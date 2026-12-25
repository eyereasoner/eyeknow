import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Knowledge, check, know, parse, verify } from '../src/index.js';
import { keyOf } from '../src/terms.js';

const path = (name) => new URL(`../examples/${name}`, import.meta.url);
const text = (name) => readFileSync(path(name), 'utf8');
const P = '@prefix : <http://example.org/>. @prefix log: <http://www.w3.org/2000/10/swap/log#>. @prefix math: <http://www.w3.org/2000/10/swap/math#>. @prefix list: <http://www.w3.org/2000/10/swap/list#>. @prefix string: <http://www.w3.org/2000/10/swap/string#>. @prefix xsd: <http://www.w3.org/2001/XMLSchema#>.\n';
const statements = (n3) => parse(n3).triples.map((item) => keyOf(item)).sort();
const documents = (name, change = (n3) => n3) => [{ text: change(text(`${name}.n3`)), name }, ...(existsSync(path(`${name}.query.n3`)) ? [{ text: text(`${name}.query.n3`), asking: true }] : [])];
// The answers to { question } => { question }, or without one what is new.
const answers = (n3, question = null, options = {}) => know([{ text: P + n3 }, ...(question ? [{ text: `${P}{${question}} => {${question}}.`, asking: true }] : [])], options).answers.map((line) => line.trim()).sort();
const scale = Number(process.env.EYEKNOW_SCALE ?? 1);              // more forged proofs
const uses = (term, index) => (term.kind === 'slot' ? term.index === index : (term.items ?? []).some((item) => uses(item, index)));
const names = readdirSync(path('')).filter((name) => name.endsWith('.answer.n3')).map((name) => name.replace('.answer.n3', ''));
assert.equal(names.length, 11);

for (const name of names) {
  test(`${name}: the answer of eye, whatever the order of facts and rules, and a proof that is Notation3`, () => {
    const expected = statements(text(`${name}.answer.n3`));
    const { triples, prefixes } = parse(text(`${name}.n3`));
    const question = existsSync(path(`${name}.query.n3`)) ? parse(text(`${name}.query.n3`)).triples : [];
    let seed = 7;
    for (let round = 0; round < 4; round++) {
      const knowledge = new Knowledge();
      const order = [...triples];
      if (round) for (let i = order.length - 1; i > 0; i--) { seed = (seed * 48271) % 2147483647; const j = seed % (i + 1); [order[i], order[j]] = [order[j], order[i]]; }
      knowledge.add(order);
      knowledge.add(question, { asking: true });
      const nodes = (knowledge.questions.length ? knowledge.questions : knowledge.forward).flatMap((rule) => knowledge.ask(rule));
      const found = new Set(nodes.flatMap((node) => (node.term.kind === 'formula' ? node.term.items : [node.term])).filter((item) => question.length || knowledge.questions.length || !knowledge.known.has(item)).map((item) => keyOf(item)));
      assert.deepEqual([...found].sort(), expected);
      check(nodes, knowledge);
    }
    assert.ok(prefixes.size);
    const proof = parse(know(documents(name), { proof: true }).text).triples;
    assert.ok(proof.some((item) => item.items[1].value.endsWith('reason#component')));
  });
}

test('changing a value, a rule or a premise of a proof makes it fail', () => {
  let count = 0;
  for (const name of names) {
    const knowledge = new Knowledge();
    knowledge.add(parse(text(`${name}.n3`)).triples);
    if (existsSync(path(`${name}.query.n3`))) knowledge.add(parse(text(`${name}.query.n3`)).triples, { asking: true });
    const nodes = (knowledge.questions.length ? knowledge.questions : knowledge.forward).flatMap((rule) => knowledge.ask(rule));
    const { order } = check(nodes, knowledge);
    const other = parse(`${P}:other :than :these.`).triples[0];
    const refused = (node, key, value) => {
      const kept = node[key];
      node[key] = value;
      assert.throws(() => check(nodes, knowledge), /does not check/, `${name} ${key}`);
      node[key] = kept;
      count++;
    };
    for (const node of order.filter((item, i) => i % Math.ceil(order.length / 20) === 0)) {
      if (node.builtin) { refused(node, 'term', { ...other }); continue; }
      refused(node, 'term', other);
      if (!node.rule) continue;
      const used = node.env.findIndex((value, i) => value && [node.rule.head, ...node.rule.goals.map((goal) => goal.term)].some((term) => uses(term, i)));
      if (used >= 0) refused(node, 'env', node.env.with(used, other.items[0]));
      refused(node, 'rule', { ...node.rule });
      if (node.because) { refused(node, 'because', node.because.before); refused(node, 'because', { ...node.because, node: { term: other, rule: node.rule, env: node.env, because: null } }); refused(node, 'because', { ...node.because, node }); }
    }
    check(nodes, knowledge);
  }
  assert.ok(count > 200, `${count} changes`);
});

const saved = (name, change) => { const all = documents(name, change); return [know(all, { proof: true }).text, all]; };
test('a saved proof can be read back and checked, also with nodes, concluded rules and quoted formulas', () => {
  const programs = [...names.map((name) => documents(name)), ...[
    [':a a :P; :q [ :r _:u ]. _:u :s 1. {?x a :P} => {?x :parent _:y. _:y :of ?x}. {?y :of ?x} => {?y :has _:z}.', '?x ?p ?y. ?y ?q ?z'],
    [':m a :Cat. :c a :Dog. {?x a :Cat} => {{?y a :Dog} => {?y :fears ?x, _:n}}.', '?x :fears ?y'],
    [':e :says {{?x a :Glitter} => {?x a :Gold, ?k}. :e :is :wise}. {:e :says ?all} => ?all. :s a :Glitter.', '?x a :Gold. ?y :is ?z'],
    ['{:r :s :t. :d :e _:f} :p :o. {{?x :e ?y. ?z :s ?w} :p ?o} => {{?x :e ?y} :q ?z}.', '?f :q ?z'],
    ['{:it :is :raining} => {:ground :is :wet}. {:ground :is :wet} => false. {?p => ?c. ?c => false} => {?p => false}.', '?p => false'],
    ['{(1 3) math:quotient ?z. (?z 3.0) math:product ?y. (:a) log:skolem ?s} => {?s :is ?z, ?y, "a\\"b\\n"@en}.', '?x :is ?y'],
    [':a :p 1, 2; :name "A". {(?v {?x :p ?v} ?l) log:collectAllIn ?s. ?s2 log:notIncludes {?x :r ?w}. ?x :name ?n. {?x :name ?n} log:callWithOptional {?x :r ?k}} => {?x :all ?l}.', '?x :all ?y'],
  ].map(([data, question]) => [{ text: P + data }, { text: `${P}{${question}} => {${question}}.`, asking: true }])];
  for (const all of programs) {
    const { answers: expected } = know(all);
    assert.ok(expected.length);
    assert.deepEqual(verify(know(all, { proof: true }).text, all).answers, expected);
  }
});

// What came with the Notation3 suite, all in one: reading a formula, looking in
// it, rules that go on for the one that concludes them, and equal numbers.
const FORMULAS = `${P}:e :says { :a :likes :b. :b :likes _:c. _:c :age 1.50 }. :l :of [ rdf:first 1.0; rdf:rest [ rdf:first 2; rdf:rest () ] ].
{ :e :says ?f. ?f log:includes { ?x :likes ?y } } => { ?x :loves ?y }.
{ :e :says ?f. ?f log:notIncludes { ?z :likes :a } } => { :a :is :alone }.
{ :l :of ?l. ?l list:length ?n. ?l list:first "1"^^xsd:decimal } => { :l :size ?n }.
{ ?x math:negation ?y } => { { ?x math:sum 3 } => { :no :way ?y }. }.
{ ?x math:cos ?y. _:p math:sin _:q } => { { ?x math:cos 1.0 } => { :zero :cos ?x, ?y } }.
{ { :a :b 1. { ?p :b ?q } => { ?q :c ?p } } log:conclusion ?c. ?c log:includes { ?x :c ?y } } => { ?x :rests ?y }.`;
test('a forged proof proves nothing that does not follow', () => {
  let seed = 11, refused = 0, tried = 0;
  const random = (n) => { seed = (seed * 48271) % 2147483647; return seed % n; };
  const derived = [{ text: `${P}:m a :Cat. :c a :Dog. :k a :Cow. {?x a :Cat} => {{?y a :Dog} => {?y :fears ?x, _:n}}. {?x a :Cow} => {?x :gives 1.5}.` }, { text: `${P}{?x ?p ?y} => {?x ?p ?y}.`, asking: true }];
  for (const all of [...['path', 'socrates', 'witch', 'zebra', 'peano', 'meal', 'dog', 'defeasible-logic', 'access-control-policy'].map((name) => documents(name)), derived, [{ text: FORMULAS }]]) {
    const proof = know(all, { proof: true }).text, tokens = proof.split(/(\s+|(?<=[({])|(?=[)}])|(?=\.\s))/);
    const places = tokens.flatMap((token, i) => (/\S/.test(token) ? [i] : [])), same = (line) => line.replace(/_:b\d+/g, '_:b'), truth = new Set(know(all).answers.map(same));
    const start = performance.now();
    for (let i = 0; i < 1500 * scale && performance.now() - start < 1000 * scale; i++) {
      const forged = [...tokens], a = places[random(places.length)], b = places[random(places.length)];
      if (random(4) === 0) forged[a] = '';
      else if (random(2)) forged[a] = tokens[b];
      else [forged[a], forged[b]] = [tokens[b], tokens[a]];
      const text = forged.join('');
      if (text === proof) continue;
      tried++;
      let found = [];
      try { found = verify(text, all).answers; } catch (error) { assert.ok(!(error instanceof TypeError), `${error.stack}`); refused++; }
      for (const line of found) assert.ok(truth.has(same(line)), `${line} from\n${forged.slice(a - 9, a + 9).join('')}`);
    }
  }
  assert.ok(refused > tried * 0.5, `${refused} of ${tried}`);
});

test('a proof cannot leave open what a built-in relation is about', () => {
  for (const premise of ['?x log:notEqualTo 3', '3 log:notEqualTo ?x', '?x log:equalTo 3', '?x math:lessThan 3', '(?x) log:notEqualTo (3)', '(1 2) list:notMember ?x', '?x string:notMatches "a"', '?x math:cos 1.0']) {
    for (const open of ['?x', '?v_0', '?e_0', '_:x']) {
      const rule = `{${premise}} => {:a :is :other}`;
      const proof = `${P}@prefix r: <http://www.w3.org/2000/10/swap/reason#>. <#1> r:gives {${premise.replace('?x', open)}}. <#2> r:gives {:a :is :other}; r:rule {${rule}}; r:with (${open}); r:evidence (<#1>). <#proof> r:component <#2>.`;
      assert.throws(() => verify(proof, [{ text: `${P}${rule}.` }]), /does not check/, `${premise} with ${open}`);
    }
  }
});

test('the command writes a proof and checks it, whole, through a pipe', () => {
  const at = mkdtempSync(join(tmpdir(), 'eyeknow-')), run = (...args) => spawnSync(process.execPath, [fileURLToPath(new URL('../eyeknow.js', import.meta.url)), ...args], { encoding: 'utf8', maxBuffer: 1e9 });
  try {
    const data = join(at, 'data.n3'), proof = join(at, 'proof.n3'), count = 5000;
    writeFileSync(data, `${P}${Array.from({ length: count }, (_, i) => `:n${i} a :A.`).join('\n')}\n{?x a :A} => {?x a :B}.`);
    writeFileSync(proof, run('--proof', data).stdout);
    const good = run('--check', proof, data);
    assert.equal(good.status, 0, good.stderr);
    assert.match(good.stdout, /^# The proof checks, in 10000 steps\./);
    assert.equal(good.stdout.match(/ a :B\.\n/g).length, count);
    writeFileSync(data, readFileSync(data, 'utf8').replace(':n7 a :A.', ''));
    const bad = run('--check', proof, data);
    assert.equal(bad.status, 1);
    assert.equal(bad.stdout, '');
    assert.match(bad.stderr, /^eyeknow: the proof does not check: the fact of .* is not given\n$/);
  } finally { rmSync(at, { recursive: true }); }
});

test('the command reads the documents that rules name, and tells what is missing', () => {
  const at = mkdtempSync(join(tmpdir(), 'eyeknow-')), run = (name) => spawnSync(process.execPath, [fileURLToPath(new URL('../eyeknow.js', import.meta.url)), join(at, name)], { encoding: 'utf8' });
  try {
    writeFileSync(join(at, 'other.n3'), `${P}:a :b :c.`);
    const rule = (name) => `${P}{ <${name}> log:semantics ?f. ?f log:includes { ?x :b ?y } } => { ?x :has ?y }.`;
    writeFileSync(join(at, 'good.n3'), rule('other.n3'));
    writeFileSync(join(at, 'none.n3'), rule('nothing.n3'));
    const good = run('good.n3'), none = run('none.n3');
    assert.deepEqual([good.status, good.stderr], [0, '']);
    assert.match(good.stdout, /^:a :has :c\.$/m);
    assert.equal(none.status, 3);
    assert.match(none.stderr, /^# eyeknow: cannot read file:.*nothing\.n3: /);
  } finally { rmSync(at, { recursive: true }); }
});

test('a saved proof shows that a search missed nothing', () => {
  const [proof, all] = saved('meal');
  assert.equal(verify(proof, all).trusted, 0);
  assert.equal(verify(proof, all).searches, 2);
  const refuse = (change, pattern) => {
    const text = change(proof);
    assert.notEqual(text, proof);
    assert.throws(() => verify(text, all), pattern);
  };
  // Each forgery makes the lasagne seem safe for Kim, or leaves out what shows it.
  const [table] = proof.match(/<#table\d+> r:goal \{:lasagne :contains \?\w+\};\s+r:has .*\n/);
  refuse((text) => text.replace(table, table.replace(' {:lasagne :contains :cashews}', '')), /a table has not all answers/);
  refuse((text) => text.replace(table, ''), /a table is missing/);
  refuse((text) => text.replace(/<#search1>[^.]*\.\n/, ''), /a search is missing/);
  // A fact that is new since the proof was made.
  assert.throws(() => verify(proof, documents('meal', (n3) => `${n3}\n:rice a :Nut.`)), /does not check/);
  // An entry that is not the goal does not make a table complete.
  const small = [{ text: `${P}:a a :C. {:a a :C} => {:a :p 1}. {?s log:notIncludes {:a :p 1}} => {:a :lacks :p}.` }, { text: `${P}{:a ?p ?x} => {:a ?p ?x}.`, asking: true }];
  const empty = [{ text: small[0].text.replace(':a a :C. {', '{') }, small[1]];
  const lacking = know(empty, { proof: true }).text;
  assert.deepEqual(verify(lacking, empty).answers, [':a :lacks :p.\n']);
  for (const entry of ['', '{:b :p 1}', '{:a :p 2}', '{:a :p 1}']) {
    assert.throws(() => verify(lacking.replace(/r:goal \{:a :p 1\};\s+r:has \(\)/, `r:goal {:a :p 1}; r:has (${entry})`), small), /does not check/, entry);
  }
});

test('two rules that each hold when the other does not have no proof, either way', () => {
  const all = [{ text: `${P}{?s log:notIncludes {:a :q 1}} => {:a :p 1}. {?s log:notIncludes {:a :p 1}} => {:a :q 1}.` }, { text: `${P}{:a ?p 1} => {:a ?p 1}.`, asking: true }];
  assert.throws(() => know(all), /depends on whether/);
  const proof = `@prefix r: <http://www.w3.org/2000/10/swap/reason#>. ${P}
<#1> r:gives {?s log:notIncludes {:a :q 1}}; r:asked {?s log:notIncludes {:a :q 1}}.
<#2> r:gives {:a :p 1}; r:rule {{?s log:notIncludes {:a :q 1}} => {:a :p 1}}; r:with (?s); r:evidence (<#1>).
<#3> r:gives {:a :p 1}; r:rule {{:a ?p 1} => {:a ?p 1}}; r:with (:p); r:evidence (<#2>).
<#5> r:gives ({:a :p 1} true); r:rule {{:a :p 1} => ({:a :p 1} true)}; r:evidence (<#2>).
<#search1> r:for ({:a :q 1} true); r:found ().
<#search2> r:for ({:a :p 1} true); r:found (<#5>).
<#table1> r:goal {:a :q 1}; r:has ().
<#table2> r:goal {:a :p 1}; r:has ({:a :p 1}).
<#proof> r:component <#3>.`;
  assert.throws(() => verify(proof, all), /rests on itself/);
  // Rules that conclude such rules: neither can come first.
  assert.throws(() => answers(':t :on 1. {:t :on 1. ?s log:notIncludes {:a :q 1}} => {{:t :on 1} => {:a :p 1}}. {:t :on 1. ?s log:notIncludes {:a :p 1}} => {{:t :on 1} => {:a :q 1}}.', ':a ?p 1'), /concluded from what was not known|depends on whether/);
});

test('a search that a concluded rule rests on is trusted, and counted', () => {
  const all = [{ text: `${P}:a a :C. {?x a :C. ?s log:notIncludes {?x :old ?y}} => {{?z a :C} => {?z :near ?x}}.` }, { text: `${P}{?x :near ?y} => {?x :near ?y}.`, asking: true }];
  assert.equal(verify(know(all, { proof: true }).text, all).trusted, 1);
});

test('a proof is about the facts and the question it is checked against', () => {
  const [proof, all] = saved('socrates');
  assert.throws(() => verify(proof, documents('socrates', (n3) => n3.replace(':Socrates a :Human', ':Plato a :Human'))), /the fact of .* is not given/);
  assert.throws(() => verify(proof, documents('socrates', (n3) => n3.replace(/\{\s*\?A/, '{ ?S :is :known. ?A'))), /does not check/);
  assert.throws(() => verify(proof, [all[0], { text: `${P}{?x :is ?y} => {?x :is ?y}.`, asking: true }]), /does not check/);
});

test('=> and <= are one kind of rule, and rules that need each other finish', () => {
  for (const rules of ['{?x :edge ?y} => {?x :path ?y}. {?x :path ?y. ?y :path ?z} => {?x :path ?z}.', '{?x :path ?z} <= {?x :path ?y. ?y :path ?z}. {?x :path ?y} <= {?x :edge ?y}.']) {
    assert.deepEqual(answers(`:a :edge :b. :b :edge :c. :c :edge :a. ${rules}`, ':a :path ?x'), [':a :path :a.', ':a :path :b.', ':a :path :c.']);
  }
  assert.deepEqual(answers('{?x :even true} <= {?y :odd true. ?y :next ?x}. {?x :odd true} <= {?y :even true. ?y :next ?x}. :0 :even true; :next :1. :1 :next :2. :2 :next :1.', '?x :even true'), [':0 :even true.', ':2 :even true.']);
  assert.deepEqual(answers('{?x ?p ?y. ?p :inverse ?q} => {?y ?q ?x}. :child :inverse :parent. :a :child :b.', '?x :parent ?y'), [':b :parent :a.']);
});

test('negation and collecting see all that follows, or are refused', () => {
  assert.deepEqual(answers(':a a :Bird. :b a :Bird; :broken :wing. {?x :broken ?y} => {?x :grounded true}. {?x a :Bird. ?s log:notIncludes {?x :grounded true}} => {?x :flies true}.', '?x :flies true'), [':a :flies true.']);
  // The variable is known only from the premise after it.
  assert.deepEqual(answers(':a a :C. :b a :C; :p 1. {?s log:notIncludes {?x :p ?y}. ?x a :C} => {?x :lacks :p}.'), [':a :lacks :p.']);
  assert.deepEqual(answers(':a :p 3, 1, 2. {(?v {:a :p ?v} ?l) log:collectAllIn ?s. ?l list:sort ?m} => {:a :all ?m}.'), [':a :all (1 2 3).']);
  assert.throws(() => answers(':a a :C. {?x a :C. ?s log:notIncludes {?x :p true}} => {?x :p true}.'), /depends on whether it does not hold/);
  assert.throws(() => answers(':a a :C. {?x a :C. ?s log:notIncludes {?x :q true}} => {?x :p true}. {?x a :C. ?s log:notIncludes {?x :p true}} => {?x :q true}.'), /depends on whether it does not hold/);
});

test('a blank node in a conclusion is one new node for the same values', () => {
  assert.deepEqual(answers(':a a :P. :b a :P. {?x a :P} => {?x :parent _:y. _:y a :P2}.'), ['_:b0 a :P2.', '_:b1 a :P2.', ':a :parent _:b0.', ':b :parent _:b1.'].sort());
  assert.deepEqual(answers(':a :p _:u; :q [ :r 1 ].', '?x :q ?y. ?y :r ?z'), [':a :q _:b0.', '_:b0 :r 1.'].sort());
  assert.throws(() => answers(':a a :P. {?x a :P} => {?x :parent _:y. _:y a :P}.', null, { limit: 10000 }), /stopped after 10000 steps/);
});

test('arithmetic is exact, and waits for its values', () => {
  const value = (premise) => answers(`{${premise}} => {:x :is ?z}.`)[0]?.slice(7, -1);
  assert.equal(value('(0.1 0.2) math:sum ?z'), '0.3');
  assert.equal(value('(1 3) math:quotient ?z'), '0.3333333333333333e0');
  assert.equal(value('(1 8) math:quotient ?z'), '0.125');
  assert.equal(value('(2 200) math:exponentiation ?z'), String(2n ** 200n));
  assert.equal(value('(-7 3) math:remainder ?z'), '-1');
  assert.equal(value('(?y 1) math:sum ?z. (2 3) math:product ?y'), '7');
  assert.equal(value('(1 0) math:quotient ?z'), undefined);
  assert.equal(value('2 math:equalTo 2.0. ("a" "b") string:concatenation ?z'), '"ab"');
});

test('what came with the Notation3 suite, and its proof', () => {
  const all = [{ text: FORMULAS }], { answers: found, unknown } = know(all);
  const facts = found.map((line) => line.trim()).filter((line) => !line.includes('=>'));
  assert.deepEqual(facts.sort(), [':1 :rests :a.', ':a :is :alone.', ':a :loves :b.', ':b :loves _:g0.', ':l :size 2.', ':zero :cos 0.0.', ':zero :cos 1.0.'].map((line) => line.replace(':1', '1')).sort());
  assert.equal(unknown.length, 1);
  assert.match(unknown[0], /too little is known for .* math:negation|math:sum/);
  assert.deepEqual(verify(know(all, { proof: true }).text, all).answers.sort(), found.sort());
});

test('a rule that knows too little gives nothing, and that is told', () => {
  const rules = `${P}:a a :C. { ?x string:contains "a" } => { ?x :has "a" }. { ?x a :C } => { ?x :ok true }.`;
  const { answers: found, unknown } = know([{ text: rules }]);
  assert.deepEqual(found, [':a :ok true.\n']);
  assert.match(unknown.join(), /^too little is known for \?x string:contains "a"/);
  // But what is not known must be sure.
  assert.throws(() => answers('{?x string:contains "a"} => {:a :has "a"}. {?s log:notIncludes {:a :has "a"}} => {:a :is :free}.'), /too little is known/);
  assert.deepEqual(answers('{?x string:contains "a"} => {:a :has "a"}. {:a :has "a"} => {:a :is :full}. {?s log:notIncludes {:a :is :old}} => {:a :is :free}.'), [':a :is :free.']);
});

test('other documents: what is in them, and what cannot be read', () => {
  const read = (name) => ({ 'http://e/a': '@prefix : <#>. :x :p 1. { ?x :p ?y } => { ?x :q ?y }.', 'http://e/bad': ':x :p' })[name] ?? (() => { throw new Error('HTTP 404'); })();
  const all = [{ text: `${P}{ <http://e/a> log:semantics ?f. ?f log:conclusion ?c. ?c log:includes { ?x <http://e/a#q> ?y } } => { ?x :has ?y }. { <http://e/none> log:semantics ?f } => { :a :b ?f }. { <http://e/bad> log:semanticsOrError ?f. ?f log:rawType ?t } => { :bad :is ?t }.` }];
  const { answers: found, unknown, text: proof } = { ...know(all, { read }), text: know(all, { read, proof: true }).text };
  assert.deepEqual(found, ['<http://e/a#x> :has 1.\n', ':bad :is log:Literal.\n']);
  assert.deepEqual(unknown, ['cannot read http://e/none: HTTP 404']);
  assert.deepEqual(verify(proof, all, { read }).answers, found);
  assert.throws(() => verify(proof, all), /does not check/);
});

test('numbers of one type are equal by value, and a quoted blank node is something', () => {
  assert.deepEqual(answers(':a :p 1.50, "1"^^xsd:double. {:a :p "1.5"^^xsd:decimal, 1.0e0. "01"^^xsd:integer log:equalTo 1. 1 log:notEqualTo 1.0} => {:a :is 1}.'), [':a :is 1.']);
  const says = '_:x :says { _:y :b :c }.';
  assert.equal(answers(`${says} { ?a :says { ?a :b :c } } => { :a :is 1 }.`).length, 0);
  assert.equal(answers(`${says} { ?a :says { :d :b :c } } => { :a :is 1 }.`).length, 0);
  assert.equal(answers(`${says} { ?a :says { ?d :b :c } } => { :a :is 1 }.`).length, 1);
  assert.equal(answers(':x :says { :d :b :c }. { ?a :says { _:z :b :c } } => { :a :is 1 }.').length, 1);
});

const suite = new URL('../.cache/notation3tests/', import.meta.url);
test('the Notation3 suite passes', { skip: existsSync(suite) ? false : 'npm run sync fetches it' }, () => {
  const { stdout } = spawnSync(process.execPath, [fileURLToPath(new URL('../tools/notation3tests.js', import.meta.url))], { encoding: 'utf8' });
  assert.match(stdout, /^(\d{4,})\/\1 tests of the Notation3 suite pass\n$/);
});

test('what is not supported is an error, not an answer that is missing', () => {
  assert.throws(() => answers('{(1 2) list:shuffle ?x} => {:a :b ?x}.'), /list#shuffle is not supported yet/);
  const date = (value) => `"${value}"^^xsd:dateTime`;
  assert.throws(() => answers(`{(${date('2026-01-02T00:00:00Z')} ${date('2026-01-01T00:00:00Z')}) math:difference ?x} => {:a :b ?x}.`), /arithmetic on dateTime values is not supported yet/);
  assert.deepEqual(answers(`{${date('2026-01-01T01:00:00+02:00')} math:lessThan ${date('2026-01-01T00:00:00Z')}} => {:a :b 1}.`), [':a :b 1.']);
  assert.deepEqual(answers(`{${date('2026-01-01T01:00:00Z')} math:lessThan ${date('2026-01-01T00:00:00Z')}} => {:a :b 1}.`), []);
});

test('a rule can conclude rules, also from data and from each other', () => {
  assert.deepEqual(answers(':m a :Cat. :c a :Dog. {?x a :Cat} => {{?y a :Dog} => {?y :fears ?x}}.', '?a :fears ?b'), [':c :fears :m.']);
  assert.deepEqual(answers(':part a :Transitive. :a :part :b. :b :part :c. {?p a :Transitive} => {{?x ?p ?y. ?y ?p ?z} => {?x ?p ?z}}.', ':a :part ?x'), [':a :part :b.', ':a :part :c.']);
  assert.deepEqual(answers(':e :says {{?x a :Glitter} => {?x a :Gold}. :e :is :wise}. {:e :says ?all} => ?all. :s a :Glitter.', '?x a :Gold. ?y :is :wise'), [':e :is :wise.', ':s a :Gold.']);
  // A concluded rule makes another one hold.
  assert.deepEqual(answers(':x a :A. {?x a :A} => {{?y a :B} => {{?z a :C} => {?z :of ?x, ?y}}}. :y a :B. :z a :C.', ':z :of ?w'), [':z :of :x.', ':z :of :y.']);
  // A blank node in it is a new node for each value of the concluded rule.
  assert.equal(answers(':t :on true. :a a :P. :b a :P. {:t :on true} => {{?x a :P} => {?x :has _:n}}.', '?x :has ?n').length, 2);
  // The proof rests on what concluded the rule.
  const { text: proof } = know([{ text: `${P}:m a :Cat. :c a :Dog. {?x a :Cat} => {{?y a :Dog} => {?y :fears ?x}}.` }, { text: `${P}{?a :fears ?b} => {?a :fears ?b}.`, asking: true }], { proof: true });
  assert.match(proof, /r:gives \{:m a :Cat\}/);
  assert.throws(() => answers(':a a :A. {:a a :A. ?s log:notIncludes {:a a :B}} => {{:a a :A} => {:a a :B}}.', '?x a :B'), /concluded from what was not known|depends on whether/);
  assert.throws(() => answers('{?x a :A} => {{:a a :B} => ?y}. :a a :A, :B.', '?x a :B'), /parts are not known/);
  assert.throws(() => answers(':a :says 3. {:a :says ?x} => ?x.', '?x a :B'), /not a formula/);
  assert.ok(know([{ text: `${P}:a :says false. {:a :says ?x} => ?x.` }]).contradiction);
});

test('rules are data: a premise can ask for them', () => {
  assert.deepEqual(answers('{:it :is :raining} => {:ground :is :wet}. {:ground :is :wet} => false. {?p => ?c. ?c => false} => {?p => false}.', '?p => false').length, 2);
  assert.deepEqual(answers('{:a :b ?x} <= {?x :c :d}. {{:a :b ?y} <= ?w} => {:body :is ?w}.', ':body :is ?w').length, 1);
  const { contradiction } = know([{ text: `${P}{:it :is :raining} => {:ground :is :wet}. {:ground :is :wet} => false. {?p => ?c. ?c => false} => {?p => false}. :it :is :raining.` }]);
  assert.ok(contradiction);
});

test('formulas are equal whatever the order of their triples', () => {
  const data = '{:r :s :t. :d :e :f} :p :o.';
  assert.deepEqual(answers(data, '{:d :e :f. :r :s :t} :p ?o').length, 1);
  assert.deepEqual(answers(data, '{:d ?e :f. ?r :s :t. :d :e :f} :p ?o').length, 1);
  assert.deepEqual(answers(`${data} {{?x :s ?y. ?x2 :e ?y2} :p :o} => {?x :and ?x2}.`), [':r :and :d.']);
  assert.deepEqual(answers(data, '{:d ?e :f} :p ?o'), []);
  assert.deepEqual(answers(data, '{:d :e :f. ?x :s :z} :p ?o'), []);
  // Two ways to be equal are two answers.
  assert.deepEqual(answers('{:a :n 1. :b :n 2} :p :o. {{?x :n ?i. ?y :n ?j} :p :o} => {?x :and ?y}.'), [':a :and :b.', ':b :and :a.']);
});

test('searches: calls, options, choices and maps', () => {
  const data = ':a a :P; :name "A". :b a :P. ';
  assert.deepEqual(answers(`${data}{?x a :P. ?s log:includes {?x :name ?n}} => {?x :is ?n}.`), [':a :is "A".']);
  assert.deepEqual(answers(`${data}{{?x a :P} log:callWithOptional {?x :name ?n}. ({?x :name ?m} {?r log:equalTo "named"} {?r log:equalTo "unnamed"}) log:ifThenElseIn ?s} => {?x :is ?r}.`), [':a :is "named".', ':b :is "unnamed".']);
  assert.deepEqual(answers('{((1 2 3) math:negation) list:map ?l} => {:x :is ?l}.'), [':x :is (-1 -2 -3).']);
  // Two searches with the same variable inside do not wait for each other.
  assert.deepEqual(answers(`${data}{(?x {?x a :P} ?l) log:collectAllIn ?s. (?x {?x :name ?n} ?m) log:collectAllIn ?s. (?l!list:length ?m!list:length) math:sum ?n2} => {:x :is ?n2}.`), [':x :is 3.']);
  assert.deepEqual(answers('{((3 1 3 2) ">=") list:sort ?l. (?l 0) list:memberAt ?f. ?l list:select (2 ?r)} => {:x :is ?l, ?f, ?r}.'), [':x :is (3 3 1).', ':x :is (3 3 2 1).', ':x :is 3.']);
});

test('a contradiction stops, and errors say where they are', () => {
  const { contradiction, text: written } = know([{ text: `${P}:a a :Cat, :Dog. {?x a :Cat. ?x a :Dog} => false. {?x a :Cat} => {?x :says "meow"}.` }]);
  assert.match(contradiction, /:a a :Cat/);
  assert.equal(written, '');
  assert.throws(() => know([{ text: ':a :b\n  %.', name: 'file.n3' }]), /^Error: file\.n3:1:1: the prefix : is not declared/);
  assert.throws(() => know([{ text: `${P}:a :b`, name: 'f' }]), /f:2:6: a term expected, not "the end"/);
});

test('Notation3 is read as written', () => {
  const same = (a, b) => assert.deepEqual(statements(P + a), statements(P + b));
  same(':a :b :c, :d; :e "x"@en .', ':a :b :c. :a :b :d. :a :e "x"@EN.');
  same(':a is :b of :c. :a = :b. :a has :p "\\u0041".', ':c :b :a. :a <http://www.w3.org/2002/07/owl#sameAs> :b. :a :p "A".');
  same(':a :b """x"y\n""". # comment\n', ':a :b "x\\"y\\n".');
  same('[ id :a :p 4.e2 ]. :c <- :q :a. :a :r """"""".', ':a :p 4.e2. :a :q :c. :a :r "\\"".');
  assert.equal(parse('@base <http://a/b/c;p?q>. <../../g> <?y> <g;x=1/../y>.').triples[0].items.map((item) => item.value).join(' '), 'http://a/g http://a/b/c;p?y http://a/b/y');
  for (const wrong of ['<http://e/\\u0020x>', '"\\uD800"', '"\\u0000"', 'e.:x']) assert.throws(() => parse(`@prefix e.: <http://e/>. @prefix : <http://e/>. :a :b ${wrong}.`), wrong);
  same('PREFIX q: <http://example.org/>\nq:a.b q:p (1 2.5 3e0 -4).', ':a.b :p (1 2.5 3e0 -4).');
});

test('the paper names the version of the package', () => {
  const read = (name) => readFileSync(new URL(`../${name}`, import.meta.url), 'utf8');
  assert.equal(read('PAPER.md').match(/^Version: +eyeknow (.*)$/m)[1], JSON.parse(read('package.json')).version);
});
