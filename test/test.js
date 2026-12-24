import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import { Knowledge, check, know, parse } from '../src/index.js';
import { keyOf } from '../src/terms.js';

const path = (name) => new URL(`../examples/${name}`, import.meta.url);
const text = (name) => readFileSync(path(name), 'utf8');
const P = '@prefix : <http://example.org/>. @prefix log: <http://www.w3.org/2000/10/swap/log#>. @prefix math: <http://www.w3.org/2000/10/swap/math#>. @prefix list: <http://www.w3.org/2000/10/swap/list#>. @prefix string: <http://www.w3.org/2000/10/swap/string#>. @prefix xsd: <http://www.w3.org/2001/XMLSchema#>.\n';
const statements = (n3) => parse(n3).triples.map((item) => keyOf(item)).sort();
const documents = (name, change = (n3) => n3) => [{ text: change(text(`${name}.n3`)), name }, ...(existsSync(path(`${name}.query.n3`)) ? [{ text: text(`${name}.query.n3`), asking: true }] : [])];
// The answers to { question } => { question }, or without one what is new.
const answers = (n3, question = null, options = {}) => know([{ text: P + n3 }, ...(question ? [{ text: `${P}{${question}} => {${question}}.`, asking: true }] : [])], options).answers.map((line) => line.trim()).sort();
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
      if (node.builtin) { if (!node.supports) refused(node, 'term', { ...other }); continue; }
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
  assert.equal(value('(1 3) math:quotient ?z'), '"0.3333333333333333"^^xsd:double');
  assert.equal(value('(1 8) math:quotient ?z'), '0.125');
  assert.equal(value('(2 200) math:exponentiation ?z'), String(2n ** 200n));
  assert.equal(value('(-7 3) math:remainder ?z'), '2');
  assert.equal(value('(?y 1) math:sum ?z. (2 3) math:product ?y'), '7');
  assert.equal(value('(1 0) math:quotient ?z'), undefined);
  assert.equal(value('2 math:equalTo 2.0. ("a" "b") string:concatenation ?z'), '"ab"');
  assert.throws(() => value('(?y 1) math:sum ?z'), /too little is known for \(\?y 1\) math:sum \?z/);
});

test('what is not supported is an error, not an answer that is missing', () => {
  assert.throws(() => answers('{(1 2) list:select ?x} => {:a :b ?x}.'), /list#select is not supported yet/);
  const date = (value) => `"${value}"^^xsd:dateTime`;
  assert.throws(() => answers(`{(${date('2026-01-02T00:00:00Z')} ${date('2026-01-01T00:00:00Z')}) math:difference ?x} => {:a :b ?x}.`), /arithmetic on dateTime values is not supported yet/);
  assert.deepEqual(answers(`{${date('2026-01-01T01:00:00+02:00')} math:lessThan ${date('2026-01-01T00:00:00Z')}} => {:a :b 1}.`), [':a :b 1.']);
  assert.deepEqual(answers(`{${date('2026-01-01T01:00:00Z')} math:lessThan ${date('2026-01-01T00:00:00Z')}} => {:a :b 1}.`), []);
});

test('a contradiction stops, and errors say where they are', () => {
  const { contradiction, text: written } = know([{ text: `${P}:a a :Cat, :Dog. {?x a :Cat. ?x a :Dog} => false. {?x a :Cat} => {?x :says "meow"}.` }]);
  assert.match(contradiction, /:a a :Cat/);
  assert.equal(written, '');
  assert.throws(() => know([{ text: ':a :b\n  %.', name: 'file.n3' }]), /^Error: file\.n3:1:1: the prefix : is not declared/);
  assert.throws(() => know([{ text: `${P}:a :b`, name: 'f' }]), /f:2:6: a term expected, not "the end"/);
  assert.throws(() => answers('{:a :b :c} => {{:d :e :f} => {:g :h :i}}. :a :b :c.'), /not supported yet/);
});

test('Notation3 is read as written', () => {
  const same = (a, b) => assert.deepEqual(statements(P + a), statements(P + b));
  same(':a :b :c, :d; :e "x"@en .', ':a :b :c. :a :b :d. :a :e "x"@EN.');
  same(':a is :b of :c. :a = :b. :a has :p "\\u0041".', ':c :b :a. :a <http://www.w3.org/2002/07/owl#sameAs> :b. :a :p "A".');
  same(':a :b """x"y\n""". # comment\n', ':a :b "x\\"y\\n".');
  same('PREFIX q: <http://example.org/>\nq:a.b q:p (1 2.5 3e0 -4).', ':a.b :p (1 2.5 3e0 -4).');
});
