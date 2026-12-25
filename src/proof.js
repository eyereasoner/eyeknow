// Proofs as Notation3: writing the steps, and reading them back so that they
// can be checked again, elsewhere and later.
import { writer, parse } from './n3.js';
import { SEARCHES } from './builtins.js';
import { RULE, keyOfRule, makeRule, triplesOf } from './rules.js';
import { concludes } from './check.js';
import { FALSE, TRUE, Var, blank, compound, fill, iri, keyOf, list, numberOf, resolve } from './terms.js';

const REASON = 'http://www.w3.org/2000/10/swap/reason#';
const BASE = 'http://proof.invalid/';

// A step has what it r:gives, and
// - a given fact its r:source;
// - an inference its r:rule, the values of its variables r:with, and as
//   r:evidence a step for each premise; one more when a step concluded the rule;
// - a built-in relation nothing more, or for one that searches what was r:asked.
// Then come the searches, with the steps they r:found, and the tables that
// confirm them: what each r:has for its goal. Those are not steps: a table that
// has too much, or too little, does not confirm anything.
export function proofText({ order, all, trusted }, nodes, prefixes, knowledge) {
  const known = new Map(prefixes), blanks = new Map(), number = new Map(order.map((node, i) => [node, `<#${i + 1}>`]));
  known.set(known.has('r') ? 'reason' : 'r', REASON);
  const out = writer(known, blanks);
  const reason = (name) => out.write(iri(REASON + name));
  const braces = (term) => (term.kind === 'triple' ? `{${out.write(term)}}` : out.write(term));
  const steps = (items) => `(${items.map((item) => number.get(item)).join(' ')})`;
  // The nodes a rule makes are written as its blank nodes.
  const ruleText = (rule) => {
    const { goals, plain, nodes: made } = rule.whole ?? rule;
    const named = (term) => (made.includes(term) ? { kind: 'named', name: `n${made.indexOf(term)}` } : term.items && !term.ground ? { ...term, items: term.items.map(named) } : term);
    return `{{${goals.map((goal) => out.write(goal.term)).join('. ')}} => ${braces(named(plain))}}`;
  };
  const makers = new Map();
  const lines = order.map((node) => {
    const parts = [`${number.get(node)} ${reason('gives')} ${braces(node.term)}`];
    let evidence = [];
    if (node.rule) {
      const { rule } = node;
      if (rule.number) makers.set(rule.number, rule);
      for (let link = node.because; link !== null; link = link.before) evidence[link.index] = link.node;
      if (rule.from) evidence.push(rule.from);
      parts.push(`${reason('rule')} ${ruleText(rule)}`);
      if (rule.size) parts.push(`${reason('with')} (${Array.from({ length: rule.size }, (_, i) => (node.env[i] ? out.write(node.env[i]) : '?none')).join(' ')})`);
    } else if (SEARCHES.has(node.term.items[1])) parts.push(`${reason('asked')} ${braces(node.goal)}`);
    else if (!node.builtin) {
      if (node.from) evidence = [node.from];
      parts.push(`${reason('source')} ${JSON.stringify(node.source)}`);
    }
    if (evidence.length) parts.push(`${reason('evidence')} ${steps(evidence)}`);
    return `${parts.join(';\n    ')}.\n`;
  });
  let count = 0;
  for (const { formula, template, found } of all.searches.values()) {
    lines.push(`<#search${++count}> ${reason('for')} (${out.write(formula)} ${out.write(template)});\n    ${reason('found')} ${steps(found)}.\n`);
  }
  const has = (name, about, terms) => lines.push(`<#${name}> ${about}${reason('has')} (${terms.map(braces).join(' ')}).\n`);
  if (all.searches.size && knowledge.derived.size) has('rules', '', [...knowledge.derived.values()]);
  if (!trusted) [...all.tables.values()].forEach(({ goal, answers }, i) => has(`table${i + 1}`, `${reason('goal')} ${braces(goal)};\n    `, answers.map((node) => node.term)));
  const definitions = nodeTexts(blanks, out, reason, makers, ruleText);
  return `${out.header()}\n${definitions.map((text) => `${text}\n`).join('')}${lines.join('\n')}\n<#proof> ${reason('component')} ${[...new Set(nodes)].map((node) => number.get(node)).join(', ') || '()'}.\n`;
}

// What each blank node is: one of a document, by its label, or one that a
// rule made for these values. The nodes among those values come first.
function nodeTexts(blanks, out, reason, makers, ruleText) {
  const texts = new Map(), pending = [...blanks.keys()].reverse();
  const inside = (term, found) => {
    if (term.kind === 'blank' || term.kind === 'skolem') found.push(term);
    else if (term.items) for (const item of term.items) inside(item, found);
    return found;
  };
  while (pending.length) {
    const term = pending.at(-1);
    const missing = texts.has(term) ? [] : (term.items ?? []).flatMap((item) => inside(item, [])).filter((item) => !texts.has(item));
    if (missing.length) { pending.push(...missing); continue; }
    pending.pop();
    if (texts.has(term)) continue;
    const self = out.write(term);
    if (term.kind === 'blank') { texts.set(term, `${self} ${reason('label')} ${JSON.stringify(term.label)}.\n`); continue; }
    const [number, index] = term.name.split('.'), values = `${reason('with')} (${term.items.map(out.write).join(' ')})`;
    const rule = makers.get(Number(number));
    texts.set(term, rule ? `${self} ${reason('node')} ${index};\n    ${reason('rule')} ${ruleText(rule)};\n    ${values}.\n` : `${self} ${values}.\n`);
  }
  return [...texts.values()];
}

// The nodes of the answers in a proof, for check(). Only what is needed to
// know what a step says is looked at here; whether it is right is for check().
export function readProof(text, knowledge) {
  knowledge.settled = true;                        // nothing is searched
  const fail = (message) => { throw new Error(`the proof does not check: ${message}`); };
  const subjects = new Map();
  const components = [];
  for (const { items: [s, p, o] } of parse(text, { base: BASE, source: 'proof', anyIri: true }).triples) {
    if (s.kind !== 'iri' || !p.value?.startsWith(REASON)) fail('it has a statement that is not a step');
    const name = p.value.slice(REASON.length);
    if (!subjects.has(s)) subjects.set(s, {});
    if (name === 'component') { if (o.kind === 'iri') components.push(o); continue; }
    if (subjects.get(s)[name]) fail(`${s.value} has ${name} twice`);
    subjects.get(s)[name] = o;
  }

  // The terms of the proof, with its nodes, and variables that a search can fill in.
  const nodes = new Map(), names = new Map(), same = new Map();
  const actual = (term) => {
    if (term.kind === 'iri') return nodes.get(term) ?? term;
    if (term.kind === 'named') return term.blank ? term : { ...term, blank: term.name.startsWith('g_') ? 'given' : term.name.startsWith('e_') };
    if (!term.items) return term;
    if (!same.has(term)) same.set(term, compound(term.kind, term.items.map(actual), term.name));
    return same.get(term);
  };
  const open = (term) => {
    if (term.kind !== 'named') return term.ground || !term.items ? term : compound(term.kind, term.items.map(open), term.name);
    if (!names.has(term.name)) names.set(term.name, new Var(term.blank));
    return names.get(term.name);
  };
  const itemsOf = (term) => (term === undefined ? [] : term.kind === 'list' ? term.items : fail('a list is expected'));
  const value = (term) => open(actual(term));

  const given = new Map(), stated = new Map();
  for (const term of knowledge.known) given.set(keyOf(term), term);
  const state = (rule) => {
    const key = keyOfRule(rule);
    if (!stated.has(key)) stated.set(key, []);
    stated.get(key).push(rule);
  };
  for (const rule of knowledge.stated) if (!rule.whole) state(rule);
  const read = (term) => {
    const [item] = term?.kind === 'formula' ? term.items : [];
    if (item?.items[1] !== RULE) fail('a rule is expected');
    return makeRule(actual(item.items[2]), actual(item.items[0]));
  };

  // What the nodes are.
  for (const [subject, { label, node, rule, with: values }] of subjects) {
    if (!label && !values || subjects.get(subject).gives) continue;
    if (label) nodes.set(subject, blank(label.value));
    else {
      const maker = rule && read(rule);
      if (maker && !(numberOf(node ?? TRUE)?.units < maker.nodes.length)) fail('a node is not made by its rule');
      nodes.set(subject, compound('skolem', itemsOf(values).map(actual), maker ? `${maker.number}.${node.value}` : 'node'));
    }
  }

  const steps = new Map();
  const step = (name) => steps.get(name) ?? fail(`${name.value ?? 'a term'} is not an earlier step`);
  const says = (term) => keyOf(term.kind === 'triple' ? compound('formula', [term]) : term);
  for (const [subject, { gives, rule: written, with: values, evidence, asked }] of subjects) {
    if (gives === undefined) continue;
    const because = itemsOf(evidence).map(step), what = value(gives);
    let node;
    if (written) {
      let rule = read(written), from;
      const key = keyOfRule(rule);
      if (because.length > rule.goals.length) {
        from = because.pop();
        // Every conclusion of it is a rule by itself.
        if (!concludes(from.term, rule)) fail(`the rule of ${subject.value} is not what its step concludes`);
        rule.from = from;
        knowledge.stated.add(rule);
      } else if (rule.head.kind === 'list') {
        // A search: what holds of its formula, holds.
        if (rule.head.items.length !== 2 || keyOfRule(makeRule(rule.head, rule.head.items[0])) !== key) fail(`the search of ${subject.value} is for something else`);
        knowledge.stated.add(rule);
      } else [rule] = stated.get(key) ?? fail(`the rule of ${subject.value} is not given`);
      const all = itemsOf(values).map(value);
      if (all.length !== rule.size || because.length !== rule.goals.length) fail(`${subject.value} has other values or evidence than its rule needs`);
      const links = because.reduce((before, item, index) => ({ node: item, index, before }), null);
      const wanted = says(what);
      // An answer is the whole conclusion of its rule; another step, one triple of it.
      const parts = triplesOf(rule.head).map((head) => ({ ...rule, head, whole: rule }));
      const own = (components.includes(subject) ? [rule] : [...parts, rule]).find((item) => says(resolve(fill(item.head, [...all]))) === wanted) ?? fail(`the rule of ${subject.value} concludes something else`);
      knowledge.stated.add(own);
      node = { term: resolve(fill(own.head, [...all])), rule: own, env: all, because: links };
    } else {
      const [term] = what.kind === 'formula' && what.items.length === 1 ? what.items : fail(`${subject.value} gives no fact`);
      if (asked) {
        const goal = value(asked).items?.[0] ?? fail('a fact is expected');
        node = { term, builtin: true, goal };
      } else if (subjects.get(subject).source) {
        node = because.length ? { term, from: because[0] } : { term: given.get(keyOf(term)) ?? fail(`the fact of ${subject.value} is not given`) };
      } else node = { term, builtin: true };
    }
    steps.set(subject, node);
  }

  // What was searched for, and what confirms it. Rules here are not given: no
  // step can rest on them.
  for (const { for: sought, found, goal, has } of subjects.values()) {
    if (sought) {
      const pair = value(sought);
      if (pair.kind !== 'list' || pair.items.length !== 2) fail('a search is for a formula and a template');
      const [formula, template] = pair.items;
      knowledge.asked.set(keyOf(pair), { formula, template, found: itemsOf(found).map(step) });
    } else if (has) {
      const terms = itemsOf(has).map((term) => (term === FALSE ? term : value(term).items?.[0] ?? fail('a fact is expected')));
      if (goal) {
        const about = value(goal).items?.[0] ?? fail('a goal is expected');
        knowledge.complete.set(keyOf(about), { goal: about, answers: terms.map((term) => ({ term })), keys: new Set(terms.map((term) => keyOf(term))) });
      } else for (const term of terms) knowledge.conclude(term, 'proof', { term: TRUE, builtin: true });
    }
  }

  // The answers must be answers to the questions.
  const asking = new Set((knowledge.questions.length ? knowledge.questions : knowledge.forward).map(keyOfRule));
  // A rule that goes on for one that concludes it is asked too.
  if (!knowledge.questions.length) for (const rule of knowledge.stated) if (rule.goesOn) asking.add(keyOfRule(rule));
  return components.map((name) => {
    const node = step(name);
    if (!node.rule || node.rule.whole || !(asking.has(keyOfRule(node.rule)) || (!knowledge.questions.length && node.rule.from))) fail(`${name.value} is no answer to a question`);
    return node;
  });
}
