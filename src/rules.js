// Rules: how a document's rules become premises and a conclusion with slots.
import { BUILTINS, SAMPLES, SEARCHES, formulas } from './builtins.js';
import { writer } from './n3.js';
import { FALSE, NS, TRUE, Var, compound, deref, fill, iri, keyOf, list, match, resolve, slot, triple, unifiers, variablesOf } from './terms.js';

export const RULE = iri(`${NS.log}implies`), REVERSED = iri(`${NS.log}isImpliedBy`);
// These hold when their formula does, so a rule can have it as premises itself.
const INCLUDES = new Set([`${NS.log}includes`, 'http://eulersharp.sourceforge.net/2003/03swap/log-rules#call'].map(iri)), CALL = iri(`${NS.log}call`);
export const QUESTION = new Set([iri(`${NS.log}impliesAnswer`), iri(`${NS.log}query`)]);

export const triplesOf = (term) => (term.kind === 'formula' ? term.items : term.kind === 'triple' ? [term] : []);
// Where Notation3 and eye have their built-in relations. One that eyeknow does
// not have must not look like a relation that does not hold.
export const RESERVED = /^http:\/\/(www\.w3\.org\/(2000\/10\/swap\/(log|math|list|string|time|crypto|graph|os)#|2007\/rif-builtin-(function|predicate)#)|eulersharp\.sourceforge\.net\/2003\/03swap\/(log|prolog)-?(rules|flags)?#)/;
export const isFormula = (term) => term.kind === 'formula' || term === TRUE || term === FALSE;

// b <= a is a => b.
export const straight = (item) => (item.items[1] === REVERSED ? triple(item.items[2], RULE, item.items[0]) : item);
// That is so for one that looks in ?all, a variable that nothing else gives a
// value; known has the variables that something could.
function premisesOf(body, known = namesIn(body)) {
  return triplesOf(body).flatMap((item) => {
    const [s, p, o] = item.items;
    if (INCLUDES.has(p) && s.kind === 'named' && !known.has(s.name) && o.kind === 'formula') return premisesOf(o, known);
    if (p === CALL && isFormula(s) && isFormula(o) && s !== FALSE && o !== FALSE) return [...premisesOf(s, known), ...premisesOf(o, known)];
    return [straight(item)];
  });
}
// The variables of a formula, but those that only say where a search looks.
function namesIn(term, found = new Set()) {
  if (term.kind === 'named') found.add(term.name);
  else if (term.kind === 'triple') term.items.forEach((item, i) => { if (i !== SEARCHES.get(term.items[1])?.where || item.kind !== 'named') namesIn(item, found); });
  else if (term.items && !term.ground) for (const item of term.items) namesIn(item, found);
  return found;
}
// A rule as data, with variables a search can fill in.
export const asData = (term, names = new Map()) => rewrite(term, (item) => {
  if (item.kind !== 'named') return undefined;
  if (!names.has(item.name)) names.set(item.name, new Var(item.blank));
  return names.get(item.name);
});

// The formula of a document, which says something: its blank nodes are things.
formulas.asData = (term) => {
  const names = new Map();
  return rewrite(term, (item) => {
    if (item.kind !== 'named') return undefined;
    if (!names.has(item.name)) names.set(item.name, new Var(item.blank && 'given'));
    return names.get(item.name);
  });
};

// Replace what change() maps, in a whole term.
function rewrite(term, change) {
  const found = change(term);
  if (found !== undefined) return found;
  return term.items === undefined || term.ground ? term : compound(term.kind, term.items.map((item) => rewrite(item, change)), term.name);
}
function slotsIn(term, found = new Set()) {
  if (term.kind === 'slot') found.add(term.index);
  else if (term.items !== undefined && !term.ground) for (const item of term.items) slotsIn(item, found);
  return found;
}

// A rule: its conclusion and premises, with a slot for each variable. A
// blank node of the conclusion is a new node, made from the values of the
// conclusion's variables: the same ones give the same node, also when the rule
// is written twice.
const numbers = new Map();
export function makeRule(head, body, source = '') {
  const slots = new Map();
  const nameOf = (term) => (term.kind === 'var' ? term : term.name);
  // A blank node that is only inside a formula of the conclusion is said there.
  let blankIs = true;
  const place = (term) => {
    if (term.kind !== 'named' && term.kind !== 'var') return undefined;
    const name = nameOf(term);
    if (!slots.has(name)) slots.set(name, slot(slots.size, term.kind === 'var' ? '' : name, term.blank && blankIs));
    return slots.get(name);
  };
  const made = new Set(), values = new Set();
  const look = (term, inner) => {
    if (term.kind === 'named' || term.kind === 'var') (term.blank && !inner && !slots.has(nameOf(term)) ? made : values).add(term);
    else if (term.items && !term.ground) for (const item of term.items) look(item, inner || term.kind === 'formula');
  };
  const premises = premisesOf(body).map((item) => rewrite(item, place));
  blankIs = 'given';
  for (const item of triplesOf(head)) look(item, false);
  const names = new Map([...made].map((term) => [nameOf(term), 0]));
  [...names.keys()].forEach((name, i) => names.set(name, i));
  const frontier = [...new Map([...values].map((term) => [nameOf(term), term])).values()].map((term) => rewrite(term, place));
  const nodes = [...names].map(([, n]) => slot(-1 - n, ''));
  const isMade = (term) => (term.kind === 'named' || term.kind === 'var') && names.has(nameOf(term));
  const plain = rewrite(head, (term) => (isMade(term) ? nodes[names.get(nameOf(term))] : place(term)));
  let number = 0;
  if (nodes.length) {
    const key = keyOfParts(premises, plain, nodes);
    if (!numbers.has(key)) numbers.set(key, numbers.size + 1);
    number = numbers.get(key);
  }
  const conclusion = nodes.length ? rewrite(plain, (term) => (nodes.includes(term) ? compound('skolem', frontier, `${number}.${nodes.indexOf(term)}`) : undefined)) : plain;
  const goals = premises.map((term) => ({ term, builtin: BUILTINS.get(term.items[1]), waits: [] }));
  // The variables that a premise can give a value: not those that are only in
  // the braces of a search.
  for (const goal of goals) {
    const [s, p, o] = goal.term.items, search = SEARCHES.get(p);
    if (search?.waits !== 'all') goal.slots = slotsIn(goal.term);
    else { const inner = search.inside(s, o); goal.slots = slotsIn(list([s, o].flatMap((term) => (inner.includes(term) ? [] : term.items ?? [term])).filter((term) => !inner.includes(term)))); }
  }
  goals.forEach((goal, i) => {
    const search = SEARCHES.get(goal.term.items[1]), where = goal.term.items[search?.where];
    // Where to look can come from another premise.
    if (where?.kind === 'slot') goal.waits = goals.flatMap((other, j) => (j !== i && other.slots.has(where.index) && other.term.items[SEARCHES.get(other.term.items[1])?.where] !== where ? [[j, where.index]] : []));
    if (search === undefined || search.waits === 'none') return;
    // The variables inside the formulas that other premises have too.
    const inside = slotsIn(list(search.inside(goal.term.items[0], goal.term.items[2])));
    goal.waits.push(...[...inside].flatMap((index) => goals.flatMap((other, j) => ((search.waits === 'all' ? j !== i : j < i) && other.slots.has(index) ? [[j, index]] : []))));
  });
  return { head: conclusion, plain, nodes, number, frontier, goals, size: slots.size, source };
}

// The same text for rules that differ only in the names of their variables.
function keyOfParts(premises, plain, nodes) {
  const names = new Map(nodes.map((node, i) => [node, `!${i}`]));
  return `${premises.map((item) => keyOf(item, names)).join(' ')} => ${keyOf(plain, names)}`;
}
export const keyOfRule = (rule) => (rule.key ??= keyOfParts(rule.goals.map((goal) => goal.term), rule.plain, rule.nodes));

// What a rule that concludes rules adds, when it concludes this: its rules,
// and everything when its conclusion is a variable.
export function concludedBy(maker, term) {
  if (!isFormula(term)) throw new Error(`a rule${maker.source ? ` of ${maker.source}` : ''} concludes ${term.kind === 'var' ? 'something whose parts are not known' : 'a term that is not a formula'}`);
  if (term === FALSE) return [term];
  return triplesOf(term).map(straight).filter((item) => item.items[1] === RULE || maker.head.kind === 'slot');
}

// The values a rule starts with for a goal, for each way its conclusion fits.
export function forGoal(rule, goal, found) {
  const env = new Array(rule.size);
  unifiers(() => rule.head.items.every((item, i) => match(item, env, goal.items[i])), () => found(Array.from(env, (term) => term && resolve(term))));
}

// { A } => { { B } => { C } } says the same as { A. B } => { C }, which can go on
// where the first knows too little.
export function joined(body, head) {
  const [item, more] = head.kind === 'formula' ? head.items.map(straight) : [];
  if (item === undefined || more !== undefined || item.items[1] !== RULE || !isFormula(item.items[0]) || !isFormula(item.items[2]) || body === FALSE || item.items[0] === FALSE) return null;
  return triple(compound('formula', [...triplesOf(body), ...triplesOf(item.items[0])]), RULE, item.items[2]);
}

// When no premise can be tried: too little is known.
export class Unknown extends Error {}
// What a built-in relation looks at: a node described as a list is that list,
// but not where the question is what the node itself is.
const EQUAL = new Set([iri(`${NS.log}equalTo`), iri(`${NS.log}notEqualTo`)]), TYPE = iri(`${NS.log}rawType`);
export function viewed(goal, lists) {
  const [s, p, o] = goal.items.map(deref);
  if (lists.size === 0 || p === TYPE || (EQUAL.has(p) && s.kind !== 'list' && o.kind !== 'list')) return goal;
  return triple(asList(s, lists), p, asList(o, lists));
}
function asList(term, lists) {
  term = deref(term);
  if (term.kind === 'blank') return lists.get(term)?.() ?? term;
  return term.kind === 'list' ? list(term.items.map((item) => asList(item, lists))) : term;
}

// The first premise that can be tried with the values known so far. For a
// built-in relation also the pairs to unify, one for each way it holds.
export function nextPremise(rule, left, env, solve, lists) {
  for (const index of left) {
    const { term, builtin, waits } = rule.goals[index];
    if (waits.some(([other, at]) => !env[at]?.ground && left.includes(other))) continue;
    const goal = fill(term, env), [s, p, o] = goal.items;
    if (builtin === undefined) return { index, goal };
    if (SEARCHES.has(p)) {
      const [from, , to] = viewed(goal, lists).items, found = builtin(deref(from), deref(to), solve);
      if (found !== null) return { index, goal, pairs: found };
      continue;
    }
    const seen = viewed(goal, lists), found = builtin(deref(seen.items[0]), deref(seen.items[2]));
    if (found !== null) return { index, goal, pairs: found.map(([x, y]) => [seen, triple(x, p, y)]) };
  }
  // A relation that always has something holds, when it does not matter for what.
  for (const index of left) {
    const goal = fill(rule.goals[index].term, env), [s, p, o] = goal.items.map(deref), sample = SAMPLES.get(p);
    if (sample === undefined || s.kind !== 'var' || o.kind !== 'var' || s === o) continue;
    const others = variablesOf(list([fill(rule.head, env), ...left.filter((other) => other !== index).map((other) => fill(rule.goals[other].term, env))]));
    if (!others.has(s) && !others.has(o)) return { index, goal, pairs: BUILTINS.get(p)(sample, o).map(([x, y]) => [goal, triple(x, p, y)]) };
  }
  const names = writer([['math', NS.math], ['log', NS.log], ['list', NS.list], ['string', NS.string]]);
  throw new Unknown(`too little is known for ${names.write(rule.goals[left[0]].term)}${rule.source ? ` in a rule of ${rule.source}` : ''}`);
}
