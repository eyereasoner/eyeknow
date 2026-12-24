// Terms. A term without variables exists once: equal terms are the same
// object, so comparing them is one step, however large they are.
const LOG = 'http://www.w3.org/2000/10/swap/log#';
const XSD = 'http://www.w3.org/2001/XMLSchema#';
const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
export const NS = { log: LOG, xsd: XSD, rdf: RDF, math: 'http://www.w3.org/2000/10/swap/math#',
  list: 'http://www.w3.org/2000/10/swap/list#', string: 'http://www.w3.org/2000/10/swap/string#' };

const known = new Map();
function once(key, make) {
  let term = known.get(key);
  if (term === undefined) {
    term = make();
    term.ground = true;
    term.id = String(known.size);
    known.set(key, term);
  }
  return term;
}

export const iri = (value) => once(`<${value}`, () => ({ kind: 'iri', value }));
export const blank = (label) => once(`_${label}`, () => ({ kind: 'blank', label }));
export const literal = (value, type = `${XSD}string`, lang = '') =>
  once(`"${type} ${lang} ${value}`, () => ({ kind: 'literal', value, type, lang }));
export const TRUE = literal('true', `${XSD}boolean`);
export const FALSE = literal('false', `${XSD}boolean`);

// kind is 'list', 'formula' (its items are triples), 'triple' (subject,
// predicate, object) or 'skolem': the node a rule makes, named after the rule,
// the blank node in it and the values it was made for.
export function compound(kind, items, name = '') {
  if (items.every((item) => item.ground)) return once(`${kind}${name}(${items.map((item) => item.id).join(' ')}`, () => ({ kind, items, name }));
  return { kind, items, name, ground: false };
}
export const list = (items) => compound('list', items);
export const triple = (s, p, o) => compound('triple', [s, p, o]);

// A variable of a running search; its value is only set while two terms are
// being unified. A slot is a variable of a rule: a place in its environment.
export class Var { kind = 'var'; ground = false; value = null; }
export const slot = (index, name) => ({ kind: 'slot', index, name, ground: false });

export function deref(term) {
  while (term.kind === 'var' && term.value !== null) term = term.value;
  return term;
}

// The term with every variable that has a value replaced.
export function resolve(term) {
  if (term.ground) return term;
  term = deref(term);
  return term.items && !term.ground ? compound(term.kind, term.items.map(resolve), term.name) : term;
}

export function rename(term, names = new Map()) {
  if (term.ground) return term;
  if (term.kind === 'var') {
    if (!names.has(term)) names.set(term, new Var());
    return names.get(term);
  }
  return compound(term.kind, term.items.map((item) => rename(item, names)), term.name);
}

// A text that is the same for terms that differ only in their variables.
export function keyOf(term, names = new Map()) {
  if (term.ground) return term.id;
  if (term.kind === 'var') {
    if (!names.has(term)) names.set(term, `?${names.size}`);
    return names.get(term);
  }
  return `${term.kind[0]}${term.name}(${term.items.map((item) => keyOf(item, names)).join(' ')})`;
}

const trail = [];
export const mark = () => trail.length;
export const undo = (to) => { while (trail.length > to) trail.pop().value = null; };

function occurs(variable, term) {
  term = deref(term);
  return term === variable || (!term.ground && term.items !== undefined && term.items.some((item) => occurs(variable, item)));
}
function bind(variable, term) {
  if (!term.ground && occurs(variable, term)) return false;
  variable.value = term;
  trail.push(variable);
  return true;
}
export function unify(a, b) {
  a = deref(a);
  b = deref(b);
  if (a === b) return true;
  if (a.kind === 'var') return bind(a, b);
  if (b.kind === 'var') return bind(b, a);
  if ((a.ground && b.ground) || a.kind !== b.kind || a.name !== b.name || a.items?.length !== b.items?.length) return false;
  return a.items !== undefined && a.items.every((item, i) => unify(item, b.items[i]));
}

// A term of a rule, with the values its environment gives; a slot without a
// value gets a new variable.
export function fill(term, env) {
  if (term.ground) return term;
  if (term.kind === 'slot') return (env[term.index] ??= new Var());
  return compound(term.kind, term.items.map((item) => fill(item, env)), term.name);
}

// Unify a term of a rule with a term of the search, setting its environment.
export function match(term, env, other) {
  if (term.ground) return unify(term, other);
  if (term.kind === 'slot') {
    if (env[term.index] !== undefined) return unify(env[term.index], other);
    env[term.index] = other;
    return true;
  }
  other = deref(other);
  if (other.kind === 'var') {
    // What a rule makes is known only after its premises.
    return hasSkolem(term) || bind(other, fill(term, env));
  }
  if (other.kind !== term.kind || other.name !== term.name || other.items.length !== term.items.length) return false;
  return term.items.every((item, i) => match(item, env, other.items[i]));
}
const hasSkolem = (term) => term.kind === 'skolem' || (term.items !== undefined && term.items.some(hasSkolem));

// Numbers: whole and decimal numbers are exact, as a BigInt and a count of
// decimals; a double is a JavaScript number.
const INTEGER = /^[+-]?\d+$/, DECIMAL = /^[+-]?\d*\.\d+$/;
const DOUBLES = new Set([`${XSD}double`, `${XSD}float`]);
const EXACT = new Set(['integer', 'decimal', 'nonNegativeInteger', 'positiveInteger', 'nonPositiveInteger', 'negativeInteger',
  'long', 'int', 'short', 'byte', 'unsignedLong', 'unsignedInt', 'unsignedShort', 'unsignedByte'].map((name) => XSD + name));
export function numberOf(term) {
  if (term.kind !== 'literal') return null;
  if (term.number === undefined) {
    term.number = null;
    if (DOUBLES.has(term.type)) term.number = { double: Number(term.value.replace('INF', 'Infinity')) };
    else if (EXACT.has(term.type) && INTEGER.test(term.value)) term.number = { units: BigInt(term.value), scale: 0 };
    else if (EXACT.has(term.type) && DECIMAL.test(term.value)) {
      const at = term.value.indexOf('.');
      term.number = { units: BigInt(term.value.replace('.', '').replace('+', '')), scale: term.value.length - at - 1 };
    }
  }
  return term.number;
}
export const isDouble = (number) => number.double !== undefined;
export const toDouble = (number) => (isDouble(number) ? number.double : Number(`${number.units}e-${number.scale}`));
export function numberTerm(number) {
  if (isDouble(number)) return literal(String(number.double).replace('Infinity', 'INF'), `${XSD}double`);
  let { units, scale } = number;
  while (scale > 0 && units % 10n === 0n) { units /= 10n; scale--; }
  if (scale === 0) return literal(String(units), `${XSD}integer`);
  const digits = String(units < 0n ? -units : units).padStart(scale + 1, '0');
  return literal(`${units < 0n ? '-' : ''}${digits.slice(0, -scale)}.${digits.slice(-scale)}`, `${XSD}decimal`);
}
