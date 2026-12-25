// Terms. A term without variables exists once: equal terms are the same
// object, so comparing them is one step, however large they are. Numbers of one
// type can be written in several ways, as 1.0 and 1.00: same is the term with
// every number in one way, so two terms are equal when they have the same same.
const LOG = 'http://www.w3.org/2000/10/swap/log#';
const XSD = 'http://www.w3.org/2001/XMLSchema#';
const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
export const NS = { log: LOG, xsd: XSD, rdf: RDF, math: 'http://www.w3.org/2000/10/swap/math#',
  list: 'http://www.w3.org/2000/10/swap/list#', string: 'http://www.w3.org/2000/10/swap/string#',
  time: 'http://www.w3.org/2000/10/swap/time#', crypto: 'http://www.w3.org/2000/10/swap/crypto#' };

// Numbers: whole and decimal numbers are exact, as a BigInt and a count of
// decimals; a double is a JavaScript number.
const INTEGER = /^[+-]?\d+$/, DECIMAL = /^[+-]?\d*\.\d+$/, DOUBLE = /^(NaN|[+-]?(INF|(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?))$/;
const DOUBLES = new Set([`${XSD}double`, `${XSD}float`]);
const EXACT = new Set(['integer', 'decimal', 'nonNegativeInteger', 'positiveInteger', 'nonPositiveInteger', 'negativeInteger',
  'long', 'int', 'short', 'byte', 'unsignedLong', 'unsignedInt', 'unsignedShort', 'unsignedByte'].map((name) => XSD + name));

const known = new Map();
function once(key, make) {
  let term = known.get(key);
  if (term === undefined) {
    term = make();
    term.ground = true;
    term.id = String(known.size);
    term.same = term;
    known.set(key, term);
  }
  return term;
}

export const iri = (value) => once(`<${value}`, () => ({ kind: 'iri', value }));
export const blank = (label) => once(`_${label}`, () => ({ kind: 'blank', label }));
export function literal(value, type = `${XSD}string`, lang = '') {
  const term = once(`"${type} ${lang} ${value}`, () => ({ kind: 'literal', value, type, lang }));
  if (term.number === undefined && numberOf(term) !== null) {
    const plain = plainText(term.number);
    if (plain !== value) term.same = literal(plain, type);
  }
  return term;
}
export const TRUE = literal('true', `${XSD}boolean`);
export const FALSE = literal('false', `${XSD}boolean`);

// kind is 'list', 'formula' (its items are triples, whose order does not
// matter), 'triple' (subject, predicate, object) or 'skolem': the node a rule makes, named after the rule,
// the blank node in it and the values it was made for.
export function compound(kind, items, name = '') {
  if (items.every((item) => item.ground)) {
    if (kind === 'formula' && items.length > 1) items = [...new Set(items)];
    const ids = items.map((item) => item.id);
    if (kind === 'formula') ids.sort();
    const term = once(`${kind}${name}(${ids.join(' ')}`, () => ({ kind, items, name }));
    if (term.same === term && items.some((item) => item.same !== item)) term.same = compound(kind, items.map((item) => item.same), name);
    return term;
  }
  return { kind, items, name, ground: false };
}
export const list = (items) => compound('list', items);
export const variablesOf = (term, found = new Set()) => {
  term = deref(term);
  if (term.kind === 'var') found.add(term);
  else if (!term.ground && term.items) for (const item of term.items) variablesOf(item, found);
  return found;
};
export const triple = (s, p, o) => compound('triple', [s, p, o]);

// A variable of a running search; its value is only set while two terms are
// being unified. A slot is a variable of a rule: a place in its environment.
// blank says that it was a blank node inside braces: true in a premise, where it
// can be anything, and 'given' in what is said, where it is something without a
// name, that no other term is equal to.
export class Var { kind = 'var'; ground = false; value = null; constructor(blank = false) { this.blank = blank; } }
export const slot = (index, name, blank = false) => ({ kind: 'slot', index, name, blank, ground: false });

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
    if (!names.has(term)) names.set(term, new Var(term.blank));
    return names.get(term);
  }
  return compound(term.kind, term.items.map((item) => rename(item, names)), term.name);
}

// A text that is the same for terms that differ only in their variables.
export function keyOf(term, names = new Map()) {
  if (term.ground) return term.id;
  if (term.kind === 'var' || term.kind === 'slot') {
    if (!names.has(term)) names.set(term, `${term.blank === 'given' ? '!' : '?'}${names.size}`);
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
  if (variable.blank === 'given') {
    if (term.kind === 'var' && term.blank !== 'given') [variable, term] = [term, variable];
    else if (term.kind !== 'var' && !term.fixed) return false;
  }
  if (!term.ground && occurs(variable, term)) return false;
  variable.value = term;
  trail.push(variable);
  return true;
}
// The formulas that unify() met: it leaves them to unifiers(), as they can be
// equal in more than one way.
let pending = [];
let tries = 0;

// Call found() for each way in which attempt(), made of unify() and match(),
// can succeed. Two formulas are equal when each triple of one is in the other.
export function unifiers(attempt, found) {
  const from = mark(), outer = pending;
  pending = [];
  if (attempt()) {
    if (pending.length === 0) found();
    else { tries = 0; settle(pending, found); }
  }
  undo(from);
  pending = outer;
}
function settle([pair, ...rest], found) {
  if (pair === undefined) { found(); return; }
  const [a, b] = pair.map((term) => term.items);
  const both = (x, y, next) => {
    if (++tries > 1_000_000) throw new Error('two formulas have too many ways to be equal');
    const at = mark();
    pending = [];
    if (unify(x, y)) next(pending);
    undo(at);
  };
  const cover = (i, used, more) => {
    if (i < a.length) {
      // A triple that is the same as one in a formula without variables is that one.
      const same = pair[1].ground && a[i].ground ? b.indexOf(a[i]) : -1;
      if (same >= 0) cover(i + 1, new Set(used).add(same), more);
      else b.forEach((y, j) => both(a[i], y, (extra) => cover(i + 1, new Set(used).add(j), [...more, ...extra])));
      return;
    }
    const missing = b.findIndex((y, j) => !used.has(j));
    if (missing < 0) settle([...more, ...rest], found);
    else a.forEach((x) => both(x, b[missing], (extra) => cover(i, new Set(used).add(missing), [...more, ...extra])));
  };
  cover(0, new Set(), []);
}

export function unify(a, b) {
  a = deref(a);
  b = deref(b);
  if (a === b) return true;
  if (a.kind === 'var') return bind(a, b);
  if (b.kind === 'var') return bind(b, a);
  if (a.ground && b.ground) return a.same === b.same;
  if (a.kind !== b.kind) return false;
  if (a.kind === 'formula') { pending.push([a, b]); return true; }
  if (a.name !== b.name || a.items?.length !== b.items?.length) return false;
  return a.items !== undefined && a.items.every((item, i) => unify(item, b.items[i]));
}

// A term of a rule, with the values its environment gives; a slot without a
// value gets a new variable.
export function fill(term, env) {
  if (term.ground) return term;
  if (term.kind === 'slot') return (env[term.index] ??= new Var(term.blank));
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
  if (term.kind === 'formula') return unify(fill(term, env), other);
  if (other.kind !== term.kind || other.name !== term.name || other.items.length !== term.items.length) return false;
  return term.items.every((item, i) => match(item, env, other.items[i]));
}
const hasSkolem = (term) => term.kind === 'skolem' || (term.items !== undefined && term.items.some(hasSkolem));

export function numberOf(term) {
  if (term.kind !== 'literal') return null;
  if (term.number === undefined) {
    term.number = null;
    if (DOUBLES.has(term.type)) term.number = DOUBLE.test(term.value) ? { double: Number(term.value.replace('INF', 'Infinity')) } : null;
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
// The number that a double is written as, in decimals; one that is far too large
// or small for that stays a double.
export function decimalOf(double) {
  const [, sign, whole, part = '', power = '0'] = /^(-?)(\d+)(?:\.(\d+))?(?:e(.+))?$/.exec(String(double)) ?? [];
  const scale = part.length - Number(power);
  if (whole === undefined || Math.abs(scale) > 60) return { double };
  return { units: BigInt(sign + whole + part) * 10n ** BigInt(Math.max(0, -scale)), scale: Math.max(0, scale), decimal: true };
}
const shortest = ({ units, scale }) => { while (scale > 0 && units % 10n === 0n) { units /= 10n; scale--; } return { units, scale }; };
function digitsOf({ units, scale }) {
  const digits = String(units < 0n ? -units : units).padStart(scale + 1, '0');
  return `${units < 0n ? '-' : ''}${scale ? `${digits.slice(0, -scale)}.${digits.slice(-scale)}` : digits}`;
}
const plainText = (number) => (isDouble(number) ? String(number.double === 0 ? 0 : number.double).replace('Infinity', 'INF') : digitsOf(shortest(number)));
export function numberTerm(number) {
  if (isDouble(number)) return literal(String(number.double).replace('Infinity', 'INF').replace(/^[-\d.]+$/, '$&e0'), `${XSD}double`);
  const text = digitsOf(shortest(number));
  return text.includes('.') ? literal(text, `${XSD}decimal`) : number.decimal ? literal(`${text}.0`, `${XSD}decimal`) : literal(text, `${XSD}integer`);
}
