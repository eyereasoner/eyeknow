// The built-in relations. Each takes the subject and object as far as they
// are known, and gives the [subject, object] pairs that hold, or null when
// too little is known yet: the engine then tries the next premise first.
import { FALSE, NS, TRUE, Var, compound, deref, isDouble, iri, list, literal, numberOf, numberTerm, toDouble, triple, variablesOf } from './terms.js';

// eye's own relations, those that its examples use.
const eye = 'http://eulersharp.sourceforge.net/2003/03swap/log-rules#';
const graph = 'http://www.w3.org/2000/10/swap/graph#';
const { math, string, log, list: lists, rdf } = NS;
export const BUILTINS = new Map();
const define = (space, name, give) => BUILTINS.set(iri(space + name), give);
const unknown = (term) => term.kind === 'var';
const NONE = [];

// ---- numbers
const align = (a, b) => {
  const scale = Math.max(a.scale, b.scale);
  return [a.units * 10n ** BigInt(scale - a.scale), b.units * 10n ** BigInt(scale - b.scale), scale];
};
const exact = (whole, doubles) => (a, b) => {
  if (isDouble(a) || isDouble(b)) return { double: doubles(toDouble(a), toDouble(b)) };
  const [x, y, scale] = align(a, b);
  return whole(x, y, scale);
};
const add = exact((x, y, scale) => ({ units: x + y, scale }), (x, y) => x + y);
const subtract = exact((x, y, scale) => ({ units: x - y, scale }), (x, y) => x - y);
const multiply = exact((x, y, scale) => ({ units: x * y, scale: 2 * scale }), (x, y) => x * y);
// Exact when it has at most 17 decimals, and a double otherwise.
const divide = exact((x, y) => {
  if (y === 0n) return null;
  for (let scale = 0; scale <= 17; scale++) {
    const scaled = x * 10n ** BigInt(scale);
    if (scaled % y === 0n) return { units: scaled / y, scale };
  }
  return { double: Number(x) / Number(y) };
}, (x, y) => (y === 0 ? null : x / y));
const whole = (operation) => exact((x, y, scale) => (scale > 0 || y === 0n ? null : { units: operation(x, y), scale: 0 }), () => null);
const power = (a, b) => {
  if (!isDouble(a) && !isDouble(b) && b.scale === 0 && b.units >= 0n && b.units <= 1000000n) return { units: a.units ** b.units, scale: a.scale * Number(b.units) };
  return { double: toDouble(a) ** toDouble(b) };
};
const compare = (a, b) => {
  const [x, y] = isDouble(a) || isDouble(b) ? [toDouble(a), toDouble(b)] : align(a, b);
  return x < y ? -1 : x > y ? 1 : x === y ? 0 : NaN;
};
// Dates compare as moments; one without a time zone is taken as UTC.
const DATED = new Set([`${NS.xsd}dateTime`, `${NS.xsd}date`]);
const TIMED = /#(dateTime|date|time|duration|dayTimeDuration|yearMonthDuration)$/;
function momentOf(term) {
  if (term.kind !== 'literal' || !DATED.has(term.type)) return null;
  const at = Date.parse(/(Z|[+-]\d\d:\d\d)$/.test(term.value) ? term.value.replace(/^(\d{4}-\d\d-\d\d)([+-].*)$/, '$1T00:00:00$2') : `${term.value}${term.value.includes('T') ? 'Z' : ''}`);
  return Number.isNaN(at) ? null : { double: at };
}
// The number of a term, or null when it is none. Dates and durations have no
// arithmetic here, and that must not look like a relation that does not hold.
function numeric(term) {
  if (term.kind === 'literal' && TIMED.test(term.type)) throw new Error(`arithmetic on ${term.type.split('#')[1]} values is not supported yet`);
  return numberOf(term);
}
// The numbers in a list: null while one is unknown, NONE when one is no number.
function numbers(term, count = null) {
  if (unknown(term)) return null;
  if (term.kind !== 'list' || (count !== null && term.items.length !== count)) return NONE;
  const items = term.items.map(deref);
  if (items.some(unknown)) return null;
  const found = items.map(numeric);
  return found.includes(null) ? NONE : found;
}
const gives = (s, number) => (number === null || (isDouble(number) && Number.isNaN(number.double)) ? NONE : [[s, numberTerm(number)]]);
// The object may be the same number in another form, as 2.0 for 2.
const result = (s, o, number) => {
  const given = numberOf(o);
  return number !== null && given !== null && compare(given, number) === 0 ? [[s, o]] : gives(s, number);
};
const folded = (name, start, operation) => define(math, name, (s, o) => {
  const found = numbers(s);
  return found === null ? null : found === NONE && s.items?.length !== 0 ? NONE : result(s, o, found.reduce(operation, { units: start, scale: 0 }));
});
folded('sum', 0n, add);
folded('product', 1n, multiply);
const floor = (x, y) => x / y - (x % y !== 0n && (x < 0n) !== (y < 0n) ? 1n : 0n);
// (base ?x) math:exponentiation known, by a logarithm.
const powers = (s, o) => {
  const [base, exponent] = s.kind === 'list' && s.items.length === 2 ? s.items.map(deref) : [];
  const [a, b] = base && unknown(exponent) ? [numberOf(base), numberOf(o)] : [null, null];
  return a && b ? [[list([base, numberTerm({ double: Math.log(toDouble(b)) / Math.log(toDouble(a)) })]), o]] : null;
};
for (const [name, operation] of Object.entries({ difference: subtract, quotient: divide, exponentiation: power,
  integerQuotient: whole((x, y) => x / y), remainder: whole((x, y) => x - y * floor(x, y)) })) {
  define(math, name, (s, o) => { 
    const found = numbers(s, 2);
    if (found === null) return operation === power ? powers(s, o) : null;
    if (found === NONE) return NONE;
    const answer = operation(...found), given = numberOf(o);
    // An exponent that powers() found gives the number back, but for rounding.
    if (operation === power && given && answer && isDouble(answer) && Math.abs(answer.double - toDouble(given)) <= 1e-12 * Math.abs(answer.double)) return [[s, o]];
    return result(s, o, answer);
  });
}
const rounded = (a) => (isDouble(a) ? { double: Math.floor(a.double + 0.5) } : { units: floor(a.units * 2n + 10n ** BigInt(a.scale), 2n * 10n ** BigInt(a.scale)), scale: 0 });
for (const [name, operation] of Object.entries({ negation: (a) => subtract({ units: 0n, scale: 0 }, a), rounded,
  absoluteValue: (a) => (compare(a, { units: 0n, scale: 0 }) < 0 ? subtract({ units: 0n, scale: 0 }, a) : a),
  ...Object.fromEntries(['sin', 'cos', 'tan', 'asin', 'acos', 'atan'].map((f) => [f, (a) => ({ double: Math[f](toDouble(a)) })])) })) {
  define(math, name, (s, o) => { const a = numeric(s); return unknown(s) ? null : a === null ? NONE : result(s, o, operation(a)); });
}
for (const [name, test] of Object.entries({ greaterThan: (c) => c > 0, lessThan: (c) => c < 0, notGreaterThan: (c) => c <= 0,
  notLessThan: (c) => c >= 0, equalTo: (c) => c === 0, notEqualTo: (c) => c !== 0 })) {
  define(math, name, (s, o) => {
    if (unknown(s) || unknown(o)) return null;
    const [a, b] = momentOf(s) && momentOf(o) && s.type === o.type ? [momentOf(s), momentOf(o)] : [numeric(s), numeric(o)];
    return a !== null && b !== null && test(compare(a, b)) ? [[s, o]] : NONE;
  });
}

for (const [name, better] of [['max', 1], ['min', -1]]) {
  const give = (s) => { const found = numbers(s); return found === null ? null : found.length ? gives(s, found.reduce((a, b) => (compare(b, a) === better ? b : a))) : NONE; };
  define(math, name, give);
  define(eye, name, give);
}
define(eye, 'avg', (s) => { const found = numbers(s); return found === null ? null : found.length ? gives(s, divide(found.reduce(add), { units: BigInt(found.length), scale: 0 })) : NONE; });
// (number base) math:logarithm exponent.
define(math, 'logarithm', (s) => {
  const found = numbers(s, 2);
  return found === null ? null : found.length ? gives(s, { double: Math.log(toDouble(found[0])) / Math.log(toDouble(found[1])) }) : NONE;
});
define(math, 'memberCount', (s, o) => (unknown(s) ? null : ['list', 'formula'].includes(s.kind) ? result(s, o, { units: BigInt(s.items.length), scale: 0 }) : NONE));
define(log, 'repeat', (s, o) => {
  const count = numberOf(s), given = numberOf(o);
  if (unknown(s)) return null;
  if (count && given) return !isDouble(given) && given.scale === 0 && given.units >= 0n && compare(given, count) < 0 ? [[s, o]] : NONE;
  return count === null ? NONE : Array.from({ length: Math.max(0, toDouble(count)) }, (_, i) => [s, numberTerm({ units: BigInt(i), scale: 0 })]);
});

// ---- lists
const items = (term) => (term.kind === 'list' ? term.items : null);
// A relation on a list that must be known.
const onList = (name, give) => define(lists, name, (s, o) => (unknown(s) ? null : items(s) === null ? NONE : give(s.items, o, s)));
onList('first', (all, o, s) => (all.length ? [[s, all[0]]] : NONE));
define(rdf, 'first', BUILTINS.get(iri(`${lists}first`)));
onList('rest', (all, o, s) => (all.length ? [[s, list(all.slice(1))]] : NONE));
define(rdf, 'rest', BUILTINS.get(iri(`${lists}rest`)));
onList('last', (all, o, s) => (all.length ? [[s, all.at(-1)]] : NONE));
onList('length', (all, o, s) => result(s, o, { units: BigInt(all.length), scale: 0 }));
onList('member', (all, o, s) => all.map((item) => [s, item]));
onList('notMember', (all, o, s) => (!o.ground || !s.ground ? null : all.includes(o) ? NONE : [[s, o]]));
// (list "=<") and (list ">=") sort up and down and keep what is there twice;
// "@<" and "@>" keep it once.
onList('sort', (all, o, s) => {
  if (!s.ground) return null;
  const how = all.length === 2 && items(all[0]) ? { '=<': [1, 1], '>=': [-1, 1], '@=<': [1, 1], '@>=': [-1, 1], '<': [1, 0], '>': [-1, 0], '@<': [1, 0], '@>': [-1, 0] }[all[1].value] : undefined;
  if (how === undefined) return [[s, list([...new Set(all)].sort(order))]];
  return [[s, list((how[1] ? [...all[0].items] : [...new Set(all[0].items)]).sort((a, b) => how[0] * order(a, b)))]];
});
onList('removeDuplicates', (all, o, s) => (s.ground ? [[s, list([...new Set(all)])]] : null));
define(lists, 'in', (s, o) => (unknown(o) ? null : items(o) === null ? NONE : o.items.map((item) => [item, o])));
define(lists, 'reverse', (s, o) => {
  if (items(s) !== null) return [[s, list(s.items.toReversed())]];
  return unknown(s) && items(o) !== null ? [[list(o.items.toReversed()), o]] : unknown(s) && unknown(o) ? null : NONE;
});
define(lists, 'firstRest', (s, o) => {
  if (items(s) !== null) return s.items.length ? [[s, list([s.items[0], list(s.items.slice(1))])]] : NONE;
  if (!unknown(s)) return NONE;
  if (unknown(o)) return null;
  if (items(o)?.length !== 2) return NONE;
  const rest = deref(o.items[1]);
  return unknown(rest) ? null : items(rest) === null ? NONE : [[list([o.items[0], ...rest.items]), o]];
});
define(lists, 'append', (s, o) => {
  if (unknown(s)) return null;
  if (items(s) === null) return NONE;
  const parts = s.items.map(deref);
  if (parts.some((part) => !unknown(part) && items(part) === null)) return NONE;
  if (parts.every((part) => items(part) !== null)) return [[s, list(parts.flatMap((part) => part.items))]];
  if (unknown(o)) return null;
  if (items(o) === null) return NONE;
  // Every way to divide the whole list over the parts.
  const found = [];
  const divideOver = (index, from, chosen) => {
    if (index === parts.length) { if (from === o.items.length) found.push([list(chosen), o]); return; }
    const size = unknown(parts[index]) ? null : parts[index].items.length;
    const [least, most] = size !== null ? [size, size] : index === parts.length - 1 ? [o.items.length - from, o.items.length - from] : [0, o.items.length - from];
    for (let count = least; count <= most && from + count <= o.items.length; count++) divideOver(index + 1, from + count, [...chosen, list(o.items.slice(from, from + count))]);
  };
  divideOver(0, 0, []);
  return found;
});

onList('select', (all, o, s) => all.map((item, i) => [s, list([item, list(all.toSpliced(i, 1))])]));
onList('iterate', (all, o, s) => all.map((item, i) => [s, list([literal(String(i), `${NS.xsd}integer`), item])]));
const onTwo = (name, give) => define(lists, name, (s, o) => {
  if (unknown(s)) return null;
  const two = s.kind === 'list' && s.items.length === 2 ? s.items.map(deref) : null;
  return two === null ? NONE : unknown(two[0]) ? null : items(two[0]) === null ? NONE : give(two[0].items, two[1], (item, answer) => [list([two[0], item]), answer]);
});
onTwo('memberAt', (all, at, pair) => all.map((item, i) => pair(literal(String(i), `${NS.xsd}integer`), item)));
onTwo('removeAt', (all, at, pair) => all.map((item, i) => pair(literal(String(i), `${NS.xsd}integer`), list(all.toSpliced(i, 1)))));
onTwo('remove', (all, item, pair) => (item.ground && all.every((other) => deref(other).ground) ? [pair(item, list(all.filter((other) => other !== item)))] : null));
define(lists, 'setEqualTo', (s, o) => {
  if (!s.ground || !o.ground) return null;
  return items(s) && items(o) && s.items.every((item) => o.items.includes(item)) && o.items.every((item) => s.items.includes(item)) ? [[s, o]] : NONE;
});
for (const [name, same] of [['firstRest', 'firstRest'], ['length', 'length'], ['sort', 'sort'], ['distinct', 'removeDuplicates'], ['reverse', 'reverse']]) define(eye, name, BUILTINS.get(iri(lists + same)));

// An order over all terms: numbers, IRIs, blank nodes, texts, lists.
const RANK = { iri: 1, blank: 2, skolem: 2, literal: 3, list: 4 };
function order(a, b) {
  if (a === b) return 0;
  const [x, y] = [numberOf(a), numberOf(b)];
  if (x !== null || y !== null) return x === null ? 1 : y === null ? -1 : compare(x, y) || (a.value < b.value ? -1 : 1);
  const [p, q] = [RANK[a.kind] ?? 5, RANK[b.kind] ?? 5];
  if (p !== q) return p - q;
  if (a.kind === 'list') {
    for (let i = 0; i < Math.min(a.items.length, b.items.length); i++) {
      const found = order(a.items[i], b.items[i]);
      if (found !== 0) return found;
    }
    return a.items.length - b.items.length;
  }
  const [m, n] = [a.value ?? a.id, b.value ?? b.id];
  return m < n ? -1 : m > n ? 1 : (a.type + a.lang < b.type + b.lang ? -1 : 1);
}

// ---- texts
const textOf = (term) => (term.kind === 'literal' ? (term.type.endsWith('#double') ? term.value.replace(/e0$/, '') : term.value) : term.kind === 'iri' ? term.value : null);
define(string, 'concatenation', (s) => {
  if (unknown(s) || (items(s) !== null && s.items.some((item) => unknown(deref(item))))) return null;
  const parts = items(s)?.map((item) => textOf(deref(item))) ?? [null];
  return parts.includes(null) ? NONE : [[s, literal(parts.join(''))]];
});
// (list separator) string:join text.
define(string, 'join', (s) => {
  if (!s.ground) return null;
  const parts = items(s)?.length === 2 && items(s.items[0]) ? [...s.items[0].items, s.items[1]].map(textOf) : [null];
  return parts.includes(null) ? NONE : [[s, literal(parts.slice(0, -1).join(parts.at(-1)))]];
});
// (text pattern) string:scrape the first group of the pattern.
define(string, 'scrape', (s) => {
  if (!s.ground) return null;
  const [text, form] = items(s)?.length === 2 ? s.items.map(textOf) : [null, null];
  const group = text === null || form === null ? undefined : pattern(form)?.exec(text)?.[1];
  return group === undefined ? NONE : [[s, literal(group)]];
});
const pattern = (text) => { try { return new RegExp(text, 'u'); } catch { return null; } };
for (const [name, test] of Object.entries({ contains: (a, b) => a.includes(b), containsIgnoringCase: (a, b) => a.toLowerCase().includes(b.toLowerCase()),
  startsWith: (a, b) => a.startsWith(b), endsWith: (a, b) => a.endsWith(b), equalIgnoringCase: (a, b) => a.toLowerCase() === b.toLowerCase(),
  lessThan: (a, b) => a < b, greaterThan: (a, b) => a > b, notLessThan: (a, b) => a >= b, notGreaterThan: (a, b) => a <= b,
  matches: (a, b) => pattern(b)?.test(a) ?? false, notMatches: (a, b) => !(pattern(b)?.test(a) ?? true) })) {
  define(string, name, (s, o) => {
    if (unknown(s) || unknown(o)) return null;
    const [a, b] = [textOf(s), textOf(o)];
    return a !== null && b !== null && test(a, b) ? [[s, o]] : NONE;
  });
}

// ---- terms and what follows
define(log, 'equalTo', (s) => [[s, s]]);
define(log, 'notEqualTo', (s, o) => (s === o ? NONE : s.ground && o.ground ? [[s, o]] : null));
define(log, 'uri', (s, o) => (s.kind === 'iri' ? [[s, literal(s.value)]] : unknown(s) && o.kind === 'literal' ? [[iri(o.value), o]] : unknown(s) ? null : NONE));

// (text datatype) log:dtlit literal.
define(log, 'dtlit', (s, o) => {
  if (o.kind === 'literal') return [[list([literal(o.value), iri(o.type)]), o]];
  if (!s.ground) return unknown(s) || items(s) ? null : NONE;
  const [text, type] = items(s)?.length === 2 ? s.items : [];
  return text?.kind === 'literal' && type.kind === 'iri' ? [[s, literal(text.value, type.value)]] : NONE;
});
// A node that stands for the subject: the same one for the same subject.
define(log, 'skolem', (s) => (s.ground ? [[s, compound('skolem', [s], 'node')]] : null));
// The triples of a list of formulas together, with TRUE for the empty one.
const together = (s) => {
  if (unknown(s) || items(s)?.some((item) => unknown(deref(item)))) return null;
  const all = items(s)?.map(deref);
  return all?.every((item) => item.kind === 'formula' || item === TRUE) ? [[s, compound('formula', all.flatMap((item) => item.items ?? []))]] : NONE;
};
define(log, 'conjunction', together);
define(graph, 'union', together);

// These search all that follows. solve(formula, template) gives the ways the
// formula holds, each a node whose term is the list of the formula and the
// template, filled in. They give pairs to unify, instead of subject and object.
const scope = (term) => { if (term.kind === 'formula' || term.kind === 'iri') throw new Error('eyeknow searches all it knows, not a given formula or file'); };
const formula = (term) => {
  if (term.kind === 'formula' || term === TRUE) return term;
  throw new Error('a formula { } is expected');
};
const variables = (...terms) => list([...variablesOf(list(terms))]);
const filled = (nodes) => nodes.map((node) => node.term.items[1]);
const holds = [TRUE, TRUE];

// Each has in what it looks, and whether it waits for the variables that other
// premises have there: 'all' of them, those 'before' it, or none.
export const SEARCHES = new Map();
const search = (names, inside, waits, give) => {
  for (const name of names) { define('', name, give); SEARCHES.set(iri(name), { inside, waits }); }
};
const parts = (term, count) => (term.kind === 'list' && term.items.length === count ? term.items.map(deref) : null);
const second = (s, o) => [o], twoOf = (s) => (s.items ?? []).slice(0, 2);

const some = (where, solve) => { const vars = variables(where); return filled(solve(formula(where), vars)).map((values) => [vars, values]); };
search([`${log}includes`], second, 'none', (s, o, solve) => { scope(s); return unknown(o) ? null : some(o, solve); });
search([`${log}call`], second, 'none', (s, o, solve) => {
  if (unknown(s) || unknown(o)) return null;
  const vars = variables(s, o);
  return filled(solve(formula(s), list([o, vars]))).flatMap((term) => {
    const [then, values] = term.items;
    return filled(solve(formula(then), values)).map((all) => [vars, all]);
  });
});
search([`${eye}call`], second, 'none', (s, o, solve) => { scope(s); return unknown(o) ? null : some(o, solve); });
search([`${log}notIncludes`, `${eye}fail`], second, 'all', (s, o, solve) => { scope(s); return unknown(o) ? null : solve(formula(o), TRUE).length ? NONE : [holds]; });
const collect = (within, all, solve) => {
  scope(within);
  const three = parts(all, 3);
  if (three === null) return unknown(all) ? null : NONE;
  return unknown(three[1]) ? null : [[three[2], list(filled(solve(formula(three[1]), three[0])))]];
};
search([`${log}collectAllIn`], twoOf, 'all', (s, o, solve) => collect(o, s, solve));
search([`${eye}findall`], (s, o) => twoOf(o), 'all', (s, o, solve) => collect(s, o, solve));
search([`${log}forAllIn`], twoOf, 'all', (s, o, solve) => {
  scope(o);
  const two = parts(s, 2);
  if (two === null || two.some(unknown)) return unknown(s) || two !== null ? null : NONE;
  return filled(solve(formula(two[0]), formula(two[1]))).every((then) => solve(then, TRUE).length > 0) ? [holds] : NONE;
});
// All ways the first holds, each with all ways the second then holds, if any.
const optional = (first, then, solve) => {
  const vars = variables(first, then);
  return filled(solve(formula(first), list([then, vars]))).flatMap((term) => {
    const [next, values] = term.items, found = filled(solve(formula(next), values));
    return (found.length ? found : [values]).map((all) => [vars, all]);
  });
};
search([`${eye}optional`], second, 'before', (s, o, solve) => { scope(s); return unknown(o) ? null : optional(TRUE, o, solve); });
search([`${log}callWithOptional`], (s, o) => [s, o], 'before', (s, o, solve) => (unknown(s) || unknown(o) ? null : optional(s, o, solve)));
search([`${log}ifThenElseIn`], (s) => [s], 'before', (s, o, solve) => {
  scope(o);
  const three = parts(s, 3);
  if (three === null || three.some(unknown)) return unknown(s) || three !== null ? null : NONE;
  const [when, then, otherwise] = three, vars = variables(when, then);
  const found = filled(solve(formula(when), list([then, vars])));
  if (!found.length) return otherwise === FALSE ? NONE : some(otherwise, solve);
  return found.flatMap((term) => (term.items[0] === FALSE ? [] : filled(solve(formula(term.items[0]), term.items[1])).map((all) => [vars, all])));
});
// (list relation) list:map gives what the items have for the relation.
search([`${lists}map`], () => [], 'none', (s, o, solve) => {
  const two = parts(s, 2);
  if (two === null || !two.every((term) => term.ground)) return unknown(s) || two !== null ? null : NONE;
  if (items(two[0]) === null) return NONE;
  const value = new Var();
  return [[o, list(two[0].items.flatMap((item) => filled(solve(compound('formula', [triple(item, two[1], value)]), value))))]];
});
