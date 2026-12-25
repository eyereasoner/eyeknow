// The built-in relations. Each takes the subject and object as far as they
// are known, and gives the [subject, object] pairs that hold, or null when
// too little is known yet: the engine then tries the next premise first.
import { formulaOf } from './n3.js';
import { FALSE, NS, TRUE, Var, compound, decimalOf, deref, isDouble, iri, keyOf, list, literal, numberOf, numberTerm, resolve, toDouble, triple, unifiers, unify, variablesOf } from './terms.js';

// eye's own relations, those that its examples use.
const eye = 'http://eulersharp.sourceforge.net/2003/03swap/log-rules#';
const graph = 'http://www.w3.org/2000/10/swap/graph#';
const { math, string, log, list: lists, rdf, time, crypto } = NS;
export const BUILTINS = new Map();
const define = (space, name, give) => BUILTINS.set(iri(space + name), give);
const unknown = (term) => term.kind === 'var';
const NONE = [];
const same = (a, b) => a.ground && b.ground && a.same === b.same;
const integer = (value) => literal(String(value), `${NS.xsd}integer`);
// For a relation that always has something: a subject for which it holds.
export const SAMPLES = new Map();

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
const close = (a, b) => Math.abs(toDouble(a) - toDouble(b)) <= 1e-12 * Math.max(1, Math.abs(toDouble(b)));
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
  integerQuotient: whole((x, y) => x / y), remainder: exact((x, y, scale) => (y === 0n ? null : { units: x % y, scale }), (x, y) => x % y) })) {
  define(math, name, (s, o) => { 
    const found = numbers(s, 2);
    if (found === null) return operation === power ? powers(s, o) : null;
    if (found === NONE) return NONE;
    const answer = operation(...found), given = numberOf(o);
    // An exponent that powers() found gives the number back, but for rounding.
    if (operation === power && given && answer && isDouble(answer) && close(answer, given)) return [[s, o]];
    return result(s, o, answer);
  });
}
const rounded = (a) => (isDouble(a) ? { double: Math.floor(a.double + 0.5) } : { units: floor(a.units * 2n + 10n ** BigInt(a.scale), 2n * 10n ** BigInt(a.scale)), scale: 0 });
const negated = (a) => subtract({ units: 0n, scale: 0 }, a);
for (const [name, operation, back] of [['negation', negated, negated], ['rounded', rounded],
  ['absoluteValue', (a) => (compare(a, { units: 0n, scale: 0 }) < 0 ? negated(a) : a)]]) {
  define(math, name, (s, o) => {
    if (!unknown(s)) { const a = numeric(s); return a === null ? NONE : result(s, o, operation(a)); }
    return back === undefined || unknown(o) ? null : numeric(o) === null ? NONE : [[numberTerm(back(numeric(o))), o]];
  });
}
SAMPLES.set(iri(`${math}negation`), integer(0));
// Functions that are only close to exact, with the one that goes back. For a
// number in decimals they give one in decimals, as precise as a double.
const degrees = 180 / Math.PI;
for (const [name, there, back, sample = 0] of [['sin', Math.sin, Math.asin], ['cos', Math.cos, Math.acos], ['tan', Math.tan, Math.atan],
  ['asin', Math.asin, Math.sin], ['acos', Math.acos, Math.cos, 1], ['atan', Math.atan, Math.tan],
  ['sinh', Math.sinh, Math.asinh], ['cosh', Math.cosh, Math.acosh], ['tanh', Math.tanh, Math.atanh],
  ['degrees', (a) => a * degrees, (a) => a / degrees]]) {
  const like = (number, answer) => (isDouble(number) || !Number.isFinite(answer) ? { double: answer } : decimalOf(answer));
  define(math, name, (s, o) => {
    if (unknown(s) && unknown(o)) return null;
    const [from, to] = [numeric(s), numeric(o)];
    if (unknown(s)) return to === null || Number.isNaN(back(toDouble(to))) ? NONE : [[numberTerm(like(to, back(toDouble(to)))), o]];
    if (from === null) return NONE;
    const answer = like(from, there(toDouble(from)));
    return to !== null && close(answer, to) ? [[s, o]] : result(s, o, answer);
  });
  SAMPLES.set(iri(math + name), integer(sample));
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
onList('length', (all, o, s) => [[s, integer(all.length)]]);
onList('member', (all, o, s) => all.map((item) => [s, item]));
onList('notMember', (all, o, s) => (!o.ground || !s.ground ? null : all.some((item) => same(item, o)) ? NONE : [[s, o]]));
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
// A list that is given has the same numbers, maybe of another type.
const made = (s, o, found) => {
  const given = items(o), equal = (a, b) => a === b || (numberOf(a) && numberOf(b) && compare(numberOf(a), numberOf(b)) === 0);
  return [[s, given?.length === found.length && found.every((item, i) => equal(deref(item), deref(given[i]))) ? o : list(found)]];
};
define(lists, 'append', (s, o) => {
  if (unknown(s)) return null;
  if (items(s) === null) return NONE;
  const parts = s.items.map(deref);
  if (parts.some((part) => !unknown(part) && items(part) === null)) return NONE;
  if (parts.every((part) => items(part) !== null)) return made(s, o, parts.flatMap((part) => part.items));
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
onList('iterate', (all, o, s) => all.map((item, i) => [s, list([integer(i), item])]));
const onTwo = (name, give) => define(lists, name, (s, o) => {
  if (unknown(s)) return null;
  const two = s.kind === 'list' && s.items.length === 2 ? s.items.map(deref) : null;
  return two === null ? NONE : unknown(two[0]) ? null : items(two[0]) === null ? NONE : give(two[0].items, two[1], (item, answer) => [list([two[0], item]), answer]);
});
onTwo('memberAt', (all, at, pair) => all.map((item, i) => pair(integer(i), item)));
onTwo('removeAt', (all, at, pair) => all.map((item, i) => pair(integer(i), list(all.toSpliced(i, 1)))));
onTwo('remove', (all, item, pair) => (item.ground && all.every((other) => deref(other).ground) ? [pair(item, list(all.filter((other) => !same(deref(other), item))))] : null));
define(lists, 'setEqualTo', (s, o) => {
  if (!s.ground || !o.ground) return null;
  return items(s) && items(o) && s.items.every((item) => o.items.some((other) => same(item, other))) && o.items.every((item) => s.items.some((other) => same(item, other))) ? [[s, o]] : NONE;
});
for (const [name, same] of [['firstRest', 'firstRest'], ['length', 'length'], ['sort', 'sort'], ['distinct', 'removeDuplicates'], ['reverse', 'reverse']]) define(eye, name, BUILTINS.get(iri(lists + same)));

// An order over all terms: numbers, IRIs, blank nodes, texts, lists.
const RANK = { iri: 1, blank: 2, skolem: 2, literal: 3, list: 4 };
function order(a, b) {
  if (a.same === b.same) return 0;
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
// XPath lets one escape more signs than JavaScript, and write a plain brace.
const pattern = (text, flags = '') => {
  for (const [form, mode] of [[text, 'u'], [text.replace(/\\([^\w\s])/g, (all, sign) => ('^$\\.*+?()[]{}|/-'.includes(sign) ? all : sign)), 'u'], [text, '']]) {
    try { return new RegExp(form, mode + flags); } catch { /* the next way */ }
  }
  return null;
};
// (text pattern new) string:replace text: $1 in the new part is a group.
define(string, 'replace', (s) => {
  if (!s.ground) return null;
  const [text, form, instead] = items(s)?.length === 3 ? s.items.map(textOf) : [null], find = text === null || form === null || instead === null ? null : pattern(form, 'g');
  return find === null ? NONE : [[s, literal(text.replace(find, (...found) => instead.replace(/\\(.)|\$(\d)/gsu, (all, sign, group) => sign ?? (typeof found[group] === 'string' ? found[group] : ''))))]];
});
define(string, 'format', (s) => {
  if (!s.ground) return null;
  const [form, ...values] = items(s)?.map(textOf) ?? [null];
  if (form == null || values.includes(null)) return NONE;
  const text = form.replace(/%(.?)/gsu, (all, kind) => {
    if (kind === '%') return '%';
    if (kind !== 's' && kind !== 'd') throw new Error(`string:format has %s, %d and %%, not ${all}`);
    return values.shift() ?? '';
  });
  return [[s, literal(text)]];
});
for (const [name, test] of Object.entries({ contains: (a, b) => a.includes(b), containsIgnoringCase: (a, b) => a.toLowerCase().includes(b.toLowerCase()),
  startsWith: (a, b) => a.startsWith(b), endsWith: (a, b) => a.endsWith(b), equalIgnoringCase: (a, b) => a.toLowerCase() === b.toLowerCase(), notEqualIgnoringCase: (a, b) => a.toLowerCase() !== b.toLowerCase(),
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
// Unequal when nothing that is still unknown can make them equal.
define(log, 'notEqualTo', (s, o) => {
  if (s.ground && o.ground) return s.same === o.same ? NONE : [[s, o]];
  let equal = false;
  unifiers(() => unify(s, o), () => { equal = true; });
  return equal ? null : [[s, o]];
});
define(log, 'uri', (s, o) => (s.kind === 'iri' ? [[s, literal(s.value)]] : unknown(s) && o.kind === 'literal' ? [[iri(o.value), o]] : unknown(s) ? null : NONE));

// (text datatype) log:dtlit literal.
define(log, 'dtlit', (s, o) => {
  if (o.kind === 'literal' && !s.ground) return [[list([literal(o.value), iri(o.type)]), o]];
  if (!s.ground) return unknown(s) || items(s) ? null : NONE;
  const [text, type] = items(s)?.length === 2 ? s.items : [];
  // The type alone does not say which language.
  if (type?.value === `${rdf}langString`) return o.lang && o.value === text.value ? [[s, o]] : unknown(o) ? null : NONE;
  return text?.kind === 'literal' && type.kind === 'iri' ? [[s, literal(text.value, type.value)]] : NONE;
});
// (text language) log:langlit literal.
define(log, 'langlit', (s, o) => {
  if (o.kind === 'literal' && !s.ground) return o.lang ? [[list([literal(o.value), literal(o.lang)]), o]] : NONE;
  if (!s.ground) return unknown(s) || items(s) ? null : NONE;
  const [text, lang] = items(s)?.length === 2 ? s.items : [];
  return text?.kind === 'literal' && lang.kind === 'literal' && /^[A-Za-z]+(-[A-Za-z0-9]+)*$/.test(lang.value) ? [[s, literal(text.value, `${NS.rdf}langString`, lang.value.toLowerCase())]] : NONE;
});
SAMPLES.set(iri(`${log}uri`), iri('urn:a')).set(iri(`${log}dtlit`), list([literal('0'), iri(`${NS.xsd}integer`)])).set(iri(`${log}langlit`), list([literal('a'), literal('en')]));
define(log, 'rawType', (s) => (unknown(s) ? null : [[s, iri(s.kind === 'list' ? `${rdf}List` : log + ({ formula: 'Formula', literal: 'Literal' }[s.kind] ?? 'Other'))]]));

// ---- dates and digests
const DATE = /^(-?\d{4,})-(\d\d)-(\d\d)(?:T(\d\d):(\d\d):(\d\d(?:\.\d+)?))?(Z|[+-]\d\d:\d\d)?$/;
['year', 'month', 'day', 'hour', 'minute', 'second', 'timeZone'].forEach((name, i) => define(time, name, (s) => {
  if (unknown(s)) return null;
  const found = s.kind === 'literal' ? DATE.exec(s.value)?.[i + 1] : undefined;
  return found === undefined ? NONE : [[s, name === 'timeZone' ? literal(found) : numberTerm(numberOf(literal(found, `${NS.xsd}decimal`)))]];
}));
// SHA-1, in hexadecimal.
function sha1(text) {
  const bytes = [...new TextEncoder().encode(text)], length = bytes.length * 8;
  bytes.push(128);
  while (bytes.length % 64 !== 56) bytes.push(0);
  for (let i = 7; i >= 0; i--) bytes.push(Math.floor(length / 2 ** (8 * i)) % 256);
  const turn = (x, n) => (x << n) | (x >>> (32 - n)), state = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0];
  for (let at = 0; at < bytes.length; at += 64) {
    const w = Array.from({ length: 16 }, (_, i) => bytes.slice(at + 4 * i, at + 4 * i + 4).reduce((x, byte) => (x << 8) | byte, 0));
    let [a, b, c, d, e] = state;
    for (let i = 0; i < 80; i++) {
      if (i > 15) w.push(turn(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1));
      const f = i < 20 ? (b & c) | (~b & d) : i >= 40 && i < 60 ? (b & c) | (b & d) | (c & d) : b ^ c ^ d;
      [a, b, c, d, e] = [(turn(a, 5) + f + e + w[i] + [0x5A827999, 0x6ED9EBA1, 0x8F1BBCDC, 0xCA62C1D6][Math.floor(i / 20)]) | 0, a, turn(b, 30), c, d];
    }
    [a, b, c, d, e].forEach((x, i) => { state[i] = (state[i] + x) | 0; });
  }
  return state.map((x) => (x >>> 0).toString(16).padStart(8, '0')).join('');
}
define(crypto, 'sha', (s) => (unknown(s) ? null : textOf(s) === null ? NONE : [[s, literal(sha1(textOf(s)))]]));

// ---- other documents
// How to read one, what was read, and what could not be read: a relation then
// does not hold, and that is told. conclude is set by the engine.
export const world = { read: null, conclude: null, problems: new Set(), documents: new Map() };
export const enter = (read) => { Object.assign(world, { read, problems: new Set(), documents: new Map() }); };
function documentAt(name) {
  if (!world.documents.has(name)) {
    let found;
    try {
      if (!world.read) throw new Error('there is nothing here to read documents with');
      found = { text: world.read(name) };
    } catch (error) { found = { error: error.message }; }
    world.documents.set(name, found);
  }
  return world.documents.get(name);
}
const telling = (problem) => { world.problems.add(problem); return NONE; };
// The formula of a text, with its variables as those of a search.
export const formulas = { asData: null };
const said = (text, base) => { try { return { formula: formulas.asData(formulaOf(text, base)) }; } catch (error) { return { error: error.message }; } };
const semantics = (s) => {
  const name = s.value.replace(/#.*$/su, ''), { text, error } = documentAt(name);
  return error === undefined ? said(text, name) : { error };
};
define(log, 'content', (s) => {
  if (s.kind !== 'iri') return unknown(s) ? null : NONE;
  const { text, error } = documentAt(s.value.replace(/#.*$/su, ''));
  return error === undefined ? [[s, literal(text)]] : telling(`cannot read ${s.value}: ${error}`);
});
define(log, 'semantics', (s) => {
  if (s.kind !== 'iri') return unknown(s) ? null : NONE;
  const { formula, error } = semantics(s);
  return error === undefined ? [[s, formula]] : telling(`cannot read ${s.value}: ${error}`);
});
define(log, 'semanticsOrError', (s) => {
  if (s.kind !== 'iri') return unknown(s) ? null : NONE;
  const { formula, error } = semantics(s);
  return [[s, formula ?? literal(error)]];
});
define(log, 'parsedAsN3', (s) => {
  if (s.kind !== 'literal') return unknown(s) ? null : NONE;
  if (s.type !== `${NS.xsd}string`) return NONE;
  const { formula, error } = said(s.value, '');
  return error === undefined ? [[s, formula]] : telling(`a text is not Notation3: ${error}`);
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
// Where to look: in all that is known when it is a variable, and otherwise in
// the formula it is, where a formula holds when each of its triples is there.
const inside = (where, solve) => {
  if (where.kind === 'iri') throw new Error('eyeknow searches all it knows or a given formula, not a file; log:semantics gives the formula of a file');
  if (where.kind !== 'formula' && where !== TRUE) return solve;
  return (sought, template) => {
    const found = new Map(), given = triplesIn(where);
    const next = (left) => {
      if (!left.length) { const term = resolve(list([sought, template])); found.set(keyOf(term), { term }); return; }
      for (const item of given) unifiers(() => unify(left[0], item), () => next(left.slice(1)));
    };
    next(triplesIn(sought));
    return [...found.values()];
  };
};
const triplesIn = (term) => (term.items ?? []).map((item) => (item.items[1].value === `${log}isImpliedBy` ? triple(item.items[2], iri(`${log}implies`), item.items[0]) : item));
// log:includes and log:notIncludes look in nothing else.
const isWhere = (term) => unknown(term) || term.kind === 'formula' || term === TRUE;
const formula = (term) => {
  if (term.kind === 'formula' || term === TRUE) return term;
  throw new Error('a formula { } is expected');
};
const variables = (...terms) => list([...variablesOf(list(terms))]);
const filled = (nodes) => nodes.map((node) => node.term.items[1]);
const holds = [TRUE, TRUE];

// Each has in what it looks, and whether it waits for the variables that other
// premises have there: 'all' of them, those 'before' it, or none. where is the
// place, 0 or 2, of what it looks in.
export const SEARCHES = new Map();
const search = (names, inside, waits, give, where) => {
  for (const name of names) { define('', name, give); SEARCHES.set(iri(name), { inside, waits, where }); }
};
const parts = (term, count) => (term.kind === 'list' && term.items.length === count ? term.items.map(deref) : null);
const second = (s, o) => [o], twoOf = (s) => (s.items ?? []).slice(0, 2);

const some = (where, solve, also = where) => { const vars = variables(where, also); return filled(solve(formula(where), vars)).map((values) => [vars, values]); };
search([`${log}includes`], second, 'none', (s, o, solve) => (!isWhere(s) ? NONE : unknown(o) ? null : some(o, inside(s, solve), s)), 0);
search([`${log}call`], second, 'none', (s, o, solve) => {
  if (unknown(s) || unknown(o)) return null;
  const vars = variables(s, o);
  return filled(solve(formula(s), list([o, vars]))).flatMap((term) => {
    const [then, values] = term.items;
    return filled(solve(formula(then), values)).map((all) => [vars, all]);
  });
});
search([`${eye}call`], second, 'none', (s, o, solve) => (unknown(o) ? null : some(o, inside(s, solve), s)), 0);
const lacks = (s, o, solve) => (unknown(o) ? null : inside(s, solve)(formula(o), TRUE).length ? NONE : [holds]);
search([`${log}notIncludes`], second, 'all', (s, o, solve) => (!isWhere(s) || (!unknown(s) && o.kind === 'literal' && o !== TRUE) ? NONE : lacks(s, o, solve)), 0);
search([`${eye}fail`], second, 'all', lacks, 0);
const collect = (within, all, solve) => {
  const three = parts(all, 3);
  if (three === null) return unknown(all) ? null : NONE;
  if (unknown(three[1])) return null;
  const found = list(filled(inside(within, solve)(formula(three[1]), three[0])));
  // A blank node says that there is something, and there is: this list.
  return three[2].kind === 'blank' ? [holds] : [[three[2], found]];
};
search([`${log}collectAllIn`], twoOf, 'all', (s, o, solve) => collect(o, s, solve), 2);
search([`${eye}findall`], (s, o) => twoOf(o), 'all', (s, o, solve) => collect(s, o, solve), 0);
search([`${log}forAllIn`], twoOf, 'all', (s, o, solve) => {
  const two = parts(s, 2), look = inside(o, solve);
  if (two === null || two.some(unknown)) return unknown(s) || two !== null ? null : NONE;
  return filled(look(formula(two[0]), formula(two[1]))).every((then) => look(then, TRUE).length > 0) ? [holds] : NONE;
}, 2);
// All ways the first holds, each with all ways the second then holds, if any.
const optional = (first, then, solve) => {
  const vars = variables(first, then);
  return filled(solve(formula(first), list([then, vars]))).flatMap((term) => {
    const [next, values] = term.items, found = filled(solve(formula(next), values));
    return (found.length ? found : [values]).map((all) => [vars, all]);
  });
};
search([`${eye}optional`], second, 'before', (s, o, solve) => (unknown(o) ? null : optional(TRUE, o, inside(s, solve))), 0);
search([`${log}callWithOptional`], (s, o) => [s, o], 'before', (s, o, solve) => (unknown(s) || unknown(o) ? null : optional(s, o, solve)));
search([`${log}ifThenElseIn`], (s) => [s], 'before', (s, o, solve) => {
  const three = parts(s, 3), look = inside(o, solve);
  if (three === null || three.some(unknown)) return unknown(s) || three !== null ? null : NONE;
  const [when, then, otherwise] = three, vars = variables(when, then);
  const found = filled(look(formula(when), list([then, vars])));
  if (!found.length) return otherwise === FALSE ? NONE : some(otherwise, look);
  return found.flatMap((term) => (term.items[0] === FALSE ? [] : filled(look(formula(term.items[0]), term.items[1])).map((all) => [vars, all])));
}, 2);
// All that follows from a formula by itself.
search([`${log}conclusion`], (s) => [s], 'all', (s, o) => (unknown(s) ? null : s.kind !== 'formula' && s !== TRUE ? NONE : [[o, world.conclude(s)]]));
// (list relation) list:map gives what the items have for the relation.
search([`${lists}map`], () => [], 'none', (s, o, solve) => {
  const two = parts(s, 2);
  if (two === null || !two.every((term) => term.ground)) return unknown(s) || two !== null ? null : NONE;
  if (items(two[0]) === null) return NONE;
  const value = new Var();
  return [[o, list(two[0].items.flatMap((item) => filled(solve(compound('formula', [triple(item, two[1], value)]), value))))]];
});
