// Reading and writing Notation3.
import { NS, TRUE, blank, compound, iri, list, literal, triple } from './terms.js';

const TOKEN = new RegExp([
  /(?<space>(?:\s|#[^\n]*)+)/, /(?<iri><(?:[^<>"{}|^`\\\s]|\\u[0-9A-Fa-f]{4}|\\U[0-9A-Fa-f]{8})*>)/,
  /(?<string>"""(?:[^"\\]|\\[^]|"(?!""))*"""|'''(?:[^'\\]|\\[^]|'(?!''))*'''|"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*')/,
  /(?<number>[+-]?(?:\d+(?:\.\d+)?[eE][+-]?\d+|\d*\.\d+(?:[eE][+-]?\d+)?|\d+))/, /(?<variable>\?[\p{L}_][\p{L}\p{N}_-]*)/u,
  /(?<at>@[A-Za-z]+(?:-[A-Za-z0-9]+)*)/, /(?<blank>_:[\p{L}\p{N}_](?:[\p{L}\p{N}_.-]*[\p{L}\p{N}_-])?)/u,
  /(?<name>(?:[\p{L}][\p{L}\p{N}_.-]*)?:(?:(?:[\p{L}\p{N}_:]|%[0-9A-Fa-f]{2}|\\[^\s\w])(?:(?:[\p{L}\p{N}_:.-]|%[0-9A-Fa-f]{2}|\\[^\s\w])*(?:[\p{L}\p{N}_:-]|%[0-9A-Fa-f]{2}|\\[^\s\w]))?)?)/u,
  /(?<word>[A-Za-z]+)/, /(?<mark><=|=>|\^\^|[=.;,()[\]{}!^])/,
].map((part) => part.source).join('|'), 'uy');
const ESCAPES = { t: '\t', b: '\b', n: '\n', r: '\r', f: '\f', '"': '"', "'": "'", '\\': '\\' };
const unescape = (text) => text.replace(/\\(?:u([0-9A-Fa-f]{4})|U([0-9A-Fa-f]{8})|(.))/gs,
  (all, short, long, one) => (one === undefined ? String.fromCodePoint(parseInt(short ?? long, 16)) : ESCAPES[one] ?? all));

let documents = 0;

// The triples of a document, with { kind: 'named', name } for its variables,
// and its prefixes. A blank node inside { } is a variable there, named after
// it and the braces it is in.
export function parse(text, { base = '', source = base, document = `${++documents}` } = {}) {
  const prefixes = new Map();
  let at = 0, kind, value, blanks = 0, scopes = 0, scope = null, triples = [];
  const position = () => { const before = text.slice(0, at - (value?.length ?? 0)).split('\n'); return `${source}:${before.length}:${before.at(-1).length + 1}`; };
  const fail = (message) => { throw new Error(`${position()}: ${message}`); };
  const next = () => {
    do {
      if (at >= text.length) { kind = 'end'; value = ''; return; }
      TOKEN.lastIndex = at;
      const found = TOKEN.exec(text);
      if (found === null) { value = ''; fail(`cannot read ${JSON.stringify(text.slice(at, at + 20))}`); }
      at = TOKEN.lastIndex;
      value = found[0];
      for (const name in found.groups) if (found.groups[name] !== undefined) { kind = name; break; }
    } while (kind === 'space');
  };
  const is = (mark) => kind === 'mark' && value === mark;
  const expect = (mark) => { if (!is(mark)) fail(`${JSON.stringify(mark)} expected, not ${JSON.stringify(value || 'the end')}`); next(); };
  const resolveIri = (relative) => {
    if (/^[A-Za-z][A-Za-z0-9+.-]*:/.test(relative) || base === '') return relative;
    try { return new URL(relative, base).href; } catch { return relative; }
  };
  const node = (label) => (scope === null ? blank(`${document}_${label}`) : { kind: 'named', name: `_${scope}_${label}`, blank: true, ground: false });
  const nameOf = (token) => {
    const colon = token.indexOf(':'), prefix = token.slice(0, colon);
    if (!prefixes.has(prefix)) fail(`the prefix ${prefix}: is not declared`);
    return iri(prefixes.get(prefix) + token.slice(colon + 1).replace(/\\(.)/g, '$1'));
  };
  const item = () => {
    const token = value;
    switch (kind) {
      case 'iri': next(); return iri(resolveIri(unescape(token.slice(1, -1))));
      case 'name': { const found = nameOf(token); next(); return found; }
      case 'variable': next(); return { kind: 'named', name: token.slice(1), ground: false };
      case 'blank': next(); return node(token.slice(2));
      case 'number': next(); return literal(token, NS.xsd + (/[eE]/.test(token) ? 'double' : token.includes('.') ? 'decimal' : 'integer'));
      case 'string': {
        const quotes = /^("""|''')/.test(token) ? 3 : 1, content = unescape(token.slice(quotes, -quotes));
        next();
        if (kind === 'at') { const lang = value.slice(1).toLowerCase(); next(); return literal(content, `${NS.rdf}langString`, lang); }
        if (!is('^^')) return literal(content);
        next();
        const type = item();
        if (type.kind !== 'iri') fail('a datatype is an IRI');
        return literal(content, type.value);
      }
      case 'word': if (token === 'true' || token === 'false') { next(); return literal(token, `${NS.xsd}boolean`); } break;
      case 'mark':
        if (token === '(') {
          const items = [];
          for (next(); !is(')');) items.push(path());
          next();
          return list(items);
        }
        if (token === '[') {
          const own = node(`.${++blanks}`);
          next();
          if (!is(']')) properties(own);
          expect(']');
          return own;
        }
        if (token === '{') {
          const outer = [scope, triples];
          scope = ++scopes;
          triples = [];
          next();
          statements('}');
          expect('}');
          const formula = compound('formula', triples);
          [scope, triples] = outer;
          return formula;
        }
    }
    return fail(`a term expected, not ${JSON.stringify(token || 'the end')}`);
  };
  // a!p is what a has as p, and a^p what has a as p.
  function path() {
    let term = item();
    while (is('!') || is('^')) {
      const forward = value === '!';
      next();
      const property = item(), result = node(`.${++blanks}`);
      triples.push(forward ? triple(term, property, result) : triple(result, property, term));
      term = result;
    }
    return term;
  }
  function verb() {
    const words = { a: `${NS.rdf}type`, '=': 'http://www.w3.org/2002/07/owl#sameAs', '=>': `${NS.log}implies`, '<=': `${NS.log}isImpliedBy` };
    if ((kind === 'word' || kind === 'mark') && Object.hasOwn(words, value)) { const found = iri(words[value]); next(); return [found, true]; }
    if (kind === 'word' && value === 'has') { next(); return [path(), true]; }
    if (kind === 'word' && value === 'is') {
      next();
      const found = path();
      if (value !== 'of') fail('"of" expected');
      next();
      return [found, false];
    }
    return [path(), true];
  }
  function properties(subject) {
    do {
      while (is(';')) next();
      if (is('.') || is(']') || is('}') || kind === 'end') return;
      const [predicate, forward] = verb();
      do {
        if (is(',')) next();
        const object = path();
        triples.push(forward ? triple(subject, predicate, object) : triple(object, predicate, subject));
      } while (is(','));
    } while (is(';'));
  }
  function statements(close) {
    while (kind !== 'end' && !(close && is(close))) {
      const word = kind === 'at' ? value : kind === 'word' && /^(prefix|base)$/i.test(value) ? `@${value.toLowerCase()}` : null;
      if (word === '@prefix' || word === '@base') {
        const dotted = kind === 'at';
        next();
        const name = value;
        if (word === '@prefix') { if (kind !== 'name' || !name.endsWith(':')) fail('a prefix ends in a colon'); next(); }
        if (kind !== 'iri') fail('an IRI expected');
        const target = resolveIri(unescape(value.slice(1, -1)));
        if (word === '@prefix') prefixes.set(name.slice(0, -1), target); else base = target;
        next();
        if (dotted) expect('.');
        continue;
      }
      if (word !== null) fail(`${word} is not supported`);
      const count = triples.length, alone = is('[');
      const subject = path();
      if (is('.') || (close && is(close)) || kind === 'end') { if (!alone && triples.length === count && subject !== TRUE) fail('a statement needs a property'); } else properties(subject);
      if (!(close && is(close))) expect('.');
    }
  }
  next();
  statements();
  if (kind !== 'end') fail(`unexpected ${value}`);
  return { triples, prefixes };
}

const LOCAL = /^(?:[\p{L}\p{N}_](?:[\p{L}\p{N}_.-]*[\p{L}\p{N}_-])?)?$/u;
const quoted = (text) => JSON.stringify(text).replace(/[\u007f-\u009f]/g, (ch) => `\\u${ch.charCodeAt(0).toString(16).padStart(4, '0')}`);

// A writer with these prefixes; header() declares those it used.
//
// In a proof, nodes is a map that gets the blank nodes, which are written as
// <#node0>: a label would mean another node inside each pair of braces.
export function writer(prefixes, nodes = null) {
  const used = new Set(), labels = new Map(), names = new Map();
  const label = (map, term, start) => { if (!map.has(term)) map.set(term, `${start}${map.size}`); return map.get(term); };
  const short = (value) => {
    let best = null;
    for (const [prefix, start] of prefixes) {
      if (value.startsWith(start) && LOCAL.test(value.slice(start.length)) && (best === null || start.length > best[1].length)) best = [prefix, start];
    }
    if (best === null) return `<${value.replace(/[\x00-\x20<>"{}|^`\\]/g, (ch) => `\\u${ch.charCodeAt(0).toString(16).padStart(4, '0')}`)}>`;
    used.add(best[0]);
    return `${best[0]}:${value.slice(best[1].length)}`;
  };
  const write = (term) => {
    switch (term.kind) {
      case 'iri': return short(term.value);
      case 'blank': case 'skolem': return nodes ? `<#${label(nodes, term, 'node')}>` : label(labels, term, '_:b');
      case 'named': return `_:${term.name}`;
      case 'var': case 'slot': return term.name?.match(/^(?!e_|v\d)[A-Za-z]\w*$/) ? `?${term.name}` : label(names, term, term.blank ? '?e_' : '?v');
      case 'list': return `(${term.items.map(write).join(' ')})`;
      case 'formula': return `{${term.items.map((item) => write(item)).join('. ')}}`;
      case 'triple': return `${write(term.items[0])} ${({ [`${NS.rdf}type`]: 'a', [`${NS.log}implies`]: '=>' })[term.items[1].value] ?? write(term.items[1])} ${write(term.items[2])}`;
      default:
        if (term.lang) return `${quoted(term.value)}@${term.lang}`;
        if (term.type === `${NS.xsd}string`) return quoted(term.value);
        if (term.type === `${NS.xsd}integer` && /^[+-]?\d+$/.test(term.value)) return term.value;
        if (term.type === `${NS.xsd}decimal` && /^[+-]?\d*\.\d+$/.test(term.value)) return term.value;
        if (term.type === `${NS.xsd}double` && /^[+-]?\d+(\.\d+)?[eE][+-]?\d+$/.test(term.value)) return term.value;
        if (term.type === `${NS.xsd}boolean` && /^(true|false)$/.test(term.value)) return term.value;
        return `${quoted(term.value)}^^${short(term.type)}`;
    }
  };
  return { write, header: () => [...prefixes].filter(([prefix]) => used.has(prefix)).map(([prefix, start]) => `@prefix ${prefix}: <${start}>.\n`).join('') };
}
