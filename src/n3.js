// Reading and writing Notation3.
import { NS, TRUE, blank, compound, iri, list, literal, triple } from './terms.js';

const TOKEN = new RegExp([
  /(?<space>(?:\s|#[^\n]*)+)/, /(?<iri><(?:[^<>"{}|^`\\\x00-\x20]|\\u[0-9A-Fa-f]{4}|\\U[0-9A-Fa-f]{8})*>)/,
  /(?<string>"""(?:"{0,2}(?:[^"\\]|\\[^]))*"{0,2}"""|'''(?:'{0,2}(?:[^'\\]|\\[^]))*'{0,2}'''|"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*')/,
  /(?<number>[+-]?(?:\d+\.?\d*[eE][+-]?\d+|\d*\.\d+(?:[eE][+-]?\d+)?|\d+))/, /(?<variable>\?[\p{L}_][\p{L}\p{N}_-]*)/u,
  /(?<at>@[A-Za-z]+(?:-[A-Za-z0-9]+)*)/, /(?<blank>_:[\p{L}\p{N}_](?:[\p{L}\p{N}_.-]*[\p{L}\p{N}_-])?)/u,
  /(?<name>(?:[\p{L}](?:[\p{L}\p{N}_.-]*[\p{L}\p{N}_-])?)?:(?:(?:[\p{L}\p{N}_:]|%[0-9A-Fa-f]{2}|\\[^\s\w])(?:(?:[\p{L}\p{N}_:.-]|%[0-9A-Fa-f]{2}|\\[^\s\w])*(?:[\p{L}\p{N}_:-]|%[0-9A-Fa-f]{2}|\\[^\s\w]))?)?)/u,
  /(?<word>[A-Za-z]+)/, /(?<mark><=|=>|<-|\^\^|[=.;,()[\]{}!^])/,
].map((part) => part.source).join('|'), 'uy');
const ESCAPES = { t: '\t', b: '\b', n: '\n', r: '\r', f: '\f', '"': '"', "'": "'", '\\': '\\' };
const unescape = (text) => text.replace(/\\(?:u([0-9A-Fa-f]{4})|U([0-9A-Fa-f]{8})|(.))/gs,
  (all, short, long, one) => {
    if (one !== undefined) return ESCAPES[one] ?? all;
    const code = parseInt(short ?? long, 16);
    if (code === 0 || (code >= 0xD800 && code <= 0xDFFF) || (code & 0xFFFE) === 0xFFFE || code > 0x10FFFF) throw new Error(`${all} is not a character`);
    return String.fromCodePoint(code);
  });

// A relative IRI in full, as RFC 3986 says.
const partsOf = (text) => /^(?:([A-Za-z][A-Za-z0-9+.-]*):)?(?:\/\/([^/?#]*))?([^?#]*)(?:\?([^#]*))?(?:#(.*))?$/su.exec(text).slice(1);
export function resolveIri(relative, base) {
  const [scheme, host, path, query, fragment] = partsOf(relative);
  if (scheme !== undefined || base === '') return relative;
  const [baseScheme, baseHost, basePath, baseQuery] = partsOf(base);
  const from = host !== undefined || path.startsWith('/') ? path : path === '' ? basePath : (baseHost !== undefined && basePath === '' ? '/' : basePath.slice(0, basePath.lastIndexOf('/') + 1)) + path;
  const kept = [];
  if (path === '' && host === undefined) kept.push(from);
  else {
    const parts = from.split('/');
    parts.forEach((part, i) => {
      const last = i === parts.length - 1;
      if (part === '..') { if (kept.length > 1 || (kept.length && kept[0] !== '')) kept.pop(); if (last) kept.push(''); }
      else if (part === '.') { if (last) kept.push(''); }
      else kept.push(part);
    });
  }
  const at = host ?? baseHost, asks = query ?? (path === '' && host === undefined ? baseQuery : undefined);
  return `${baseScheme === undefined ? '' : `${baseScheme}:`}${at === undefined ? '' : `//${at}`}${kept.join('/')}${asks === undefined ? '' : `?${asks}`}${fragment === undefined ? '' : `#${fragment}`}`;
}

let documents = 0;
// Prefixes that need no declaration.
const USUAL = { ...NS, rdfs: 'http://www.w3.org/2000/01/rdf-schema#', owl: 'http://www.w3.org/2002/07/owl#' };
const FIRST = iri(`${NS.rdf}first`), REST = iri(`${NS.rdf}rest`), NIL = iri(`${NS.rdf}nil`);
const listOr = (term) => (term === NIL ? list([]) : term);

// The blank nodes that rdf:first and rdf:rest describe as a list, each with that
// list. They are not the list itself, but built-in relations read them as one.
export function describedLists(triples) {
  const cells = new Map();
  for (const { items: [s, p, o] } of triples) {
    if (s.kind !== 'blank' || (p !== FIRST && p !== REST)) continue;
    if (!cells.has(s)) cells.set(s, { first: [], rest: [] });
    cells.get(s)[p === FIRST ? 'first' : 'rest'].push(o);
  }
  const next = (cell) => { const found = cells.get(cell); return found?.first.length === 1 && found.rest.length === 1 ? found.rest[0] : null; };
  const isList = (start) => {
    const passed = [];
    let at = start, good;
    for (; good === undefined; at = next(at)) {
      if (at === null) good = false;
      else if (at.kind === 'list') good = true;
      else if (cells.get(at)?.good !== undefined) good = cells.get(at).good;
      else { if (cells.has(at)) { cells.get(at).good = false; passed.push(at); } if (next(at) === null) good = false; }
    }
    for (const cell of passed) cells.get(cell).good = good;
    return good;
  };
  const whole = new Map();
  const replace = (term) => {
    if (term.kind !== 'blank') return term.items ? compound(term.kind, term.items.map(replace), term.name) : term;
    if (whole.has(term) || !cells.has(term) || !isList(term)) return whole.get(term) ?? term;
    whole.set(term, term);                         // a list inside itself is none
    const items = [];
    let at = term;
    for (; at.kind === 'blank'; at = next(at)) items.push(replace(cells.get(at).first[0]));
    whole.set(term, list([...items, ...at.items.map(replace)]));
    return whole.get(term);
  };
  return new Map([...cells.keys()].filter((cell) => isList(cell)).map((cell) => [cell, replace]));
}

// The triples of a document, with { kind: 'named', name } for its variables,
// and its prefixes. A blank node inside { } is a variable there, named after
// it and the braces it is in.
// anyIri allows IRIs with signs that they cannot have, but that a rule made.
export function parse(text, { base = '', source = base, document = `${++documents}`, anyIri = false } = {}) {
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
  const plain = (written) => { try { return unescape(written); } catch (error) { return fail(error.message); } };
  const fullIri = (token) => {
    const text = plain(token.slice(1, -1));
    if (!anyIri && /[\x00-\x20<>"{}|^`\\]/.test(text)) fail(`${token} is not an IRI`);
    return anyIri && !text.startsWith('#') ? text : resolveIri(text, base);
  };
  const node = (label) => (scope === null ? blank(`${document}_${label}`) : { kind: 'named', name: `_${scope}_${label}`, blank: true, ground: false });
  const nameOf = (token) => {
    const colon = token.indexOf(':'), prefix = token.slice(0, colon);
    const start = prefixes.get(prefix) ?? USUAL[prefix] ?? fail(`the prefix ${prefix}: is not declared`);
    return iri(start + token.slice(colon + 1).replace(/\\(.)/g, '$1'));
  };
  const item = () => {
    const token = value;
    switch (kind) {
      case 'iri': { const found = iri(fullIri(token)); next(); return listOr(found); }
      case 'name': { const found = nameOf(token); next(); return listOr(found); }
      case 'variable': next(); return { kind: 'named', name: token.slice(1), ground: false };
      case 'blank': next(); return node(token.slice(2));
      case 'number': next(); return literal(token, NS.xsd + (/[eE]/.test(token) ? 'double' : token.includes('.') ? 'decimal' : 'integer'));
      case 'string': {
        const quotes = /^("""|''')/.test(token) ? 3 : 1, content = plain(token.slice(quotes, -quotes));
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
          next();
          let own;
          if (kind === 'word' && value === 'id') { next(); own = item(); } else own = node(`.${++blanks}`);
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
    if (is('<-')) { next(); return [path(), false]; }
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
        const target = fullIri(value);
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
      case 'var': case 'slot':
        if (term.blank === 'given' && !nodes) return label(names, term, '_:g');
        return term.name?.match(/^(?!e_|g_|v\d)[A-Za-z]\w*$/) ? `?${term.name}` : label(names, term, term.blank === 'given' ? '?g_' : term.blank ? '?e_' : '?v');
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

// The formula { } that a text says, with its prefixes in it.
export function formulaOf(text, base = '') {
  const { triples } = parse(`{${text}\n} <is:said> <is:said>.`, { base, source: base || 'a text' });
  if (triples.length !== 1 || triples[0].items[0].kind !== 'formula') throw new Error('it has braces that do not match');
  return triples[0].items[0];
}
