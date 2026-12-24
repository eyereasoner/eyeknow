// Reason over documents { text, name, base, asking } and write the result.
import { parse, writer } from './n3.js';
import { Knowledge, triplesOf } from './engine.js';
import { check } from './check.js';
import { iri } from './terms.js';

export { parse, writer } from './n3.js';
export { Knowledge } from './engine.js';
export { check } from './check.js';

const REASON = 'http://www.w3.org/2000/10/swap/reason#';

export function know(documents, { proof = false, limit } = {}) {
  const start = performance.now();
  const knowledge = new Knowledge({ limit }), prefixes = new Map();
  for (const { text, name = '', base = '', asking = false } of documents) {
    const read = parse(text, { base, source: name });
    for (const [prefix, target] of read.prefixes) if (!prefixes.has(prefix)) prefixes.set(prefix, target);
    knowledge.add(read.triples, { source: name, asking });
  }
  const loaded = performance.now();
  knowledge.settle();
  let contradiction = null;
  for (const fuse of knowledge.fuses) {
    const [found] = knowledge.ask(fuse);
    if (found) contradiction ??= writer(prefixes).write(resolved(fuse, found));
  }
  const asked = knowledge.questions.length > 0;
  const nodes = contradiction ? [] : (asked ? knowledge.questions : knowledge.forward).flatMap((question) => knowledge.ask(question));
  const searched = performance.now();
  // Only what checks is shown.
  const { steps, searches, order } = check(nodes, knowledge);
  const checked = performance.now();
  if (proof) prefixes.set(prefixes.has('r') ? 'reason' : 'r', REASON);
  const out = writer(prefixes), lines = new Set();
  for (const node of nodes) for (const item of triplesOf(node.term)) if (asked || !knowledge.known.has(item)) lines.add(`${out.write(item)}.\n`);
  let body = [...lines].join('');
  if (proof) body = writeProof(order, nodes, out);
  const text = `${out.header()}${body ? '\n' : ''}${body}`;
  return { text, answers: [...lines], contradiction, stats: { answers: lines.size, steps, searches, inferences: knowledge.steps,
    load: Math.round(loaded - start), search: Math.round(searched - loaded), check: Math.round(checked - searched) } };
}

const resolved = (fuse, node) => ({ kind: 'formula', items: fuse.goals.map((goal) => fillIn(goal.term, node.env)) });
const fillIn = (term, env) => (term.kind === 'slot' ? env[term.index] ?? term : term.ground || !term.items ? term
  : { ...term, items: term.items.map((item) => fillIn(item, env)) });

// The proof as numbered steps in Notation3, premises before conclusions.
function writeProof(order, nodes, out) {
  const numbers = new Map(order.map((node, i) => [node, `<#${i + 1}>`]));
  const reason = (name) => out.write(iri(REASON + name));
  const statement = (term) => (term.kind === 'list' ? out.write(term.items[0]) : term.kind === 'triple' ? `{${out.write(term)}}` : out.write(term));
  const lines = order.map((node) => {
    const parts = [`${numbers.get(node)} ${reason('gives')} ${statement(node.term)}`];
    const because = [];
    if (node.rule) {
      for (let link = node.because; link !== null; link = link.before) because[link.index] = link.node;
      const rule = node.rule.whole ?? node.rule;
      parts.push(`${reason('rule')} {${rule.goals.map((goal) => out.write(goal.term)).join('. ')}} => ${statement(rule.head)}`.replace(/^(\S+) (.*)$/, '$1 {$2}'));
      if (node.rule.from) because.push(node.rule.from);
    } else if (node.builtin) because.push(...(node.searches ?? []).flatMap((search) => search.found));
    else if (node.from) because.push(node.from);
    else parts.push(`${reason('source')} ${JSON.stringify(node.source)}`);
    if (because.length) parts.push(`${reason('evidence')} (${because.map((item) => numbers.get(item)).join(' ')})`);
    return `${parts.join(';\n    ')}.\n`;
  });
  return `${lines.join('\n')}\n<#proof> ${reason('component')} ${[...new Set(nodes)].map((node) => numbers.get(node)).join(', ') || '()'}.\n`;
}
