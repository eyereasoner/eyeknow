// Reason over documents { text, name, base, asking } and write the result.
import { parse, writer } from './n3.js';
import { Knowledge } from './engine.js';
import { triplesOf } from './rules.js';
import { check } from './check.js';
import { enter, world } from './builtins.js';
import { proofText, readProof } from './proof.js';

export { parse, writer } from './n3.js';
export { Knowledge } from './engine.js';
export { check } from './check.js';

function load(documents, limit) {
  const knowledge = new Knowledge({ limit }), prefixes = new Map();
  documents.forEach(({ text, name = '', base = '', asking = false }, i) => {
    const read = parse(text, { base, source: name, document: `d${i + 1}` });
    for (const [prefix, target] of read.prefixes) if (!prefixes.has(prefix)) prefixes.set(prefix, target);
    knowledge.add(read.triples, { source: name, asking });
  });
  return { knowledge, prefixes };
}
// The answers as lines; without a question, only what is new.
function linesOf(nodes, knowledge, out) {
  const all = nodes.flatMap((node) => triplesOf(node.term));
  return [...new Set(all.filter((item) => knowledge.questions.length || !knowledge.given.has(item)).map((item) => `${out.write(item)}.\n`))];
}
const page = (out, body) => `${out.header()}${body ? '\n' : ''}${body}`;

// Check a saved proof against the documents it is about, without searching.
// The text has the answers that it proves.
export function verify(proof, documents, { read = null } = {}) {
  enter(read);
  const { knowledge, prefixes } = load(documents);
  const nodes = readProof(proof, knowledge);
  const { steps, searches, trusted } = check(nodes, knowledge);
  const out = writer(prefixes), answers = linesOf(nodes, knowledge, out);
  return { text: page(out, answers.join('')), answers, steps, searches, trusted };
}

// read(iri) gives the text of a document, for log:semantics. unknown tells which
// rules gave no answers as too little is known, and what could not be read.
export function know(documents, { proof = false, limit, read = null } = {}) {
  enter(read);
  const start = performance.now();
  const { knowledge, prefixes } = load(documents, limit);
  const loaded = performance.now();
  knowledge.settle();
  let contradiction = null;
  for (const fuse of knowledge.fuses) {
    const [found] = knowledge.ask(fuse, { partial: true });
    if (found) contradiction ??= writer(prefixes).write(resolved(fuse, found));
  }
  const nodes = contradiction ? [] : (knowledge.questions.length ? knowledge.questions : knowledge.forward).flatMap((question) => knowledge.ask(question, { partial: true }));
  const searched = performance.now();
  // Only what checks is shown.
  const checking = check(nodes, knowledge), { steps, searches, trusted } = checking;
  const checked = performance.now();
  const out = writer(prefixes), answers = linesOf(nodes, knowledge, out);
  const text = proof ? proofText(checking, nodes, prefixes, knowledge) : page(out, answers.join(''));
  return { text, answers, contradiction, unknown: [...knowledge.unknown, ...world.problems], stats: { answers: answers.length, steps, searches, trusted, inferences: knowledge.steps,
    load: Math.round(loaded - start), search: Math.round(searched - loaded), check: Math.round(checked - searched) } };
}

const resolved = (fuse, node) => ({ kind: 'formula', items: fuse.goals.map((goal) => fillIn(goal.term, node.env)) });
const fillIn = (term, env) => (term.kind === 'slot' ? env[term.index] ?? term : term.ground || !term.items ? term
  : { ...term, items: term.items.map((item) => fillIn(item, env)) });
