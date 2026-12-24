// Checking a proof, without the engine: every step is its rule with the
// variables filled in, and rests on steps that give its premises. What a
// step says about all that follows (that something is not known, or that a
// list has everything) rests on a complete search, which this does not repeat;
// it counts those steps, and checks the answers they did find.
import { blank, compound, fill, keyOf, list, mark, rename, undo, unify } from './terms.js';
import { BUILTINS, SCOPED } from './builtins.js';

// A term with its variables made constants, so that nothing can fill them in.
const fixed = new Map();
const freeze = (term) => {
  if (term.ground) return term;
  if (term.kind === 'var') { if (!fixed.has(term)) fixed.set(term, blank(`fixed_${fixed.size}`)); return fixed.get(term); }
  return compound(term.kind, term.items.map(freeze), term.name);
};
// Whether a term is an instance of a more general one.
function instance(term, general) {
  const from = mark(), found = unify(freeze(term), rename(general));
  undo(from);
  return found;
}

// The number of steps and of complete searches in a proof, or an error. The
// nodes are visited once each; order gives them, premises first.
export function check(nodes, knowledge) {
  const state = new Map(), order = [];
  let searches = 0;
  const pending = nodes.map((node) => [node, false]);
  const fail = (message, node) => { throw new Error(`the proof does not check: ${message} (${keyOf(node.term)})`); };
  while (pending.length) {
    const [node, done] = pending.pop();
    if (done) { state.set(node, 'done'); order.push(node); continue; }
    if (state.get(node) === 'done') continue;
    if (state.get(node) === 'open') fail('a step rests on itself', node);
    state.set(node, 'open');
    pending.push([node, true]);
    const next = [];
    if (node.builtin) {
      const [s, p, o] = node.term.items.map(freeze);
      if (SCOPED.has(p)) {
        searches++;
        next.push(...node.supports);
        // What was searched for: the formula of each answer found.
        const [subject, , object] = node.term.items, two = p.value.endsWith('AllIn') && !p.value.endsWith('collectAllIn');
        const sought = p.value.endsWith('collectAllIn') ? subject.items[1] : two ? subject.items[0] : object;
        node.supports.forEach((item, i) => {
          const general = two && i % 2 ? node.supports[i - 1].term.items[1] : sought;
          if (item.term.kind !== 'list' || !instance(item.term.items[0], general)) fail('a search has an answer to another question', node);
        });
        if (p.value.endsWith('collectAllIn') && keyOf(node.term.items[0].items[2]) !== keyOf(list(node.supports.map((item) => item.term.items[1])))) fail('a collected list has other items than its answers', node);
      } else if (!BUILTINS.get(p)?.(s, o)?.some(([x, y]) => instance(s, x) && instance(o, y))) fail('a built-in relation does not hold', node);
    } else if (node.rule === undefined) {
      if (!knowledge.known.has(node.term)) fail('a fact is not given', node);
    } else {
      const env = [...node.env], { rule } = node, seen = new Set();
      if (!knowledge.stated.has(rule)) fail('a rule is not given', node);
      for (let link = node.because; link !== null; link = link.before) {
        if (seen.has(link.index) || !instance(fill(rule.goals[link.index].term, env), link.node.term)) fail('a premise is not what its step gives', node);
        seen.add(link.index);
        next.push(link.node);
      }
      if (seen.size !== rule.goals.length) fail('a premise has no step', node);
      if (keyOf(fill(rule.head, env)) !== keyOf(node.term)) fail('the rule concludes something else', node);
    }
    for (const item of next) if (state.get(item) !== 'done') pending.push([item, false]);
  }
  return { steps: order.length, searches, order };
}
