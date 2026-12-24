// Checking a proof, without the engine: every step is its rule with the
// variables filled in, and rests on steps that give its premises. What a
// step says about all that follows (that something is not known, or that a
// list has everything) rests on complete searches, which this does not repeat.
// It counts those steps, checks each answer the searches found, and draws the
// conclusion from these answers again.
import { RULE, keyOfRule, makeRule, straight, triplesOf } from './rules.js';
import { FALSE, TRUE, blank, compound, deref, fill, keyOf, list, rename, resolve, triple, unifiers, unify } from './terms.js';
import { BUILTINS, SEARCHES } from './builtins.js';

// A term with its variables made constants, so that nothing can fill them in.
const fixed = new Map();
const freeze = (term) => {
  if (term.ground) return term;
  if (term.kind === 'var') { if (!fixed.has(term)) fixed.set(term, blank(`fixed_${fixed.size}`)); return fixed.get(term); }
  return compound(term.kind, term.items.map(freeze), term.name);
};
// Whether a term is an instance of a more general one.
function instance(term, general) {
  let found = false;
  unifiers(() => unify(freeze(term), rename(general)), () => { found = true; });
  return found;
}

export function concludes(term, rule) {
  if (term === FALSE) return rule.head === FALSE && rule.goals.length === 0;
  return triplesOf(term).map(straight).some((item) => {
    const [s, p, o] = item.items;
    return keyOfRule(p === RULE ? makeRule(o, s) : makeRule(compound('formula', [item]), TRUE)) === keyOfRule(rule);
  });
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
      const p = node.term.items[1], relation = BUILTINS.get(p);
      if (SEARCHES.has(p)) {
        searches++;
        const [s, , o] = node.goal.items.map(deref);
        const pairs = relation(s, o, (formula, template) => {
          const key = keyOf(list([formula, template]));
          const search = node.searches.find((item) => item.key === key) ?? fail('a search is missing', node);
          for (const item of search.found) {
            if (!item.rule || !instance(item.term, list([formula, template]))) fail('a search has an answer to another question', node);
            next.push(item);
          }
          return search.found;
        });
        let holds = false;
        for (const [a, b] of pairs ?? []) unifiers(() => unify(a, b), () => { holds ||= keyOf(resolve(node.goal)) === keyOf(node.term); });
        if (!holds || node.goal.items[1] !== p) fail('the searches give something else', node);
      } else {
        const [s, , o] = node.term.items.map(freeze);
        if (!relation?.(s, o)?.some(([x, y]) => instance(triple(s, p, o), triple(x, p, y)))) fail('a built-in relation does not hold', node);
      }
    } else if (node.rule === undefined) {
      const given = node.from ? triplesOf(node.from.term).some((item) => keyOf(straight(item)) === keyOf(node.term)) : knowledge.known.has(node.term);
      if (!given) fail('a fact is not given', node);
      if (node.from) next.push(node.from);
    } else {
      const env = [...node.env], { rule } = node, seen = new Set();
      if (!knowledge.stated.has(rule)) fail('a rule is not given', node);
      if (rule.from) {
        // A rule that a step concludes.
        if (!concludes(rule.from.term, rule.whole ?? rule)) fail('a rule is not what its step concludes', node);
        next.push(rule.from);
      }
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
