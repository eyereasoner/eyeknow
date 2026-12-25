// Checking a proof, without searching. Every step is its rule with the
// variables filled in, and rests on steps that give its premises. What a step
// says about all that follows (that something is not known, or that a list has
// everything) is confirmed from the tables of the search: they have all
// answers when no fact and no rule gives one more from what is in them.
import { BUILTINS, SEARCHES } from './builtins.js';
import { RULE, Unknown, asData, concludedBy, forGoal, keyOfRule, makeRule, nextPremise, straight, triplesOf, viewed } from './rules.js';
import { FALSE, TRUE, blank, compound, deref, fill, keyOf, list, rename, resolve, triple, unifiers, unify } from './terms.js';

// A term with its variables made constants, so that nothing can fill them in.
const fixed = new Map();
const freeze = (term) => {
  if (term.ground) return term;
  if (term.kind === 'var') { if (!fixed.has(term)) fixed.set(term, Object.assign(blank(`fixed_${fixed.size}`), { fixed: true })); return fixed.get(term); }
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

// Confirms that searches found everything. knowledge.complete has the tables,
// and knowledge.asked the searches. tables and searches are those it used.
class Completeness {
  tables = new Map();
  searches = new Map();
  active = new Set();
  constructor(knowledge) { this.knowledge = knowledge; }

  // Whether the rules that rules conclude are all there. When that rests on a
  // search itself, there is no order in which to confirm the two.
  get confirmed() {
    if (this.rulesKnown === undefined) {
      this.rulesKnown = true;
      this.close((expand) => this.knowledge.makers.forEach((maker) => expand(maker, [], (term) => {
        if (concludedBy(maker, term).some((item) => !this.knowledge.derived.has(keyOf(item)))) throw new Error('the proof does not check: a concluded rule is missing');
      })), (formula, template) => { this.rulesKnown = false; return this.search(formula, template).found; });
    }
    return this.rulesKnown;
  }
  search(formula, template) {
    const search = this.knowledge.asked.get(keyOf(list([formula, template])));
    if (search === undefined) throw new Error('the proof does not check: a search is missing');
    return search;
  }
  // The nodes a search found, after confirming that there are no others; used
  // gets those of the searches that this rests on as well.
  found(formula, template, used) {
    const key = keyOf(list([formula, template])), { found } = this.search(formula, template);
    if (this.active.has(key)) throw new Error('the proof does not check: a search rests on itself');
    if (!this.searches.has(key)) {
      const rests = [...found];
      if (this.confirmed) {
        this.active.add(key);
        const keys = new Set(found.map((node) => keyOf(node.term)));
        this.close((expand) => expand(makeRule(list([formula, template]), formula), [], (term) => {
          if (!keys.has(keyOf(term))) throw new Error('the proof does not check: a search has another answer');
        }), (...inner) => this.found(...inner, rests));
        this.active.delete(key);
      }
      this.searches.set(key, { formula, template, found, rests });
    }
    used.push(...this.searches.get(key).rests);
    return found;
  }

  // Expand what start() gives, and each table that this reads, one step.
  close(start, solve) {
    const seen = new Map(), waiting = [];
    const read = (goal) => {
      const rules = this.knowledge.rulesFor(goal);
      this.knowledge.mustKnow(goal.items[1], rules);
      if (!rules.length) return this.knowledge.factsFor(goal);
      const key = keyOf(goal), table = this.knowledge.complete.get(key);
      if (table === undefined) throw new Error('the proof does not check: a table is missing');
      if (!seen.has(key) && !this.tables.has(key)) { seen.set(key, table); waiting.push(table); }
      return table.answers;
    };
    const expand = (rule, env, each) => {
      const frames = [{ env, left: rule.goals.map((_, i) => i) }];
      while (frames.length) {
        const frame = frames.pop();
        if (!frame.left.length) { each(resolve(fill(rule.head, frame.env))); continue; }
        let next;
        try { next = nextPremise(rule, frame.left, frame.env, solve, this.knowledge.lists); } catch (error) {
          // The rule that says the same as this one goes on.
          if (error instanceof Unknown && rule.joined && this.knowledge.derived.has(keyOf(asData(rule.joined)))) continue;
          throw error;
        }
        const { index, goal, pairs } = next, left = frame.left.filter((other) => other !== index);
        for (const [a, b] of pairs ?? read(goal).map(({ term }) => [goal, term.ground ? term : rename(term)])) {
          unifiers(() => unify(a, b), () => frames.push({ env: Array.from(frame.env, (term) => term && resolve(term)), left }));
        }
      }
    };
    start(expand);
    while (waiting.length) {
      const { goal, keys, answers } = waiting.pop();
      if (goal.ground && answers.some(({ term }) => term.same === goal.same)) continue;           // it has the only answer there can be
      const each = (term) => { if (!keys.has(keyOf(term))) throw new Error('the proof does not check: a table has not all answers'); };
      for (const { term } of this.knowledge.factsFor(goal)) unifiers(() => unify(goal, term.ground ? term : rename(term)), () => each(term.ground ? term : resolve(goal)));
      for (const rule of this.knowledge.rulesFor(goal)) forGoal(rule, goal, (env) => expand(rule, env, each));
    }
    for (const [key, table] of seen) this.tables.set(key, table);
  }
}

// The number of steps in a proof, and how it used searches, or an error. The
// nodes are visited once each; order gives them, premises first.
export function check(nodes, knowledge) {
  const state = new Map(), order = [];
  const all = new Completeness(knowledge);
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
        const [s, , o] = (node.goal && viewed(node.goal, knowledge.lists).items.map(deref)) ?? fail('it is not known what a search asked', node);
        const pairs = relation(s, o, (formula, template) => {
          const found = all.found(formula, template, next);
          for (const item of found) if (!item.rule || !instance(item.term, list([formula, template]))) fail('a search has an answer to another question', node);
          return found;
        });
        let holds = false;
        for (const [a, b] of pairs ?? []) unifiers(() => unify(a, b), () => { holds ||= keyOf(resolve(node.goal)) === keyOf(node.term); });
        if (!holds || node.goal.items[1] !== p) fail('the searches give something else', node);
      } else {
        const seen = viewed(node.term, knowledge.lists), [s, , o] = seen.items.map(deref);
        if (!relation?.(s, o)?.some(([x, y]) => instance(seen, triple(x, p, y)))) fail('a built-in relation does not hold', node);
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
  return { steps: order.length, searches: all.searches.size, trusted: all.searches.size && !all.confirmed ? all.searches.size : 0, order, all };
}
