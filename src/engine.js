// The engine. It starts from a question and remembers the answers of every
// goal in a table, so a goal is searched once, whoever asks: rules need no
// direction, their order does not matter, and a rule that needs itself waits
// for more answers instead of looping.
import { BUILTINS, formulas, world } from './builtins.js';
import { check } from './check.js';
import { QUESTION, RESERVED, RULE, REVERSED, Unknown, asData, concludedBy, forGoal, isFormula, joined, makeRule, nextPremise, straight, triplesOf } from './rules.js';
import { FALSE, NS, TRUE, Var, compound, deref, fill, keyOf, list, match, rename, resolve, triple, unifiers, unify } from './terms.js';
import { describedLists, writer } from './n3.js';

// What a list of facts has for a pattern, by predicate and then by subject or object.
class Facts {
  all = [];
  indexes = [null, null, null];
  at(position) {
    if (this.indexes[position] === null) {
      const index = this.indexes[position] = new Map();
      for (const node of this.all) {
        const term = node.term.items[position].same;
        if (!index.has(term)) index.set(term, []);
        index.get(term).push(node);
      }
    }
    return this.indexes[position];
  }
  add(node) {
    this.all.push(node);
    this.indexes = [null, null, null];
    if (!node.term.ground) this.open = true;       // a rule: any position can match
  }
  for(goal) {
    let best = this.all;
    if (this.open) return best;
    for (const position of [0, 2]) {
      const term = goal.items[position];
      if (!term.ground || best.length < 8) continue;
      const found = this.at(position).get(term.same) ?? [];
      if (found.length < best.length) best = found;
    }
    return best;
  }
}

export class Knowledge {
  facts = new Map();
  everything = new Facts();
  known = new Set();
  given = new Set();             // those of them that a document gives
  rules = new Map();
  stated = new Set();            // the rules and questions a proof may cite
  open = [];                     // rules whose conclusion can have any property
  allRules = [];
  questions = [];
  forward = [];
  makers = [];                   // rules that conclude rules, as questions
  derived = new Map();
  settled = false;
  fuses = [];
  complete = new Map();
  asked = new Map();
  active = new Set();
  steps = 0;
  lists = new Map();             // the blank nodes that are described as a list
  unknown = new Set();           // the rules that gave nothing as too little is known

  constructor({ limit = 50_000_000 } = {}) { this.limit = limit; }

  // Add the triples of a document. asking: its rules are questions.
  add(triples, { source = '', asking = false } = {}) {
    for (const [node, view] of describedLists(triples)) {
      let term;
      this.lists.set(node, () => (term ??= formulas.asData(view(node))));
    }
    for (const item of triples) {
      const [s, p, o] = straight(item).items;
      this.settled = false;
      if (QUESTION.has(p) || (p === RULE && asking)) this.questions.push(this.state(makeRule(o, s, source)));
      else if (p === RULE && isFormula(s) && (isFormula(o) || o.kind === 'named')) this.addRule(s, o, { source, forward: item.items[1] === RULE });
      else if (item.ground) this.addFact(item, source);
      else if (!this.lists.has(s) || !BUILTINS.has(p)) this.addRule(TRUE, compound('formula', [item]), { source, stated: false });
    }
  }
  state(rule) { this.stated.add(rule); return rule; }
  // from: the node that gives this fact or rule, when no document does.
  addFact(term, source, from) {
    if (from === undefined) this.given.add(term);
    if (this.known.has(term)) return;
    this.known.add(term);
    const node = { term, source, from }, p = term.items[1];
    if (!this.facts.has(p)) this.facts.set(p, new Facts());
    this.facts.get(p).add(node);
    if (p !== RULE) this.everything.add(node);
  }
  addRule(body, head, { source = '', forward = false, stated = true, from } = {}) {
    if (stated) this.addFact(asData(triple(body, RULE, head)), source, from);
    if (body === FALSE) return;
    const rule = this.state(Object.assign(makeRule(head, body, source), { from }));
    if (from === undefined && (rule.joined = joined(body, head)) !== null) {
      // The rules that this one says the same as can be cited too.
      for (let item = rule.joined; item !== null; item = joined(item.items[0], item.items[2])) this.state(Object.assign(makeRule(item.items[2], item.items[0], source), { goesOn: forward }));
    }
    if (head === FALSE) { this.fuses.push(rule); return; }
    if (forward) this.forward.push(rule);
    if (rule.head.kind === 'slot') { this.makers.push(rule); return; }
    if (triplesOf(rule.head).some((item) => straight(item).items[1] === RULE)) this.makers.push(rule);
    for (const conclusion of triplesOf(rule.head)) {
      const p = conclusion.items[1];
      if (p === RULE || p === REVERSED) continue;
      if (BUILTINS.has(p)) throw new Error(`${source}: a rule concludes ${p.value}, which is built in`);
      const own = { ...rule, head: conclusion, whole: rule };
      this.allRules.push(this.state(own));
      if (p.kind === 'slot') this.open.push(own);
      else this.rules.set(p, [...this.rules.get(p) ?? [], own]);
    }
  }
  rulesFor(goal) {
    const p = goal.items[1];
    if (p.kind === 'var') return this.allRules;
    const own = this.rules.get(p) ?? [];
    return this.open.length ? [...own, ...this.open] : own;
  }
  mustKnow(p, rulesFor) {
    if (p.kind !== 'iri' || rulesFor.length || this.facts.has(p)) return;
    if (p.missing ??= RESERVED.test(p.value)) throw new Error(`the built-in relation ${p.value} is not supported yet`);
  }
  factsFor(goal) {
    const p = goal.items[1];
    if (p.kind !== 'var') return this.facts.get(p)?.for(goal) ?? [];
    // Rules are also facts, for who asks about formulas.
    const rules = goal.items[0].kind === 'formula' || goal.items[2].kind === 'formula' ? this.facts.get(RULE)?.all ?? [] : [];
    return [...this.everything.for(goal), ...rules];
  }

  // Find the rules that rules conclude, until there are no new ones. A search
  // to the end that was made before the last of them must still have the same
  // answers after it.
  settle() {
    this.settled = true;
    if (!this.makers.length) return;
    const searches = new Map();
    const forget = () => {
      for (const [key, search] of this.asked) if (!searches.has(key)) searches.set(key, search);
      this.asked.clear();
      this.complete.clear();
    };
    for (let count = -1; count !== this.derived.size;) {
      count = this.derived.size;
      forget();
      // Together, so that the order of the rules does not matter.
      const found = this.makers.map((maker) => [maker, this.ask(maker)]);
      for (const [maker, nodes] of found) for (const node of nodes) this.derive(maker, node);
    }
    forget();
    const answers = (found) => found.map((node) => keyOf(node.term)).sort().join('\n');
    for (const { formula, template, found } of searches.values()) {
      if (answers(this.solve(formula, template)) !== answers(found)) throw new Error('a rule is concluded from what was not known, and then changes that');
    }
  }
  derive(maker, node) {
    for (const item of concludedBy(maker, node.term)) this.conclude(item, maker.source, node);
  }
  conclude(item, source, from) {
    const key = keyOf(item);
    if (this.derived.has(key)) return;
    this.derived.set(key, item);
    if (item === FALSE) { this.addRule(TRUE, FALSE, { source, stated: false, from }); return; }
    const [s, p, o] = item.items;
    if (p === RULE && isFormula(s) && (isFormula(o) || o.kind === 'var')) this.addRule(s, o, { source, forward: true, from });
    else if (p === RULE) throw new Error(`a rule is concluded whose parts are not known: ${writer([['log', NS.log]]).write(item)}`);
    else if (item.ground) this.addFact(item, source, from);
    else this.addRule(TRUE, compound('formula', [item]), { source, stated: false, from });
  }

  // The nodes of all answers to a question, a rule by itself. A rule for which
  // too little is known stops this, or with partial, gives nothing and is kept
  // in unknown: that is right for what holds, not for what does not hold.
  ask(question, { partial = false } = {}) {
    if (!this.settled) this.settle();
    return new Search(this, partial).run(question);
  }
  // Go on with the rule that says the same, when this one concludes a rule and
  // knows too little.
  goOn(rule) {
    if (!rule.joined) return false;
    const item = asData(rule.joined), key = keyOf(item);
    if (!this.derived.has(key)) {
      this.derived.set(key, item);
      this.addRule(rule.joined.items[0], rule.joined.items[2], { source: rule.source, forward: true, stated: false });
    }
    return true;
  }

  // The ways a formula holds, searched to the end: what negation and
  // collecting build on. A search that needs its own outcome has none.
  solve(formula, template) {
    const pair = list([formula, template]), key = keyOf(pair);
    if (this.asked.has(key)) return this.asked.get(key).found;
    if (this.active.has(key)) throw new Error(`whether ${writer([]).write(formula)} holds depends on whether it does not hold`);
    this.active.add(key);
    try {
      const found = this.ask(this.state(makeRule(pair, formula)));
      this.asked.set(key, { formula, template, found });
      return found;
    } finally { this.active.delete(key); }
  }
}

// One search to the end. A table has the answers to a goal, and the frames
// that read them. A frame is a rule with the values known so far and the
// premises left. Tables of a finished search are complete, and kept; a
// search inside another one never reads that one's unfinished tables.
class Search {
  tables = new Map();
  agenda = [];
  constructor(knowledge, partial) { this.knowledge = knowledge; this.partial = partial; }

  run(question) {
    const table = this.newTable(null);
    this.agenda.push({ frame: { rule: question, table, env: new Array(question.size), left: question.goals.map((_, i) => i), because: null } });
    while (this.agenda.length) {
      const task = this.agenda.pop();
      if (task.frame.table.closed) continue;
      if (++this.knowledge.steps > this.knowledge.limit) throw new Error(`stopped after ${this.knowledge.limit} steps; --limit sets another number`);
      if (task.answers === undefined) { this.step(task.frame); continue; }
      const node = task.answers[task.next++];
      if (task.next < task.answers.length) this.agenda.push(task); else task.waiting = true;
      const { frame, goal, index } = task;
      this.advance(frame, index, goal, node.term.ground ? node.term : rename(node.term), node);
    }
    if (!this.lacking) for (const [key, found] of this.tables) this.knowledge.complete.set(key, found);
    return table.answers;
  }

  newTable(goal) { return { goal, answers: [], keys: new Set(), readers: [], closed: false }; }

  tableFor(goal, rulesFor) {
    const key = keyOf(goal);
    let table = this.knowledge.complete.get(key) ?? this.tables.get(key);
    if (table !== undefined) return table;
    table = this.newTable(goal);
    this.tables.set(key, table);
    for (const node of this.knowledge.factsFor(goal)) {
      const term = node.term.ground ? node.term : rename(node.term);
      unifiers(() => unify(goal, term), () => this.answer(table, node.term.ground ? term : resolve(term), node));
    }
    if (table.closed) return table;
    for (const rule of rulesFor.toReversed()) {
      forGoal(rule, goal, (env) => this.agenda.push({ frame: { rule, table, env, left: rule.goals.map((_, i) => i), because: null } }));
    }
    return table;
  }

  // Go on with the first premise that can be tried.
  step(frame) {
    const { rule, left, env } = frame;
    if (left.length === 0) {
      const term = resolve(fill(rule.head, env));
      this.answer(frame.table, term, { term, rule, env, because: frame.because });
      return;
    }
    let next;
    try { next = nextPremise(rule, left, env, (formula, template) => this.knowledge.solve(formula, template), this.knowledge.lists); } catch (error) {
      if (!(error instanceof Unknown) || error.inside) throw error;
      if (frame.table.goal === null && this.knowledge.goOn(rule)) return;
      if (!this.partial) { error.inside = true; throw error; }
      this.lacking = true;
      this.knowledge.unknown.add(error.message);
      return;
    }
    const { index, goal, pairs } = next;
    if (pairs) {
      for (const [a, b] of pairs.toReversed()) this.advance(frame, index, a, b, { builtin: true, goal });
      return;
    }
    const rulesFor = this.knowledge.rulesFor(goal);
    this.knowledge.mustKnow(goal.items[1], rulesFor);
    const table = rulesFor.length ? this.tableFor(goal, rulesFor) : null;
    const task = { frame, index, goal, answers: table?.answers ?? this.knowledge.factsFor(goal), next: 0, waiting: false };
    table?.readers.push(task);
    if (task.answers.length) this.agenda.push(task); else task.waiting = true;
  }

  // The frame after an answer to one of its premises: goal is that answer.
  advance(frame, index, goal, answer, node) {
    unifiers(() => unify(goal, answer), () => {
      const env = frame.env.map((term) => (term === undefined ? undefined : resolve(term)));
      const found = node.builtin ? { ...node, term: resolve(node.goal) } : node;
      this.agenda.push({ frame: { rule: frame.rule, table: frame.table, env, left: frame.left.filter((other) => other !== index),
        because: { node: found, index, before: frame.because } } });
    });
  }

  answer(table, term, node) {
    const key = keyOf(term);
    if (table.keys.has(key)) return;
    table.keys.add(key);
    table.answers.push(node);
    for (const task of table.readers) if (task.waiting) { task.waiting = false; this.agenda.push(task); }
    // A goal without variables has one answer.
    if (table.goal?.ground) table.closed = true;
  }
}

// All that follows from a formula by itself, together with what it has.
const conclusions = new Map();
world.conclude = (formula) => {
  const key = keyOf(formula);
  if (conclusions.has(key)) return conclusions.get(key);
  const knowledge = new Knowledge(), [s, p, o] = [new Var(), new Var(), new Var()], all = compound('formula', [triple(s, p, o)]);
  knowledge.add(triplesOf(formula), { source: 'a formula' });
  const nodes = knowledge.ask(makeRule(all, all));
  if (knowledge.fuses.some((fuse) => knowledge.ask(fuse).length)) throw new Error('log:conclusion of a formula that contradicts itself');
  knowledge.questions.forEach((question) => knowledge.state(question));
  check(nodes.map((node) => node.because.node), knowledge);
  const items = new Map([...triplesOf(formula), ...knowledge.derived.values(), ...nodes.flatMap((node) => node.term.items)].filter((item) => item !== FALSE).map((item) => [keyOf(item), item]));
  conclusions.set(key, compound('formula', [...items.values()]));
  return conclusions.get(key);
};
