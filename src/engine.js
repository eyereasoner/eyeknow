// The engine. It starts from a question and remembers the answers of every
// goal in a table, so a goal is searched once, whoever asks: rules need no
// direction, their order does not matter, and a rule that needs itself waits
// for more answers instead of looping.
import { BUILTINS, SEARCHES } from './builtins.js';
import { QUESTION, RESERVED, RULE, REVERSED, asData, isFormula, makeRule, straight, triplesOf } from './rules.js';
import { FALSE, NS, TRUE, compound, deref, fill, keyOf, list, match, rename, resolve, triple, unifiers, unify } from './terms.js';
import { writer } from './n3.js';

// What a list of facts has for a pattern, by predicate and then by subject or object.
class Facts {
  all = [];
  indexes = [null, null, null];
  at(position) {
    if (this.indexes[position] === null) {
      const index = this.indexes[position] = new Map();
      for (const node of this.all) {
        const term = node.term.items[position];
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
      const found = this.at(position).get(term) ?? [];
      if (found.length < best.length) best = found;
    }
    return best;
  }
}

export class Knowledge {
  facts = new Map();
  everything = new Facts();
  known = new Set();
  rules = new Map();
  stated = new Set();            // the rules and questions a proof may cite
  open = [];                     // rules whose conclusion can have any property
  allRules = [];
  questions = [];
  forward = [];
  makers = [];                   // rules that conclude rules, as questions
  derived = new Set();
  settled = false;
  fuses = [];
  complete = new Map();
  asked = new Map();
  active = new Set();
  steps = 0;

  constructor({ limit = 50_000_000 } = {}) { this.limit = limit; }

  // Add the triples of a document. asking: its rules are questions.
  add(triples, { source = '', asking = false } = {}) {
    for (const item of triples) {
      const [s, p, o] = straight(item).items;
      this.settled = false;
      if (QUESTION.has(p) || (p === RULE && asking)) this.questions.push(this.state(makeRule(o, s, source)));
      else if (p === RULE && isFormula(s) && (isFormula(o) || o.kind === 'named')) this.addRule(s, o, { source, forward: item.items[1] === RULE });
      else if (item.ground) this.addFact(item, source);
      else this.addRule(TRUE, compound('formula', [item]), { source, stated: false });
    }
  }
  state(rule) { this.stated.add(rule); return rule; }
  // from: the node that gives this fact or rule, when no document does.
  addFact(term, source, from) {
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
    return (p.kind === 'var' ? this.everything : this.facts.get(p))?.for(goal) ?? [];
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
      for (const maker of [...this.makers]) for (const node of this.ask(maker)) this.derive(maker, node);
    }
    forget();
    const answers = (found) => found.map((node) => keyOf(node.term)).sort().join('\n');
    for (const { formula, template, found } of searches.values()) {
      if (answers(this.solve(formula, template)) !== answers(found)) throw new Error('a rule is concluded from what was not known, and then changes that');
    }
  }
  derive(maker, node) {
    if (node.term === FALSE && !this.derived.has(FALSE)) {
      this.derived.add(FALSE);
      this.addRule(TRUE, FALSE, { source: maker.source, stated: false, from: node });
    }
    if (!isFormula(node.term)) throw new Error(`a rule${maker.source ? ` of ${maker.source}` : ''} concludes ${node.term.kind === 'var' ? 'something whose parts are not known' : 'a term that is not a formula'}`);
    for (const item of triplesOf(node.term).map(straight)) {
      const [s, p, o] = item.items, key = keyOf(item);
      if ((p !== RULE && maker.head.kind !== 'slot') || this.derived.has(key)) continue;
      this.derived.add(key);
      if (p === RULE && isFormula(s) && (isFormula(o) || o.kind === 'var')) this.addRule(s, o, { source: maker.source, forward: true, from: node });
      else if (p === RULE) throw new Error(`a rule is concluded whose parts are not known: ${writer([[ 'log', NS.log ]]).write(item)}`);
      else if (item.ground) this.addFact(item, maker.source, node);
      else this.addRule(TRUE, compound('formula', [item]), { source: maker.source, stated: false, from: node });
    }
  }

  // The nodes of all answers to a question, a rule by itself.
  ask(question) {
    if (!this.settled) this.settle();
    return new Search(this).run(question);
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
  constructor(knowledge) { this.knowledge = knowledge; }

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
    for (const [key, found] of this.tables) this.knowledge.complete.set(key, found);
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
      const env = new Array(rule.size);
      unifiers(() => rule.head.items.every((item, i) => match(item, env, goal.items[i])), () => {
        this.agenda.push({ frame: { rule, table, env: Array.from(env, (term) => term && resolve(term)), left: rule.goals.map((_, i) => i), because: null } });
      });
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
    for (const index of left) {
      const { term, builtin, waits } = rule.goals[index];
      if (waits.some(([other, at]) => !env[at]?.ground && left.includes(other))) continue;
      const goal = fill(term, env);
      if (builtin === undefined) {
        const rulesFor = this.knowledge.rulesFor(goal);
        this.knowledge.mustKnow(goal.items[1], rulesFor);
        const table = rulesFor.length ? this.tableFor(goal, rulesFor) : null;
        const task = { frame, index, goal, answers: table?.answers ?? this.knowledge.factsFor(goal), next: 0, waiting: false };
        table?.readers.push(task);
        if (task.answers.length) this.agenda.push(task); else task.waiting = true;
        return;
      }
      const searches = SEARCHES.has(goal.items[1]) ? [] : null;
      const found = builtin(deref(goal.items[0]), deref(goal.items[2]), (formula, template) => {
        const answers = this.knowledge.solve(formula, template);
        searches.push({ key: keyOf(list([formula, template])), formula, template, found: answers });
        return answers;
      });
      if (found === null) continue;
      for (const [s, o] of found.toReversed()) {
        if (searches) this.advance(frame, index, s, o, { builtin: true, goal, searches });
        else this.advance(frame, index, goal, triple(s, goal.items[1], o), { builtin: true });
      }
      return;
    }
    const names = writer([['math', NS.math], ['log', NS.log], ['list', NS.list], ['string', NS.string]]);
    throw new Error(`too little is known for ${names.write(rule.goals[left[0]].term)}${rule.source ? ` in a rule of ${rule.source}` : ''}`);
  }

  // The frame after an answer to one of its premises: goal is that answer.
  advance(frame, index, goal, answer, node) {
    unifiers(() => unify(goal, answer), () => {
      const env = frame.env.map((term) => (term === undefined ? undefined : resolve(term)));
      const found = node.builtin ? { ...node, term: resolve(node.goal ?? goal) } : node;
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
