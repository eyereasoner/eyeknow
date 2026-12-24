// The engine. It starts from a question and remembers the answers of every
// goal in a table, so a goal is searched once, whoever asks: rules need no
// direction, their order does not matter, and a rule that needs itself waits
// for more answers instead of looping.
import { BUILTINS, SCOPED } from './builtins.js';
import { FALSE, NS, TRUE, Var, compound, deref, fill, iri, keyOf, list, mark, match, rename, resolve, slot, undo, unify } from './terms.js';
import { writer } from './n3.js';

const RULE = iri(`${NS.log}implies`), REVERSED = iri(`${NS.log}isImpliedBy`);
const QUESTION = new Set([iri(`${NS.log}impliesAnswer`), iri(`${NS.log}query`)]);

export const triplesOf = (term) => (term.kind === 'formula' ? term.items : term.kind === 'triple' ? [term] : []);
// Where Notation3 and eye have their built-in relations. One that eyeknow does
// not have must not look like a relation that does not hold.
const RESERVED = /^http:\/\/(www\.w3\.org\/(2000\/10\/swap\/(log|math|list|string|time|crypto|graph|os)#|2007\/rif-builtin-(function|predicate)#)|eulersharp\.sourceforge\.net\/2003\/03swap\/(log|prolog)-?(rules|flags)?#)/;
const isFormula = (term) => term.kind === 'formula' || term === TRUE || term === FALSE;

// Replace what change() maps, in a whole term.
function rewrite(term, change) {
  const found = change(term);
  if (found !== undefined) return found;
  return term.items === undefined || term.ground ? term : compound(term.kind, term.items.map((item) => rewrite(item, change)), term.name);
}
function slotsIn(term, found = new Set()) {
  if (term.kind === 'slot') found.add(term.index);
  else if (term.items !== undefined && !term.ground) for (const item of term.items) slotsIn(item, found);
  return found;
}

// A rule: its conclusion and premises, with a slot for each variable. A
// blank node of the conclusion is a new node, made from the values of the
// conclusion's variables: the same ones give the same node.
let rules = 0;
function makeRule(head, body, source = '') {
  const id = ++rules, slots = new Map();
  const place = (term) => {
    if (term.kind !== 'named' && term.kind !== 'var') return undefined;
    const name = term.kind === 'var' ? term : term.name;
    if (!slots.has(name)) slots.set(name, slot(slots.size, term.kind === 'var' ? '' : name));
    return slots.get(name);
  };
  const made = new Set(), values = new Set();
  const look = (term, inner) => {
    if (term.kind === 'named') (term.blank && !inner ? made : values).add(term);
    else if (term.items && !term.ground) for (const item of term.items) look(item, inner || term.kind === 'formula');
  };
  for (const item of triplesOf(head)) look(item, false);
  const names = new Set([...made].map((term) => term.name));
  const premises = triplesOf(body).map((item) => rewrite(item, place));
  const frontier = [...new Map([...values].map((term) => [term.name, term])).values()].map((term) => rewrite(term, place));
  const conclusion = rewrite(head, (term) => (term.kind === 'named' && names.has(term.name) ? compound('skolem', frontier, `${id}${term.name}`) : place(term)));
  const goals = premises.map((term) => ({ term, builtin: BUILTINS.get(term.items[1]), waits: [] }));
  goals.forEach((goal, i) => {
    if (!SCOPED.has(goal.term.items[1])) return;
    // The variables inside the formulas that other premises have too.
    const [s, , o] = goal.term.items;
    const inside = slotsIn(goal.term.items[1].value.endsWith('AllIn') ? list((s.items ?? []).slice(0, 2)) : o);
    goal.waits = [...inside].filter((index) => premises.some((other, j) => j !== i && slotsIn(other).has(index)));
  });
  goals.forEach((goal) => { goal.slots = slotsIn(goal.term); });
  return { id, head: conclusion, goals, size: slots.size, source };
}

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
  for(goal) {
    let best = this.all;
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
  fuses = [];
  complete = new Map();
  asked = new Map();
  active = new Set();
  steps = 0;

  constructor({ limit = 50_000_000 } = {}) { this.limit = limit; }

  // Add the triples of a document. asking: its rules are questions.
  add(triples, { source = '', asking = false } = {}) {
    for (const item of triples) {
      let [s, p, o] = item.items;
      if (p === REVERSED) [s, p, o] = [o, RULE, s];
      if (QUESTION.has(p) || (p === RULE && asking)) this.questions.push(this.state(makeRule(o, s, source)));
      else if (p === RULE && isFormula(s) && isFormula(o)) this.addRule(s, o, source, item.items[1] === RULE);
      else if (item.ground) this.addFact(item, source);
      else this.addRule(TRUE, compound('formula', [item]), source, false);
    }
  }
  state(rule) { this.stated.add(rule); return rule; }
  addFact(term, source) {
    if (this.known.has(term)) return;
    this.known.add(term);
    const node = { term, source }, p = term.items[1];
    if (!this.facts.has(p)) this.facts.set(p, new Facts());
    this.facts.get(p).all.push(node);
    this.everything.all.push(node);
  }
  addRule(body, head, source, forward) {
    if (body === FALSE) return;
    const rule = this.state(makeRule(head, body, source));
    if (head === FALSE) { this.fuses.push(rule); return; }
    if (forward) this.forward.push(rule);
    for (const conclusion of triplesOf(rule.head)) {
      const p = conclusion.items[1];
      if (p === RULE || p === REVERSED) throw new Error(`${source}: a rule that concludes a rule is not supported yet`);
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

  // The nodes of all answers to a question, a rule by itself.
  ask(question) { return new Search(this).run(question); }

  // The ways a formula holds, searched to the end: what negation and
  // collecting build on. A search that needs its own outcome has none.
  solve(formula, template) {
    const pair = list([formula, template]), key = keyOf(pair);
    if (this.asked.has(key)) return this.asked.get(key);
    if (this.active.has(key)) throw new Error(`whether ${writer([]).write(formula)} holds depends on whether it does not hold`);
    this.active.add(key);
    try {
      const found = this.ask(this.state(makeRule(pair, formula)));
      this.asked.set(key, found);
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
      const from = mark();
      if (unify(goal, node.term)) this.answer(table, node.term, node);
      undo(from);
    }
    if (table.closed) return table;
    for (const rule of rulesFor.toReversed()) {
      const env = new Array(rule.size), from = mark();
      const fits = rule.head.items.every((item, i) => match(item, env, goal.items[i]));
      if (fits) for (let i = 0; i < env.length; i++) if (env[i] !== undefined) env[i] = resolve(env[i]);
      undo(from);
      if (fits) this.agenda.push({ frame: { rule, table, env, left: rule.goals.map((_, i) => i), because: null } });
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
      if (waits.some((at) => !env[at]?.ground && left.some((other) => other !== index && rule.goals[other].slots.has(at)))) continue;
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
      const found = builtin(deref(goal.items[0]), deref(goal.items[2]), (formula, template) => this.knowledge.solve(formula, template));
      if (found === null) continue;
      for (const [s, o, supports] of found.toReversed()) this.advance(frame, index, goal, compound('triple', [s, goal.items[1], o]), { builtin: true, supports });
      return;
    }
    const names = writer([['math', NS.math], ['log', NS.log], ['list', NS.list], ['string', NS.string]]);
    throw new Error(`too little is known for ${names.write(rule.goals[left[0]].term)}${rule.source ? ` in a rule of ${rule.source}` : ''}`);
  }

  // The frame after an answer to one of its premises.
  advance(frame, index, goal, answer, node) {
    const from = mark();
    if (unify(goal, answer)) {
      const env = frame.env.map((term) => (term === undefined ? undefined : resolve(term)));
      const found = node.builtin ? { ...node, term: resolve(goal) } : node;
      this.agenda.push({ frame: { rule: frame.rule, table: frame.table, env, left: frame.left.filter((other) => other !== index),
        because: { node: found, index, before: frame.because } } });
    }
    undo(from);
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
