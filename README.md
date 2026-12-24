# eyeknow

A small [Notation3](https://w3c.github.io/N3/spec/) reasoner. You give it facts and rules and ask
a question; it answers, and checks the proof of every answer before it shows it.
[The paper](PAPER.md) tells why it exists and how it works.

```n3
@prefix : <http://example.org/>.

:a :edge :b. :b :edge :c. :c :edge :a.

{ ?x :edge ?y } => { ?x :path ?y }.
{ ?x :path ?y. ?y :path ?z } => { ?x :path ?z }.
```

```sh
node eyeknow.js data.n3 --query question.n3       # the answers
node eyeknow.js data.n3 --query question.n3 --proof
npm test
```

A question is a rule, `{ :a :path ?x } => { :a :path ?x }.` Without one, eyeknow writes what the
`=>` rules conclude. It needs Node 20 or later and nothing else.

## Four ideas

1. **One language.** Data, rules, questions and proofs are Notation3. Turtle data is already a program.
2. **One kind of rule.** `=>` and `<=` write the same rule in two directions. The order of rules
   and facts never changes which answers there are.
3. **One engine.** It starts from the question and remembers the answers of every goal, so nothing
   is searched twice, and rules that need themselves, like the one above, just finish.
4. **One proof.** Every answer has its steps, and a separate checker goes over them first.

## How it is built

| File | What it does |
| --- | --- |
| `src/n3.js` | reads and writes Notation3 |
| `src/terms.js` | terms, unification, exact numbers |
| `src/engine.js` | rules, tables of answers, negation, collecting |
| `src/builtins.js` | the `math:`, `list:`, `string:` and `log:` relations |
| `src/check.js` | the proof checker, which does not use the engine |

- **Negation and collecting** (`log:notIncludes`, `log:collectAllIn`, `log:forAllIn`) look at
  everything that follows, in a search that is finished first. A rule that would depend on its own
  negation is refused.
- **A blank node in a conclusion** is a new node, the same one for the same values of the
  variables in that conclusion. Rules that keep inventing nodes never end; `--limit` stops them.
- **Numbers**: integers and decimals are exact, of any size.

## Limits

- Not supported yet: rules that conclude rules, quoted `log:implies` in a premise, variables
  declared with `@forAll` and `@forSome`, and the built-ins that are not in `src/builtins.js`. Using
  one is an error, not a missing answer. `log:callWithCut` depends on the order of rules, so it does not fit here.
- Two quoted formulas are the same when their triples are in the same order.
- The checker repeats each step, but not a search: that something is *not* known, or that a
  collected list is complete, rests on the engine. `--stats` counts these as `searches`. It checks
  proofs as they are made; reading a saved proof back to check it is not supported yet.

## Examples

`examples/` has ten cases from [EYE](https://github.com/eyereasoner/eye) and `meal.n3`, the example
of the paper, with EYE's answers in `NAME.answer.n3`. The tests compare with them, also after shuffling the facts and rules.
`tools/compare.sh` makes those answers again and times the reasoners.
