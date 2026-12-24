# eyeknow

A small [Notation3](https://w3c.github.io/N3/spec/) reasoner. You give it facts and rules and ask
a question; it answers, and checks the proof of every answer before it shows it.
[The paper](PAPER.md) tells why it exists and how it works. Try it in the
[playground](https://eyereasoner.github.io/eyeknow/playground), in your browser.

```n3
@prefix : <http://example.org/>.

:a :edge :b. :b :edge :c. :c :edge :a.

{ ?x :edge ?y } => { ?x :path ?y }.
{ ?x :path ?y. ?y :path ?z } => { ?x :path ?z }.
```

```sh
npm install -g eyeknow
eyeknow data.n3 --query question.n3               # the answers
eyeknow data.n3 --query question.n3 --proof > proof.n3
eyeknow data.n3 --query question.n3 --check proof.n3
```

In a copy of the repository, `node eyeknow.js` does the same and `npm test` runs the tests.

In a program, `know` gives the answers and `verify` checks a saved proof:

```js
import { know, verify } from 'eyeknow';

const documents = [{ text: data }, { text: question, asking: true }];
const { answers } = know(documents);
const { text: proof } = know(documents, { proof: true });
verify(proof, documents);                 // throws when the proof is wrong
```

A question is a rule, `{ :a :path ?x } => { :a :path ?x }.` Without one, eyeknow writes what the
`=>` rules conclude. It needs Node 20 or later and nothing else.

`--check` goes over a saved proof with the same data and question, and without searching. It writes
the answers that the proof proves, or says what is wrong with it.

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
| `src/rules.js` | how rules become premises and conclusions |
| `src/engine.js` | tables of answers, negation, collecting, concluded rules |
| `src/builtins.js` | the `math:`, `list:`, `string:` and `log:` relations |
| `src/check.js` | the proof checker, which never searches |
| `src/proof.js` | writes proofs and reads them back |

- **Negation and collecting** (`log:notIncludes`, `log:collectAllIn`, `log:forAllIn`) look at
  everything that follows, in a search that is finished first. A rule that would depend on its own
  negation is refused.
- **The proof shows that a search missed nothing.** It has the tables of the search, and the checker
  confirms that no fact and no rule adds an answer to them.
- **A blank node in a conclusion** is a new node, the same one for the same values of the
  variables in that conclusion. Rules that keep inventing nodes never end; `--limit` stops them.
- **Rules that conclude rules** are applied first, until they give no new rules. Rules are also
  data: a premise `{ ?p => ?c }` asks for them.
- **Quoted formulas** are equal when they have the same triples, in any order.
- **Repeating changes nothing**: a fact or rule that is written twice counts once.
- **Numbers**: integers and decimals are exact, of any size.

## Limits

- Not supported yet: variables declared with `@forAll` and `@forSome`, annotations `{| |}`, reading
  documents with `log:semantics`, and the other built-ins that are not in `src/builtins.js`. Using
  one is an error, not a missing answer.
- `log:callWithCut` depends on the order of rules, and `log:becomes` changes facts while reasoning,
  so they do not fit here.
- A rule that is concluded because something is *not* known, and then changes that, is refused.
- When a rule is concluded from something that is *not* known, the searches cannot be confirmed to be
  complete. `--check` and `--stats` then say how many are `trusted`.
- `--check` shows that the answers in a proof hold, not that there are no others.
- Relative IRIs in a document depend on where the file is, so check a proof with the files in the
  same place, or use full IRIs.

## Examples

`examples/` has ten cases from [EYE](https://github.com/eyereasoner/eye) and `meal.n3`, the example
of the paper, with EYE's answers in `NAME.answer.n3`. The tests compare with them, also after shuffling the facts and rules.
`tools/compare.sh` makes those answers again and times the reasoners.

## The playground

`playground.html` runs `src/` in the browser, and sends nothing to a server. To try it from a copy of
the repository, serve that folder, for example with `python3 -m http.server`, and open
`playground.html` there.

## Releasing

`./release patch "What changed"` tests, sets the version, commits, tags and pushes. The tag starts
`.github/workflows/release.yml`, which tries the package, publishes it to npm and creates the GitHub
release. npm must know that workflow as the trusted publisher of `eyeknow`.
