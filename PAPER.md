# To know, and to show why

```text
Title:      To Know, and to Show Why: A White Paper on eyeknow
Version:    eyeknow 0.1.4
Author:     Jos De Roo (KNoWS, IDLab, Ghent University – imec)
```

**Abstract**

eyeknow is a small reasoner for the Web of data. It takes facts and rules in
Notation3, answers questions about them, and checks the proof of each answer
before showing it. It follows three earlier reasoners, EYE, EyeProlog and
eyemind, and asks what remains when only the ideas that proved essential are
kept. The answer so far is one language, one kind of rule, one engine and one
kind of proof, in about 2,000 lines of JavaScript. This paper explains
those four choices, follows one example from the facts to the checked answer,
reports how eyeknow compares with its predecessors, and says what it cannot
do.

## 1. A dish and a guest

You are cooking for friends. Kim is allergic to nuts. You plan a lasagne, and
the recipe lists pasta and pesto. No nuts there. But the pesto is made with
cashews, and that is written on another label.

Finding the problem takes no special insight. It takes patience: follow each
ingredient to its own ingredients, remember what Kim cannot eat, and put the
two together. Explaining it is just as easy. *The lasagne is made with pesto,
the pesto with cashews, and cashews are nuts.* Nobody needs to trust you. Your
friends can read the labels themselves.

Much of what we ask computers has this shape. May this person see this file?
Which machines depend on the part that failed? Does this shipment meet the
rules of the country it goes to? The facts are spread over many places, the
rules are known, and the answer follows by small steps. What matters is that
no step is forgotten, and that someone else can go over them.

That is what a reasoner does. It keeps the facts and the rules apart from the
program that applies them, so both can be read, shared and changed. And it
can show, for each answer, the steps that lead to it.

## 2. What came before

eyeknow stands on three reasoners by the same author.

**EYE** [1, 2] reasons in Notation3, a language that extends the Web's data
format with rules. It showed how much is gained when data and rules share one
language, and when each answer has a proof that can itself be published as
data. It runs on Prolog, and it treats rules in two ways: some are applied
forward, from the facts to whatever follows, and others backward, from a
question to what would answer it. The writer of the rules chooses which.

**EyeProlog** [3] went the other way and started from Prolog itself. It showed
how far two very old ideas carry: *terms*, which can describe anything by
nesting names, and *unification*, which finds what makes two terms equal.
Nearly all of a reasoner can be built on them.

**eyemind** [4] brought many languages together, from Notation3 and SPARQL to
rules in everyday sentences. It showed that every proof can be checked before
it leaves the program, that remembering answers prevents endless loops, and
that reasoning about what is *not* known can be made safe.

Each of them taught something, and each carries weight that a newcomer has to
learn. eyeknow keeps the lessons and tries to leave the weight behind.

## 3. One language

Everything given to eyeknow, and everything it writes, is Notation3 [5, 6]. A
fact is a short sentence of three parts:

```n3
:pesto :madeWith :cashews.
```

Each name stands for a Web address, so that two people who have never met can
speak about the same thing without confusion. Such sentences are RDF, the
standard data model of the Web [7], and a file of RDF data in the common Turtle
format is already a program for eyeknow. It has no rules yet, but it can be
asked questions.

A rule joins sentences with *if* and *then*. Braces hold the sentences, and
names that begin with a question mark can stand for anything:

```n3
{ ?x :contains ?y. ?y :contains ?z } => { ?x :contains ?z }.
```

If one thing contains a second, and the second a third, then the first
contains the third. A question is written as a rule as well: *if you find
this, then tell me that.* So there is one notation to learn, for data, rules,
questions and proofs.

## 4. One kind of rule

Notation3 has two arrows. One can write `{ A } => { B }`, or `{ B } <= { A }`.
As logic they say the same: B holds if A does. In EYE they also tell the
program how to work, and a rule written with the wrong arrow can be slow, or
never come to an end.

In eyeknow the arrows only mean what they say. Which one is used, and in what
order the rules and the facts are written, makes no difference to which
answers follow. This is a promise that can be tested, and the tests of
eyeknow do so: they shuffle the facts and rules of the examples and expect the
same answers.

The gain is that a rule can be read by itself. To know whether it is right,
you ask whether it is true, not what the program will do with it. Kowalski
described this separation in 1979 as *algorithm = logic + control* [8]. Here
the author of the rules writes the logic, and the control is left to the
engine.

Rules can also be the subject of rules. *Whatever is transitive follows this
rule* is itself a rule, one that concludes another:

```n3
{ ?p a :Transitive } => { { ?x ?p ?y. ?y ?p ?z } => { ?x ?p ?z } }.
```

eyeknow finds such concluded rules first, and then uses them like any other. A
premise can ask for rules as well. This is how general knowledge about classes
and relations can be written in the language itself, instead of being built
into the program.

## 5. One engine

The engine starts from the question. Asked what suits Kim, it looks for rules
that could tell, and turns their conditions into new questions. Those lead to
others, until facts answer them. What has nothing to do with the question is
not looked at.

Working backward like this has a classic trap. To know what the lasagne
contains, the rule above asks what the lasagne contains. A simple program would
ask forever.

The remedy is a notebook. Every question gets a page, and every answer found
is written on it once. When the same question comes up again, even in the
middle of answering it, nobody starts over: the engine reads the page so far,
and is told when a new line is added. When no page receives new lines any more,
all answers have been found. Logic programmers call this *tabling*. Tamaki and
Sato described it in 1986 [9], and the XSB system made it practical [10].

Tabling does two jobs at once. Rules that refer to themselves simply finish
when there is only a limited number of things they can speak about. And work
is shared: a question that many rules ask is answered once.

A second idea keeps this fast. Two terms that are equal and contain no
variables are stored only once, so comparing them takes one step, whether they
are a single name or a list with a hundred items.

## 6. What is not known

Which dishes suit Sam? Those in which nothing is known that Sam cannot eat. Such a
conclusion differs from the others, because it rests on something that is
absent. It can only be drawn after everything has been looked at, and it can
change when a new fact arrives.

Therefore eyeknow first finishes the search for what is to be absent, and only
then draws the conclusion. The same holds for collecting: a list of *all*
ingredients is only right when none can follow.

Some rules make this impossible. *A dish suits you if it does not suit you* has
no sensible answer. When a search comes to depend on its own absence like
this, eyeknow stops and says so. How far such rules can still be given a
clear meaning in RDF is a subject of current research [11]; eyeknow takes the
cautious side.

Rules can also speak of things that have no name. *Everyone who is employed
has an employer* introduces someone, without saying who. eyeknow makes a new
nameless thing for them, and always the same one for the same values, so that
applying the rule twice does not produce two employers. A rule that keeps
producing new things from new things would go on forever. No program can
recognize all such cases in advance, so eyeknow counts its steps and stops at a
limit with a message.

## 7. The example, from facts to proof

Here is the dinner of the first section, as eyeknow reads it. It is
[`examples/meal.n3`](examples/meal.n3) without its header and comments.

```n3
:lasagne a :Dish; :madeWith :pasta, :pesto.
:risotto a :Dish; :madeWith :rice, :mushrooms.
:pesto :madeWith :basil, :cashews.
:pasta :madeWith :wheat.
:cashews a :Nut.

:Kim :allergicTo :Nut.
:Sam :allergicTo :Mushroom.
:mushrooms a :Mushroom.

{ ?x :madeWith ?y } => { ?x :contains ?y }.
{ ?x :contains ?y. ?y :contains ?z } => { ?x :contains ?z }.

{ ?guest :allergicTo ?kind. ?dish :contains ?x. ?x a ?kind } => { ?dish :unsafeFor ?guest }.

{ ?guest :allergicTo ?kind. ?dish a :Dish. ?all log:notIncludes { ?dish :unsafeFor ?guest } } => { ?dish :suits ?guest }.
```

The last rule holds the reasoning about absence: a dish suits a guest when it
is not known to be unsafe. Asked which dish suits whom, eyeknow answers:

```n3
:risotto :suits :Kim.
:lasagne :suits :Sam.
```

Suppose Kim asks what is wrong with the lasagne. Among the numbered steps of
the proof that `:lasagne :unsafeFor :Kim` are these two:

```n3
<#6> r:gives {:lasagne :contains :cashews};
    r:rule {{?x :contains ?y. ?y :contains ?z} => {?x :contains ?z}};
    r:with (:lasagne :pesto :cashews);
    r:evidence (<#3> <#5>).

<#8> r:gives {:lasagne :unsafeFor :Kim};
    r:rule {{?guest :allergicTo ?kind. ?dish :contains ?x. ?x a ?kind} => {?dish :unsafeFor ?guest}};
    r:with (:Kim :Nut :lasagne :cashews);
    r:evidence (<#1> <#6> <#7>).
```

Each step says what it gives, by which rule, with which values for the rule's
variables, and on which earlier steps it rests. Following the evidence back leads to the facts, and each fact names the
file it came from. It is the explanation you would give at the table. The
proof is Notation3 too, so it can be stored, sent and queried like other data.

## 8. One proof, and a second look

A program that finds answers has to be clever, and clever programs have
mistakes. So eyeknow does not take its own word. Before an answer is shown, a
separate checker of fewer than two hundred lines goes over its proof. It asks
simple questions. Is this fact really among those given? Is this rule? Do the earlier steps give
exactly what the rule requires? Is the sum right? Does any step rest on
itself? If one of these fails, there is an error instead of an answer.

Finding is hard and checking is easy, and mathematics has used this difference
for a long time: De Bruijn's Automath project, begun in the 1960s, set out to
let computers check complete mathematical proofs [12]. What a reader has to
trust is then no longer the search, but a smaller part: the checker, together
with the terms, the reading of rules and the built-in relations, such as sums,
that it shares with the engine.

The proof can also be saved and checked later, by someone else, on another
computer. That person needs the proof, the facts, the rules and the question.
eyeknow then reads the steps back and goes over them in the same way, without
searching for anything. If a fact has changed in the meantime, or somebody has
tampered with a step, it says which step fails.

The tests put the checker to work by damaging proofs. They swap, remove and
replace words in saved proofs, thousands of times, and make sure that
no damaged proof is ever accepted for an answer that does not follow.

### Checking that nothing was missed

*Nothing was found* is not a step, so it needs another kind of evidence. Think
of someone who says that no ingredient of the risotto is a nut. You do not
have to repeat their whole search. It is enough that they hand you their
notes: the risotto contains rice and mushrooms, rice contains nothing further, and
mushrooms contain nothing further. You then check that the notes are closed: no
label and no rule adds anything to a list that is not already on it.

eyeknow does the same with the pages of its notebook. For each search that an
answer rests on, the proof has the questions that came up and the answers to
each:

```n3
<#table9> r:goal {:risotto :contains ?v3};
    r:has ({:risotto :contains :rice} {:risotto :contains :mushrooms}).
```

The checker takes each page and applies every fact and every rule that could add
to it, once, using only what is on the pages. If something new comes out, the
notes were incomplete, and the proof is refused. If nothing does, nothing was
missed. A search that rests on itself is refused too, because then two opposite
answers could each seem right.

One case remains open. If a rule is itself *concluded* from something that is
not known, there is no clear order in which to confirm the two. eyeknow then says how
many searches it had to take on trust.

## 9. How it compares

A small reasoner is only interesting if it still does the work. The first test
was to take ten of EYE's own examples, among them a shortest path, a logic puzzle
with five houses, an access policy, and a Fibonacci number of
hundreds of digits. eyeknow gives the same answers on all ten.

The table shows the time for a complete run from the command line, in
milliseconds, as the median of three runs on one laptop.

| Example | EYE | eyemind | eyeknow |
| --- | ---: | ---: | ---: |
| Socrates | 71 | 97 | 67 |
| Access policy | 73 | 110 | 75 |
| Birds that fly, by default | 70 | 109 | 79 |
| Shortest path | 74 | 163 | 116 |
| Five houses puzzle | 85 | 247 | 169 |
| Fibonacci | 96 | 704 | 448 |
| Path in both directions | 72 | 112 | 73 |

Most of these times are spent on starting the program, so small differences mean little. EYE is
clearly faster on the puzzle and on Fibonacci. In the path example, a rule refers to
itself first thing. All three reasoners remember earlier answers there, which is
called tabling, so that the search ends.

The comparison was useful for eyemind too. In an earlier version of this table
it needed more than six seconds for Fibonacci, and stopped without an answer on the
path example. Looking into why led to improvements in eyemind itself.

One larger test climbs a chain of ten thousand steps through a hierarchy of
classes. eyeknow took 740 milliseconds, eyemind 1144 and EYE 1782. When EYE
reads the data with its separate reader for Turtle, it needs only 369, and is
the fastest of the three.

In all, 82 of EYE's cases could be compared automatically, some of the ten
among them. On 49 the answers are the same. On 27 eyeknow stops with a message:
most of these use a relation or notation it does not have. Six differ. In three
of them, only the notation of numbers differs. In another, EYE leaves out two
products of very large numbers that eyeknow computes correctly. In the fifth, a
rule is written twice: EYE counts it twice, while for eyeknow repeating
something adds nothing. In the last, eyeknow does miss the answers. One of the
rules gives it too little to start from, and it says so.

A second test comes from outside. The Notation3 test suite [13] is a collection
of 1163 small programs, made to compare reasoners. Each of them tries one detail of
the language or of its relations: what must follow, what must not, and what
must be refused. The previous version of eyeknow passed 691. This one passes all
of them. The proof of what each program concludes was also saved, read back and
checked.

Most of the work was in the details of reading and of numbers. One part was
a matter of principle. Some of these programs have a rule that cannot be tried, because
nothing says what one of its names stands for. At first eyeknow
refused the whole program. Now it leaves out that rule, gives the
other answers, and says which rule it left out. It still refuses when something
is to be absent, or when *all* of something is collected, because then every rule counts.

One principle came out of this comparison. At first, a relation that eyeknow did not know
simply never held, and answers silently went missing. Now it is an error. A
reasoner may say that it cannot do something. It should not let that look like a
*no*.

## 10. What it does not do

The limits of this version are plain:

- Some built-in relations of EYE are missing. Using one is an error.
- A rule that has too little to start from gives no answers. eyeknow reports it,
  but does not look for another way.
- Some notation is not read yet, such as annotations on a sentence.
- Relations whose result depends on the order of rules, such as EYE's cut, are left
  out on purpose. They contradict the promise of Section 4. So are relations that
  change the facts during the reasoning.
- Checking a proof shows that its answers hold. It does not show that there are
  no other answers.

And there is a limit that no version will remove. A proof shows that an answer
follows from the facts and the rules. It does not show that they are true. If
the label on the pesto is wrong, the reasoning is flawless and Kim is still in
trouble. What a proof does give is the place to look: it names every fact and every
rule it used.

## 11. Why small matters

It would be easy to see the size of eyeknow as a lack of ambition. It is
meant as the opposite.

A program of this size can be read in an afternoon. A student can learn from it
how reasoning works, change it, and see what happens. Someone who depends on its
answers can find out what they depend on. It runs wherever JavaScript does
and brings no other software with it.

Small also moves things to where they belong. Knowledge about classes, permissions or
units of measurement does not have to be built into a reasoner. It can be
written as rules, in files that others can read, discuss and
improve, and that keep their value when the program is replaced.

This matters more as language models write more of our texts and programs. They
are good at turning a regulation or a recipe into rules, and at putting an answer in
friendly words. They are not good at guaranteeing that nothing was skipped in
between. A reasoner is, and one that is small, reads the language of the
Web and shows its steps would make a natural partner. eyeknow has not been
tried in that role yet; it is one of the reasons to build it.

## 12. Conclusion

Two decades of building reasoners suggest that a few ideas do most of the
work: describe the world in short sentences, state rules that are simply true,
remember what has been asked, be careful with what is absent, and let nobody
believe an answer without its reasons. eyeknow is an attempt to have those ideas
and little else.

It is young, and the list of what it cannot do is longer than one would like. But it
already finds the cashews in the lasagne, and it can tell you how it knows.

## References

1. R. Verborgh and J. De Roo. [*Drawing Conclusions from Linked Data on the Web: The EYE Reasoner*](https://doi.org/10.1109/ms.2015.63). 2015.
2. [EYE](https://github.com/eyereasoner/eye), source code and examples.
3. [EyeProlog](https://github.com/eyereasoner/eyeprolog), source code.
4. J. De Roo. [*Answers That Can Be Checked: A White Paper on eyemind*](https://github.com/eyereasoner/eyemind/blob/main/PAPER.md). 2026.
5. T. Berners-Lee, D. Connolly, L. Kagal, Y. Scharf and J. Hendler. [*N3Logic: A Logical Framework for the World Wide Web*](https://arxiv.org/abs/0711.1533). 2007.
6. D. Arndt and P.-A. Champin. [*Notation3: Graph Terms for RDF*](https://arxiv.org/abs/2610.31266). 2026.
7. W3C. [*RDF 1.1 Concepts and Abstract Syntax*](https://www.w3.org/TR/rdf11-concepts/). 2014.
8. R. Kowalski. [*Algorithm = Logic + Control*](https://www.doc.ic.ac.uk/~rak/papers/algorithm%20%3D%20logic%20%2B%20control.pdf). 1979.
9. H. Tamaki and T. Sato. [*OLD Resolution with Tabulation*](https://doi.org/10.1007/3-540-16492-8_66). 1986.
10. T. Swift and D. S. Warren. [*XSB: Extending Prolog with Tabled Logic Programming*](https://arxiv.org/abs/1012.5123). 2010.
11. N. Küchenmeister, A. Ivliev, D. Arndt and M. Krötzsch. [*Stratified Negation in RDF Rules: A Correct Approach*](https://arxiv.org/abs/2607.28778). 2026.
12. N. G. de Bruijn. [*The AUTOMATH Mathematics Checking Project*](https://pure.tue.nl/ws/portalfiles/portal/4304253/696505.pdf). 1974.
13. P. Hochstenbach. [*Notation3 Test Cases*](https://codeberg.org/phochste/notation3tests). 2025.
