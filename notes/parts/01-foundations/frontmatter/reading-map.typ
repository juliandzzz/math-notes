#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": data-table

#part-opening([Reading Map]) <p1-sec-reading-map>

Formal definitions in Part I appear in dependency order: from Chapter 2 onward
every proof uses only concepts already defined (in Chapter 4, the finite pigeonhole principle is previewed with finite examples and proved by induction in Chapter 5), and the reference columns point
to the section of the named book developing the same construction. Each basic
notion has exactly one home. Chapter 1 defines the propositional and first-order
languages --- signatures, terms, formulas, free and bound variables --- together with
truth and validity, using familiar sets and functions before Chapters 2--4
construct them. Chapter 5 owns inductively generated sets and rule induction,
Chapter 7 studies Chapter 1's syntax and interprets it in structures, and Chapter
8 adds proof systems and metatheory. A dash indicates that the source does not
treat the topic.

#v(0.6em)

#set text(size: 9.5pt)
#data-table(
  (
    ([1], [Logic and formal language], [1.1--1.4; 2.1--2.4], [4.1], [2.1--2.9; 3.1; 4.1]),
    ([2], [Sets and constructions], [1.2; 1.4], [4.1], [7.1]),
    ([3], [Relations and orders], [1.2; 8.4], [10.1], [7.3]),
    ([4], [Functions and mappings], [1.2; 2.1], [2.3], [2.1; 7.1]),
    ([5], [Induction, recursion and types], [1.2; 8.4--8.5; 17.6], [13.2; 18.4], [7.1--7.10; 8.1--8.11]),
    ([6], [Operations and algebraic structures], [17.6--17.7], [---], [9.1--9.3; 10.1--10.10]),
    ([7], [Formal syntax and model semantics], [1.1--1.6; 2.1; 3.1--3.5; 5.1--5.6], [4.1--4.2; 10.1], [2.1--2.3; 3.3; 4.1; 7.1--7.2]),
    ([8], [Proof systems and metatheory], [2.2--2.8; 3.1; 5.1; 6.1--6.8; 7.1--7.5], [8.1--8.7; 16.2], [2.3; 3.1--3.4; 5.1--5.6]),
  ),
  columns: (0.5fr, 2fr, 1.45fr, 1.3fr, 1.15fr),
  header: ([Ch.], [Construction], [MLC], [LAMR], [TPIL]),
  breakable: true,
)

The metatheory of these constructions is now part of Part I: Chapter 7 merges
what was previously a separate Part III introduction to formal languages, and
Chapter 8 carries the proof systems, soundness, completeness, and compactness
theorems. Part III starts from those results and studies computability,
incompleteness, undecidability, the lambda calculus, type theory, and Lean.

#heading(level: 2, numbering: none, outlined: false)[Official online versions]

- MLC: #link("https://www.cambridge.org/core/books/mathematical-logic-and-computation/300504EAD8410522CE0C27595D2825A2")[Cambridge Core page]
- LAMR: #link("https://avigad.github.io/lamr/")[avigad.github.io/lamr]
- TPIL: #link("https://leanprover.github.io/theorem_proving_in_lean4/")[leanprover.github.io/theorem_proving_in_lean4]