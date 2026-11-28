#import "/notes/common/template.typ": part-opening

#part-opening([Reading Map])

All four Extended Notes are optional; no Core chapter depends on them. The numbers
below are the printed note numbers. Notes 1--2 extend Core Chapters 5 and 6
respectively and can be read immediately after the corresponding Core chapter.
Note 3 (@p3-note-lawvere-lambek) connects the lambda calculus to categorical logic,
and Note 4 (@p3-note-pl-verification) uses operational and denotational semantics,
resource-sensitive logics, and temporal verification to reason about programs.
The former Part III notes on advanced model theory and on proof theory now appear
in Part I Extended Notes 3--4, where their syntax and proof-system prerequisites
are developed.

#set text(size: 9.5pt)

#table(
  columns: (0.55fr, 2.2fr, 1.35fr, 1.25fr, 1fr),
  inset: 5pt,
  align: (left, left, left, left, left),
  table.header(
    [*Note*], [*Title*], [*MLC*], [*LAMR*], [*TPIL*],
  ),
  [1], [Advanced type theory], [13.1--13.8; 17.5--17.6], [18.2--18.5], [4.1; 4.4],
  [2], [The Lean implementation and advanced formalization], [17.5--17.7], [9.1--9.4; 13.1--13.2], [12.1--12.6],
  [3], [Lawvere's fixed-point theorem and Curry--Howard--Lambek], [---], [---], [Synthesizes Part I, Part II, and Core Ch. 3--5],
  [4], [Programming Language Semantics, Linear Logic, Separation Logic, and Model Checking], [---], [---], [---],
)
