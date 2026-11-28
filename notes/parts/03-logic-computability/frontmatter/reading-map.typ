#import "/notes/common/template.typ": part-opening
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide

#part-opening([Reading Map]) <p3-sec-reading-map>

Six Core chapters (C1--C6) carry the main dependency chain of Part III.

Part III assumes the foundations of Part I, especially Chapters 7 and 8:
formal languages and Tarski semantics, and the proof systems with soundness,
completeness, and compactness. Those results are used here, not re-proved.

Section numbers in the table follow the published editions of MLC, LAMR, and
TPIL. MLC results are numbered by chapter, section, and item (for example, MLC
Theorem 1.3.4 is unique readability for terms); the Reading Guides inside each
chapter and note give item-level pointers for the results used there.

#v(0.6em)

#set text(size: 9.5pt)

#table(
  columns: (0.5fr, 2fr, 1.45fr, 1.3fr, 1.1fr),
  inset: 4.5pt,
  align: (left, left, left, left, left),
  table.header(
    [*Ch.*], [*Notes*], [*MLC*], [*LAMR*], [*TPIL*],
  ),
  [C1], [Arithmetic, syntax, and effective coding], [9.1--9.5; 10.1--10.7; 12.1--12.2], [13.2; 14.4], [7.1; 8.3--8.5],
  [C2], [Computability and decidability], [8.1--8.6; 11.1--11.9; 12.5], [6.1--6.6; 14.1--14.5], [8.3--8.6],
  [C3], [Arithmetization, representability, and incompleteness], [9.1--9.5; 10.1--10.7; 12.1--12.4], [13.2; 14.4], [8.3--8.5],
  [C4], [Undecidability of validity and Presburger arithmetic], [11.1--11.9; 12.5], [6.1--6.6; 14.1--14.5], [8.3--8.6],
  [C5], [Lambda calculus and type theory], [11.7; 13.1--13.8; 17.5--17.6], [18.2--18.5], [2.1--2.9; 3.1; 4.1; 4.4],
  [C6], [Formalization in Lean], [17.5--17.7], [9.1--9.4; 13.1--13.2], [2.3--2.4; 3.1--3.3; 5.1--5.9; 6.1; 7.8; 9.1; 10.8; 11.1; 12.1--12.6],
)

The chapter order is a dependency order: arithmetic syntax (C1) provides the
coding used by computability (C2) and by the arithmetization in C3. Then C3
develops the diagonal argument and the incompleteness theorems, and C4 applies
the same machinery to first-order validity and Presburger arithmetic. C5 and C6 can be
read after Part I Chapters 7--8 and do not depend on the incompleteness results.

#heading(level: 2, numbering: none, outlined: false)[Official online versions]

- MLC: #link("https://www.cambridge.org/core/books/mathematical-logic-and-computation/300504EAD8410522CE0C27595D2825A2")[Cambridge Core page]
- LAMR: #link("https://avigad.github.io/lamr/")[avigad.github.io/lamr]
- TPIL: #link("https://leanprover.github.io/theorem_proving_in_lean4/")[leanprover.github.io/theorem_proving_in_lean4]