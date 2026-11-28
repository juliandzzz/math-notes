#import "/notes/common/template.typ": part-opening
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/template.typ": remark

#part-opening([Reading Map]) <p4-sec-reading-map>

Section numbers in the table below follow the tables of contents of the editions listed under
`textbook/`; the 18.901 column gives lecture numbers from the Fall 2024 notes. A
dash marks the absence of a treatment in that source, not a gap in the Core
notes: modules over a general ring, tensor products over a ring, and
representation theory have no counterpart in the three primary sources, and are
developed here from the definitions. The supplementary sources used for those
topics are listed, with their licenses, in `textbook/part04/SOURCES.md`.

#reading-guide((
  ([Chapter 1. Algebraic structures and homomorphisms],
    [#("\u{00A7}")3.2, #("\u{00A7}")3.3, #("\u{00A7}")6.1--6.2, #("\u{00A7}")9.1, #("\u{00A7}")10.1, #("\u{00A7}")11.1--11.2, #("\u{00A7}")14.1--14.2],
    [---],
    [---]),
  ([Chapter 2. Rings, fields, and algebraic constructions],
    [#("\u{00A7}")16.1--16.4, #("\u{00A7}")17.1--17.3, #("\u{00A7}")18.1--18.2, #("\u{00A7}")21.1--21.2, #("\u{00A7}")22.1],
    [#("\u{00A7}")4 (polynomials)],
    [---]),
  ([Chapter 3. Modules and vector spaces],
    [#("\u{00A7}")20.1--20.3],
    [1B--1C, 2A--2C, 3A--3B, 3E, 3F, 9D],
    [---]),
  ([Chapter 4. Fields: extensions and Galois theory],
    [#("\u{00A7}")21.1--21.3, #("\u{00A7}")22.1, #("\u{00A7}")23.1--23.3],
    [#("\u{00A7}")3F (fields as vector spaces)],
    [---]),
  ([Chapter 5. Linear operators and structure],
    [---],
    [3C, 5A--5D, 6A--6C, 7A--7C],
    [---]),
  ([Chapter 6. Representation theory],
    [Etingof, #("\u{00A7}")2.1, #("\u{00A7}")2.3, #("\u{00A7}")2.15, #("\u{00A7}")3.1--3.2, #("\u{00A7}")4.1--4.2, #("\u{00A7}")4.5],
    [---],
    [---]),
))

Chapter 6 introduces the representation theory used later in Part IX. Its source
is Pavel Etingof et al., *Introduction to Representation Theory*; the other two
columns do not apply.

#heading(level: 2, numbering: none, outlined: false)[How the sources differ]

#remark("Three books, three conventions")[
  Judson states the definitions of groups, rings and fields in the order used
  here, but writes composition as juxtaposition and homomorphisms on the left of
  the argument, like most algebra texts. Axler works with abstract vector spaces
  from the first chapter and deliberately postpones determinants to Chapter 9;
  the proofs in Chapter 5 follow that route, so no determinant is used to prove the
  existence of eigenvalues. Galois theory is developed from field extensions in
  Chapter 4, with the finite-field recap placed where it is needed rather than in a
  separate chapter. The 18.901 notes are retained only as a cross-check for the
  finite-group material; topology now belongs to Part V.
]