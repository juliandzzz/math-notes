#import "/notes/common/template.typ": part-opening, remark
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

#part-opening([Reading Map]) <ag-reading-map>

Part X, Number Theory and Arithmetic Geometry, joins two routes. Chapters 1--8 follow the structural algebra of Part IV through the Stacks Project's *Commutative Algebra* (Chapter 10) and *Schemes* (Chapter 26), together with selected sections of Ravi Vakil's *The Rising Sea: Foundations of Algebraic Geometry* (the 21 October 2025 draft). Chapters 9--14 then apply the field, ideal, and Galois theory of Part IV to number fields. Exact source files, provenance, licenses, and the versions read are recorded in `textbook/part10/SOURCES.md`. Stacks chapters are cited by chapter and section; each chapter also has a permanent chapter tag. Vakil explicitly asks readers to cite the draft date and section rather than page number.

#heading(level: 2, numbering: none, outlined: false)[Core reading route]

#reading-guide((
  (
    [Ideals, prime ideals, and spectra],
    [Stacks, Ch. 10 #("\u{00A7}")#("\u{00A7}")3, 17, 21, 27; Vakil #("\u{00A7}")#("\u{00A7}")3.2--3.5],
    [@ag-unit-ideals],
  ),
  (
    [Localization and local rings],
    [Stacks, Ch. 10 #("\u{00A7}")#("\u{00A7}")9, 18; Vakil #("\u{00A7}")#("\u{00A7}")4.1, 4.3],
    [@ag-unit-localization],
  ),
  (
    [Noetherianity and Nakayama],
    [Stacks, Ch. 10 #("\u{00A7}")#("\u{00A7}")5, 20, 31, 59; Vakil #("\u{00A7}")8.2],
    [@ag-unit-noetherian],
  ),
  (
    [Tensor products and flatness],
    [Stacks, Ch. 10 #("\u{00A7}")#("\u{00A7}")12, 14, 39],
    [@ag-unit-tensor],
  ),
  (
    [Integral extensions, dimension, primary decomposition],
    [Stacks, Ch. 10 #("\u{00A7}")#("\u{00A7}")36, 41, 60--68; Vakil #("\u{00A7}")#("\u{00A7}")12.1--12.3],
    [@ag-unit-dimension],
  ),
  (
    [Affine algebraic sets and Nullstellensatz],
    [Stacks, Ch. 10 #("\u{00A7}")#("\u{00A7}")34--35 and Ch. 33; Vakil #("\u{00A7}")#("\u{00A7}")3.2--3.5],
    [@ag-unit-affine],
  ),
  (
    [Sheaves, affine schemes, gluing],
    [Stacks, Ch. 6 #("\u{00A7}")#("\u{00A7}")1--13 and Ch. 26 #("\u{00A7}")#("\u{00A7}")2, 5--6, 9, 14; Vakil #("\u{00A7}")#("\u{00A7}")2.2--2.5, 4.1--4.4],
    [@ag-unit-schemes],
  ),
  (
    [Projective spaces and varieties],
    [Stacks, Ch. 27 #("\u{00A7}")#("\u{00A7}")8, 12--14; Vakil #("\u{00A7}")#("\u{00A7}")4.5, 9.3],
    [@ag-unit-projective],
  ),
))

The Stacks Project is a research-level reference rather than a first course, intended for selective consultation after the corresponding chapter. Vakil's notes begin with category theory and sheaves before developing schemes and serve as the main narrative companion for the geometric half. For the commutative-algebra sequence, Atiyah--Macdonald, *Introduction to Commutative Algebra* (1969), is a compact print companion cited by chapter below but not included here.

#heading(level: 2, numbering: none, outlined: false)[How the route is organized]

Chapters 1--5 supply the commutative algebra---spectra, localization, Noetherianity, flatness, integral dependence, Krull dimension, and primary decomposition---used by both later tracks. Chapter 1 introduces $upright("Spec")$ as a topological space, deferring its structure sheaf until Chapter 7. Chapter 6 restricts affine algebraic sets to algebraically closed fields because the Nullstellensatz requires that hypothesis; Chapter 7 removes that restriction by defining affine schemes over arbitrary commutative unital rings. Chapter 8 treats projective space classically via homogeneous coordinates and affine charts; Chapters 9--14 then develop algebraic number theory from number fields and Dedekind domains through valuations, local fields, prime splitting, ideal class groups, and Dirichlet's unit theorem.

#remark("Reading sketches and hypotheses")[
  An unlabeled proof block is complete. Every proof sketch is explicitly labeled, names the omitted argument, and points to a source or to a later chapter. In particular, the strong Nullstellensatz assumes an algebraically closed field, the dimension formula assumes a finitely generated domain over a field, and the affine-scheme correspondence uses unital commutative rings and unital ring maps. Statements about schemes are not silently asserted for arbitrary topological spaces.
]