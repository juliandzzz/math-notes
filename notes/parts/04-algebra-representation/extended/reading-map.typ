#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/references.typ": note-ref

#part-opening([Reading Map])

The six Extended Notes are optional and are not prerequisites for Core Chapters 1--6.

#guide-table((
  ([1], [Finite groups, solvability, and radicals],
    [Judson #("\u{00A7}")13.1 (finite abelian groups), #("\u{00A7}")13.2 (solvable groups), #("\u{00A7}")14.2 (the class equation), #("\u{00A7}")15.1--15.2 (the Sylow theorems and applications); the radicals block develops the derived series and solvability criteria used in the Galois chapter]),
  ([2], [General module theory and structure theorems],
    [No counterpart in Judson or Axler; developed here, with the supplementary sources recorded in `SOURCES.md`]),
  ([3], [Infinite-dimensional linear algebra],
    [Axler #("\u{00A7}")2C and #("\u{00A7}")5A--5B give the finite-dimensional results the note contrasts with; the infinite-dimensional theory is developed here]),
  ([4], [Universal algebra and Birkhoff's HSP theorem],
    [Burris and Sankappanavar, Ch. II #("\u{00A7}")#("\u{00A7}")1--2, 5--7, 9--11; Part IV Chapters 1--3 supply the concrete group, ring and module examples]),
  ([5], [Infinite-dimensional Lie algebras, VOAs, and quantum groups], [Affine Lie algebras, Virasoro and vertex operators, and Hopf algebras]),
  ([6], [#note-ref(<p4-note-noncompact-super>, [Noncompact Lie Representations, Lie Superalgebras, and Conformal Blocks])], [Noncompact unitary representations, conformal Casimir equations, and superalgebra representations]),
),
  columns: (1.3fr, 1.5fr, 2.6fr),
  header: ([*Note*], [*Topic*], [*Sections developed*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: false,
)
