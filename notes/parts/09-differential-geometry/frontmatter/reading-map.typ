#import "/notes/common/template.typ": part-opening, remark
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/references.typ": part-ref

#part-opening([Reading Map]) <dg-sec-reading-map>

Part IX starts from finite-dimensional, Hausdorff, second-countable smooth
manifolds and builds the differential structures that point-set topology alone
does not determine: tangent maps, differential forms, integration, connections,
Lie groups, and Riemannian curvature. It assumes the multivariable calculus and
linear algebra developed earlier in the repository; Part V supplies compactness,
separation, and the singular homology and cohomology used in the de Rham
comparison, while smooth bump functions and partitions of unity are proved in
Chapter 1.

#guide-table((
  ([1. Smooth structures], [Lee, *Introduction to Smooth Manifolds*, 2nd ed., pp. 1--97; MIT OCW 18.965, Fall 2004, L1--3, L6--7], [Charts, tangent/cotangent bundles, vector fields, rank theorem, tensors, bump functions and partitions of unity]),
  ([2. Lie groups and Lie algebras], [Lee, *Introduction to Smooth Manifolds*, Chs. 7, 15 and 20; Hall, *Lie Groups, Lie Algebras, and Representations*, Chs. 1--3], [Lie groups, Lie algebras, the Lie functor, exponential map, $op("SU")(2)$ and $op("SO")(3)$]),
  ([3. Forms and Stokes], [Lee, *Introduction to Smooth Manifolds*, pp. 349--439; Bott--Tu, Chs. 1--2], [Exterior algebra, pullback, d, Poincar#("\u{00E9}") lemma, Stokes]),
  ([4. Bundles and connections], [Lee, *Introduction to Smooth Manifolds*, pp. 249--271; MIT OCW 18.965, L6--8], [Covariant derivatives, curvature, local connection forms]),
  ([5. Riemannian geometry], [Lee, *Introduction to Riemannian Manifolds*, 2nd ed., metrics pp. 9--54; connections and Levi-Civita pp. 85--150], [Metrics, Levi-Civita, geodesics, parallel transport]),
  ([6. Curvature], [Lee, *Introduction to Riemannian Manifolds*, curvature pp. 193--224; Ghomi, Vol. II, L12--16], [Curvature conventions, model spaces, Jacobi fields]),
  ([7. Flows and symmetries], [Lee, *Introduction to Smooth Manifolds*, vector fields pp. 174--204 and flows pp. 205--248; MIT OCW 18.965, L29], [Flows, Lie derivatives, Cartan formula, smooth actions]),
  ([8. de Rham theory], [Lee, *Introduction to Smooth Manifolds*, de Rham cohomology pp. 440--466 and theorem pp. 467--489; Bott--Tu, Chs. 1--2], [de Rham complex, homotopy invariance, comparison with singular cohomology]),
  ([9. Connecting the structures], [Lee, *Introduction to Smooth Manifolds*, Chs. 7 and 20; Hatcher, #("\u{00A7}")1.1 and #("\u{00A7}")2.3; Stacks, Ch. 13], [Comparison of the algebraic, topological, differential and homological constructions; functoriality; exactness; the Lean formalization]),
),
  columns: (0.85fr, 1.7fr, 1.4fr),
  header: ([*Chapter*], [*Sources and sections*], [*Developed here*]),
  size: 8.5pt,
)

#heading(level: 2, numbering: none, outlined: false)[Dependencies and boundaries]

The analytic chain is: multivariable calculus and topology #("\u{2192}") smooth structures
and the rank theorem #("\u{2192}") Lie groups and Lie algebras #("\u{2192}") vector bundles and
differential forms #("\u{2192}") Stokes and connections #("\u{2192}") Riemannian metrics and the
Levi-Civita connection #("\u{2192}") curvature, geodesics, and flows #("\u{2192}") de Rham cohomology #("\u{2192}")
the closing comparison. The Stokes theorem needs orientation and compactness
(or compact support); the de Rham comparison theorem additionally uses the
standard smooth-manifold hypotheses. The Riemannian chapters assume finite
dimension. Completeness and global curvature consequences are deferred to
Extended Notes and carry their own hypotheses.

Chapter 1 establishes the manifold and tangent-space foundations
(#part-ref(<dg-ch01-sec-charts>, [charts and atlases]) and
#part-ref(<dg-ch01-sec-tangent>, [tangent spaces])) used directly by the
Lie-group chapter and the smooth-action sections rather than importing them from
an earlier Part; on the topological side, de Rham comparison links to Part V
Chapter 4 instead of repeating singular chains or cup products.

#heading(level: 2, numbering: none, outlined: false)[Proof and verification conventions]

A `#proof` gives a complete argument; `#proof-sketch` names what is omitted and
points to a source; `#reference-note` identifies a substantial theorem cited
rather than proved. Foundational coordinate arguments, the Poincar#("\u{00E9}") lemma,
Cartan's homotopy formula, Stokes' reduction, and the existence-and-uniqueness
proof for the Levi-Civita connection are developed here. Hopf--Rinow, de Rham's
comparison theorem, and the selected global curvature theorems are stated with
precise hypotheses and explicit source locations. Lean blocks are checked
companions for the exact statements and assumptions they encode; they do not
verify the surrounding prose or prove the manifold form of a result when the
formalized API covers only normed vector spaces.

#remark("Use and provenance")[
  `textbook/part09/SOURCES.md` records retrieval and license
  provenance. MIT OCW's *Geometry of Manifolds* (18.965, Fall 2004) carries
  CC BY-NC-SA 4.0 terms; because compatibility of copying that licensed
  material with this repository's distribution is unresolved, these notes cite
  and link it without reproducing or bundling PDFs. The Springer textbooks and
  Ghomi's online notes are citation/link-only references. No source prose,
  figures, or exercises are reproduced.
]