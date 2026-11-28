#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table

#part-opening([Reading Map])

The seven Extended Notes expand Part X's algebraic-geometry and number-theory Core chapters into full scheme constructions, Grothendieck's Galois formalism, analytic and arithmetic number theory, twistor and positive geometry, sheaf and #("\u{00E9}")tale cohomology, and class field theory with the Langlands program.

#guide-table((
  ([1], [Scheme Constructions: Fiber Products, Quasicoherent Sheaves, and Proj], [Glued fiber products, quasicoherent modules, projective spectra, and functor of points]),
  ([2], [Grothendieck's Galois Theory], [Finite #("\u{00E9}")tale covers, fiber functors, profinite fundamental groups, and Galois categories]),
  ([3], [Analytic Number Theory, Dirichlet $L$-Functions, and the Prime Number Theorem], [Euler products, analytic continuation, zero-free regions, and prime distribution]),
  ([4], [Elliptic Curves, Modular Forms, and the Mordell--Weil Theorem], [Group law, isogenies, modular forms, weak Mordell--Weil, and height descent]),
  ([5], [Twistor Geometry, Positive Geometry, and Feynman Integrals], [Spinor helicity, twistors, positive geometries, and integral reductions]),
  ([6], [Sheaf Cohomology, Serre Duality, Riemann--Roch, and Etale Cohomology], [Sheaf cohomology, duality, Riemann--Roch, intersection theory, and Weil bounds]),
  ([7], [Class Field Theory, Adeles, and an Introduction to the Langlands Program], [Adelic harmonic analysis, reciprocity, and automorphic representations]),
),
  columns: (0.45fr, 2.0fr, 2.55fr),
  header: ([*Note*], [*Topic*], [*Developed here*]),
  size: 9pt,
  ragged: true,
)

Note 1 lifts Core Chapters 7--8 to fiber products, quasicoherent sheaves, scheme-theoretic $upright("Proj")$, graded-module and twisting sheaves, the #("\u{010C}")ech complex, and the computation of $H^i (upright("P")^n_k, cal(O)(d))$. Beyond the scheme and number-theory foundations of Notes 1--4, @p10-note-cohomology-rr-etale (Note 6) continues the algebraic-geometric route and @p10-note-cft-langlands (Note 7) the arithmetic one, while @p10-note-twistors-amplitudes (Note 5) provides a separate application route using projective geometry and the physics prerequisites listed in that note.
