#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/references.typ": note-ref

#part-opening([Reading Map])

The ten Extended Notes deepen the smooth-manifold, Riemannian, and Lie-theoretic foundations of the Core chapters into representation theory, global comparison geometry, relativistic spin geometry, gauge theory, index theory, quantization, moduli and geometric flows, and mathematical general relativity.

#guide-table((
  ([1], [Lie-Group Representations and Further Lie Theory], [Compact Lie representations, Peter--Weyl, maximal tori, and root-space structure]),
  ([2], [Geodesic completeness and Hopf--Rinow], [Metric completeness, minimizing geodesics, and exponential-map surjectivity]),
  ([3], [Global consequences of curvature bounds], [Jacobi fields, Bonnet--Myers, Cartan--Hadamard, and comparison theorems]),
  ([4], [Further geometric structures], [Symplectic, complex, and K#("\u{00E4}")hler manifolds and compatibility conditions]),
  ([5], [Relativistic geometry and spinors], [Lorentzian signature, causality, Clifford algebras, spin structures, and Dirac operators]),
  ([6], [Geometric mechanics and gauge geometry], [Symplectic reduction, principal bundles, connections, curvature, and Chern--Weil theory]),
  ([7], [Elliptic Complexes, Hodge Theory, Atiyah--Singer Index, Yang--Mills, and Wigner's Classification], [Hodge decomposition, McKean--Singer supertrace, Bogomol'nyi instanton bound, and Poincar#("\u{00E9}") unitary representations]),
  ([8], [BV Formalism, L-Infinity Algebras, and Deformation and Geometric Quantization], [BV master equations, homotopy transfer, star products, and geometric quantization]),
  ([9], [Morse-Floer Theory, Moduli Spaces, Toric Mirror Symmetry, and Geometric Flows], [Morse--Floer theory, deformation and instanton moduli, toric mirror symmetry, and geometric flows]),
  ([10], [Mathematical General Relativity, Black Holes, and Holographic Entanglement], [Einstein initial data, positive mass, horizons, and holographic entropy]),
),
  columns: (0.45fr, 2.0fr, 2.55fr),
  header: ([*Note*], [*Topic*], [*Developed here*]),
  size: 9pt,
  ragged: true,
)

#heading(level: 2, numbering: none, outlined: false)[Routes toward physics and modern geometry]

Notes 2--4 add geodesic completeness and global curvature consequences, then symplectic, principal-bundle, and K#("\u{00E4}")hler structures. Note 5 develops pseudo-Riemannian and Lorentzian geometry, causal cones, Lorentz/Poincar#("\u{00E9}") symmetry, Clifford algebras, Stiefel--Whitney classes and the $w_2$ spin obstruction, spin structures, and Dirac operators; global causal conclusions require additional hypotheses stated in the note. Note 6 extends, rather than repeats, Note 4's symplectic and principal-connection introductions: it develops Hamiltonian and Poisson geometry, moment maps, regular symplectic reduction, holonomy, gauge transformations, and Chern--Weil theory. These notes assume the differential forms, bundles, connections, Lie groups, and Riemannian geometry developed in the Core chapters; their computational counterpart is Part XIII's #note-ref(<na-extA-computational-physics>, [Extended Note 1 on computational physics]), which separates sampling, discretization, and model error while applying structure-preserving and multiscale methods.

For the subsequent routes, compact Lie representations (Note 1) and the elliptic index and Yang--Mills framework (Note 7) lead to three distinct directions: @p9-note-bv-quantization (Note 8) for quantization, @p9-note-morse-floer-moduli (Note 9) for variational geometry, moduli, mirror symmetry, and geometric flows, and @p9-note-math-gr-holography (Note 10) for relativity and holography, which distinguishes theorems of mathematical general relativity from holographic prescriptions.
