#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/references.typ": note-ref

#part-opening([Reading Map])

The three Extended Notes extend the Core numerical-analysis chapters to statistical sampling and multiscale simulation, structure-preserving PDE discretizations, and randomized linear algebra.

#guide-table((
  ([1], [Computational Physics: Sampling, Structure, and Scales], [Monte Carlo and MCMC sampling, symplectic integrators, and multiscale coupling]),
  ([2], [Finite Element Exterior Calculus and Structure-Preserving Discretization], [Discrete de Rham complexes, Whitney forms, Hodge Laplacians, and inf-sup stability]),
  ([3], [Randomized Numerical Linear Algebra, Preconditioning, and Inverse Problems], [Randomized SVD, sketching, Krylov preconditioning, and Tikhonov regularization]),
),
  columns: (0.45fr, 2.0fr, 2.55fr),
  header: ([*Note*], [*Topic*], [*Developed here*]),
  size: 9pt,
  ragged: true,
)

#heading(level: 2, numbering: none, outlined: false)[Notes and cross-Part interfaces]

Extended Note 1 builds on the Core error-analysis vocabulary and Part XI's probability foundations to separate sampling variance, discretization bias, and model or closure error. Because a finite trace or a small estimated standard error leaves bias and mixing unverified, its Markov-chain, symplectic, and multiscale limits carry explicit ergodicity, smoothness, scale-separation, and step-size hypotheses. For further reading on Note 1's methods, Robert and Casella [RC] and Meyn, Tweedie, and Glynn [MT] treat Monte Carlo/MCMC and ergodic theory, while Hairer, Lubich, and Wanner [HLW] and Pavliotis and Stuart [PS] treat symplectic integration, averaging, and homogenization. For the geometric background, Part IX's #note-ref(<dg-extE>, [Extended Note 6 on geometric mechanics and gauge geometry]) develops Hamiltonian mechanics and bundles, and #note-ref(<dg-extD>, [Extended Note 5 on relativistic geometry and spinors]) covers Lorentzian and spin geometry; this Part treats numerical algorithms rather than physical gauge-field or gravitational dynamics.
