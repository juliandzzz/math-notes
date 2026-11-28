#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/references.typ": part-ref

#part-opening([Reading Map])

Each Extended Note addresses an obstruction left open by the preceding method.
Free-space fundamental solutions do not enforce bounded-domain boundary
conditions, leading to Green functions and then to generator domains with
evolution semigroups and resolvents. Non-smoothing hyperbolic problems instead
require coercive a priori energy estimates, while nonlinear shock formation and
oscillatory dispersion call for entropy selection and Strichartz bounds. The first four notes (Notes A--D) develop the analytic PDE methods of Core
Chapter 4 using the distribution, Sobolev, and weak-solution vocabulary of Part
VII. Notes E--G branch into hyperbolic dynamics and KAM theory, direct
variational methods, and integrable systems; @p8-note-lorentzian-aqft (Note H)
uses distributions and operator methods for perturbative and algebraic quantum
field theory, and @p8-note-fluid-dynamics (Note I) applies weak solutions and
energy methods to incompressible flow. The listed references supply theorem
proofs not rebuilt here. For asymptotic regimes in singularly perturbed evolution or
semiclassical propagation, Part XV's #part-ref(<am15-u4-chapter>, [Chapter 4]),
#part-ref(<am15-u5-chapter>, [Chapter 5]), and
#part-ref(<am15-u6-chapter>, [Chapter 6]) discuss the corresponding boundary-layer,
averaging, and WKB regimes.

#guide-table((
  ([Extended Note A. Fundamental solutions and Green functions], [Evans [6]; Taylor [20]], [Free-space and causal kernels, Green identities, boundary conditions, and limitations of formal kernel formulas]),
  ([Extended Note B. Resolvents, semigroups, and propagators], [Pazy [19, Chapters 1--2]; Taylor [20]], [Generator-resolvent relation and heat/wave evolution operators]),
  ([Extended Note C. Energy estimates and weak formulations], [Evans [6]; Taylor [20]], [Energy identities/inequalities, weak hyperbolic solutions, and the role of coercivity and Gr#("\u{00F6}")nwall bounds]),
  ([Extended Note D. Nonlinear, dispersive, and hyperbolic methods], [Evans [6, Chapter 9]; Strauss [7]; Tao [21]], [Characteristic breakdown, entropy selection, finite propagation, and the scope of dispersive estimates]),
  ([Extended Note E. Hyperbolic dynamics, chaos, and KAM theory], [Katok--Hasselblatt; Arnold, *Mathematical Methods of Classical Mechanics*, App. 8; P#("\u{00F6}")schel (2001)], [Symbolic shift dynamics, Smale horseshoes, Lyapunov exponents, Diophantine small denominators, and KAM torus persistence]),
  ([Extended Note F. Direct methods and critical point theory], [Dacorogna; Struwe; Braides, *$Gamma$-Convergence for Beginners*], [Weak lower semicontinuity, Tonelli's direct method, Palais--Smale, Ambrosetti--Rabinowitz Mountain Pass, and $Gamma$-convergence]),
  ([Extended Note G. Integrable systems and solitons], [Faddeev--Takhtajan; Babelon--Bernard--Talon], [Lax pairs, solitons, and Yang--Baxter equations]),
  ([Extended Note H. Lorentzian perturbative QFT, algebraic QFT, and quantum anomalies], [Streater--Wightman; Haag; Hollands--Wald], [LSZ reduction, local operator algebras, modular flow, and quantum anomalies]),
  ([Extended Note I. Mathematical fluid dynamics], [Majda--Bertozzi; Constantin--E--Titi; Arnold--Khesin], [Euler and Navier--Stokes, Onsager regularity, convex integration, and Arnold geometry]),
),
  columns: (1.35fr, 1.55fr, 2.2fr),
  header: ([*Extended Note*], [*Reading pointers*], [*Developed here*]),
  size: 8.5pt,
  ragged: true,
)

Distributional identities, Green's formula calculations, semigroup examples, and
elementary energy inequalities are derived directly in these notes; abstract
generation theorems, elliptic/parabolic regularity, scalar entropy existence,
and dispersive Strichartz estimates are cited with their hypotheses, norms, and
time/domain regimes, since a formal kernel or energy calculation alone does not
establish existence.
