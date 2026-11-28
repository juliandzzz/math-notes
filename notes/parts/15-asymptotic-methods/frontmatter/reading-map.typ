#import "/notes/common/template.typ": part-opening
#import "/notes/common/references.typ": part-ref
#part-opening([Reading Map]) <am15-reading-map>

Every asymptotic claim in Part XV specifies four items: the limiting parameter, the comparison scale, the domain of uniformity in any auxiliary variable, and whether the remainder is pointwise or uniform, absolute or relative. Matching formal coefficients fixes candidate terms, not an error bound.

#heading(level: 2, numbering: none, outlined: false)[Route through the chapters]

- *Chapter 1: Scales and uniformity.* Asymptotic scales, remainder-defined Poincar#("\u{00E9}") expansions, and uniform versus pointwise bounds on auxiliary parameter sets; this chapter fixes the remainder conventions used across the Part.
- *Chapter 2: Asymptotic integrals.* Local Gaussian, Fresnel, and saddle-point approximations for large-parameter integrals, paired with the global dominance, compact-support, and contour-deformation hypotheses needed to bound the omitted region.
- *Chapter 3: Regular and singular perturbations.* Fixed-interval residual-to-error bounds via Gr#("\u{00F6}")nwall's inequality contrasted with singular limits where a small highest-derivative coefficient, a dropped boundary condition, or a periodic solvability obstruction invalidates a regular expansion.
- *Chapter 4: Boundary layers and matching.* Outer and stretched inner expansions, overlap matching, and composite approximations, together with an exactly solved model that separates formal matching from a uniform error bound.
- *Chapter 5: Multiple scales and averaging.* Slow-time modulation to cancel secular terms in weakly nonlinear oscillators, paired with the first-order averaging theorem that bounds the error uniformly on fixed slow-time intervals.
- *Chapter 6: WKB and turning points.* Formal eikonal and transport equations away from turning points, breakdown of the WKB amplitude at a simple zero of the coefficient, and the local Airy scaling and cited connection formula across the turning point.

Chapters 1--3 establish the remainder conventions, integral localization estimates, and perturbation obstructions. Chapters 4 and 5 extend Chapter 3's boundary-layer and resonance examples into matched and slow-time approximations, and Chapter 6 applies the same outer-versus-local scaling structure to oscillatory equations with turning points.

#heading(level: 2, numbering: none, outlined: false)[Prerequisites and interfaces]

The Part assumes one-variable calculus, uniform convergence, and elementary ODEs. Part VI's #part-ref(<ra-u02-def-uniform-conv>, [definition of uniform convergence]) underlies the supremum remainders in Chapter 1. Part VII's #part-ref(<cha-c05>, [Fourier transform chapter]) and #part-ref(<cha-c06>, [distributions and Sobolev chapter]) supply the oscillatory-integral and function-space background for Chapter 2. Part VIII, Chapter 4's #part-ref(<de-pde-weak>, [weak-solution discussion]) fixes the solution-class setting for PDE residual-to-error estimates noted in Chapter 3, and Part XIII's #part-ref(<na-def-condition>, [conditioning discussion]) separates truncation error from problem sensitivity. Advanced PDE asymptotics belong to Part VIII's Extended Notes.

#heading(level: 2, numbering: none, outlined: false)[What is proved and what is formal]

Uniqueness of Poincar#("\u{00E9}") coefficients, the uniform Taylor remainder, the interior Laplace and endpoint integral estimates, the Gr#("\u{00F6}")nwall residual-to-error bound, and the constant-coefficient convection--diffusion error bound are proved in full. Stationary phase, steepest descent, and first-order averaging are given with proof sketches under explicit regularity, compact-support, contour, and compact-trajectory hypotheses. Boundary-layer matching, multiple-scale expansions, and variable-coefficient WKB are formal constructions unless paired with an independent stability or exact-solution bound. Turning-point connection formulas are derived at the level of local Airy scaling and rely on cited Liouville--Green theorems for general smooth potentials.

Citations point to standard theorem sources rather than implying full proofs in this Part; bibliographic provenance and access limits are recorded in `textbook/part15/SOURCES.md`.