#import "/notes/common/template.typ": part-opening, remark
#part-opening([Reading Map]) <na-reading-guide>

Part XIII is a self-contained first course assuming calculus, linear algebra, and elementary real analysis. Every computed result is evaluated through two distinct comparisons: forward error measures its distance from the exact solution of the posed problem, while backward error measures the smallest data perturbation for which it is exact. Problem conditioning bounds the ratio between them, whereas stability is a property of the algorithm. Plots and numerical runs exhibit finite-precision or pre-asymptotic behavior at fixed parameters and do not prove asymptotic theorems.

== A route through the course

- *Chapters 1--2: arithmetic and reliability.* Chapter 1 introduces the standard floating-point rounding model and cancellation counterexamples; Chapter 2 separates problem conditioning from algorithm backward stability through an ill-conditioned linear system and normal-equation condition squaring.
- *Chapters 3--5: scalar approximation.* Chapter 3 contrasts global linear bisection with local quadratic Newton convergence; Chapter 4 separates interpolation remainder and equispaced Runge divergence from polynomial approximation; Chapter 5 contrasts composite quadrature error orders with the truncation--rounding trade-off in finite differences.
- *Chapters 6--7: matrix computation.* Chapter 6 develops dense factorizations (LU with partial pivoting, Cholesky, Householder QR) with their operation counts and backward-error bounds; Chapter 7 separates normal from nonnormal eigenvalue conditioning and introduces sparse matrix-vector Krylov iterations (GMRES, conjugate gradients).
- *Chapters 8--9: differential equations.* Chapter 8 separates local truncation defect, zero-stability, and finite-step absolute stability for ODE integrators; Chapter 9 pairs Fourier amplification and Lax equivalence for finite-difference PDE schemes with C#("\u{00E9}")a's quasi-optimality bound for conforming finite elements.

A one-semester course can read all nine chapters and assign the starred exercises (1.1, 2.1, 3.1, 4.1, 5.1, 6.1, 7.1, 8.1, 9.1). Exercises with an `R` suffix ask for a short reproducible computation; the reference solutions are at the end. The example program uses only the Python standard library and prints expected results.

== Reading by topic

- Floating-point arithmetic, summation, conditioning, backward stability, and dense linear algebra: Higham [H], especially the chapters on floating-point arithmetic, error analysis, linear systems, least squares, and eigenvalue problems.
- Root finding and nonlinear systems: the convergence arguments in Chapter 3 are self-contained; [H] supplies the error-analysis framework used to interpret their computed residuals.
- Interpolation, polynomial approximation, and spectral approximation: Trefethen [T], read alongside the interpolation discussion in Chapter 4.
- Quadrature and numerical differentiation: the formulas and error bounds in Chapter 5 are developed here; [H] is a supplementary source on rounding and stability.
- LU, Cholesky, QR, least squares, and eigenvalue algorithms: Trefethen and Bau [TB] for the algorithmic geometry, supplemented by [H] for backward error.
- Sparse matrices, preconditioning, Krylov methods, and Lanczos: Saad [S], especially its chapters on sparse storage, basic iterations, Krylov methods, and preconditioning.
- ODE integration and stability: LeVeque [L] for time stepping and stability; [H] for the floating-point layer.
- Finite differences, PDE stability and convergence: LeVeque [L]. Finite elements and Galerkin error estimates: Ern and Guermond [EG].

The source list, DOI links, identifiers, and the metadata-verification method are recorded in `textbook/part13/SOURCES.md`; the printed bibliography is Chapter-independent and included in the PDF.

#remark("The boundary with optimization")[
  This Part treats solving $F(x)=0$, not minimizing an objective function. Optimization algorithms, modeling, and Hessian-based minimization theory belong to Part XIV; damping enters here only as a step-acceptance safeguard for Newton's root iteration.
]
