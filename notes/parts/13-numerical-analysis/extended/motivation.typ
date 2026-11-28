#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Part XIII's Core chapters establish floating-point error analysis, conditioning, quadrature, dense and Krylov linear algebra, and classical ODE/PDE discretizations, yet large-scale scientific computing faces regimes where standard deterministic schemes fail or stall. High-dimensional integrals and long-time Hamiltonian dynamics require Monte Carlo sampling, symplectic structure preservation, and multiscale coupling; electromagnetic and fluid PDEs suffer spurious modes unless finite elements preserve the underlying de Rham cohomology; and massive data matrices and ill-posed inverse problems demand randomized sketching, preconditioning, and regularization.

These three Extended Notes carry Part XIII's quantitative error-and-stability discipline into those modern computational frontiers. Note 1 treats computational physics through Monte Carlo/MCMC sampling, symplectic integrators, and multiscale methods; Note 2 develops finite element exterior calculus (discrete de Rham complexes, Whitney forms, Hodge Laplacians, and inf-sup stability); and Note 3 develops randomized numerical linear algebra, sketching, Krylov preconditioning, and Tikhonov regularization for inverse problems.
