#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Existence and uniqueness theorems rarely hand back a usable number, and replacing a continuous mathematical problem by finite-precision arithmetic introduces an entirely new class of failure modes: catastrophic cancellation, ill-conditioned linear systems, Runge divergence, and unstable time-stepping schemes that amplify tiny rounding errors exponentially. Getting reliable answers on real computers requires a mathematical theory of finite-precision approximation, not just code.

Part XIII frames scientific computing around the fundamental separation between *problem conditioning* (an intrinsic property of the mathematical map) and *algorithmic stability* (measured cleanly through backward error). Across floating-point arithmetic, root finding, interpolation, quadrature, dense and Krylov matrix factorizations, and ODE/PDE discretizations, every method is paired with quantitative error bounds and stability regions.
