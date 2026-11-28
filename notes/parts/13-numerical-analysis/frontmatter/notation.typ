#import "/notes/common/template.typ": part-opening
#part-opening([Notation and computational conventions]) <na-notation>

Unless noted otherwise, vectors use the Euclidean norm and matrices the induced 2-norm; subscripts identify another norm. The scalar unit roundoff is denoted by $u$, not machine epsilon. Bounds that use the standard model assume finite, normal results and a correctly rounded basic operation; overflow, underflow, exceptional values, and non-IEEE hardware need separate treatment.

- $x^*$ is an exact solution; $hat(x)$ is a computed approximation. Forward error is measured between these values.
- $r = b - A hat(x)$ is the residual of a computed linear-system solution; $norm(A)$ is an induced operator norm unless specified otherwise.
- $kappa(A) = norm(A) norm(A^(-1))$ for nonsingular $A$. The condition number of a problem is relative to the stated input and output norms.
- $h$ is a spatial, quadrature, or integrator step; $k$ is also used for a time step in the core ODE/PDE chapters; $n$ is a problem size, with local meaning stated as needed.
- $O(h^p)$ is an asymptotic statement as $h -> 0$ with all other hypotheses fixed. It does not promise a useful bound at a particular non-asymptotic step.
- In PDE examples, homogeneous Dirichlet boundary data are imposed where shown. In finite elements, $V = H_0^1(Omega)$ for the model Poisson problem.

We distinguish machine *epsilon*, the gap between 1 and the next larger representable number (binary64: $2^(-52)$), from *unit roundoff*, half that gap under round-to-nearest (binary64: $u = 2^(-53)$). The exact meanings can vary by software API, so a report should name its convention.
