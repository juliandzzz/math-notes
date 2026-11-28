#import "/notes/common/template.typ": solution

== Chapter 7

*7.1.* The characteristic polynomial is $(1-lambda)^2-M epsilon$, so $lambda=1 plus.minus sqrt(M epsilon)$. The perturbation changes the lower-left entry of the unperturbed upper-triangular Jordan matrix; that matrix is nonnormal, so the normal-matrix theorem does not apply.

*7.2.* Let $m(z)$ be the minimal polynomial of $r_0$ with respect to $A$ (so $m(A) r_0 = 0$ and its degree $d$ is minimal, hence $d <= n$ by Cayley--Hamilton; the same argument also applies to the minimal polynomial of $A$). Because $A$ is nonsingular, $m(0) != 0$ (otherwise $m(z) = z q(z)$ with $A q(A) r_0 = 0$ would force $q(A) r_0 = 0$, contradicting minimality). Writing $m(z) = m(0) + z q(z)$ with $deg(q) = d - 1 <= n - 1$, $m(A) r_0 = 0$ gives $A^(-1) r_0 = -(q(A) r_0) / m(0) in K_d (A, r_0) subset.eq K_n (A, r_0)$. Thus the exact correction $x^* - x_0 = A^(-1) r_0$ lies in $K_d (A, r_0)$ (even when $K_d$ is a proper subspace of $RR^n$), so minimizing the Euclidean residual over $x_0 + K_m (A, r_0)$ reaches zero residual by step $d <= n$. Practical solvers stop early when the tolerance is met, may use restarted spaces, and pay a rising orthogonalization cost; roundoff changes the exact-arithmetic argument.

*7.3.* The factor is $(3-1)/(3+1)=1/2$. It is at most $10^(-2)$ after 7 steps because $(1/2)^7=1/128 approx 0.0078$; including the theorem's leading 2 requires one more step for a bound below $10^(-2)$.