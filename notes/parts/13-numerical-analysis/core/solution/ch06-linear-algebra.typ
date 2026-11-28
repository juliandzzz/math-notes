#import "/notes/common/template.typ": solution

== Chapter 6

*6.1.* $kappa_2(A^T A)=kappa_2(A)^2=10^(10)$. With a zero residual, the first-order relative amplification from forming and solving the normal equations can reach the scale $10^(10)$ rather than $10^5$, a difference of five decimal orders. For nonzero residuals the original least-squares problem can itself have sensitivity on the $kappa_2(A)^2$ scale.

*6.2.* $rho(B)=2$, so the fixed-point iteration is not convergent for every start; the second component of the error doubles in magnitude. The finite-dimensional criterion is $rho(B)<1$.

*6.3.* The relative residuals are $10^(-8)/10^(-7)=10^(-1)$ and $10^(-8)/10^8=10^(-16)$. A raw residual has no scale-independent meaning.
