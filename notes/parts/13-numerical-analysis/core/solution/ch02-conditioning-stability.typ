#import "/notes/common/template.typ": solution

== Chapter 2

*2.1.* $norm(r)_2=10^(-12)$ and $norm(b)_2=sqrt(1+10^(-16))approx 1$, so the relative residual is about $10^(-12)$. Here $kappa_2(A)=10^8$, giving a forward bound about $10^(-4)$. In general, the actual error can be much smaller when a residual aligns with a favorable singular-vector direction, because the normwise condition bound is worst-case.

*2.2.* Direct substitution gives $A(1,1)^T=(2,2+epsilon)^T$. If the second component of $b$ is perturbed by $delta$, subtracting the first equation from the second gives $epsilon x_2=epsilon+delta$, hence $x_2=1+delta/epsilon$. A perturbation $delta$ comparable to $epsilon$ changes the solution by order one.

*2.3.* The raw residual norm without the right-hand-side scale gives no relative bound. If the relative residual were $10^(-14)$ and $kappa approx 10^(12)$, the bound would still be about $10^(-2)$, not $10^(-14)$. Assessing forward accuracy requires a scaled residual or backward error and a compatible condition estimate.
