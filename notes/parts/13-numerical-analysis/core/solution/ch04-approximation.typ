#import "/notes/common/template.typ": solution

== Chapter 4

*4.1.* $p_1(x)=f_0(x_1-x)/(x_1-x_0)+f_1(x-x_0)/(x_1-x_0)$. At $x=x_0$, the first basis factor is 1 and the second 0; at $x=x_1$ the roles reverse. Distinct nodes make denominators nonzero and are necessary for two independently prescribed values.

*4.2.* The remainder is $f''(xi)(x-x_0)(x-x_1)/2$. Here $max|f''|<=e$ and $|x(x-1)|<=1/4$ on $[0,1]$, so $|f-p_1|<=e/8$ uniformly.

*4.3.* If the abscissas are distinct, the degree-29 interpolant exactly fits noisy observations and can oscillate between nodes. Data noise, approximation bias, interpolation growth, basis conditioning, and rounding are distinct. A lower-degree least-squares fit need not match every noisy fluctuation; a basis orthonormal for the discrete sample inner product makes its full-rank design well-conditioned.
