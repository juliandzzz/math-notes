#import "/notes/common/template.typ": solution

#solution(<cha-ex-heat-torus>)[For each $k in ZZ$ and $t >= 0$,
$ c_k (u(t)) = e^(-4 pi^2 t k^2) c_k (f) . $
Whenever $0 <= s <= t$, monotonicity of the exponential and $8 pi^2 k^2 >= 0$ give
$ e^(-8 pi^2 t k^2) |c_k (f)|^2 <= e^(-8 pi^2 s k^2) |c_k (f)|^2 $
termwise (with equality at $k = 0$, leaving the zero-frequency mode $c_0 (u(t)) = c_0 (f)$
constant). Summing over $k in ZZ$ and applying Parseval yields
$
  norm(u(t))_2^2
  &= sum_(k in ZZ) e^(-8 pi^2 t k^2) |c_k (f)|^2 \
  &<= sum_(k in ZZ) e^(-8 pi^2 s k^2) |c_k (f)|^2 = norm(u(s))_2^2,
$
so $t |-> norm(u(t))_2$ is nonincreasing in time.]

#solution(<cha-ex-poisson-torus>)[Set $c_0(u)=0$ and, for $k !=0$, set
$ c_k (u)=(c_k (f))/(4 pi^2|k|^2) . $
Since $f$ is a mean-zero trigonometric polynomial, this defines a mean-zero trigonometric polynomial and $-Delta u=f$ termwise.]
