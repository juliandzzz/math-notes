#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

These worked answers accompany the Extended Notes. The elementary kernel and energy calculations are derived directly; abstract existence and dispersive results retain the proof status stated in these notes.

== Fundamental solutions and Green functions

#solution(<de-extA-ex-planar-flux>)[
  For $r>0$, $partial_r Phi_2=-1/(2 pi r)$. The flux of $-gradient Phi_2$ through a circle of radius $r$ is $-2 pi r partial_r Phi_2=1$, which fixes the coefficient of the point mass at the origin. Local integrability follows from

  $
    integral_0^rho |log(r)| r dif r<infinity.
  $
]

#solution(<de-extA-ex-heat-source>)[
  Write the Duhamel integral as

  $
    u(t)=integral_0^t K_(kappa)(dot.op, t-s) * F(s) dif s.
  $

  Because $partial_t K_(kappa)(dot.op, t-s)$ has $L^1(RR^d)$ norm growing like $(t-s)^(-1)$, which is not integrable near $s=t$, fix $t>0$ and truncate to $0<epsilon<t$:

  $
    u_(epsilon)(t)=integral_0^(t-epsilon) K_(kappa)(dot.op, t-s) * F(s) dif s.
  $

  On $[0, t-epsilon]$, we have $t-s>=epsilon>0$, so $K_kappa$ and its derivatives are smooth and bounded, allowing differentiation under the integral sign:

  $
    partial_t u_(epsilon)(t) = K_(kappa)(dot.op, epsilon) * F(t-epsilon) + integral_0^(t-epsilon) (partial_t K_(kappa)(dot.op, t-s)) * F(s) dif s.
  $

  For $t-s>=epsilon>0$, $partial_t K_kappa = kappa Delta K_kappa$; integrating by parts in space inside the convolution transfers the Laplacian onto the smooth compactly supported source $F(s)$:

  $
    (partial_t K_(kappa)(dot.op, t-s)) * F(s) &= kappa (Delta K_(kappa)(dot.op, t-s)) * F(s) \
    &= kappa K_(kappa)(dot.op, t-s) * (Delta F(s)).
  $

  Since $norm(K_(kappa)(dot.op, t-s))_(L^1)=1$, the integrand is bounded by $kappa norm(Delta F(s))_(L^infinity)$, removing the singularity near $s=t$. On compact time intervals in $(0,infinity)$, $u_epsilon->u$ in the uniform norm, and the derivatives converge uniformly as well: $K_(kappa)(dot.op, epsilon)*F(t-epsilon)->F(t)$ by the heat approximate-identity limit and uniform continuity of $F$, while the omitted integral has length $epsilon$ and bounded integrand. The uniform derivative limit therefore gives

  $
    u_(t)(t) = F(t) + kappa integral_0^t K_(kappa)(dot.op, t-s) * Delta F(s) dif s.
  $

  Differentiating $u(t)$ in space puts derivatives directly onto $F(s)$, giving

  $
    kappa Delta u(t)=kappa integral_0^t K_(kappa)(dot.op, t-s) * Delta F(s) dif s,
  $

  so $u_t-kappa Delta u=F$. Finally, $norm(u(t))_(L^infinity)<=integral_0^t norm(F(s))_(L^infinity) dif s -> 0$ as $t arrow.b 0$, giving zero initial data.
]

#solution(<de-extA-ex-interval-green>)[
  Put $k=sqrt(alpha)$. The left and right homogeneous solutions are $sinh(k x)$ and $sinh(k(L-x))$. Their Green kernel is
  $ G(x,y)=frac(sinh(k min(x,y)) sinh(k(L-max(x,y))), k sinh(k L)). $
  It is continuous, vanishes at the endpoints, and its $x$-derivative jump at $x=y$ is $-1$, so $-partial_x^2 G + alpha G=delta_y$. As $k arrow.b 0$, using $sinh(k s)~k s$ gives $G(x,y)->(min(x,y)(L-max(x,y)))/L$, the kernel for $alpha=0$.
]
