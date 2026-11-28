#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Scales and uniformity

#solution(<am15-u1-exer-scale>)[
  From largest to smallest the order is
  $ epsilon, quad epsilon^(3/2), quad epsilon^2 log(1/epsilon), quad epsilon^2. $
  Indeed,
  $
    epsilon^(3/2)/epsilon=epsilon^(1/2)->0,
  $
  $
    epsilon^2 log(1/epsilon)/epsilon^(3/2)=epsilon^(1/2)log(1/epsilon)->0,
  $
  and
  $
    epsilon^2/(epsilon^2 log(1/epsilon))=1/log(1/epsilon)->0.
  $
]

#solution(<am15-u1-exer-factorial>)[
  Integrating the finite geometric identity gives
  $ |R_(N)(epsilon)|<=epsilon^(N+1) integral_0^infinity e^(-t)t^(N+1) dif t=(N+1)!epsilon^(N+1), $
  so the fixed-order remainder is $O(epsilon^(N+1))$. The infinite series does not converge for any $epsilon>0$: the ratio of successive term magnitudes is $(n+1)epsilon$, which eventually exceeds one. A Poincar#("\u{00E9}") expansion requires these fixed-order remainder estimates, not convergence of the infinite series.
]

#solution(<am15-u1-exer-uniform>)[
  On $0<=x<=M$, the bound is:
  $
    |e^(-epsilon x)-1| &= 1-e^(-epsilon x) \
    &<= epsilon x \
    &<= epsilon M.
  $
  So convergence is uniform. On the unbounded half-line choose $x(epsilon)=1/epsilon$; then $|e^(-epsilon x)-1|=1-e^(-1)$, which does not tend to zero.
]