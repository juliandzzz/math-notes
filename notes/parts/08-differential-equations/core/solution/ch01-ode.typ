#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

These solutions spell out the main estimates and calculations. Exercises not
listed here remain for independent work; an omitted answer is not an assertion
that no further hypotheses are needed.

== ODEs <de-solutions-ode>

#solution(<de-ode-ex1>)[
  The fixed-point map is
  $ (T x)(t)=integral_0^t (s+x(s)) dif s . $
  Because $f(t,x)=t+x$ is defined on all of $RR^2$, $T$ maps the entire Banach
  space $C([-h,h])$ into itself with no state-ball restriction. For
  $x,y in C([-h,h])$, $norm(T x-T y)_infinity <= h norm(x-y)_infinity$, so it is a
  contraction in the supremum norm if $h<1$.
  Starting at $x_0=0$ gives
  $ x_1(t)=integral_0^t s dif s=t^2/2, $
  then
  $ x_2(t)=integral_0^t (s+s^2/2) dif s=t^2/2+t^3/6. $
]

#solution(<de-ode-ex2>)[
  On $0<=t<=a$, both $x_a$ and its derivative are zero. For $t>=a$,
  $ x'_(a)(t)=(t-a)/2=sqrt((t-a)^2/4)=sqrt(abs(x_(a)(t))). $
  At $t=a$ the one-sided derivatives agree and equal zero, so the function is $C^1$ and solves the IVP.
  The Lipschitz quotient at zero is
  $ |sqrt(h)-sqrt(0)|/|h-0|=1/sqrt(h), $
  unbounded as $h arrow.b 0$.
]

#solution(<de-ode-ex3>)[
  An integrating factor gives
  $ x(t)=e^(-2t) integral_0^t e^(3s) dif s=(e^t-e^(-2t))/3. $
  The homogeneous solution is $C e^(-2t)$; its only equilibrium is zero and
  every homogeneous trajectory tends exponentially to it.
]

#solution(<de-ode-ex4>)[
  Set $V(x,y)=2x^2+y^2/2$. Then
  $ dot(V)=4 x y + y (-4 x)=0, $
  so every level curve $2x^2+y^2/2=E>0$ is an invariant ellipse around the origin. These curves
  remain inside arbitrarily small balls around $(0,0)$ when $E$ is sufficiently
  small, proving Lyapunov stability. Since a trajectory starting on
  $2x^2+y^2/2=E>0$ stays on that ellipse at a positive distance from the
  origin, no nonzero trajectory converges to $(0,0)$, so the origin is not
  attractive and hence not asymptotically stable.
]

#solution(<de-ode-ex5>)[
  $dot(V)=x dot(x)=-x^4<0$ for $x !=0$, and $V=x^2/2$ is positive definite
  and proper. The direct Lyapunov theorem gives global asymptotic stability; the
  scalar solution is $x(t)=x_0/sqrt(1+2x_0^2t)$ for $t>=0$. Its linearization is
  $x'=0$ because $F'(0)=0$, so the linear theorem is inconclusive.
]
