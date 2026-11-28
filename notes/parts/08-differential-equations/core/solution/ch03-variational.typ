#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Calculus of variations <de-solutions-variational>

#solution(<de-var-ex-01>)[
  For $L(y,v)=v^2/2+V(y)$, the Euler--Lagrange equation is
  $V'(y)-y''=0$, or $y''=V'(y)$. Replacing $+V$ by $-V$ changes this to
  $y''=-V'(y)$. It suffices that $V$ be $C^1$ for the equation and that the
  candidate path be $C^2$; the classical first-variation derivation assumes the
  stated endpoint conditions.
]

#solution(<de-var-ex-02>)[
  Here $L_v=y'$ and the endpoint cost is
  $ Psi=alpha y(a)^2/2+beta (y(b)-c)^2/2. $
  The Euler--Lagrange equation is $y''=0$.
  The natural conditions are $y'(a)=alpha y(a)$ and
  $y'(b)=-beta (y(b)-c)$. If $alpha=0$, the left endpoint has zero slope; if $beta=0$,
  the right endpoint has zero slope. These are the free-endpoint conditions
  arising because no endpoint penalty remains there.
]

#solution(<de-var-ex-03>)[
  The augmented Lagrangian is $L_(lambda)(y,v)=v^2/2+lambda y$. Its equation is
  $y''=lambda$, hence $y(t)=lambda(t^2-t)/2$ after imposing zero endpoints. The integral
  constraint gives $lambda=-12M$ and therefore $y(t)=6M t(1-t)$. The derivative of
  the constraint on the admissible variation space is
  $ K'[y](eta)=integral_0^1 eta(t)d t, $
  which is nonzero (take $eta=t(1-t)$), so the
  regular constraint qualification holds. Strict convexity of the Dirichlet
  energy gives the unique minimizer.
]

#solution(<de-var-ex-06>)[
  Reachability requires and suffices that $|x_1-x_0|<=U T$, since
  $
    x_1-x_0=integral_0^T u(t)d t.
  $

  Cauchy--Schwarz gives
  $ integral_0^T u^2/2 d t >= (x_1-x_0)^2/(2T), $
  with equality exactly when
  $u$ is constant almost everywhere. The constant $(x_1-x_0)/T$ satisfies the
  bound precisely in the reachable case. Under the minimization convention the
  Hamiltonian is $H=p u+u^2/2$, so the pointwise minimizer is the projection of
  $-p$ onto $[-U,U]$; the constant costate and endpoint displacement yield this
  same control.
]

#solution(<de-var-ex-07>)[
  The Euler--Lagrange equation is $y''+c y=0$. With zero endpoint values, the
  only stationary path is zero unless $c=k^2 pi^2$ for a positive integer $k$;
  at resonance the stationary paths are $A sin(k pi t)$. For the direction
  $eta_j=sin(j pi t)$, the second variation is
  $ delta^2J(eta_j,eta_j)=(j^2 pi^2-c)/2. $
  Thus for $c<pi^2$ the zero path is the strict
  minimizer; at $c=pi^2$ every multiple of $sin(pi t)$ is a minimizer; for
  $c>pi^2$ there are both negative and positive directions, so each stationary
  path is a saddle. In this quadratic example the eigenmodes fully expose the
  second variation: because $J$ is purely quadratic and the sine modes
  diagonalize $delta^2 J$ on the admissible space, their signs decide global
  minimality or saddle behavior here. For a general nonquadratic functional, a
  nonnegative second variation is only a necessary condition and does not
  control higher-order terms or global behavior.
]