#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Dynamical systems <de-solutions-dynamics>

#solution(<de-dyn-ex1>)[
  For $a !=0$, $phi_(t)(a)=a/(1-a t)$, and $phi_(t)(0)=0$. The solution exists until
  the denominator vanishes: forward time is unbounded when $a<=0$ and is
  $t<1/a$ when $a>0$; backward time is analogously restricted for $a<0$.
  Substitution shows
  $ phi_(t)(phi_(s)(a))=a/(1-a(s+t))=phi_(t+s)(a) $
  wherever the intermediate and final solutions exist. Since positive initial data blow up in finite forward time,
  there is no globally defined flow on all of $RR$.
]

#solution(<de-dyn-ex2>)[
  The equilibria solve $x(mu-x)=0$, so they are $0$ and $mu$. At $0$, the
  derivative is $mu$; at $mu$, it is $-mu$. For $mu<0$, zero is stable and $mu$ is
  unstable; for $mu>0$, their stability is exchanged. They cross at $mu=0$,
  giving a transcritical bifurcation (the branches persist rather than being
  created or annihilated as in a saddle-node). At $mu=0$, $x'=-x^2$ is
  nonhyperbolic and one-sided attracting only.
]

#solution(<de-dyn-ex3>)[
  Write the annulus as $r_0<=r<=r_1$. On the outer circle require the radial
  component $dot(r)<=0$, and on the inner circle require $dot(r)>=0$; each
  condition points into or tangent to the annulus. The annulus is compact and
  positively invariant, so every forward trajectory starting in it exists for
  all $t>=0$ and stays in the annulus. With no equilibria, the omega-limit set
  of such a trajectory is a periodic orbit by the planar Poincar#("\u{00E9}")--Bendixson
  theorem, so the annulus contains at least one periodic orbit.
]

#solution(<de-dyn-ex4>)[
  Hamilton's equations are $dot(q)=p/m$ and $dot(p)=-V'(q)$. Hence
  $ dot(H)=V'(q)p/m+(p/m)(-V'(q))=0. $
  If a damping term $-c p$ (with $c>0$ and $m>0$) is added to $dot(p)$, then
  $dot(H)=-c p^2/m<=0$; mechanical energy is nonincreasing instead of conserved
  (and strictly decreases whenever $p != 0$).
]

#solution(<de-dyn-ex5>)[
  Both vector fields have derivative zero at the equilibrium, so the
  linearization is $x'=0$ and says neither stable nor unstable. In $x'=x^2$,
  every positive initial value moves away from zero and blows up at $1/x_0$,
  so zero is unstable. In $x'=-x^3$, every solution tends to zero, so zero is
  asymptotically stable. The nonlinear terms decide what the common zero
  linearization cannot.
]