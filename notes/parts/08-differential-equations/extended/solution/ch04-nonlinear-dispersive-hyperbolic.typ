#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Nonlinear, dispersive, and hyperbolic methods

#solution(<de-extD-ex-shock-entropy>)[
  Rankine--Hugoniot gives $s=(u_L+u_R)/2$. For a smooth convex entropy $eta$ with $q'(u)=u eta'(u)$, the entropy production is
  $ [q]-s[eta]=integral_(u_L)^(u_R) (u-s) eta'(u) dif u. $
  When $u_L>u_R$, write $d=u_L-u_R$ and pair points $s plus.minus v$ to obtain
  $ [q]-s[eta]=-integral_0^(d/2) v (eta'(s+v)-eta'(s-v))dif v<=0, $
  since $eta'$ is nondecreasing. This also yields the Kru#("\u{017E}")kov inequalities: the same integral uses the a.e. derivative $eta_k'(u)=op("sgn")(u-k)$, which is nondecreasing, and $q_k'(u)=u eta_k'(u)$ a.e. The strict ordering $u_L>s>u_R$ means characteristics from both sides enter the shock. Reversing distinct states gives positive production for $eta(u)=u^2/2$, so the expansion shock is not admissible.
]

#solution(<de-extD-ex-gradient-blowup>)[
  With $a(xi)=f''(u_0(xi))u'_0(xi)$, the characteristic Jacobian is $1+t a(xi)$. If the attained minimum is $-m<0$, the first zero occurs at $t_*=1/m=-1/min_xi a(xi)$. Along a minimizing label the numerator $u'_0(xi)$ is nonzero, whereas the denominator of the gradient formula tends to zero as $t$ approaches $t_*$ from below. The classical gradient blows up even though $u$ itself stays equal to its initial value along each characteristic.
]

#solution(<de-extD-ex-schr-scaling>)[
  Under $psi_(lambda)(x,t)=lambda^(3/2) psi(lambda x,lambda^2 t)$, the mixed norm scales by $lambda^(3/2-3/r-2/q)$. Scale invariance therefore requires $2/q+3/r=3/2$, and $(q,r)=(2,6)$ satisfies this relation. This scaling check is necessary for the stated homogeneous estimate but is not its proof.
]

#solution(<de-extD-ex-duhamel>)[
  Rewrite the equation as $partial_t psi=i Delta psi-i N(psi)$ and differentiate $e^(-i t Delta)psi(t)$. Integrating from zero to $t$ gives
  $ psi(t)=e^(i t Delta)psi_0-i integral_0^t e^(i (t-s) Delta) N(psi(s))dif s. $
  A contraction argument needs a linear homogeneous and inhomogeneous Strichartz estimate, a time-space norm in which the Duhamel map is bounded, and a local Lipschitz estimate for $N(u)-N(v)$ in the corresponding dual norm. The exponents and differentiability requirements depend on the specific nonlinearity; the identity alone is not a well-posedness theorem.
]
