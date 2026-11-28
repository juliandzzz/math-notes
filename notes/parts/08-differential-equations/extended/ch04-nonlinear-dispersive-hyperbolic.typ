#import "/notes/common/template.typ": definition, theorem, example, exercise, proof, remark

= Nonlinear Hyperbolic and Dispersive Methods <de-extD-title>

For scalar conservation laws, classical characteristic solutions can break down as characteristics compress. After breakdown, weak continuations require entropy inequalities to restore uniqueness. In free Schr#("\u{00F6}")dinger evolution, phase oscillation gives $L^infinity$ decay for integrable initial data, while square-integrable data have conserved $L^2$ norm. Below, the shock jump condition, the entropy test, and the free $RR^3$ Schr#("\u{00F6}")dinger kernel are derived directly. Kru#("\u{017E}")kov's scalar entropy well-posedness theorem and the endpoint Strichartz estimate are cited with their hypotheses and target spaces.

== Characteristics, compression, and shock formation <de-extD-characteristics>

Consider the scalar conservation law

$ u_t+partial_x f(u)=0, quad u(x,0)=u_0(x), $

with $f in C^2$. As long as a classical solution exists, the chain rule gives $u_t+f'(u)u_x=0$. Along $x'(t)=f'(u)$, the value $u$ is constant, so the characteristic map and its Jacobian are

$ x(t;xi)=xi+t f'(u_0(xi)), quad partial_xi x=1+t f''(u_0(xi))u'_0(xi). $

Where this map is invertible, $u(x(t;xi),t)=u_0(xi)$ and

$ u_(x)(x(t;xi),t)=(u'_0(xi))/(1+t f''(u_0(xi))u'_0(xi)). $

Suppose $u_0 in C_b^1(RR)$ and $f in C^2$. Then $f'$ is bounded on the range of $u_0$, so $xi |-> x(t;xi)$ is proper. If $a(xi)=f''(u_0(xi))u'_0(xi)>=0$ everywhere, then $partial_xi x>=1$ and the classical $C^1$ solution exists globally for $t>=0$. If instead $a(xi)$ attains a negative minimum $-m<0$, then $partial_xi x>=1-t m>0$ everywhere for $0<=t<1/m$. Properness and this bound make the map a global $C^1$ diffeomorphism until $t_*=1/m$. At any minimizing label the denominator tends to zero as $t$ approaches $t_*$ from below and the numerator is nonzero, so $u_x$ blows up while $norm(u(dot.op,t))_(L^infinity)=norm(u_0)_(L^infinity)$. For $f''>0$, negative initial slope compresses characteristics and positive slope spreads them.

#example("Burgers compression and expansion")[For Burgers' flux $f(u)=u^2/2$, characteristics have speed $u_0(xi)$. If $u_0(xi)=-tanh(xi)$, then $x=xi-tanh(xi)t$ and $u_x=-(sech^2(xi))/(1-t sech^2(xi))$. The first gradient blow-up is at $(xi,t)=(0,1)$. By contrast, increasing initial data has $u'_0>=0$, so its characteristic Jacobian is at least one and this mechanism causes no forward crossing.]

== Weak shocks and entropy selection <de-extD-entropy>

A bounded function with a moving jump can still solve the conservation law distributionally. Let the jump travel at speed $s$ with left and right states $u_L,u_R$. Substituting the piecewise constant profile into the distributional equation gives the Rankine--Hugoniot condition

$ s(u_R-u_L)=f(u_R)-f(u_L). $

For Burgers this is $s=(u_L+u_R)/2$ when $u_L!=u_R$. The condition cancels the delta mass supported on the jump curve, but because it is symmetric under swapping $u_L$ and $u_R$ it accepts both compressive and expansion shocks.

For a smooth convex entropy $eta$, define its entropy flux $q$ by $q'(u)=eta'(u)f'(u)$. Smooth solutions satisfy $eta(u)_t+q(u)_x=0$. Across a weak shock, the distributional entropy production is $[q]-s[eta]$, where $[h]=h(u_R)-h(u_L)$. Entropy admissibility requires it to be nonpositive for every convex entropy pair. For scalar conservation laws, the equivalent Kru#("\u{017E}")kov family is

$ eta_(k)(u)=|u-k|, quad q_(k)(u)=cases(f(k)-f(u) & quad u<k, 0 & quad u=k, f(u)-f(k) & quad u>k), quad k in RR, $

with inequalities $partial_t eta_(k)(u)+partial_x q_(k)(u)<=0$ in distributions. These inequalities distinguish compressive shocks from expansion shocks; they are not classical equations at the jump.

#example("Burgers shock orientation")[For $f(u)=u^2/2$, take states $u_L=1$, $u_R=-1$. The Rankine--Hugoniot speed is zero. With $eta(u)=u^2/2$ and $q(u)=u^3/3$, one has $[q]-s[eta]=-2/3<=0$, consistent with an entropy shock. Reversing the states keeps the speed zero but gives $[q]-s[eta]=2/3>0$, so the expansion shock violates the entropy inequality.]

#example("Burgers rarefaction fan")[
  For Burgers' equation $u_t+(u^2/2)_x=0$ with Riemann data $u_0(x)=u_L$ for $x<0$
  and $u_0(x)=u_R$ for $x>0$, where $u_L<u_R$, the entropy solution for $t>0$ is

  $ u(x,t)=cases(u_L & quad x/t<=u_L, x/t & quad u_L<x/t<u_R, u_R & quad x/t>=u_R), quad t>0. $

  Because nonconstant Riemann data do not lie in $L^1(RR)$, admissibility is verified directly by
  sectorwise substitution and the entropy condition: on each of the three open regions $x/t<u_L$,
  $u_L<x/t<u_R$, and $x/t>u_R$, $u$ is smooth and satisfies $u_t+u u_x=0$ (so
  $partial_t eta_(k)(u)+partial_x q_(k)(u)=0$ away from lines where $u=k$), while $u$ matches
  continuously across the rays $x=u_L t$ and $x=u_R t$ (and $eta_(k)(u), q_(k)(u)$ are continuous
  even where $u$ crosses $k$). Piecewise integration by parts gives $partial_t u+partial_x (u^2/2)=0$
  and $partial_t eta_(k)(u)+partial_x q_(k)(u)<=0$ (in fact $=0$) in distributions on
  $RR times (0,infinity)$ for every $k in RR$, with $u(dot.op,t)->u_0$ in $L_("loc")^1(RR)$ as
  $t arrow.b 0$.
] <de-extD-example-rarefaction>

#theorem("Scalar entropy solution theorem (cited)")[For $u_0 in L^(infinity)(RR)$ and a flux $f in C^1(RR)$, the scalar Cauchy problem has a unique bounded entropy solution on each finite time interval, with a representative continuous into $L_("loc")^1(RR)$ up to the initial trace $u_0$. The solution stays within the essential range bounds of its initial data. For two such solutions $u,v$ with initial data $u_0,v_0$, write $K=max(norm(u_0)_(L^infinity),norm(v_0)_(L^infinity))$ and $M=sup_(|w|<=K)|f'(w)|$. Then local finite-speed comparison holds:

$ integral_(-R)^R |u(x,t)-v(x,t)| dif x <= integral_(-R-M t)^(R+M t) |u_0(x)-v_0(x)| dif x quad (R>0, t>=0). $

In particular, when $u_0-v_0 in L^1(RR)$, letting $R->infinity$ gives the global contraction

$ norm(u(t)-v(t))_(L^1(RR))<=norm(u_0-v_0)_(L^1(RR)). $

This theorem is cited, not proved here; see Evans [6, Ch. 9] and Strauss [7, Ch. 1].]

The bounded-data local $L^1$ comparison establishes uniqueness for non-$L^1$ Riemann data such as the
shock and rarefaction fan above, while for $L^1(RR) inter L^(infinity)(RR)$ data the entropy condition
restores global-in-time uniqueness and $L^1(RR)$-contractive continuous dependence within bounded scalar solutions, without asserting that every distributional solution is admissible or that the entropy solution stays classically differentiable. For systems of conservation laws, entropy admissibility and uniqueness do not follow from this scalar theorem.

== Dispersion and Strichartz estimates <de-extD-dispersion>

The free Schr#("\u{00F6}")dinger equation in $RR^3$ is

$ i partial_t psi+Delta psi=0, quad psi(x,0)=psi_0(x). $

For Schwartz initial data, Fourier inversion gives $psi(t)=e^(i t Delta)psi_0$. For $t!=0$, the Gaussian Fourier integral yields the kernel representation

$ (e^(i t Delta)psi_0)(x)=(4 pi i t)^(-3/2)integral_(RR^3) exp(i|x-y|^2/(4t)) psi_0(y)d y. $

Taking absolute values proves the dispersive estimate

$ norm(e^(i t Delta)psi_0)_(L^(infinity)(RR^3))<=(4 pi|t|)^(-3/2)norm(psi_0)_(L^1(RR^3)), quad t!=0. $

Plancherel's theorem also gives $norm(e^(i t Delta)psi_0)_2=norm(psi_0)_2$ for all $t in RR$, making $e^(i t Delta)$ a global unitary group on $L^2(RR^3)$, while for $L^1(RR^3)$ data the kernel bound trades spatial integrability for pointwise $L^infinity$ decay at rate $|t|^(-3/2)$. The kernel formula is derived on Schwartz functions and the $L^1->L^infinity$ bound extends by density. Unlike the wave kernel, this kernel is nonzero everywhere in $RR^3$ for $t!=0$, so the Schr#("\u{00F6}")dinger flow has infinite propagation speed.

A stronger space-time consequence is the Strichartz estimate

$ norm(e^(i t Delta)psi_0)_(L_t^2 L_x^6(RR times RR^3))<=C norm(psi_0)_(L^2(RR^3)). $

This three-dimensional endpoint admissible estimate is cited without proof [21, Ch. 2]. Unlike the $L^1->L^infinity$ decay bound, it requires only the conserved $L^2(RR^3)$ norm of $psi_0$ yet gains $L^6$ spatial integrability when averaged in $L^2$ over $t in RR$. Such mixed norms can be used in fixed-point arguments when the nonlinear estimates close.

For a semilinear equation such as $i psi_t+Delta psi=N(psi)$, sufficiently regular solutions satisfy the Duhamel identity

$ psi(t)=e^(i t Delta)psi_0-i integral_0^t e^(i (t-s) Delta)N(psi(s))d s. $

This identity follows by differentiating $e^(-i t Delta)psi(t)$ for smooth solutions and integrating from $0$ to $t$.

#theorem("Inhomogeneous endpoint Strichartz estimate")[
  Let $I$ be a time interval with left endpoint $t_0$, and let
  $F in L_t^2(I;L_x^(6/5)(RR^3))$. The retarded Duhamel operator satisfies

  $ norm(integral_(t_0)^t e^(i(t-s)Delta)F(s) d s)_(L_t^(infinity)(I;L_x^2) inter L_t^2(I;L_x^6)) \
    <= C norm(F)_(L_t^2(I;L_x^(6/5))). $

  For general $F$ in the stated mixed space the operator is understood by continuous extension from smooth sources; the integral need not be a Bochner integral in $L_x^2$ as written.

  This endpoint inhomogeneous estimate is cited, not proved; see Tao [21, Chapter 2].
] <de-extD-thm-inhom-strichartz>

A local theory at lower regularity seeks a function space in which the Strichartz estimates control the integral map and the difference of two such maps. The exact nonlinear theorem depends on the nonlinearity, dimension, scaling, and chosen data space; no general local- or global-existence claim is made here. See Tao [21, Chs. 2--3] for linear dispersive estimates and their use in semilinear dispersive equations.

#remark("Method and scope")[
Characteristics track pointwise transport before crossing; entropy inequalities select weak continuations after crossing. Dispersive estimates instead exploit oscillatory cancellation and time-space integrability. These are distinct mechanisms: the $L^1->L^infinity$ bound does not by itself prove nonlinear well-posedness, and an entropy solution theorem for a scalar conservation law says nothing about Schr#("\u{00F6}")dinger dynamics. The calculations above are for a one-dimensional scalar conservation law and the free constant-coefficient Schr#("\u{00F6}")dinger operator on $RR^3$; boundaries, variable coefficients, systems, and stronger nonlinear conclusions require additional theory.]

== Exercises <de-extD-exercises>

#exercise("General shock speed")[For Burgers' equation with constant states $u_L>u_R$, derive the shock speed from the Rankine--Hugoniot condition and verify entropy admissibility for convex entropies, including the Kru#("\u{017E}")kov family. What feature of the states expresses compression?] <de-extD-ex-shock-entropy>

#exercise("Time of gradient blow-up")[For a smooth convex flux and an initial profile with $min_xi f''(u_0(xi))u'_0(xi)<0$ attained, derive the first candidate crossing time. Explain why a vanishing Jacobian invalidates the classical characteristic formula even if $u$ stays bounded.] <de-extD-ex-gradient-blowup>

#exercise("Scaling of the space-time estimate")[Use the Schr#("\u{00F6}")dinger scaling $psi_(lambda)(x,t)=lambda^(3/2)psi(lambda x,lambda^2 t)$ to check the scale relation $2/q+3/r=3/2$ for the $L_t^q L_x^r$ norms. Verify that $(q,r)=(2,6)$ satisfies it.] <de-extD-ex-schr-scaling>

#exercise("Duhamel and a nonlinear estimate")[Derive the Duhamel identity for a smooth solution of $i psi_t+Delta psi=N(psi)$. List the estimates on $N$ and the time-space norm that a contraction argument would need before it could prove local well-posedness.] <de-extD-ex-duhamel>
