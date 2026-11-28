#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Mathematical Fluid Dynamics: Euler, Navier--Stokes, Convex Integration, and Arnold Geometry <p8-note-fluid-dynamics>

The core PDE chapter (#part-ref(<de-pde-weak>, [Part VIII, Chapter 4])) introduced transport along characteristics, linear diffusion, and distributional solutions, while earlier Extended Notes developed energy methods for hyperbolic and dispersive PDEs (#part-ref(<de-extC-title>, [Part VIII, Extended Note 3])). Incompressible fluid mechanics fuses all of these mechanisms into a single nonlocal, geometrically constrained nonlinear evolution: the convective nonlinearity $(u dot.c nabla) u$ transfers energy across spatial scales, while the incompressibility constraint $op("div") u = 0$ generates an instantaneous elliptic pressure field. This note develops four pillars of modern mathematical hydrodynamics: *vorticity dynamics and 2D/3D Euler well-posedness* (Kelvin circulation, Beale--Kato--Majda, and Yudovich), *viscous Navier--Stokes theory* (Leray--Hopf weak solutions, Prodi--Serrin criticality, and Caffarelli--Kohn--Nirenberg partial regularity), *Onsager's conjecture* (Constantin--E--Titi energy conservation and Nash-type convex integration), and *Arnold's Riemannian geometry of $op("SDiff")(M)$*.

== Incompressible Euler Equations, Vorticity, and 2D/3D Well-Posedness <p8-mfd-sec-euler>

An ideal (inviscid, homogeneous, incompressible) fluid of unit density moving in $Omega in {RR^d, TT^d}$ ($d in {2, 3}$, with $TT^d = RR^d slash (2 pi ZZ)^d$) is described by its Eulerian velocity field $u : Omega times [0, T) -> RR^d$ and scalar pressure $p : Omega times [0, T) -> RR$.

#definition("Incompressible Euler system, Leray projection, and vorticity")[
  The *incompressible Euler equations* on $Omega in {RR^d, TT^d}$ ($d in {2, 3}$) are
  $ partial_t u + (u dot.c nabla) u + nabla p = 0, quad op("div") u = 0, quad u(dot.c, 0) = u_0. $
  Let $L^2_sigma (Omega) := {v in L^2 (Omega; RR^d) : op("div") v = 0 " distributionally"}$ be the closed subspace of solenoidal fields. The *Leray--Helmholtz projection* $PP : L^2 (Omega; RR^d) -> L^2_sigma (Omega)$ is the orthogonal projection onto $L^2_sigma (Omega)$, given in Fourier space (#part-ref(<cha-c05>, [Part VII, Chapter 5])) by
  $ hat(PP v)(xi) = (I - (xi times.o xi) / (|xi|^2)) hat(v)(xi) quad (xi != 0), $
  On the torus $PP$ is the identity at $xi = 0$; the value of the multiplier at the single frequency $xi = 0$ is immaterial on $RR^d$. Equivalently $PP = I - nabla Delta^(-1) op("div")$, using the mean-zero inverse Laplacian on the torus. Taking the divergence of Euler yields $-Delta p = op("div")((u dot.c nabla) u) = sum_(i, j = 1)^d partial_i partial_j (u_i u_j)$, while applying $PP$ eliminates $nabla p$ to give $partial_t u + PP ((u dot.c nabla) u) = 0$.

  The *vorticity* is defined by $omega := nabla times u$ in $d = 3$, and by the scalar $omega := partial_1 u_2 - partial_2 u_1 = nabla^perp dot.c u$ in $d = 2$, where $nabla^perp := (-partial_2, partial_1)^T$ and $x^perp := (-x_2, x_1)^T$. Since $-Delta u = nabla times omega$ in $d = 3$ and $u = nabla^perp psi$ with $Delta psi = omega$ in $d = 2$, a decaying velocity on $RR^d$ with sufficiently integrable vorticity is recovered by the *Biot--Savart law* (inverting the corresponding Laplacian):
  $ u(x) = (1 / (2 pi)) integral_(RR^2) ((x - y)^perp) / (|x - y|^2) omega(y) dif y quad (d = 2), $
  $ u(x) = (1 / (4 pi)) integral_(RR^3) (omega(y) times (x - y)) / (|x - y|^3) dif y quad (d = 3). $
  Periodic vorticity instead determines the nonzero Fourier modes of $u$; one must also prescribe its spatial mean.
] <p8-mfd-def-euler-leray>

#proposition("Vorticity equation and absence of vortex stretching in 2D")[
  Every smooth solution $(u, p)$ of the 3D incompressible Euler equations satisfies the *vorticity equation*
  $ partial_t omega + (u dot.c nabla) omega = (omega dot.c nabla) u. $
  In $d = 2$, the *vortex stretching* term $(omega dot.c nabla) u$ vanishes identically, and the scalar vorticity obeys the pure transport equation
  $ partial_t omega + (u dot.c nabla) omega = 0. $
] <p8-mfd-prop-vorticity-eq>

#proof[
  In $d = 3$, the vector calculus identity $((u dot.c nabla) u)_i = sum_j u_j partial_j u_i = sum_j u_j partial_i u_j + sum_j u_j (partial_j u_i - partial_i u_j)$ reads $(u dot.c nabla) u = (1 / 2) nabla |u|^2 + omega times u$. Rewrite Euler as $partial_t u + omega times u = -nabla (p + (1 / 2) |u|^2)$ and apply $nabla times$. Since the curl of any gradient vanishes, we obtain $partial_t omega + nabla times (omega times u) = 0$. Expanding the double cross product via the identity
  $ nabla times (omega times u) = (u dot.c nabla) omega - (omega dot.c nabla) u + omega (op("div") u) - u (op("div") omega), $
  and substituting $op("div") u = 0$ together with $op("div") omega = op("div")(nabla times u) = 0$, gives $partial_t omega + (u dot.c nabla) omega = (omega dot.c nabla) u$. For a planar flow embedded in $RR^3$ as $u(x_1, x_2, t) = (u_1, u_2, 0)$ independent of $x_3$, we have $omega = (0, 0, partial_1 u_2 - partial_2 u_1)$, so $(omega dot.c nabla) u = omega_3 partial_3 u = 0$ and the third component reduces to $partial_t omega + (u dot.c nabla) omega = 0$.
]

The geometric transport structure of Euler produces an infinite family of material conservation laws in addition to kinetic energy.

#theorem("Kelvin's circulation theorem, energy, and 2D enstrophy conservation")[
  Let $(u, p)$ be a smooth solution of incompressible Euler on $Omega in {RR^d, TT^d}$ (with $u, nabla u, p$ decaying rapidly at infinity when $Omega = RR^d$), and let $Phi_t : Omega -> Omega$ be the Lagrangian particle flow map solving $partial_t Phi_t (a) = u(Phi_t (a), t)$, $Phi_0 (a) = a$.
  + (*Kelvin's circulation theorem*) For every smooth closed loop $gamma_0 : S^1 -> Omega$ and advected loop $gamma_t := Phi_t compose gamma_0$, the circulation
    $ Gamma(t) := integral_(gamma_t) u(dot.c, t) dot.c dif x $
    is conserved: $(dif Gamma) / (dif t) = 0$.
  + (*Kinetic energy conservation*) The total kinetic energy $E(t) := (1 / 2) ||u(t)||_(L^2 (Omega))^2$ satisfies $E(t) = E(0)$.
  + (*2D Casimirs and enstrophy*) When $d = 2$, for every $F in C^1 (RR)$ with $F(0) = 0$, the Casimir integral $integral_Omega F(omega(x, t)) dif x$ is conserved. In particular, the *enstrophy* $cal(E)(t) := (1 / 2) ||omega(t)||_(L^2 (Omega))^2$ and all norms $||omega(t)||_(L^p (Omega))$ ($1 <= p <= infinity$) are constant in time.
] <p8-mfd-thm-kelvin-conservation>

#proof[
  For (1), parameterize $gamma_t$ on $S^1 = RR slash (2 pi ZZ)$ by $x(s, t) := Phi_t (gamma_0 (s))$ so that $Gamma(t) = integral_(S^1) u(x(s, t), t) dot.c partial_s x(s, t) dif s$. Differentiating under the integral sign and using $partial_t x = u(x, t)$ together with the equality of mixed partials $partial_t partial_s x = partial_s partial_t x = partial_s (u(x(s, t), t))$ gives
  $ (dif Gamma) / (dif t) = integral_(S^1) ( (partial_t u + (u dot.c nabla) u)(x(s, t), t) dot.c partial_s x(s, t) + u(x(s, t), t) dot.c partial_s (u(x(s, t), t)) ) dif s. $
  Substituting $partial_t u + (u dot.c nabla) u = -nabla p$ and noting $u dot.c partial_s u = (1 / 2) partial_s |u|^2$, the integrand collapses to an exact $s$-derivative:
  $ (dif Gamma) / (dif t) = integral_(S^1) partial_s ( (1 / 2) |u(x(s, t), t)|^2 - p(x(s, t), t) ) dif s = 0, $
  since $S^1$ has no boundary.

  For (2), take the $L^2 (Omega)$ inner product of $partial_t u + (u dot.c nabla) u + nabla p = 0$ with $u$. Using $((u dot.c nabla) u) dot.c u = (1 / 2) u dot.c nabla |u|^2$ and integrating by parts,
  $ (dif E) / (dif t) = -integral_Omega u dot.c nabla ((1 / 2) |u|^2 + p) dif x = integral_Omega (op("div") u) ((1 / 2) |u|^2 + p) dif x = 0. $

  For (3), in $d = 2$ @p8-mfd-prop-vorticity-eq states $partial_t omega + (u dot.c nabla) omega = 0$, so $omega$ is constant along characteristics (#part-ref(<de-pde-thm-transport>, [Part VIII, transport equations])): $omega(Phi_t (a), t) = omega_0 (a)$. Moreover, Liouville's formula $(dif / dif t) det(D Phi_t) = (op("div") u)(Phi_t, t) det(D Phi_t) = 0$ gives $det(D Phi_t) equiv 1$, so $Phi_t$ preserves Lebesgue measure. Changing variables $x = Phi_t (a)$ yields
  $ integral_Omega F(omega(x, t)) dif x = integral_Omega F(omega(Phi_t (a), t)) det(D Phi_t (a)) dif a = integral_Omega F(omega_0 (a)) dif a. $
  As the flow map is invertible and preserves measure, it preserves the distribution of $|omega|$, hence every $L^p$ norm, including the essential supremum. Taking $F(r) = r^2 / 2$ gives enstrophy conservation.
]

In 3D, vortex stretching $(omega dot.c nabla) u$ can amplify $|omega|$ rapidly, and global smoothness of general smooth finite-energy 3D Euler flows remains open. Nevertheless, a sharp criterion rules out blow-up unless the maximum vorticity accumulates non-integrably in time.

#theorem([Beale--Kato--Majda blow-up criterion (1984)])[
  Let $s >= 3$ be an integer and let $u in C([0, T); H^s (RR^3)) inter C^1 ([0, T); H^(s - 1)(RR^3))$ solve the 3D incompressible Euler equations with finite maximal $H^s$ existence time $T < infinity$. Then
  $ integral_0^T ||omega(t)||_(L^infinity (RR^3)) dif t = infinity. $
] <p8-mfd-thm-bkm>

#proof-sketch[
  We use local $H^s$ well-posedness with a lifespan bounded below in terms of the $H^s$ norm. The $H^s$ energy estimate follows by commuting spatial derivatives with transport and using $op("div") u = 0$ to cancel the leading transport term:
  $ (dif) / (dif t) ||u||_(H^s)^2 <= C_s ||nabla u||_(L^infinity) ||u||_(H^s)^2. $
  For the logarithmic estimate, use a smooth dyadic decomposition of $nabla u$ (#part-ref(<cha-noteB>, [Part VII, Extended Note 2])). Frequencies $|xi| <= 2$ contribute at most $C ||u||_(L^2)$ by Bernstein. For each of the next $N$ dyadic bands, the localized order-zero Biot--Savart multiplier $omega |-> nabla u$ has a convolution kernel with uniformly bounded $L^1$ norm, by rescaling a smooth multiplier supported away from the origin. These bands contribute at most $C N ||omega||_(L^infinity)$. For higher frequencies, Bernstein and the $H^s$ bound give a summed bound $C_s 2^(-N (s - 5 / 2)) ||u||_(H^s)$. Choosing $N$ to be the least positive integer making $2^(N(s - 5 / 2)) >= e + ||u||_(H^s)$ gives
  $ ||nabla u||_(L^infinity) <= C_s (1 + ||u||_(L^2) + ||omega||_(L^infinity) log(e + ||u||_(H^s))). $
  The $L^2$ norm is conserved (the energy calculation in @p8-mfd-thm-kelvin-conservation also holds for $H^s$ solutions by the Leray projection and integration by parts). Thus $Y := log(e + ||u||_(H^s))$ satisfies $Y'(t) <= C_(s, u_0) (1 + ||omega(t)||_(L^infinity)) Y(t)$. Gr#("\u{00F6}")nwall's inequality (#part-ref(<de-ode-gronwall>, [Part VIII, Gr#("\u{00F6}")nwall's inequality])) bounds $Y$ if the vorticity integral is finite, and the local $H^s$ existence theorem then extends $u$ beyond $T$.
]

The same continuation argument works in $d = 2$ on $RR^2$ and $TT^2$ for finite-energy $H^s$ data with integer $s >= 3$: the high-frequency factor is $2^(-N(s-2))$, and the zero Fourier mode on $TT^2$ does not contribute to $nabla u$. Conservation of $||omega(t)||_(L^infinity)$ by vorticity transport thus gives global smooth 2D Euler solutions for smooth Sobolev data. Yudovich extended global well-posedness to bounded vorticity, including vortex patches with jump discontinuities.

#theorem("Yudovich's global well-posedness theorem in 2D (1963)")[
  On $TT^2$, prescribe $omega_0 in L^infinity (TT^2)$ with zero mean and a mean velocity $m in RR^2$. There is a unique global weak Euler solution in the class $u in C([0, infinity); L^2_sigma (TT^2))$ with $omega in L^infinity ([0, infinity); L^infinity (TT^2))$, having initial vorticity $omega_0$ and mean velocity $m$.
  On $RR^2$, prescribe $omega_0 in L^1 inter L^infinity$. There is a unique global bounded-vorticity solution in the Biot--Savart class $u = K_2 * omega$, $omega in L^infinity ([0, infinity); L^1 inter L^infinity)$, with vorticity transported by the Lagrangian flow. No $L^2$ condition on this velocity is imposed: nonzero total circulation can give a $1 / |x|$ far field, as for compactly supported vorticity of nonzero integral.
] <p8-mfd-thm-yudovich>

#proof-sketch[
  We sketch the torus argument; for the whole-plane result see Crippa--Stefani, Theorems 1.6 and 1.8 (reference below). *Existence on $TT^2$:* Smooth $omega_0$ by mollification, preserving its mean and the $L^infinity$ bound, and fix the mean velocity $m$ in the reconstruction. The resulting global smooth solutions preserve the bound on $omega$. Elliptic estimates give uniform $L^infinity_t W^(1,p)_x$ velocity bounds for each $1 < p < infinity$ on finite time intervals. Taking $p > 2$ gives a uniform $L^infinity_{t,x}$ velocity bound by Sobolev embedding. The projected equation gives a uniform $L^infinity_t H^(-1)_x$ time derivative bound. Compactness gives strong $L^2_t L^2_x$ convergence for the quadratic term, and weak-$*$ compactness carries the vorticity bound to the limit. Spatial compactness and time equicontinuity in $H^(-1)$ also give convergence in $C_t L^2_x$ on compact time intervals, by interpolation with the uniform $H^1$ bound.

  *Uniqueness (Yudovich's $L^p$ energy method):* Suppose $u_1, u_2$ are two solutions on $TT^2$ with the same initial data and $||omega_j||_(L^infinity) <= M$. Set $w := u_1 - u_2$ and $q := p_1 - p_2$, so $partial_t w + (u_1 dot.c nabla) w + (w dot.c nabla) u_2 + nabla q = 0$. Testing with $w$ (justifiable via spatial mollification since $u_j in L^infinity_t W^(1, p)_x$ for all $p < infinity$) and using H#("\u{00F6}")lder's inequality (#part-ref(<ra-u07>, [Part VI, Chapter 9])) yields, for every $p >= 2$,
  $ (1 / 2) (dif) / (dif t) ||w||_(L^2)^2 = -integral_(TT^2) ((w dot.c nabla) u_2) dot.c w dif x <= ||nabla u_2||_(L^p) ||w||_(L^(2 p / (p - 1)))^2. $
  The $L^p$ Calder#("\u{00F3}")n--Zygmund bound grows at most linearly for $p >= 2$, giving $||nabla u_2||_(L^p) <= C p ||omega_2||_(L^p) <= C M p$ on the fixed torus. Also $||w||_(L^(2 p / (p - 1)))^2 <= ||w||_(L^infinity)^(2 / p) ||w||_(L^2)^(2 (1 - 1 / p))$. Fix a time-independent $A > 0$ large enough that $||w(t)||_(L^infinity)^2 <= A$ and $||w(t)||_(L^2)^2 <= e^(-2) A$. Then $y(t) := ||w(t)||_(L^2)^2 / A$ lies in $[0, e^(-2)]$ and satisfies
  $ y'(t) <= C M p y(t)^(1 - 1 / p) quad (p >= 2). $
  Wherever $y(t) > 0$, choose the integer $p := ceil(log(1 / y(t))) >= 2$. Then $y(t)^(-1/p) <= e$ and $p <= (3/2) log(1 / y(t))$, giving $y'(t) <= C M y(t) log(1 / y(t))$. The divergence of $integral_0^delta (dif y) / (y log(1 / y))$ at zero is Osgood's uniqueness condition, so $y(0) = 0$ forces $y(t) = 0$.
]

== Incompressible Navier--Stokes Equations and Partial Regularity <p8-mfd-sec-ns>

Adding kinematic viscosity $nu > 0$ introduces parabolic dissipation $-nu Delta u$, smoothing high frequencies while preserving the quadratic convection and nonlocal pressure.

#definition("Incompressible Navier--Stokes equations and Leray--Hopf weak solutions")[
  On $Omega in {RR^3, TT^3}$ with viscosity $nu > 0$, the *incompressible Navier--Stokes equations* are
  $ partial_t u + (u dot.c nabla) u - nu Delta u + nabla p = 0, quad op("div") u = 0, quad u(dot.c, 0) = u_0 in L^2_sigma (Omega). $
  For smooth decaying solutions, testing against $u$ gives the *viscous energy identity*
  $ (dif) / (dif t) ((1 / 2) ||u(t)||_(L^2)^2) + nu ||nabla u(t)||_(L^2)^2 = 0. $
  A *Leray--Hopf weak solution* on $[0, T)$ is a field $u in L^infinity (0, T; L^2_sigma (Omega)) inter L^2 (0, T; dot(H)^1_sigma (Omega))$ that is weakly continuous from $[0, T)$ into $L^2_sigma (Omega)$, satisfies the distributional momentum balance
  $ -integral_0^T integral_Omega (u dot.c partial_t phi + (u times.o u) : nabla phi - nu nabla u : nabla phi) dif x dif t = integral_Omega u_0 dot.c phi(dot.c, 0) dif x $
  for every $phi in C_c^infinity ([0, T) times Omega; RR^3)$ with $op("div") phi = 0$, and obeys the *strong energy inequality*
  $ (1 / 2) ||u(t)||_(L^2)^2 + nu integral_s^t ||nabla u(tau)||_(L^2)^2 dif tau <= (1 / 2) ||u(s)||_(L^2)^2 $
  for almost every $s in [0, T)$ (including $s = 0$) and every $t in [s, T)$.
] <p8-mfd-def-ns-leray-hopf>

#theorem([Global existence of Leray--Hopf weak solutions (Leray 1934, Hopf 1951)])[
  For every $u_0 in L^2_sigma (Omega)$ ($Omega = TT^3$ or $RR^3$) and $nu > 0$, there exists at least one global Leray--Hopf weak solution $u$ on $[0, infinity)$.
] <p8-mfd-thm-leray-hopf>

#proof-sketch[
  We outline the Galerkin construction on $TT^3$; the whole-space result is Leray's theorem (see references). On $RR^3$ one can regularize the advecting velocity by convolution and use local compactness in the approximation.
  + *Galerkin truncation:* Let $P_N$ be the orthogonal projection onto divergence-free trigonometric polynomials of frequency $|k| <= N$, and solve the finite-dimensional ODE system
    $ partial_t u_N + P_N PP ((u_N dot.c nabla) u_N) - nu Delta u_N = 0, quad u_N (0) = P_N u_0. $
  + *Uniform energy bound:* Taking the $L^2$ inner product with $u_N$ annihilates the nonlinear term identically ($integral ((u_N dot.c nabla) u_N) dot.c u_N dif x = 0$) and yields the exact identity
    $ (1 / 2) ||u_N (t)||_(L^2)^2 + nu integral_0^t ||nabla u_N (tau)||_(L^2)^2 dif tau = (1 / 2) ||P_N u_0||_(L^2)^2 <= (1 / 2) ||u_0||_(L^2)^2. $
    This rules out ODE blow-up and bounds $(u_N)$ uniformly in $L^infinity (0, T; L^2_sigma) inter L^2 (0, T; H^1_sigma)$ for every $T > 0$.
  + *Time derivatives and compactness:* For $phi in H^3_sigma (TT^3)$, test the Galerkin equation against $P_N phi$. The projections are uniformly bounded on $H^3$, and $H^3 (TT^3) arrow.r.hook C^1 (TT^3)$ (#part-ref(<cha-c06-thm-sobolev-embedding>, [Part VII, Sobolev embedding])). Thus the nonlinear term is bounded by $C ||u_0||_(L^2)^2 ||phi||_(H^3)$ and the viscous term by $nu ||nabla u_N||_(L^2) ||phi||_(H^3)$. This bounds $partial_t u_N$ in $L^2(0,T; H^(-3)_sigma)$. Aubin--Lions gives strong convergence in $L^2(0,T; L^2_sigma)$ along a subsequence, in addition to the weak and weak-$*$ limits in the energy class. The uniform $L^2$ velocity bound and time equicontinuity of pairings against the dense set $H^3_sigma$ also give a weakly continuous representative with $u_N(t) -> u(t)$ weakly in $L^2$ for every $t$, including $t=0$.
  + *Limit passage:* The quadratic products converge in $L^1_t L^1_x$, proving the distributional equation with the initial data. Extract strong $L^2$ convergence at almost every restart time $s$ and use strong convergence of $P_N u_0$ at $s=0$. In the Galerkin equality on $[s,t]$, the left side is weakly lower semicontinuous for every $t >= s$; this gives the strong energy inequality. Diagonal extraction on increasing finite time intervals gives a global solution.
]

In $d = 2$, the energy estimates and the two-dimensional convection bounds yield uniqueness and global interior smoothness (see @p8-mfd-exer-2d-ns). In $d = 3$, the same energy bounds alone do not supply such a theorem. Parabolic scaling explains this gap.

#proposition("Parabolic scaling invariance and supercriticality of 3D energy")[
  If $(u, p)$ solves the $d$-dimensional incompressible Navier--Stokes equations on $RR^d times (0, T)$, then for every $lambda > 0$ the rescaled pair
  $ u_lambda (x, t) := lambda u(lambda x, lambda^2 t), quad p_lambda (x, t) := lambda^2 p(lambda x, lambda^2 t) $
  also solves incompressible Navier--Stokes on $RR^d times (0, T slash lambda^2)$. Moreover, the mixed Lebesgue norm $L^p_t L^q_x$ and the kinetic energy scale as
  $ ||u_lambda||_(L^p_t L^q_x) = lambda^(1 - 2 / p - d / q) ||u||_(L^p_t L^q_x), quad ||u_lambda (dot.c, t)||_(L^2 (RR^d))^2 = lambda^(2 - d) ||u(dot.c, lambda^2 t)||_(L^2 (RR^d))^2. $
  Thus $L^p_t L^q_x$ is *scale-invariant (critical)* precisely when $2 / p + d / q = 1$; the energy space $L^infinity_t L^2_x inter L^2_t dot(H)^1_x$ is *critical* in $d = 2$ and *supercritical* in $d = 3$.
] <p8-mfd-prop-ns-scaling>

#proof[
  By the chain rule, $partial_t u_lambda (x, t) = lambda^3 (partial_t u)(lambda x, lambda^2 t)$, $((u_lambda dot.c nabla) u_lambda)(x, t) = lambda^3 ((u dot.c nabla) u)(lambda x, lambda^2 t)$, $Delta u_lambda (x, t) = lambda^3 (Delta u)(lambda x, lambda^2 t)$, and $nabla p_lambda (x, t) = lambda^3 (nabla p)(lambda x, lambda^2 t)$, while $op("div") u_lambda (x, t) = lambda^2 (op("div") u)(lambda x, lambda^2 t) = 0$. Canceling the common factor $lambda^3$ verifies the PDE. Changing variables $(y, s) = (lambda x, lambda^2 t)$ with $dif x = lambda^(-d) dif y$ and $dif t = lambda^(-2) dif s$ gives
  $ ||u_lambda||_(L^p_t L^q_x) = lambda ( integral ( integral |u(y, s)|^q lambda^(-d) dif y )^(p / q) lambda^(-2) dif s )^(1 / p) = lambda^(1 - 2 / p - d / q) ||u||_(L^p_t L^q_x). $
  When a Lebesgue exponent is infinite, use the corresponding essential supremum instead of the integral. In particular, scaling the spatial $L^2$ norm at fixed time gives the kinetic energy formula, and $integral ||nabla u_lambda||_(L^2)^2 dif t = lambda^(2 - d) integral ||nabla u||_(L^2)^2 dif s$. In $d = 3$ the factor $lambda^(-1)$ at $lambda -> infinity$ shows that small-scale rescalings can have arbitrarily small energy while keeping a nontrivial velocity profile.
]

The Prodi--Serrin condition gives uniqueness in the energy class for $q > 3$ and interior regularity, including the deep $q=3$ endpoint.

#theorem([Prodi--Serrin weak--strong uniqueness and regularity criterion])[
  Let $u$ be a Leray--Hopf weak solution of 3D Navier--Stokes on $Omega in {RR^3, TT^3}$ over $[0, T)$ with initial data $u_0 in L^2_sigma (Omega)$.
  + (*Weak--strong uniqueness*) Suppose $v$ is another Leray--Hopf weak solution with the same initial data $u_0$ satisfying the *Prodi--Serrin condition*
    $ v in L^p (0, T; L^q (Omega)), quad 2 / p + 3 / q <= 1, quad 3 < q <= infinity. $
    Then $u = v$ on $[0, T)$.
  + (*Regularity*) If $u in L^p (0, T; L^q (Omega))$ with $2 / p + 3 / q <= 1$ and $3 <= q <= infinity$, then $u$ is smooth on $(0, T) times Omega$.
] <p8-mfd-thm-prodi-serrin>

#proof[
  We prove part (1) (for finite $T$, H#("\u{00F6}")lder's inequality in time reduces $2 / p + 3 / q < 1$ to the critical equality $2 / p + 3 / q = 1$, i.e., $p = 2 / (1 - 3 / q)$). Set $w := u - v$, noting that on $TT^3$ both $u$ and $v$ have conserved spatial mean equal to that of $u_0$, so $w$ has zero mean.

  First, estimate the trilinear convection term for $w in H^1_sigma (Omega)$ (with zero mean on $TT^3$) and $v in L^q (Omega)$ ($3 < q <= infinity$). Put $1 / r := 1 / 2 - 1 / q$, so $2 <= r < 6$ and $1 / q + 1 / 2 + 1 / r = 1$. By H#("\u{00F6}")lder's inequality, interpolation $1 / r = (1 - 3 / q) / 2 + (3 / q) / 6$, and $||w||_(L^6) <= C_S ||nabla w||_(L^2)$ (#part-ref(<cha-c06-thm-sobolev-embedding>, [Part VII, Sobolev embedding])),
  $ |integral_Omega ((w dot.c nabla) w) dot.c v dif x| <= ||v||_(L^q) ||nabla w||_(L^2) ||w||_(L^r) <= C_S^(3 / q) ||v||_(L^q) ||w||_(L^2)^(1 - 3 / q) ||nabla w||_(L^2)^(1 + 3 / q). $
  Since $q > 3$, the Young exponents are $2 / (1 + 3 / q)$ and $p = 2 / (1 - 3 / q)$ (so $p=2$ when $q=infinity$). Thus
  $ |integral_Omega ((w dot.c nabla) w) dot.c v dif x| <= (nu / 2) ||nabla w||_(L^2)^2 + C(nu, q) ||v||_(L^q)^p ||w||_(L^2)^2. $

  To justify cross-testing, any energy-class field $a$ belongs to $L^(2q/3)_t L^r_x$ by interpolation, using the inhomogeneous Sobolev bound if needed on the torus (interpret $2q/3=infinity$ for $q=infinity$). Thus $v times.o a in L^2_t L^2_x$. In particular $partial_t v in L^2_t H^(-1)_x$ in the divergence-free formulation, so $v$ satisfies the energy equality and is strongly $L^2$-continuous. In the equation for $u$, write the convection pairing against $v$ as $integral_0^t integral_Omega ((u dot.c nabla)u) dot.c v$: it is integrable because $v times.o u in L^2_t L^2_x$. These pairings justify the product rule for $chevron.l u,v chevron.r_(L^2)$ by time mollification (one may first test the spatially smoothed weak equations, then pass to the limit in the indicated products). Subtract the cross identity from the sum of the energy inequality for $u$ and equality for $v$. Using $op("div")u=op("div")v=0$ and integration by parts to combine the convection terms gives
  $ (1 / 2) ||w(t)||_(L^2)^2 + nu integral_0^t ||nabla w(tau)||_(L^2)^2 dif tau <= integral_0^t |integral_Omega ((w dot.c nabla) w) dot.c v dif x| dif tau. $
  Inserting the trilinear estimate and absorbing $(nu / 2) integral_0^t ||nabla w||_(L^2)^2 dif tau$ into the left-hand side leaves
  $ (1 / 2) ||w(t)||_(L^2)^2 + (nu / 2) integral_0^t ||nabla w(tau)||_(L^2)^2 dif tau <= C(nu, q) integral_0^t ||v(tau)||_(L^q)^p ||w(tau)||_(L^2)^2 dif tau. $
  Because $t |-> ||v(t)||_(L^q)^p in L^1 (0, T)$ and $w(0) = 0$, Gr#("\u{00F6}")nwall's inequality (#part-ref(<de-ode-gronwall>, [Part VIII, Gr#("\u{00F6}")nwall's inequality])) gives $||w(t)||_(L^2) = 0$ for all $t in [0, T)$.

  For part (2) with $q > 3$, start a local strong solution at any time $s > 0$ for which $u(s) in H^1$ and the energy inequality restarts. It agrees with $u$ by (1) on its interval of existence. On that solution, testing with $-Delta u$ and interpolating $nabla u$ between $L^2$ and $L^6$ gives
  $ |integral_Omega ((u dot.c nabla)u) dot.c Delta u dif x| <= (nu/2)||Delta u||_(L^2)^2 + C(nu,q)||u||_(L^q)^p ||nabla u||_(L^2)^2. $
  Here $||nabla u||_(L^6) <= C ||Delta u||_(L^2)$ also holds on the torus, since derivatives have zero mean. Gr#("\u{00F6}")nwall and the $H^1$ local existence theorem continue the strong solution to $T$; parabolic regularity gives smoothness for $t > s$. Such restart times can be taken arbitrarily close to zero.
  The endpoint $q=3$, $p=infinity$ does not give Young absorption. We invoke the local endpoint theorem of Escauriaza--Seregin--#("\u{0160}")ver#("\u{00E1}")k, whose proof uses blow-up and backward uniqueness. In a parabolic cylinder it requires the local energy-space bounds, velocity in $L^infinity_t L^3_x$, and pressure in $L^(3/2)_(t,x)$ (see the statement in Phuc, Theorem 1.4, linked below). Here the pressure reconstructed by $(-Delta)^(-1) sum_(i,j) partial_i partial_j(u_i u_j)$ lies in $L^infinity_t L^(3/2)_x$ by Calder#("\u{00F3}")n--Zygmund boundedness, taking zero spatial mean on the torus. The local theorem therefore applies in Euclidean or periodic charts, and local regularity bootstraps to smoothness for the unforced solution.
]

Even without assuming a global Prodi--Serrin bound, *suitable* weak solutions can have only an exceedingly thin space-time singular set.

#theorem([Caffarelli--Kohn--Nirenberg partial regularity theorem (1982)])[
  A Leray--Hopf solution $(u,p)$ of the full distributional Navier--Stokes system is *suitable* if $p in L^(3/2)_("loc")((0,T) times Omega)$ and it satisfies the *local energy inequality*
  $ 2 nu integral_0^T integral_Omega |nabla u|^2 phi dif x dif t <= integral_0^T integral_Omega ( |u|^2 (partial_t phi + nu Delta phi) + (|u|^2 + 2 p) (u dot.c nabla phi) ) dif x dif t $
  for every nonnegative $phi in C_c^infinity ((0,T) times Omega)$. Let $S$ be the complement of the open set of points with a space-time neighborhood on which $u$ is essentially bounded. For a suitable weak solution the one-dimensional Hausdorff measure in the parabolic metric $d_p((x,t),(y,s)) := max(d_Omega(x,y), sqrt(|t-s|))$ vanishes on $S$:
  $ cal(P)^1 (S) = 0 quad ("and consequently " cal(H)^1 (S) = 0). $
] <p8-mfd-thm-ckn>

#proof[
  The deep analytic input, cited from Caffarelli--Kohn--Nirenberg (see references), is the gradient $epsilon$-regularity criterion. With $Q_r(z) := B_r(x) times (t-r^2,t)$ for $z=(x,t)$, there exists $epsilon_0=epsilon_0(nu)>0$ such that
  $ limsup_(r -> 0^+) (1/r) integral_(Q_r(z)) |nabla u|^2 dif x dif t < epsilon_0 $
  implies that $z$ is regular. The quantity is scale-invariant by @p8-mfd-prop-ns-scaling; the criterion itself is not proved here. We prove the Hausdorff-measure conclusion from it.
  Work on $S$ in any compact subregion of $(0,T) times Omega$. Parabolic Lebesgue differentiation applied to $|nabla u|^2$ shows $r^(-1) integral_(Q_r(z)) |nabla u|^2 -> 0$ almost everywhere (the balls have space-time volume comparable to $r^5$), so $S$ has Lebesgue measure zero. Enclose the compact piece of $S$ in an open neighborhood $U$ with arbitrarily small $integral_U |nabla u|^2$. For each point $z$ there are arbitrarily small $r$ with $integral_(Q_r(z)) |nabla u|^2 >= (epsilon_0/2) r$. Choose these radii $r < delta/5$ so that the *symmetric* parabolic balls $B_r^p(z) := B_r(x) times (t-r^2,t+r^2)$ lie in $U$.
  Apply the $5r$ covering lemma to these metric balls to select disjoint $B_(r_i)^p(z_i)$ whose $5$-fold dilates cover the piece of $S$. Their backward cylinders are disjoint subsets of $U$, so
  $ sum_i 5 r_i <= (10/epsilon_0) sum_i integral_(Q_(r_i)(z_i)) |nabla u|^2 dif x dif t <= (10/epsilon_0) integral_U |nabla u|^2 dif x dif t. $
  Let $delta -> 0$ and then shrink the integral over $U$ to zero. A countable exhaustion yields $cal(P)^1(S)=0$. For small radii a parabolic ball has Euclidean diameter at most a constant times its parabolic diameter, giving $cal(H)^1(S)=0$ as well.
]

#remark([The Navier--Stokes Millennium Problem and weak non-uniqueness])[
  @p8-mfd-thm-ckn excludes any space-time curve of singularities of positive Euclidean length, but does not exclude isolated singular points. The Clay Millennium problem asks whether smooth finite-energy 3D data in the stated whole-space or periodic settings can produce a singularity. At lower regularity, Buckmaster--Vicol (2019) proved non-uniqueness of distributional $C_t L^2_x$ solutions for the unforced equations; their examples are not asserted to be Leray--Hopf. Albritton--Bru#("\u{00E8}")--Colombo (2022) proved non-uniqueness of Leray--Hopf solutions for the *forced* equations. Neither result settles the unforced Leray--Hopf uniqueness question.
] <p8-mfd-rem-millennium>

== Onsager's Conjecture and Convex Integration <p8-mfd-sec-onsager>

In 1949, Lars Onsager proposed that weak solutions of the inviscid Euler equations can dissipate kinetic energy below spatial H#("\u{00F6}")lder exponent $1/3$ and must conserve it above that threshold. This motivates the study of vanishing-viscosity limits but does not assert that the constructed dissipative Euler solutions are such limits.

#key-idea[
  *Kolmogorov--Onsager scaling heuristic:* A constant energy flux $epsilon > 0$ through length scale $ell$ suggests $|delta_y u|^3 / ell tilde.op epsilon$ for $|y| = ell$, and hence the scaling $|delta_y u| tilde.op (epsilon ell)^(1/3)$. Spatial H#("\u{00F6}")lder regularity of exponent $alpha$ instead bounds the flux by order $ell^(3 alpha - 1)$, which tends to zero for $alpha > 1/3$. When $alpha < 1/3$ this bound no longer forces conservation; the existence of dissipation requires a separate construction.
] <p8-mfd-key-onsager-scaling>

To prove the rigid (conservation) half of Onsager's conjecture cleanly, we work in $L^3$-based Besov spaces on $TT^d$ ($d >= 2$).

#definition([Weak Euler solutions and the Besov space $B^alpha_(3, infinity)(TT^d)$])[
  A divergence-free vector field $u in L^2 (0, T; L^2_sigma (TT^d))$ is a *weak solution* of incompressible Euler on $(0, T) times TT^d$ if
  $ integral_0^T integral_(TT^d) (u dot.c partial_t phi + (u times.o u) : nabla phi) dif x dif t = 0 $
  for every $phi in C_c^infinity ((0, T) times TT^d; RR^d)$ with $op("div") phi = 0$. For $alpha in (0, 1)$, the *Besov space* $B^alpha_(3, infinity)(TT^d)$ consists of $u in L^3 (TT^d; RR^d)$ with finite seminorm
  $ [u]_(B^alpha_(3, infinity)) := sup_(y in RR^d without {0}) (||u(dot.c - y) - u(dot.c)||_(L^3 (TT^d))) / (|y|^alpha), $
  equipped with $||u||_(B^alpha_(3, infinity)) := ||u||_(L^3 (TT^d)) + [u]_(B^alpha_(3, infinity))$. Notice that $C^alpha (TT^d) arrow.r.hook B^alpha_(3, infinity)(TT^d)$ continuously.
] <p8-mfd-def-besov-weak-euler>

#lemma([Constantin--E--Titi mollifier commutator identity and bounds])[
  Let $eta in C_c^infinity (B_1 (0))$ be an *even*, nonnegative smooth mollifier with $integral_(RR^d) eta(y) dif y = 1$, set $eta_epsilon (y) := epsilon^(-d) eta(y slash epsilon)$, and write $f^epsilon := eta_epsilon * f$ for spatial convolution on $TT^d$. Define the *Reynolds commutator* $R_epsilon (u, u) := (u times.o u)^epsilon - u^epsilon times.o u^epsilon$ and $delta_y u(x) := u(x - y) - u(x)$. For $u in B^alpha_(3, infinity)(TT^d)$ ($0 < alpha < 1$) and $epsilon > 0$:
  + (*Exact commutator identity*)
    $ R_epsilon (u, u)(x) = integral_(RR^d) eta_epsilon (y) (delta_y u(x) times.o delta_y u(x)) dif y - (u(x) - u^epsilon (x)) times.o (u(x) - u^epsilon (x)). $
  + (*Gradient and commutator estimates*) There exists $C = C(eta, d) > 0$ such that
    $ ||nabla u^epsilon||_(L^3 (TT^d)) <= C epsilon^(alpha - 1) [u]_(B^alpha_(3, infinity)), quad ||R_epsilon (u, u)||_(L^(3 / 2)(TT^d)) <= 2 epsilon^(2 alpha) [u]_(B^alpha_(3, infinity))^2. $
] <p8-mfd-lem-cet-commutator>

#proof[
  For (1), expand $delta_y u(x) times.o delta_y u(x) = u(x - y) times.o u(x - y) - u(x - y) times.o u(x) - u(x) times.o u(x - y) + u(x) times.o u(x)$ and integrate against $eta_epsilon (y) dif y$. Using $integral eta_epsilon (y) dif y = 1$ and $integral eta_epsilon (y) u(x - y) dif y = u^epsilon (x)$ yields
  $ integral_(RR^d) eta_epsilon (y) (delta_y u(x) times.o delta_y u(x)) dif y = (u times.o u)^epsilon (x) - u^epsilon (x) times.o u(x) - u(x) times.o u^epsilon (x) + u(x) times.o u(x). $
  Expanding $(u - u^epsilon) times.o (u - u^epsilon) = u times.o u - u times.o u^epsilon - u^epsilon times.o u + u^epsilon times.o u^epsilon$ and subtracting cancels all cross-terms and $u times.o u$, leaving $(u times.o u)^epsilon - u^epsilon times.o u^epsilon = R_epsilon (u, u)$.

  For (2), because $integral_(RR^d) (partial_j eta_epsilon)(y) dif y = 0$, we may insert $-u(x)$ inside the convolution:
  $ partial_j u^epsilon (x) = integral_(|y| <= epsilon) (partial_j eta_epsilon)(y) delta_y u(x) dif y. $
  Applying Minkowski's integral inequality and the Besov seminorm bound $||delta_y u||_(L^3) <= |y|^alpha [u]_(B^alpha_(3, infinity))$ gives
  $ ||partial_j u^epsilon||_(L^3) <= [u]_(B^alpha_(3, infinity)) integral_(|y| <= epsilon) epsilon^(-d - 1) |(partial_j eta)(y / epsilon)| dot.c |y|^alpha dif y <= C epsilon^(alpha - 1) [u]_(B^alpha_(3, infinity)), $
  with $C := ||nabla eta||_(L^1 (RR^d))$. Next, $u(x) - u^epsilon (x) = -integral_(|y| <= epsilon) eta_epsilon (y) delta_y u(x) dif y$, so Minkowski's inequality yields
  $ ||u - u^epsilon||_(L^3) <= integral_(|y| <= epsilon) eta_epsilon (y) ||delta_y u||_(L^3) dif y <= epsilon^alpha [u]_(B^alpha_(3, infinity)). $
  Finally, taking $L^(3 / 2)$ norms in identity (1) and using $||f times.o f||_(L^(3 / 2)) <= ||f||_(L^3)^2$ (H#("\u{00F6}")lder's inequality) gives
  $ ||R_epsilon (u, u)||_(L^(3 / 2)) <= integral_(|y| <= epsilon) eta_epsilon (y) ||delta_y u||_(L^3)^2 dif y + ||u - u^epsilon||_(L^3)^2 <= 2 epsilon^(2 alpha) [u]_(B^alpha_(3, infinity))^2. $
]

#theorem([Constantin--E--Titi energy conservation theorem (1994)])[
  Let $u in L^3 (0, T; B^alpha_(3, infinity)(TT^d))$ with $1/3 < alpha < 1$ be a weak solution of the incompressible Euler equations on $(0, T) times TT^d$. Then kinetic energy is conserved: for almost every $t_1, t_2 in (0, T)$,
  $ ||u(t_2)||_(L^2 (TT^d))^2 = ||u(t_1)||_(L^2 (TT^d))^2. $
] <p8-mfd-thm-cet>

#proof[
  Convolve the projected weak Euler equation in space: test against $phi^epsilon$ and use the evenness of the mollifier to transfer convolution to the velocity and quadratic term. This gives $partial_t u^epsilon = -PP op("div")((u times.o u)^epsilon)$ in time distributions. Equivalently, there is a mean-zero, spatially smooth pressure $p^epsilon$ such that
  $ partial_t u^epsilon + op("div")(u^epsilon times.o u^epsilon) + nabla p^epsilon = -op("div")(R_epsilon (u, u)), quad op("div") u^epsilon = 0. $
  At each fixed $epsilon>0$, convolution and the projected equation give $u^epsilon in W^(1,3/2)(0,T; H^m(TT^d))$ for every $m>=0$. In particular, its kinetic energy is absolutely continuous, with derivative $chevron.l partial_t u^epsilon, u^epsilon chevron.r_(L^2)$. Pairing the equation with $u^epsilon$ kills both convection and pressure by periodic integration by parts and $op("div") u^epsilon=0$. Integrating the remaining term over $[t_1,t_2] subset.eq (0,T)$ yields
  $ (1 / 2) ||u^epsilon (t_2)||_(L^2)^2 - (1 / 2) ||u^epsilon (t_1)||_(L^2)^2 = integral_(t_1)^(t_2) integral_(TT^d) R_epsilon (u, u) : nabla u^epsilon dif x dif t. $
  Applying H#("\u{00F6}")lder's inequality in space ($L^(3 / 2)$ against $L^3$) and @p8-mfd-lem-cet-commutator,
  $ |(1 / 2) ||u^epsilon (t_2)||_(L^2)^2 - (1 / 2) ||u^epsilon (t_1)||_(L^2)^2| <= integral_(t_1)^(t_2) ||R_epsilon (u, u)(t)||_(L^(3 / 2)) ||nabla u^epsilon (t)||_(L^3) dif t <= 2 C epsilon^(3 alpha - 1) integral_(t_1)^(t_2) [u(t)]_(B^alpha_(3, infinity))^3 dif t. $
  Since $u in L^3 (0, T; B^alpha_(3, infinity)(TT^d))$ and $3 alpha - 1 > 0$, the right-hand side vanishes as $epsilon -> 0^+$. Meanwhile, for every Lebesgue point $t_k in (0, T)$ where $u(t_k) in L^2 (TT^d)$ (hence a.e. $t_1, t_2 in (0, T)$), $||u^epsilon (t_k)||_(L^2) -> ||u(t_k)||_(L^2)$ as $epsilon -> 0^+$. Passing to the limit gives $||u(t_2)||_(L^2)^2 = ||u(t_1)||_(L^2)^2$.
]

The flexible (dissipative) half of Onsager's conjecture was resolved nearly seventy years after Onsager's paper by adapting Nash's $C^1$ isometric embedding iteration (convex integration) to the incompressible Euler equations.

#theorem([Flexible side of Onsager's conjecture (Isett 2018; Buckmaster--De Lellis--Sz#("\u{00E9}")kelyhidi--Vicol 2019)])[
  For every $0 < beta < 1/3$ there is a nonzero weak Euler solution in $C^beta(RR times TT^3)$ with compact support in time. In addition, for every smooth positive $e : [0,T] -> (0,infinity)$ there are infinitely many weak Euler solutions in $C^beta([0,T] times TT^3)$ with $||u(t)||_(L^2)^2=e(t)$ for all $t$. A strictly decreasing $e$ gives strict loss of total kinetic energy, without a claim about a local energy inequality. The compactly time-supported solution gives nonuniqueness with zero initial data; the prescribed-energy statement does not prescribe initial velocities.
] <p8-mfd-thm-isett-convex-integration>

#proof-sketch[
  These are deep convex-integration results, not proved here. Isett proves compact support in time; the prescribed-energy theorem is Theorem 1.1 of Buckmaster--De Lellis--Sz#("\u{00E9}")kelyhidi--Vicol. Their Theorem 1.3 also yields multiplicity: take the zero background velocity and an isotropic positive stress with trace of spatial integral $e(t)$. The solutions converge weakly to zero at each fixed time while their squared norms are all $e(t)>0$, so no finite set of solutions can account for the sequence.
  Their iteration solves the *Euler--Reynolds system*
  $ partial_t u_q + op("div")(u_q times.o u_q) + nabla p_q = op("div") accent(R, circle)_q, quad op("div") u_q = 0, $
  with a symmetric trace-free stress $accent(R, circle)_q$. Isett's gluing step uses local exact Euler flows to arrange that the stress is supported in separated time intervals. The perturbation then uses Mikado flows, stationary flows supported in periodic tubes introduced by Daneri--Sz#("\u{00E9}")kelyhidi. At leading order its averaged quadratic tensor is chosen to be an isotropic term minus the glued stress; the isotropic term can be absorbed into pressure. The energy gap is part of the induction in the prescribed-profile proof.
  To see where the threshold arises, take a construction exponent $beta < theta < 1/3$, idealize the frequencies by $lambda_(q+1)=lambda_q^b$ for $b>1$, and put $delta_q=lambda_q^(-2 theta)$. The heuristic transport error has size $lambda_q delta_q^(1/2) delta_(q+1)^(1/2)$ before inverse divergence, and oscillations at frequency $lambda_(q+1)$ gain a factor $lambda_(q+1)^(-1)$. Requiring the resulting stress to be smaller than $delta_(q+2)$ gives
  $ 1-theta-b theta-b < -2 b^2 theta quad <==> quad theta < 1/(2b+1). $
  The upper bound approaches $1/3$ as $b -> 1^+$. This power count is not an iteration estimate: the proved induction includes extra small powers, amplitude and phase estimates, and time regularity (see Proposition 2.1 and Section 2.2 of the prescribed-energy paper). Spatial increment bounds of sizes $delta_(q+1)^(1/2)$ in $C^0$ and $lambda_(q+1) delta_(q+1)^(1/2)$ in $C^1$ give convergence in spatial $C^beta$ by interpolation, since $beta < theta$; the joint space-time bound needs the separate time estimate.
]

== Arnold's Geometric Hydrodynamics <p8-mfd-sec-arnold>

In 1966, V. I. Arnold discovered that the incompressible Euler equation is the geodesic equation on the infinite-dimensional Lie group of volume-preserving diffeomorphisms, placing ideal hydrodynamics in exact analogy with Euler's rigid body on $op("SO")(3)$ (#part-ref(<dg-extE>, [Part IX, Extended Note 5])).

#definition([The group $op("SDiff")(M)$ and its right-invariant $L^2$ metric])[
  Let $(M, g)$ be a closed oriented Riemannian manifold with Riemannian volume form $mu$ (#part-ref(<dg-ch04>, [Part IX, Chapter 4])). The *volume-preserving diffeomorphism group* is
  $ G := op("SDiff")(M) := {phi in op("Diff")(M) : phi^* mu = mu}. $
  Its smooth Lie algebra consists of divergence-free vector fields $frak(g) = frak(X)_mu (M) := {u in frak(X)(M) : op("div")_mu u = 0}$. We use the Lie algebra bracket defined by left-invariant vector fields on the group. The adjoint action for composition is pushforward, $op("Ad")_phi v = phi_* v$, whose derivative along the flow of $u$ is the *negative* vector-field bracket (#part-ref(<dg-ch06>, [Part IX, Chapter 6])):
  $ op("ad")_u v := [u,v]_frak(g) = -[u,v]_("vf") = -cal(L)_u v = nabla_v u - nabla_u v. $
  Right translation is $R_phi(psi)=psi compose phi$, so the right-trivialized velocity satisfies $dot(phi)_t=u_t compose phi_t$. Equip $frak(g)$ with the kinetic energy inner product $chevron.l u, v chevron.r_(L^2) := integral_M g(u, v) dif mu$, extended to a *right-invariant weak Riemannian metric* by $chevron.l U, V chevron.r_phi := chevron.l U compose phi^(-1), V compose phi^(-1) chevron.r_(L^2)$ for $U, V in T_phi G$.
] <p8-mfd-def-sdiff>

#theorem([Euler--Arnold geodesic equation and the dual Lie derivative on $Omega^1 (M) slash dif Omega^0 (M)$])[
  + A smooth path $t |-> phi_t$ in $op("SDiff")(M)$ is a geodesic of the right-invariant $L^2$ metric if and only if its right-trivialized velocity $u_t := dot(phi)_t compose phi_t^(-1) in frak(X)_mu (M)$ solves the *Euler--Arnold equation*
    $ partial_t u + op("ad")_u^* u = 0, $
    where $op("ad")_u^* : frak(g) -> frak(g)$ is the metric transpose defined by $chevron.l op("ad")_u^* v, w chevron.r_(L^2) = chevron.l v, op("ad")_u w chevron.r_(L^2)$ for all $w in frak(X)_mu (M)$.
  + The regular dual (the functionals represented by smooth one-forms) identifies with $Omega^1(M) slash dif Omega^0(M)$ via $chevron.l [alpha],w chevron.r := integral_M alpha(w) dif mu$. The $L^2$ metric identifies $u$ with $[u^flat]$ by Hodge decomposition (#part-ref(<p9-ih-thm-hodge>, [Part IX, Hodge decomposition])). With the transpose convention of (1),
    $ op("ad")_u^* [alpha] = [cal(L)_u alpha]. $
    This is the negative of the infinitesimal coadjoint action if the group action is defined as $(op("Ad")_(phi^(-1)))^*$.
  + Consequently, $op("ad")_u^* u = PP (nabla_u u)$, where $PP$ is now the Hodge projection onto divergence-free vector fields. The Euler--Arnold equation is precisely $partial_t u + nabla_u u + nabla p = 0$, $op("div")_mu u = 0$.
] <p8-mfd-thm-euler-arnold>

#proof[
  For (1), let $phi(t, s)$ be a smooth variation in $op("SDiff")(M)$ with fixed endpoints at $t = 0, T$, and set $u := (partial_t phi) compose phi^(-1)$ and $w := (partial_s phi) compose phi^(-1)$ (so $w|_(t = 0, T) = 0$). Differentiating $partial_t phi(t, s)(a) = u(t, s)(phi(t, s)(a))$ in $s$ and $partial_s phi(t, s)(a) = w(t, s)(phi(t, s)(a))$ in $t$ and equating mixed partials gives
  $ partial_s u + nabla_w u = partial_t w + nabla_u w quad ==> quad partial_s u = partial_t w + [u, w]_("vf") = partial_t w - op("ad")_u w. $
  Varying the right-invariant energy action $cal(S)[phi] := (1 / 2) integral_0^T chevron.l u, u chevron.r_(L^2) dif t$ and integrating by parts in $t$ yields
  $ (dif) / (dif s) |_(s = 0) cal(S)[phi(dot.c, s)] = integral_0^T chevron.l u, partial_t w - op("ad")_u w chevron.r_(L^2) dif t = integral_0^T chevron.l -partial_t u - op("ad")_u^* u, w chevron.r_(L^2) dif t. $
  Every smooth divergence-free $w(t)$ supported away from the endpoints is admissible: compose $phi_t$ on the left with the $s$-flow generated by $w(t)$ at fixed $t$. Thus stationarity is equivalent to $partial_t u + op("ad")_u^* u = 0$.

  For (2), if $alpha = dif f in dif Omega^0 (M)$, then $integral_M (dif f)(w) dif mu = integral_M op("div")_mu (f w) dif mu = 0$ for all $w in frak(X)_mu (M)$ by Stokes' theorem (#part-ref(<dg-ch02>, [Part IX, Chapter 2])), so the pairing descends to $Omega^1 (M) slash dif Omega^0 (M)$. Conversely, the Hodge decomposition $Omega^1 (M) = dif Omega^0 (M) plus.o ker(dif^*)$ shows that $u |-> [u^flat]$ is an isomorphism onto $Omega^1 (M) slash dif Omega^0 (M)$ (as $w^flat in ker(dif^*)$ iff $op("div")_mu w = 0$). Since $op("div")_mu u = 0$ implies $cal(L)_u mu = 0$, Cartan's magic formula and Stokes' theorem give
  $ 0 = integral_M cal(L)_u (alpha(w) mu) = integral_M ( (cal(L)_u alpha)(w) + alpha(cal(L)_u w) ) dif mu. $
  Because $op("ad")_u w = -cal(L)_u w$, we obtain $chevron.l op("ad")_u^* [alpha], w chevron.r = -integral_M alpha(cal(L)_u w) dif mu = integral_M (cal(L)_u alpha)(w) dif mu = chevron.l [cal(L)_u alpha], w chevron.r$, proving $op("ad")_u^* [alpha] = [cal(L)_u alpha]$.

  For (3), compute $chevron.l u, op("ad")_u w chevron.r_(L^2) = integral_M g(u, nabla_w u - nabla_u w) dif mu$. The first term is $(1 / 2) integral_M w(|u|_g^2) dif mu = (1 / 2) integral_M op("div")_mu (|u|_g^2 w) dif mu = 0$. For the second term, metric compatibility gives $-g(u, nabla_u w) = -u(g(u, w)) + g(nabla_u u, w) = -op("div")_mu (g(u, w) u) + g(nabla_u u, w)$, whose divergence integrates to $0$. Hence $chevron.l op("ad")_u^* u, w chevron.r_(L^2) = integral_M g(nabla_u u, w) dif mu = chevron.l PP (nabla_u u), w chevron.r_(L^2)$ for all $w in frak(X)_mu (M)$, so $op("ad")_u^* u = PP (nabla_u u) = nabla_u u + nabla p$. (Equivalently, in $Omega^1 (M) slash dif Omega^0 (M)$, $partial_t [u^flat] + [cal(L)_u u^flat] = 0$ says $partial_t u^flat + cal(L)_u u^flat = -dif tilde(p)$, which recovers Kelvin's circulation theorem immediately via $(dif / dif t) integral_(gamma_t) u^flat = integral_(gamma_t) (partial_t + cal(L)_u) u^flat = 0$.)
]

To study geodesic stability on $op("SDiff")(M)$, Arnold derived a closed formula for the sectional curvature (#part-ref(<dg-def-sectional-curvature>, [Part IX, sectional curvature])) of any Lie group with a right-invariant metric.

#proposition("Arnold's sectional curvature formula for right-invariant metrics")[
  Let $G$ be a Lie group with a right-invariant Riemannian metric, and write $B(u,v) := op("ad")_u^* v$. In the weak infinite-dimensional setting assume these transposes and the Levi-Civita connection exist on the smooth fields under consideration. For linearly independent $u,v in frak(g)$, define
  $ delta := (1 / 2)(B(u, v) + B(v, u)), quad beta := (1 / 2)(B(v, u) - B(u, v)), quad alpha := (1 / 2) op("ad")_u v. $
  Then the Levi-Civita covariant derivative of right-invariant fields $X_u, X_v$ satisfies $nabla_(X_u) X_v = X_(delta - alpha)$, and the unnormalized sectional curvature is
  $ chevron.l R(X_u, X_v) X_v, X_u chevron.r = ||delta||^2 + 2 chevron.l alpha, beta chevron.r - 3 ||alpha||^2 - chevron.l B(u, u), B(v, v) chevron.r. $
] <p8-mfd-prop-arnold-curvature>

#proof[
  For right-invariant vector fields, inner products $chevron.l X_a, X_b chevron.r$ are constant on $G$ and the bracket is $[X_a, X_b] = -X_(op("ad")_a b)$. The Koszul formula therefore simplifies to
  $ 2 chevron.l nabla_(X_u) X_v, X_w chevron.r = -chevron.l op("ad")_u v, w chevron.r + chevron.l op("ad")_v w, u chevron.r - chevron.l op("ad")_w u, v chevron.r = chevron.l B(u, v) + B(v, u) - op("ad")_u v, w chevron.r, $
  giving $nabla_u v = delta - alpha$, $nabla_v u = delta + alpha$, and $nabla_u u = B(u, u)$. Now expand the Riemann curvature $R(X_u, X_v) X_v = nabla_(X_u) nabla_(X_v) X_v - nabla_(X_v) nabla_(X_u) X_v - nabla_([X_u, X_v]) X_v$ (using $-[X_u, X_v] = X_(op("ad")_u v) = 2 X_alpha$) and pair with $X_u$. Metric compatibility with constant inner products yields
  $ chevron.l nabla_(X_u) nabla_(X_v) X_v, X_u chevron.r = -chevron.l nabla_v v, nabla_u u chevron.r = -chevron.l B(v, v), B(u, u) chevron.r, $
  $ -chevron.l nabla_(X_v) nabla_(X_u) X_v, X_u chevron.r = chevron.l nabla_u v, nabla_v u chevron.r = chevron.l delta - alpha, delta + alpha chevron.r = ||delta||^2 - ||alpha||^2. $
  For the bracket term $2 chevron.l nabla_alpha v, u chevron.r$, applying the Koszul formula once more gives
  $ 2 chevron.l nabla_alpha v, u chevron.r = -chevron.l op("ad")_alpha v, u chevron.r + chevron.l op("ad")_v u, alpha chevron.r - chevron.l op("ad")_u alpha, v chevron.r = chevron.l alpha, B(v, u) - B(u, v) chevron.r - 2 ||alpha||^2 = 2 chevron.l alpha, beta chevron.r - 2 ||alpha||^2, $
  where we used $-chevron.l op("ad")_alpha v, u chevron.r = chevron.l op("ad")_v alpha, u chevron.r = chevron.l alpha, B(v, u) chevron.r$ and $op("ad")_v u = -2 alpha$. Summing the three contributions gives the stated formula.
]

#theorem([Arnold's negative curvature calculation on $op("SDiff")(TT^2)$ (1966)])[
  Let the flat torus $TT^2 = RR^2 slash (2 pi ZZ)^2$ have area $S=4 pi^2$, and let $u_k(x) := cos(k dot.c x) k^perp$ for $k in ZZ^2 without {0}$. For $k,l != 0$ with $k != plus.minus l$, the sectional curvature of the two-plane spanned by $u_k,u_l$ for the unnormalized kinetic $L^2$ metric is
  $ K_(L^2)(u_k,u_l) = -((k and l)^4) / (2 S |k|^2 |l|^2) (1/(|k+l|^2) + 1/(|k-l|^2)), $
  where $k and l := k_1 l_2 - k_2 l_1$. Thus it is strictly negative for non-collinear $k,l$ and zero for collinear $k,l$ within this range. For any smooth divergence-free $v$ linearly independent of $u_k$, $K_(L^2)(u_k,v) <= 0$, with equality precisely when every nonzero Fourier mode of $v$ is parallel to $k$ as a wavevector. Equivalently, $v$ is a parallel shear in the direction $k^perp$ plus an arbitrary spatially constant field.
] <p8-mfd-thm-arnold-t2>

#proof[
  Near the identity, smooth maps of the flat torus can be written in displacement coordinates $x |-> x + f(x)$ modulo the period lattice. The ambient $L^2$ inner product on displacements is flat. Along its volume-preserving submanifold, the right-invariant fields are $X_v(phi)=v compose phi$, and the ambient derivative of $X_v$ along $X_u$ is $(nabla_u v) compose phi$. Hodge decomposition transported by $phi$ splits the ambient tangent space orthogonally into divergence-free and gradient components. Thus the second fundamental form at the identity is $II(u,v) := (I-PP) nabla_u v = nabla Delta^(-1) op("div")(nabla_u v)$.
  The Gauss identity follows by splitting the flat ambient derivative into tangential and normal parts; it gives the curvature numerator
  $ chevron.l R(u,v)v,u chevron.r_(L^2) = chevron.l II(u,u),II(v,v) chevron.r_(L^2) - ||II(u,v)||_(L^2)^2. $
  Since $u_k dot.c k=0$, we have $nabla_(u_k) u_k=0$, leaving only the negative square. For divergence-free $v$,
  $ op("div")(nabla_(u_k) v) = -sin(k dot.c x) (k^perp dot.c nabla)(k dot.c v). $
  The sine vanishes on a set with empty interior, so this divergence is zero exactly when $(k^perp dot.c nabla)(k dot.c v)=0$. For a Fourier wavevector $m$ not parallel to $k$, this forces $k dot.c hat(v)(m)=0$, while $m dot.c hat(v)(m)=0$ follows from incompressibility. Hence $hat(v)(m)=0$. The remaining nonzero modes are parallel to $k$ as wavevectors and have velocities perpendicular to $k$; the zero mode is unrestricted.

  For $v=u_l$, the divergence is $-(k and l)^2 sin(k dot.c x) sin(l dot.c x)$, the difference of cosine modes $k-l$ and $k+l$ with coefficients of absolute value $(k and l)^2/2$. They are nonzero distinct modes up to sign. A cosine mode with wavevector $m != 0$ contributes $||nabla Delta^(-1) cos(m dot.c x)||_(L^2)^2 = S/(2 |m|^2)$. Orthogonality gives $||II(u_k,u_l)||_(L^2)^2 = (S (k and l)^4/8) (|k+l|^(-2)+|k-l|^(-2))$. Dividing the negative of this by $||u_k||_(L^2)^2 ||u_l||_(L^2)^2 = S^2 |k|^2 |l|^2/4$ gives the formula.
]

#remark([Geodesic deviation, curvature signs, and Ebin--Marsden Sobolev geometry])[
  + *Geodesic deviation:* Along an Euler geodesic $phi_t$, infinitesimal perturbations satisfy $D_t^2 J + R(J,dot(phi)_t) dot(phi)_t=0$ (#part-ref(<dg-def-jacobi>, [Part IX, Jacobi fields])). For example, along a unit-speed geodesic with a parallel transverse direction on which the curvature operator equals $-kappa^2$, the scalar amplitude satisfies $j'' - kappa^2 j=0$ and has an exponentially growing mode. A single negative sectional curvature value does not establish such a rate along a whole trajectory.
  + *Both curvature signs occur:* The shear calculation does not imply nonpositivity for all two-planes. Arnold (1966, Section 11) also gives positive sections for the flat two-torus.
  + *Sobolev geometry (Ebin--Marsden):* On a closed manifold of dimension $d$, $op("SDiff")^s(M)$ for $s>d/2+1$ is a Hilbert manifold and the Euler geodesic spray is smooth there. This yields local well-posedness and smooth dependence of the Lagrangian flow on initial data. Smooth dependence in Lagrangian coordinates is not a claim of smooth dependence for the Eulerian solution map in the same Sobolev norm.
] <p8-mfd-rem-arnold-unpredictability>

#reference-note[
  *Euler:* Beale--Kato--Majda, _Remarks on the breakdown of smooth solutions for the 3-D Euler equations_, Comm. Math. Phys. 94 (1984), 61--66, #link("https://doi.org/10.1007/BF01212349")[DOI]. Yudovich, _Non-stationary flow of an ideal incompressible liquid_, USSR Comput. Math. Math. Phys. 3 (1963), 1407--1456, #link("https://doi.org/10.1016/0041-5553(63)90247-7")[DOI]; for the whole-plane bounded-vorticity class, Crippa--Stefani, _An elementary proof of existence and uniqueness for the Euler flow in localized Yudovich spaces_, Calc. Var. Partial Differential Equations 63 (2024), Theorems 1.6 and 1.8 with bounded growth function, #link("https://doi.org/10.1007/s00526-024-02750-4")[DOI].

  *Navier--Stokes:* Leray, Acta Math. 63 (1934), 193--248, #link("https://doi.org/10.1007/BF02547354")[DOI]; Hopf, Math. Nachr. 4 (1951), 213--231, #link("https://doi.org/10.1002/mana.3210040121")[DOI]; Prodi, Ann. Mat. Pura Appl. 48 (1959), 173--182, #link("https://doi.org/10.1007/BF02410664")[DOI]; Serrin, Arch. Rational Mech. Anal. 9 (1962), 187--195, #link("https://doi.org/10.1007/BF00253344")[DOI]. For the endpoint see Escauriaza--Seregin--#("\u{0160}")ver#("\u{00E1}")k, _$L^(3,infinity)$-solutions of the Navier--Stokes equations and backward uniqueness_, Russian Math. Surveys 58 (2003), 211--250, #link("https://doi.org/10.1070/RM2003v058n02ABEH000609")[DOI]. For the local formulation, see Phuc, _The Navier--Stokes equations in nonendpoint borderline Lorentz spaces_, Theorem 1.4, #link("https://doi.org/10.1007/s00021-015-0229-2")[DOI]. For the gradient criterion see Caffarelli--Kohn--Nirenberg, _Partial regularity of suitable weak solutions of the Navier--Stokes equations_, Comm. Pure Appl. Math. 35 (1982), 771--831, #link("https://doi.org/10.1002/cpa.3160350604")[DOI]. The nonuniqueness results are Buckmaster--Vicol, Ann. of Math. 189 (2019), 101--144, #link("https://doi.org/10.4007/annals.2019.189.1.3")[DOI], and Albritton--Bru#("\u{00E8}")--Colombo, Ann. of Math. 196 (2022), 415--455, #link("https://doi.org/10.4007/annals.2022.196.1.3")[DOI].

  *Onsager:* Constantin--E--Titi, Comm. Math. Phys. 165 (1994), 207--209, #link("https://doi.org/10.1007/BF02099744")[DOI]; Cheskidov--Constantin--Friedlander--Shvydkoy, Nonlinearity 21 (2008), 1233--1252, #link("https://doi.org/10.1088/0951-7715/21/6/005")[DOI]; Isett, _A proof of Onsager's conjecture_, Ann. of Math. 188 (2018), 871--963, #link("https://doi.org/10.4007/annals.2018.188.3.4")[DOI]; Buckmaster--De Lellis--Sz#("\u{00E9}")kelyhidi--Vicol, _Onsager's conjecture for admissible weak solutions_, Comm. Pure Appl. Math. 72 (2019), 229--274, #link("https://doi.org/10.1002/cpa.21781")[DOI].

  *Geometry:* Arnold, Ann. Inst. Fourier 16 (1966), 319--361, Sections 9 and 11 (Theorem 9), #link("https://doi.org/10.5802/aif.233")[DOI]; Ebin--Marsden, _Groups of diffeomorphisms and the motion of an incompressible fluid_, Ann. of Math. 92 (1970), 102--163, #link("https://doi.org/10.2307/1970699")[DOI].
] <p8-mfd-ref-note>

== Exercises <p8-mfd-sec-exercises>

#exercise("Log-Lipschitz regularity of 2D velocity from bounded vorticity")[
  Let $omega in L^1 (RR^2) inter L^infinity (RR^2)$ and let $u = K_2 * omega$ be the 2D Biot--Savart velocity of @p8-mfd-def-euler-leray.
  + By splitting the integral for $u(x) - u(y)$ into the regions $|x - z| <= 2 |x - y|$, $2 |x - y| < |x - z| <= 1$, and $|x - z| > 1$ (assuming $|x - y| < 1 / 2$), prove that $u$ is *log-Lipschitz*:
    $ |u(x) - u(y)| <= C (||omega||_(L^1) + ||omega||_(L^infinity)) |x - y| (1 + log(1 / (|x - y|))). $
  + Deduce via Osgood's ODE uniqueness criterion that the Lagrangian particle trajectories $dot(X)(t) = u(X(t), t)$ of a Yudovich solution (@p8-mfd-thm-yudovich) are uniquely determined for every initial point $X(0) = a in RR^2$, even when $nabla u in.not L^infinity$.
] <p8-mfd-exer-log-lipschitz>

#exercise([2D Navier--Stokes enstrophy identity and global smoothness])[
  Let $u$ be a smooth solution of the 2D incompressible Navier--Stokes equations on $TT^2$ with scalar vorticity $omega = partial_1 u_2 - partial_2 u_1$.
  + Derive the 2D viscous vorticity equation $partial_t omega + (u dot.c nabla) omega = nu Delta omega$ and prove the *enstrophy dissipation identity*
    $ (dif) / (dif t) ((1 / 2) ||omega(t)||_(L^2 (TT^2))^2) + nu ||nabla omega(t)||_(L^2 (TT^2))^2 = 0. $
  + Use Ladyzhenskaya's inequality $||w||_(L^4)^2 <= C ||w||_(L^2) ||nabla w||_(L^2)$ for zero-mean $w$, or its inhomogeneous version for general fields, to prove that two 2D Leray--Hopf solutions with the same $L^2_sigma$ data coincide. First justify testing the difference equation using the energy-class embedding into $L^4_t L^4_x$ on finite time intervals. The difference has zero spatial mean.
  + Show how the enstrophy identity and $||nabla u||_(L^2)=||omega||_(L^2)$ bound the $H^1$ norm of a strong solution. Use local $H^1$ well-posedness and a restart at almost any positive time to deduce global interior smoothness of the 2D Leray--Hopf solution.
] <p8-mfd-exer-2d-ns>

#exercise([Besov embedding and the Constantin--E--Titi endpoint])[
  + Verify directly that for any $alpha in (0, 1)$, $C^alpha (TT^d) subset.eq B^alpha_(3, infinity)(TT^d)$ with $[u]_(B^alpha_(3, infinity)) <= |TT^d|^(1 / 3) [u]_(C^alpha)$.
  + Suppose a weak Euler solution $u in L^3(0,T; B^(1/3)_(3,infinity)(TT^d))$ has $lim_(|y| -> 0) |y|^(-1/3) ||u(dot.c-y,t)-u(dot.c,t)||_(L^3)=0$ for almost every $t$. This is the little-Besov condition $u(t) in B^(1/3)_(3,c_0)$. In the bounds of @p8-mfd-lem-cet-commutator, restrict the increment supremum to $0<|y|<=epsilon$ and use dominated convergence in the energy estimate of @p8-mfd-thm-cet to prove conservation.
] <p8-mfd-exer-cet-endpoint>

#exercise([Euler's rigid body vs. ideal fluid and explicit $op("SDiff")(TT^2)$ curvatures])[
  + On $G = op("SO")(3)$ with a *left*-invariant metric $chevron.l Omega_1, Omega_2 chevron.r = I Omega_1 dot.c Omega_2$ (inertia tensor $I = op("diag")(I_1, I_2, I_3)$), derive the Euler--Arnold equation $I dot(Omega) = (I Omega) times Omega$ and note the sign reversal relative to right-invariant metrics on $op("SDiff")(M)$.
  + Evaluate @p8-mfd-thm-arnold-t2 explicitly for $k = (1, 0)$ paired with $l = (0, 1)$, $l = (1, 1)$, and $l = (1, n)$ ($n in ZZ_(>= 1)$), and compute the asymptotic behavior of $K_(L^2)(u_((1, 0)), u_((1, n)))$ as $n -> infinity$.
] <p8-mfd-exer-arnold-curvature>