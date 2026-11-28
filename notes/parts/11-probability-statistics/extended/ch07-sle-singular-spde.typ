#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Schramm-Loewner Evolution and Singular Stochastic PDEs <p11-note-sle-singular-spde>

Classical stochastic analysis (#part-ref(<ps-u2-thm-ito>, [Part XI, Chapter 2])) and linear stochastic PDEs (#part-ref(<ps-xa-sec-spde>, [Part XI, Extended Note 1])) describe random evolutions amenable to It#("\u{00F4}") calculus or mild semigroup integration. Two breakthroughs of modern probability push far beyond that boundary by fusing stochastic calculus with complex analysis, representation theory, and harmonic analysis. First, *Schramm--Loewner Evolution* ($"SLE"_kappa$) feeds one-dimensional Brownian motion into Loewner's conformal flow to classify all conformally invariant random planar interfaces at criticality, linking planar statistical mechanics directly to two-dimensional conformal field theory (2D CFT). Second, *singular stochastic PDEs*---exemplified by the Kardar--Parisi--Zhang (KPZ) equation and stochastic quantization of Euclidean $Phi^4_d$ quantum field theory (#part-ref(<p11-note-qft-rg-super>, [Part XI, Extended Note 5]))---involve nonlinearities of genuine Schwartz distributions where classical multiplication fails, requiring probabilistic Wick renormalization coupled with Hairer's *regularity structures* or the Gubinelli--Imkeller--Perkowski *paracontrolled calculus*.

== Loewner's Differential Equation and Chordal $"SLE"_kappa$ <p11-sle-sec-loewner>

Let $HH := {z in CC : op("Im")(z) > 0}$ denote the open upper half-plane. Planar interfaces growing from $0$ to $infinity$ inside $HH$ are encoded via conformal uniformization (#part-ref(<cha-c03-def-conformal>, [Part VII, Chapter 3])) of their complementary simply connected domains.

#definition("Compact half-plane hulls and half-plane capacity")[
  A *compact $HH$-hull* is a bounded subset $K subset.eq HH$ such that $K = HH inter overline(K)$ and $H_K := HH without K$ is simply connected. By the Riemann mapping theorem and Schwarz reflection across $RR without overline(K)$, there exists a unique conformal bijection $g_K : H_K -> HH$ satisfying the *hydrodynamic normalization* at infinity:
  $ g_K(z) = z + frac(a(K), z) + O(|z|^(-2)) quad "as" z -> infinity. $
  The coefficient $op("hcap")(K) := a(K) = lim_(z -> infinity) z (g_K(z) - z)$ is called the *half-plane capacity* of $K$.
] <p11-sle-def-hcap>

#proposition("Fundamental properties of half-plane capacity")[
  For any compact $HH$-hulls $K, K_1, K_2$ and any $r > 0$:
  + *Reality and nonnegativity:* $op("hcap")(K) in [0, infinity)$, with $op("hcap")(K) = 0$ if and only if $K = emptyset$.
  + *Scaling and translation:* $op("hcap")(r K) = r^2 op("hcap")(K)$ with $g_(r K)(z) = r g_K(z / r)$, and $op("hcap")(K + x) = op("hcap")(K)$ for all $x in RR$.
  + *Composition additivity:* If $K_1 subset.eq K_2$, then $g_(K_2) = g_(g_(K_1)(K_2 without K_1)) compose g_(K_1)$ and $op("hcap")(K_2) = op("hcap")(K_1) + op("hcap")(g_(K_1)(K_2 without K_1))$.
] <p11-sle-prop-hcap>

#proof[
  Choose $R > 0$ with $overline(K) subset.eq D_R(0)$. On $HH without overline(D_R(0))$, the function $f(z) := g_K(z) - z$ is holomorphic, vanishes at $infinity$, and is real on $RR without [-R, R]$. Schwarz reflection extends $f$ holomorphically to $CC without overline(D_R(0))$ with $f(overline(z)) = overline(f(z))$, forcing all Laurent coefficients in $f(z) = sum_(n >= 1) a_n z^(-n)$---in particular $op("hcap")(K) = a_1$---to be real. Moreover, $u(z) := op("Im")(z - g_K(z))$ is bounded and harmonic on $H_K$, vanishes on $RR without overline(K)$, and tends to $op("Im")(z) > 0$ on $partial K inter HH$. By the Poisson representation (#part-ref(<cha-c03-thm-poisson>, [Part VII, Chapter 3])) or stopped planar Brownian motion $(B_s)$ hitting $RR union K$ at $tau$, $u(z) = EE_z[op("Im")(B_tau)] >= 0$ on $H_K$, with strict positivity $u(z) > 0$ on $H_K$ whenever $K != emptyset$ (if $u equiv 0$, then $g_K(z) - z$ is real and hence constant, forcing $K = emptyset$). On the semicircle $|z| = R$ ($0 <= theta <= pi$), $u(R e^(i theta)) = -op("Im")(sum_(n >= 1) a_n R^(-n) e^(-i n theta)) = sum_(n >= 1) a_n R^(-n) sin(n theta)$; integrating against $sin theta$ yields
  $ op("hcap")(K) = a_1 = frac(2 R, pi) integral_0^pi u(R e^(i theta)) sin theta dif theta >= 0, $
  which is strictly positive whenever $K != emptyset$ (since $u(R e^(i theta)) > 0$ and $sin theta > 0$ on $(0, pi)$).

  For scaling, $z |-> r g_K(z / r)$ maps $H_(r K)$ conformally onto $HH$ with expansion $z + r^2 op("hcap")(K) / z + O(|z|^(-2))$; uniqueness of hydrodynamic normalization forces $g_(r K)(z) = r g_K(z / r)$ and $op("hcap")(r K) = r^2 op("hcap")(K)$. Translation invariance follows identically from $g_(K + x)(z) = g_K(z - x) + x$. Finally, for $K_1 subset.eq K_2$, set $tilde(K) := g_(K_1)(K_2 without K_1)$; expanding $g_(tilde(K)) compose g_(K_1) : H_(K_2) -> HH$ at $infinity$ gives
  $ g_(tilde(K))(g_(K_1)(z)) = g_(K_1)(z) + frac(op("hcap")(tilde(K)), g_(K_1)(z)) + O(|z|^(-2)) = z + frac(op("hcap")(K_1) + op("hcap")(tilde(K)), z) + O(|z|^(-2)), $
  establishing both the composition identity and capacity additivity.
] <p11-sle-proof-hcap>

A continuously growing family of hulls parameterized by half-plane capacity obeys an ordinary differential equation in $HH$ driven by a single real-valued function $W_t$.

#theorem("Chordal Loewner differential equation")[
  Let $W : [0, infinity) -> RR$ be continuous. For each $z in HH$, the initial value problem
  $ partial_t g_t(z) = frac(2, g_t(z) - W_t), quad g_0(z) = z, $
  admits a unique maximal solution on $[0, tau(z))$, where the *swallowing time* is $tau(z) := sup{t >= 0 : inf_(s in [0, t]) |g_s(z) - W_s| > 0}$. Setting $K_t := {z in HH : tau(z) <= t}$, each $K_t$ is a compact $HH$-hull with $op("hcap")(K_t) = 2 t$, and $g_t : HH without K_t -> HH$ is the unique hydrodynamically normalized conformal map $g_(K_t)$.
] <p11-sle-thm-loewner>

#proof[
  Fix $z in HH$. Since $(t, w) |-> 2 / (w - W_t)$ is continuous in $t$ and holomorphic (locally Lipschitz) in $w$ on $HH$, Picard--Lindel#("\u{00F6}")f yields a unique maximal solution $g_t(z)$ up to the first time $tau(z)$ when $g_t(z) - W_t -> 0$ or blows up. Separating imaginary parts gives
  $ partial_t op("Im")(g_t(z)) = -frac(2 op("Im")(g_t(z)), |g_t(z) - W_t|^2) < 0, $
  so $0 < op("Im")(g_t(z)) <= op("Im")(z)$ decreases strictly and blowup cannot occur before $g_t(z) - W_t -> 0$. ODE uniqueness implies $g_t$ is injective on $H_t := {z in HH : tau(z) > t}$, and holomorphic dependence on initial data makes $g_t : H_t -> HH$ holomorphic.

  To verify surjectivity onto $HH$ (and simple connectivity of $H_t$), fix $t > 0$ and $w in HH$ and solve the *backward Loewner ODE*
  $ partial_s h_s(w) = -frac(2, h_s(w) - W_(t - s)), quad h_0(w) = w, quad s in [0, t]. $
  Here $partial_s op("Im")(h_s(w)) = +2 op("Im")(h_s(w)) / |h_s(w) - W_(t - s)|^2 > 0$, so $op("Im")(h_s(w)) >= op("Im")(w) > 0$ and $|partial_s h_s(w)| <= 2 / op("Im")(w)$ on $[0, t]$. Thus $h_s(w)$ exists globally on $[0, t]$ inside $HH$, defining a holomorphic inverse $h_t : HH -> H_t$ with $g_t(h_t(w)) = w$; hence $g_t : H_t -> HH$ is a conformal bijection and $H_t$ is simply connected.

  Finally, set $M_t := sup_(s in [0, t]) |W_s|$ and take $|z| > max(2 M_t, sqrt(32 t))$ (so $|z| > 2 M_t$ and $|z|^2 > 32 t$). While $|g_s(z) - z| <= |z| / 4$ on $[0, s_0]$ ($s_0 <= t$), we have $|g_s(z) - W_s| >= |z| - |g_s(z) - z| - M_t > |z| / 4$, giving $|g_s(z) - z| <= 8 s / |z| <= 8 t / |z| < |z| / 4$. By continuity $tau(z) > t$ (so $K_t$ is bounded) and $g_s(z) = z + O(|z|^(-1))$ uniformly on $[0, t]$. Substituting this into the integral form yields
  $ g_t(z) - z = integral_0^t frac(2, z - W_s + O(|z|^(-1))) dif s = frac(2 t, z) + O(|z|^(-2)) quad "as" z -> infinity, $
  confirming $g_t = g_(K_t)$ and $op("hcap")(K_t) = 2 t$.
] <p11-sle-proof-loewner>

#remark("Converse Loewner characterization")[
  Conversely, any strictly growing family of compact $HH$-hulls $(K_t)_(t >= 0)$ parameterized by $op("hcap")(K_t) = 2 t$ and satisfying the *local growth condition* $lim_(delta -> 0^+) sup_(t in [0, T]) op("diam")(g_(K_t)(K_(t + delta) without K_t)) = 0$ is generated by the chordal Loewner equation for a unique continuous driving function $W_t$ (Lawler, Ch. 4).
] <p11-sle-rem-converse>

Schramm's foundational discovery (2000) is that combining conformal invariance with the Markov property of critical lattice interfaces uniquely determines the driving process $W_t$ up to a single real diffusivity parameter $kappa >= 0$.

#definition("Chordal Schramm\u{2013}Loewner Evolution")[
  For $kappa >= 0$, *chordal $"SLE"_kappa$* in $(HH; 0, infinity)$ is the random Loewner chain $(g_t, K_t)_(t >= 0)$ generated by $W_t := sqrt(kappa) B_t$, where $(B_t)_(t >= 0)$ is a standard one-dimensional Brownian motion (#part-ref(<ps-u2-def-brownian>, [Part XI, Chapter 2])). For any simply connected domain $D$ with distinct prime ends $a, b in partial D$, chordal $"SLE"_kappa$ in $(D; a, b)$ is the image of chordal $"SLE"_kappa$ in $(HH; 0, infinity)$ under a conformal bijection $phi : (HH; 0, infinity) -> (D; a, b)$.
] <p11-sle-def-sle>

#theorem("Schramm's classification and scaling invariance")[
  Suppose $(mu_(D; a, b))$ is a family of laws on locally growing hulls from $a$ to $b$ in simply connected domains $(D; a, b)$ satisfying:
  + *Conformal invariance:* $phi_* mu_(D; a, b) = mu_(D'; a', b')$ for every conformal bijection $phi : (D; a, b) -> (D'; a', b')$.
  + *Domain Markov property:* Under $mu_(HH; 0, infinity)$ parameterized by $op("hcap")(K_t) = 2 t$ with driving function $W_t$ and filtration $cal(F)_t = sigma(W_s : s <= t)$, the conditional law of $(g_t(K_(t + s) without K_t) - W_t)_(s >= 0)$ given $cal(F)_t$ equals $mu_(HH; 0, infinity)$.
  + *Reflection symmetry:* $mu_(HH; 0, infinity)$ is invariant under $z |-> -overline(z)$.

  Then there exists a unique $kappa >= 0$ such that $W_t = sqrt(kappa) B_t$ in law, i.e., $mu_(HH; 0, infinity)$ is chordal $"SLE"_kappa$. Moreover, chordal $"SLE"_kappa$ is *scale-invariant*: for every $r > 0$, $(r^(-1) K_(r^2 t))_(t >= 0) =^d (K_t)_(t >= 0)$, so the law on $(D; a, b)$ does not depend on the choice of $phi$.
] <p11-sle-thm-schramm>

#proof[
  Fix $t >= 0$ and define the shifted flow $tilde(g)_s^(t)(w) := g_(t + s)(g_t^(-1)(w + W_t)) - W_t$ for $s >= 0$. By @p11-sle-prop-hcap, $tilde(g)_s^(t)$ is the hydrodynamically normalized map for the shifted increment hull $tilde(K)_s^(t) := g_t(K_(t + s) without K_t) - W_t$ of capacity $2 s$. Differentiating in $s$ via @p11-sle-thm-loewner at $z = g_t^(-1)(w + W_t)$ yields
  $ partial_s tilde(g)_s^(t)(w) = frac(2, g_(t + s)(z) - W_(t + s)) = frac(2, tilde(g)_s^(t)(w) - (W_(t + s) - W_t)), quad tilde(g)_0^(t)(w) = w. $
  Hence the driving function of $(tilde(K)_s^(t))_(s >= 0)$ is the increment process $(W_(t + s) - W_t)_(s >= 0)$. The domain Markov property states that $(tilde(K)_s^(t))_(s >= 0)$ is independent of $cal(F)_t$ and distributed as $(K_s)_(s >= 0)$; uniqueness of the driving function therefore implies that $(W_t)_(t >= 0)$ is a continuous process with $W_0 = 0$ and stationary independent increments.

  Every continuous process with stationary independent increments is a Brownian motion with drift, $W_t = sqrt(kappa) B_t + mu t$ ($kappa >= 0$, $mu in RR$). Reflection $z |-> -overline(z)$ sends $g_t(z) |-> -overline(g_t(-overline(z)))$ and $W_t |-> -W_t$, forcing $mu = 0$ (as does scaling $z |-> r z$ under conformal invariance of $(HH; 0, infinity)$). For scaling invariance of $"SLE"_kappa$, set $hat(g)_t(z) := r^(-1) g_(r^2 t)(r z)$, which maps $HH without r^(-1) K_(r^2 t)$ onto $HH$ and satisfies
  $ partial_t hat(g)_t(z) = frac(2 r, g_(r^2 t)(r z) - W_(r^2 t)) = frac(2, hat(g)_t(z) - r^(-1) W_(r^2 t)). $
  By Brownian scaling, $(r^(-1) sqrt(kappa) B_(r^2 t))_(t >= 0) =^d (sqrt(kappa) B_t)_(t >= 0)$, whence $(r^(-1) K_(r^2 t))_(t >= 0) =^d (K_t)_(t >= 0)$. Because any two conformal bijections $(HH; 0, infinity) -> (D; a, b)$ differ by precomposition with $z |-> r z$ ($r > 0$), the law on $(D; a, b)$ is canonical.
] <p11-sle-proof-schramm>

A priori, @p11-sle-thm-loewner produces growing hulls $(K_t)$. The central geometric theorem of SLE proves that these hulls are generated by a continuous random curve whose topology undergoes two sharp phase transitions as $kappa$ varies.

#theorem("Rohde\u{2013}Schramm curve generation and phase transitions")[
  For every $kappa >= 0$, the limit $gamma(t) := lim_(y -> 0^+) g_t^(-1)(W_t + i y)$ exists almost surely for all $t >= 0$ simultaneously, defining a continuous *SLE trace* $gamma : [0, infinity) -> overline(HH)$ with $lim_(t -> infinity) |gamma(t)| = infinity$ such that $HH without K_t$ is the unbounded connected component of $HH without gamma[0, t]$. Moreover, $gamma$ exhibits three distinct topological phases:
  + *Simple phase ($0 <= kappa <= 4$):* $gamma$ is a.s. a simple curve with $gamma(0, infinity) subset.eq HH$ and $K_t = gamma((0, t])$.
  + *Self-touching phase ($4 < kappa < 8$):* $gamma$ is a.s. non-simple, intersects itself and $RR$ infinitely often, swallows every $z in HH$ in finite time ($tau(z) < infinity$ a.s.), yet hits no fixed $z in HH$ ($gamma[0, infinity) != overline(HH)$).
  + *Space-filling phase ($kappa >= 8$):* $gamma$ is a.s. a space-filling curve, $gamma[0, infinity) = overline(HH)$.
] <p11-sle-thm-rohde-schramm>

#proof-sketch[
  When $kappa = 0$, $W_t equiv 0$ and $gamma(t) = 2 sqrt(t) i$ is the deterministic vertical ray (@p11-sle-exer-slit). For $kappa > 0$, the phase transition at $kappa = 4$ is governed by a one-dimensional Bessel process. For any real boundary point $x in RR without {0}$, set $X_t := g_t(x) - W_t$ for $t < tau(x)$ (which preserves the sign of $x$), rescale $Y_t := |X_t| / sqrt(kappa) = op("sgn")(x) X_t / sqrt(kappa) > 0$, and let $tilde(B)_t := -op("sgn")(x) B_t$ be a standard Brownian motion. By @p11-sle-thm-loewner,
  $ dif Y_t = frac(2 / kappa, Y_t) dif t + dif tilde(B)_t = frac(delta - 1, 2 Y_t) dif t + dif tilde(B)_t, quad "with Bessel dimension" quad delta = 1 + frac(4, kappa). $
  Using the Bessel scale function $s(y) = y^(2 - delta) = y^(1 - 4 / kappa)$ for $delta != 2$ ($kappa != 4$) and $s(y) = log y$ for $delta = 2$ ($kappa = 4$) (@p11-sle-exer-bessel-duality), $Y_t$ hits $0$ in finite time a.s. iff $delta < 2$, and stays strictly positive forever iff $delta >= 2$. Solving $1 + 4 / kappa >= 2$ gives $0 < kappa <= 4$: hence $tau(x) = infinity$ a.s. for $kappa <= 4$ (preventing boundary/self-touching via the domain Markov property), whereas $tau(x) < infinity$ a.s. for $kappa > 4$ (forcing $gamma$ to touch $RR$ and itself infinitely often).

  Existence and continuity of $gamma(t)$ require uniform modulus-of-continuity control on $g_t^(-1)(W_t + i y)$ as $y -> 0^+$; Rohde--Schramm (2005) prove this for all $kappa != 8$ via sharp moment bounds on $|(g_t^(-1))'(W_t + i y)|^p$ from the backward Loewner flow, while Lawler--Schramm--Werner (2004) establish continuity and space-filling at $kappa = 8$ by identifying $"SLE"_8$ as the scaling limit of the uniform spanning tree (UST) Peano curve. The transition to space-filling at $kappa = 8$ matches the vanishing of the interior codimension $1 - kappa / 8$ in @p11-sle-thm-beffara.
] <p11-sle-sketch-rohde-schramm>

#theorem("Beffara's Hausdorff dimension formula")[
  For every $kappa > 0$, the Hausdorff dimension of the chordal $"SLE"_kappa$ trace satisfies
  $ op("dim")_H(gamma[0, infinity)) = min(1 + frac(kappa, 8), 2) quad "almost surely." $
] <p11-sle-thm-beffara>

#proof-sketch[
  For $kappa >= 8$, $gamma$ is space-filling by @p11-sle-thm-rohde-schramm so $op("dim")_H(gamma) = 2$. For $0 < kappa < 8$, the exponent $d := 1 + kappa / 8$ arises from the *SLE Green's function martingale*. Fix $z in HH$ and write $Z_t = X_t + i Y_t := g_t(z) - W_t$, $Upsilon_t(z) := Y_t / |g_t'(z)|$ (half the conformal radius of $z$ in $H_t$), and $sin Theta_t := Y_t / |Z_t|$. Differentiating the Loewner ODE gives $partial_t g_t'(z) = -2 g_t'(z) / Z_t^2$, hence
  $ partial_t log Upsilon_t(z) = -frac(2, |Z_t|^2) + op("Re")(frac(2, Z_t^2)) = -frac(4 Y_t^2, |Z_t|^4) = -frac(4 sin^2 Theta_t, |Z_t|^2). $
  Applying It#("\u{00F4}")'s formula (#part-ref(<ps-u2-thm-ito>, [Part XI, Chapter 2])) to $M_t(z) := Upsilon_t(z)^a (sin Theta_t)^b$ shows that the $dif t$ drift vanishes identically if and only if $(a, b) = (0, 0)$ or $a = kappa / 8 - 1 = -(2 - d)$ and $b = 8 / kappa - 1$, with initial value $G(z) := M_0(z) = (op("Im") z)^(d - 2) (sin arg z)^(8 / kappa - 1)$. Prior to swallowing, the Koebe $1 / 4$-theorem makes $Upsilon_t(z)$ comparable to $op("dist")(z, partial H_t) = min(op("dist")(z, K_t), op("Im") z)$. Stopping $M_t(z)$ at $sigma_epsilon := inf{t >= 0 : Upsilon_t(z) <= epsilon}$ and controlling the angular factor $(sin Theta_(sigma_epsilon))^(8 / kappa - 1)$ via the $M_t$-tilted (two-sided radial SLE) law yields the sharp one-point estimate $PP(op("dist")(z, gamma) <= epsilon) asymp epsilon^(2 - d) (op("Im") z)^(d - 2) (sin arg z)^(8 / kappa - 1)$ for $epsilon << op("Im") z$ (Rohde--Schramm 2005; Lawler). Covering compact subsets of $HH$ by $O(epsilon^(-2))$ balls of radius $epsilon$ gives $op("dim")_H(gamma) <= d$. Beffara (2008) proves the matching lower bound $op("dim")_H(gamma) >= d$ via Frostman's energy method from a sharp two-point correlation bound $PP(op("dist")(z, gamma) <= epsilon, op("dist")(w, gamma) <= epsilon) <= C epsilon^(2 (2 - d)) |z - w|^(-(2 - d))$ on compact subsets of $HH$.
] <p11-sle-sketch-beffara>

== Martingale Observables, Locality, Restriction, and 2D CFT <p11-sle-sec-cft>

A decisive strength of Loewner's equation is that conformally covariant observables evaluated in the evolving domain $H_t = HH without K_t$ become local martingales (#part-ref(<ps-u2-def-martingale>, [Part XI, Chapter 2])). By It#("\u{00F4}")'s formula, vanishing of the drift yields exact differential equations producing Cardy's crossing formula, locality and restriction, and the exact central charge of 2D conformal field theory.

#theorem("Swallowing probabilities and Cardy's crossing formula")[
  Let $kappa > 4$ and let $a < 0 < b$ be real points with swallowing times $tau_a, tau_b$ under chordal $"SLE"_kappa$ in $(HH; 0, infinity)$. Then
  $ PP(tau_b < tau_a) = frac(integral_0^(U_0) (u (1 - u))^(-4 / kappa) dif u, integral_0^1 (u (1 - u))^(-4 / kappa) dif u), quad "where" quad U_0 := frac(-a, b - a) in (0, 1). $
  In particular, at $kappa = 6$, this reduces to *Cardy's crossing formula* for critical $2$D percolation:
  $ PP(tau_b < tau_a) = frac(Gamma(2 / 3), Gamma(1 / 3)^2) integral_0^(U_0) (u (1 - u))^(-2 / 3) dif u = frac(3 Gamma(2 / 3), Gamma(1 / 3)^2) U_0^(1 / 3) attach(F, bl: 2, br: 1)(frac(1, 3), frac(2, 3); frac(4, 3); U_0). $
] <p11-sle-thm-cardy>

#proof[
  For $t < tau := min(tau_a, tau_b)$, we have $X_t := g_t(a) < W_t < g_t(b) =: Y_t$ with $dif X_t = 2 / (X_t - W_t) dif t$, $dif Y_t = 2 / (Y_t - W_t) dif t$, and $dif W_t = sqrt(kappa) dif B_t$. Define the scale- and translation-invariant ratio $U_t := (W_t - X_t) / L_t in (0, 1)$, where $L_t := Y_t - X_t$. Differentiating $U_t$ gives $partial_(W_t) U_t = 1 / L_t$, $partial_(W_t)^2 U_t = 0$, $partial_(X_t) U_t = -(1 - U_t) / L_t$, and $partial_(Y_t) U_t = -U_t / L_t$. Using $X_t - W_t = -U_t L_t$ and $Y_t - W_t = (1 - U_t) L_t$, It#("\u{00F4}")'s formula (#part-ref(<ps-u2-thm-ito>, [Part XI, Chapter 2])) yields
  $ dif U_t = frac(1, L_t^2) (frac(2 (1 - U_t), U_t) - frac(2 U_t, 1 - U_t)) dif t + frac(sqrt(kappa), L_t) dif B_t = frac(1, L_t^2) (frac(2, U_t) - frac(2, 1 - U_t)) dif t + frac(sqrt(kappa), L_t) dif B_t. $
  For any $f in C^2(0, 1)$, applying It#("\u{00F4}")'s formula to $M_t := f(U_t)$ gives
  $ dif M_t = frac(1, L_t^2) (frac(kappa, 2) f''(U_t) + (frac(2, U_t) - frac(2, 1 - U_t)) f'(U_t)) dif t + frac(sqrt(kappa), L_t) f'(U_t) dif B_t. $
  Thus $M_t$ is a local martingale on $[0, tau)$ iff $f$ solves the linear ODE $(kappa / 2) f''(u) + (2 / u - 2 / (1 - u)) f'(u) = 0$, equivalently $((u (1 - u))^(4 / kappa) f'(u))' = 0$, whose general solution (including constants) satisfies $f'(u) = C (u (1 - u))^(-4 / kappa)$. Because $kappa > 4$, $-4 / kappa > -1$ is integrable at $0$ and $1$, so $f(u) := B(1 - 4 / kappa, 1 - 4 / kappa)^(-1) integral_0^u (s (1 - s))^(-4 / kappa) dif s$ extends continuously to $[0, 1]$ with $f(0) = 0$ and $f(1) = 1$. Moreover, $partial_t L_t = 2 / (Y_t - W_t) + 2 / (W_t - X_t) > 0$, so $L_t >= b - a > 0$ for all $t < tau$; hence $X_t$ and $Y_t$ cannot meet $W_t$ simultaneously ($tau_a != tau_b$ a.s.), and $U_t -> 1$ on ${tau_b < tau_a}$ while $U_t -> 0$ on ${tau_a < tau_b}$. Since $M_t = f(U_t) in [0, 1]$ is bounded and $tau < infinity$ a.s. (@p11-sle-thm-rohde-schramm), optional stopping (#part-ref(<ps-u2-thm-ost-bounded>, [Part XI, Chapter 2])) gives $PP(tau_b < tau_a) = EE[f(U_tau)] = f(U_0)$. Setting $kappa = 6$ gives $1 - 4 / 6 = 1 / 3$ and $B(1 / 3, 1 / 3)^(-1) = Gamma(2 / 3) / Gamma(1 / 3)^2$, proving Cardy's formula.
] <p11-sle-proof-cardy>

We now excise a fixed compact $HH$-hull $A$ bounded away from $0$ and compare chordal $"SLE"_kappa$ in $HH$ with its conformal image under $Phi_A(z) := g_A(z) - g_A(0) : (HH without A; 0, infinity) -> (HH; 0, infinity)$. This single It#("\u{00F4}") calculation simultaneously proves locality at $kappa = 6$, conformal restriction at $kappa = 8 / 3$, and the exact 2D CFT central charge $c(kappa)$.

#theorem("Locality, conformal restriction, and the 2D CFT central charge")[
  Let $A$ be a compact $HH$-hull with $0 in.not overline(A)$, let $Phi_A(z) := g_A(z) - g_A(0) : HH without A -> HH$, and let $I_A := RR without Phi_A(RR without overline(A)) subset.eq RR without {0}$ be the compact real boundary image of $partial A$ under the Schwarz-reflected extension of $Phi_A$. Let $(K_t)_(t >= 0)$ be chordal $"SLE"_kappa$ stopped at the closure-contact time $tau_A := inf{t >= 0 : overline(K_t) inter overline(A) != emptyset}$. For $t < tau_A$, set $K_t^* := Phi_A(K_t)$ and $Phi_t := g_(K_t^*) compose Phi_A compose g_t^(-1) : HH without g_t(A) -> HH$. Denote the *Schwarzian derivative* by $S f(x) := f'''(x) / f'(x) - (3 / 2) (f''(x) / f'(x))^2$. Then:
  + *Image driving process:* $W_t^* := Phi_t(W_t)$ satisfies $dif W_t^* = ((kappa - 6) / 2) Phi_t''(W_t) dif t + sqrt(kappa) Phi_t'(W_t) dif B_t$.
  + *Locality at $kappa = 6$:* At $kappa = 6$, the drift vanishes identically, so after time-changing $K_t^*$ by its own half-plane capacity $s(t) = op("hcap")(K_t^*) / 2$, $(K_(t(s))^*)_(s < s(tau_A))$ has the exact law of chordal $"SLE"_6$ in $HH$ stopped at the first time its closure intersects the mapped boundary obstacle $I_A$.
  + *Central charge martingale:* For every $kappa > 0$, the process
    $ M_t := Phi_t'(W_t)^alpha exp(-frac(c(kappa), 6) integral_0^t S Phi_s(W_s) dif s) $
    is a local martingale on $[0, tau_A)$ for
    $ alpha = frac(6 - kappa, 2 kappa), quad c(kappa) = frac((6 - kappa)(3 kappa - 8), 2 kappa). $
    For $kappa in (0, infinity) without {6}$, this is the unique nontrivial pair $(alpha, c) != (0, 0)$ making $M_t$ a local martingale for every hull $A$; at $kappa = 6$, the formula collapses to the trivial pair $(alpha, c) = (0, 0)$, which is the sole solution.
  + *Conformal restriction at $kappa = 8 / 3$:* At $kappa = 8 / 3$, $c(8 / 3) = 0$ and $alpha = 5 / 8$, so $M_t = Phi_t'(W_t)^(5 / 8)$ is a bounded martingale and $PP(gamma[0, infinity) inter overline(A) = emptyset) = Phi_A'(0)^(5 / 8)$.
] <p11-sle-thm-locality-restriction>

#proof[
  For $t < tau_A$ and small $delta > 0$, the increment hull $E_delta := g_t(K_(t + delta) without K_t)$ has capacity $2 delta$ and concentrates near $W_t$, while $Phi_t$ is holomorphic in a neighborhood of $W_t$ (by Schwarz reflection) with $Phi_t(RR) subset.eq RR$ locally and $Phi_t'(W_t) > 0$. By the *infinitesimal conformal covariance (hull distortion) lemma* for half-plane capacity (Lawler, Prop. 3.41: as $op("diam")(E_delta) -> 0$ around $W_t$, $Phi_t(z) = Phi_t(W_t) + Phi_t'(W_t)(z - W_t) + O(|z - W_t|^2)$ implies $op("hcap")(Phi_t(E_delta)) / op("hcap")(E_delta) -> Phi_t'(W_t)^2$ via the harmonic representation of $op("hcap")$), we obtain $partial_t op("hcap")(K_t^*) = 2 Phi_t'(W_t)^2$. Hence $g_(K_t^*)$ obeys the time-changed Loewner ODE $partial_t g_(K_t^*)(u) = 2 Phi_t'(W_t)^2 / (g_(K_t^*)(u) - W_t^*)$ with $W_t^* := Phi_t(W_t)$. Differentiating the intertwining identity $g_(K_t^*) compose Phi_A = Phi_t compose g_t$ with respect to $t$ at $z = g_t^(-1)(w)$ gives
  $ partial_t Phi_t(w) = frac(2 Phi_t'(W_t)^2, Phi_t(w) - Phi_t(W_t)) - frac(2 Phi_t'(w), w - W_t). $
  Write $p_k := Phi_t^((k))(W_t)$ and expand at $w = W_t + epsilon$ as $epsilon -> 0$:
  $ frac(2 p_1^2, p_1 epsilon + (1 / 2) p_2 epsilon^2 + (1 / 6) p_3 epsilon^3 + O(epsilon^4)) - frac(2 (p_1 + p_2 epsilon + (1 / 2) p_3 epsilon^2 + O(epsilon^3)), epsilon) = -3 p_2 + (frac(p_2^2, 2 p_1) - frac(4, 3) p_3) epsilon + O(epsilon^2). $
  Equating coefficients of $epsilon^0$ and $epsilon^1$ yields $partial_t Phi_t(W_t) = -3 p_2$ and $partial_t Phi_t'(W_t) = p_2^2 / (2 p_1) - (4 / 3) p_3$.

  Applying It#("\u{00F4}")'s formula to $W_t^* = Phi_t(W_t)$ immediately gives
  $ dif W_t^* = (partial_t Phi_t(W_t) + frac(kappa, 2) p_2) dif t + sqrt(kappa) p_1 dif B_t = frac(kappa - 6, 2) p_2 dif t + sqrt(kappa) p_1 dif B_t, $
  proving (1). When $kappa = 6$, $W_t^*$ is a continuous local martingale with quadratic variation $dif chevron.l W^* chevron.r_t = 6 Phi_t'(W_t)^2 dif t = 6 dif s(t)$, where $s(t) := op("hcap")(K_t^*) / 2$; by the Dambis--Dubins--Schwarz time-change theorem, $tilde(W)_s := W_(t(s))^*$ is a Brownian motion of variance $6$, proving (2).

  Next, It#("\u{00F4}")'s formula on $p_1 = Phi_t'(W_t)$ gives $dif p_1 = (p_2^2 / (2 p_1) + (kappa / 2 - 4 / 3) p_3) dif t + sqrt(kappa) p_2 dif B_t$. For $M_t := p_1^alpha exp(lambda integral_0^t S Phi_s(W_s) dif s)$, the $dif t$ coefficient of $dif M_t / M_t$ equals
  $ (alpha (frac(kappa, 2) - frac(4, 3)) + lambda) frac(p_3, p_1) + (frac(alpha, 2) + frac(kappa, 2) alpha (alpha - 1) - frac(3, 2) lambda) (frac(p_2, p_1))^2. $
  Vanishing for all hulls $A$ forces both brackets to vanish. The first yields $lambda = alpha (4 / 3 - kappa / 2) = alpha (8 - 3 kappa) / 6$. Substituting into the second gives $alpha (2 kappa alpha - (6 - kappa)) / 4 = 0$, whose solutions for $kappa > 0$ are the trivial pair $(0, 0)$ and
  $ alpha = frac(6 - kappa, 2 kappa), quad lambda = -frac((6 - kappa)(3 kappa - 8), 12 kappa) = -frac(c(kappa), 6), $
  which coincides with $(0, 0)$ when $kappa = 6$ and is the unique nontrivial pair for $kappa in (0, infinity) without {6}$, proving (3).

  At $kappa = 8 / 3$, we obtain $c(8 / 3) = 0$ and $alpha = 5 / 8$, so $M_t = Phi_t'(W_t)^(5 / 8)$ is a local martingale. By the Schwarz lemma comparing harmonic measure at $infinity$ in $HH without g_t(A) subset.eq HH$, $0 < Phi_t'(W_t) <= 1$, so $M_t in (0, 1]$ is bounded. As $t -> tau_A$, $Phi_t'(W_t) -> 0$ on ${tau_A < infinity}$ and $Phi_t'(W_t) -> 1$ on ${tau_A = infinity}$ (Lawler--Schramm--Werner 2003); optional stopping (#part-ref(<ps-u2-thm-ost-bounded>, [Part XI, Chapter 2])) yields $PP(gamma[0, infinity) inter overline(A) = emptyset) = EE[M_(tau_A)] = M_0 = Phi_A'(0)^(5 / 8)$.
] <p11-sle-proof-locality-restriction>

The central charge $c(kappa)$ and boundary weight $h_(1, 2) := alpha = (6 - kappa) / (2 kappa)$ from @p11-sle-thm-locality-restriction match the representation theory of the Virasoro algebra (#part-ref(<p4-il-def-virasoro-km>, [Part IV, Extended Note 5])) identically---the Bauer--Bernard SLE/CFT correspondence.

#proposition("Level-2 Virasoro null vector and the BPZ PDE")[
  Let $(L_n)_(n in ZZ)$ satisfy the Virasoro commutation relations $[L_m, L_n] = (m - n) L_(m + n) + (c / 12) m (m^2 - 1) delta_(m + n, 0)$ (#part-ref(<p4-il-def-virasoro-km>, [Part IV, Extended Note 5])), and let $M(c, h)$ be the Virasoro *Verma module* generated by a highest-weight vector $|h chevron.r != 0$ ($L_0 |h chevron.r = h |h chevron.r$, $L_n |h chevron.r = 0$ for $n > 0$; in particular $L_(-1) |h chevron.r != 0$).
  + For $kappa > 0$ and $h = h_(1, 2) = (6 - kappa) / (2 kappa)$, a level-$2$ descendant $|chi chevron.r := (L_(-2) - mu L_(-1)^2) |h chevron.r in M(c, h)$ is a *singular (null) vector* ($L_1 |chi chevron.r = L_2 |chi chevron.r = 0$) if and only if $mu = kappa / 4$ and $c = c(kappa) = (6 - kappa)(3 kappa - 8) / (2 kappa)$. In the quotient module $M(c, h) / chevron.l |chi chevron.r chevron.r$, this singular vector decouples as $((kappa / 2) L_(-1)^2 - 2 L_(-2)) |h_(1, 2) chevron.r = 0$.
  + Let $Omega_n := {(x, x_1, dots.c, x_n) in RR^(n + 1) : x != x_j "for all" j}$, let $h_1, dots.c, h_n in RR$, and let $F in C^2(Omega_n)$. For chordal $"SLE"_kappa$ driven by $W_t = x_0 + sqrt(kappa) B_t$ ($kappa > 0$) and stopped prior to the first swallowing time $tau := min_(1 <= j <= n) tau(x_j)$, the conformally covariant observable $M_t := (product_(j = 1)^n g_t'(x_j)^(h_j)) F(W_t, g_t(x_1), dots.c, g_t(x_n))$ is a local martingale on $[0, tau)$ *for every initial configuration $(x_0, x_1, dots.c, x_n) in Omega_n$* if and only if $F$ satisfies the *level-$2$ Virasoro null-vector (BPZ) PDE* on $Omega_n$:
    $ (frac(kappa, 2) partial_x^2 + sum_(j = 1)^n (frac(2, x_j - x) partial_(x_j) - frac(2 h_j, (x_j - x)^2))) F(x, x_1, dots.c, x_n) = 0. $
    In the translation-invariant two-point case $n = 1$ with $F(x, x_1) = f(x - x_1)$ evaluated at $x_1 = 0$ ($x != 0$), this reduces to
    $ (frac(kappa, 2) partial_x^2 + frac(2, x) partial_x - frac(2 h_1, x^2)) f(x) = 0. $
] <p11-sle-prop-virasoro-bpz>

#proof[
  For (1), the Virasoro relations $[L_1, L_(-2)] = 3 L_(-1)$, $[L_1, L_(-1)] = 2 L_0$, $[L_2, L_(-2)] = 4 L_0 + c / 2$, and $[L_2, L_(-1)] = 3 L_1$ give
  $ L_1 |chi chevron.r = (3 - mu (4 h + 2)) L_(-1) |h chevron.r, quad L_2 |chi chevron.r = (4 h + frac(c, 2) - 6 h mu) |h chevron.r. $
  Because $|h chevron.r != 0$ and $L_(-1) |h chevron.r != 0$ in the Verma module $M(c, h)$, $L_1 |chi chevron.r = 0$ forces $mu = 3 / (2 (2 h + 1))$. Substituting $h = (6 - kappa) / (2 kappa)$ gives $2 h + 1 = 6 / kappa$, hence $mu = kappa / 4$, and $L_2 |chi chevron.r = 0$ forces $c = 2 (6 h mu - 4 h) = h (3 kappa - 8) = (6 - kappa)(3 kappa - 8) / (2 kappa)$. Quotienting by the submodule generated by $|chi chevron.r$ imposes the decoupling relation $((kappa / 2) L_(-1)^2 - 2 L_(-2)) |h_(1, 2) chevron.r = 0$.

  For (2), differentiating $partial_t g_t(x_j) = 2 / (g_t(x_j) - W_t)$ in $x_j$ yields $partial_t (g_t'(x_j)^(h_j)) = -2 h_j g_t'(x_j)^(h_j) / (g_t(x_j) - W_t)^2$ on $[0, tau)$. Applying It#("\u{00F4}")'s formula to $M_t$ gives
  $ dif M_t = (product_(j = 1)^n g_t'(x_j)^(h_j)) ((frac(kappa, 2) partial_x^2 + sum_(j = 1)^n (frac(2, x_j - x) partial_(x_j) - frac(2 h_j, (x_j - x)^2))) F) dif t + sqrt(kappa) (product_(j = 1)^n g_t'(x_j)^(h_j)) partial_x F dif B_t $
  evaluated at $(x, x_1, dots.c, x_n) = (W_t, g_t(x_1), dots.c, g_t(x_n))$. If $F$ solves the BPZ PDE on $Omega_n$, the drift vanishes identically for every initial configuration. Conversely, if $M_t$ is a local martingale on $[0, tau)$ for every $(x_0, x_1, dots.c, x_n) in Omega_n$, then the continuous drift coefficient must vanish at $t = 0$ at every point of $Omega_n$ (since $g_0'(x_j) = 1 > 0$), proving the global BPZ PDE---the differential realization of $((kappa / 2) L_(-1)^2 - 2 L_(-2)) chevron.l phi_(1, 2)(x) phi_1(x_1) dots.c phi_n(x_n) chevron.r = 0$. For $n = 1$ with $F(x, x_1) = f(x - x_1)$, $partial_(x_1) F = -f'(x - x_1)$, so at $x_1 = 0$ the operator reduces to $(kappa / 2) partial_x^2 + (2 / x) partial_x - 2 h_1 / x^2$.
] <p11-sle-proof-virasoro-bpz>

#remark("Canonical SLE values and critical planar lattice models")[
  The parameter $kappa$ unifies the scaling limits of critical 2D statistical mechanics: $kappa = 2$ ($c = -2$, $op("dim")_H = 5 / 4$) is loop-erased random walk (LERW); $kappa = 8 / 3$ ($c = 0$, $op("dim")_H = 4 / 3$) is conjectured to be the self-avoiding walk (SAW); $kappa = 3$ ($c = 1 / 2$, $op("dim")_H = 11 / 8$) is the critical Ising interface; $kappa = 4$ ($c = 1$, $op("dim")_H = 3 / 2$) is the level line of the 2D Gaussian free field; $kappa = 6$ ($c = 0$, $op("dim")_H = 7 / 4$) is critical site percolation on the triangular lattice (Smirnov); and $kappa = 8$ ($c = -2$, $op("dim")_H = 2$) is the UST Peano curve.
] <p11-sle-rem-models>

== Singular Stochastic PDEs and Wick Renormalization <p11-sle-sec-spde-wick>

We now turn from conformally invariant planar curves to nonlinear parabolic PDEs driven by space-time white noise. Whereas linear stochastic heat equations admit mild $L^2$ solutions in one spatial dimension (#part-ref(<ps-xa-thm-spde>, [Part XI, Extended Note 1])), nonlinear SPDEs in physically relevant dimensions suffer from small-scale (ultraviolet) divergences caused by multiplying genuine Schwartz distributions (#part-ref(<cha-c06-sec-distributions>, [Part VII, Chapter 6])).

#definition("Parabolic scaling, space-time white noise, and negative H\u{00F6}lder\u{2013}Besov spaces")[
  On $RR times TT^d$ with $TT^d = (RR / (2 pi ZZ))^d$, equip space-time points $z = (t, x)$ with the *parabolic scaling* $frak(s) = (2, 1, dots.c, 1)$ of homogeneous dimension $|frak(s)| := d + 2$ and parabolic distance $||z - z'||_frak(s) := |t - t'|^(1 / 2) + d_(TT^d)(x, x')$ (on $RR times RR^d$, replace $d_(TT^d)$ by $||x - x'||_2$ and $L^2(RR times TT^d)$ below by $L^2(RR times RR^d)$).
  + *Space-time white noise* $xi$ on $RR times TT^d$ is the centered Gaussian random tempered distribution with covariance $EE[chevron.l xi, phi chevron.r chevron.l xi, psi chevron.r] = chevron.l phi, psi chevron.r_(L^2(RR times TT^d))$.
  + For $phi in C_c^r(RR times RR^d)$ supported in the unit parabolic ball ${|s|^(1 / 2) + ||y||_2 <= 1}$, define its periodized parabolically rescaled translate on $RR times TT^d$ by $phi_z^lambda(t', x') := sum_(m in (2 pi ZZ)^d) lambda^(-|frak(s)|) phi(lambda^(-2)(t' - t), lambda^(-1)(x' - x + m))$ (for $lambda in (0, 1]$, at most one summand is nonzero at each point). For $alpha < 0$ and integer $r > -alpha$, a distribution $u in cal(S)'(RR times TT^d)$ belongs to the *local parabolic H#("\u{00F6}")lder--Besov space* $cal(C)^alpha_(frak(s), "loc")(RR times TT^d)$ if on every compact $K subset.eq RR times TT^d$,
    $ ||u||_(cal(C)^alpha_frak(s); K) := sup_(z in K) sup_(lambda in (0, 1]) sup_(||phi||_(C^r) <= 1) lambda^(-alpha) |chevron.l u, phi_z^lambda chevron.r| < infinity, $
    where the inner supremum runs over $phi in C_c^r$ supported in the unit parabolic ball (coinciding locally with $B^alpha_(infinity, infinity, frak(s))$). Write $cal(C)^(alpha -)_(frak(s), "loc") := inter.big_(epsilon > 0) cal(C)^(alpha - epsilon)_(frak(s), "loc")$.
] <p11-sle-def-whitenoise>

#proposition("Regularity of space-time white noise and the linear SHE")[
  Let $xi$ be space-time white noise on $RR times TT^d$ and let $P(t, x) := sum_(m in (2 pi ZZ)^d) (4 pi t)^(-d / 2) exp(-||x + m||_2^2 / (4 t)) bold(1)_(t > 0)$ be the periodized heat kernel on $TT^d$ (#part-ref(<de-pde-prop-heat-fourier>, [Part VIII, Chapter 4])).
  + Almost surely, $xi in cal(C)^(-(d + 2) / 2 -)_(frak(s), "loc")(RR times TT^d)$ (i.e., $xi in cal(C)^(-(d + 2) / 2 - epsilon)_(frak(s), "loc")$ for every $epsilon > 0$).
  + Because the spatial zero mode ($k = 0$) of $P$ does not decay as $t -> infinity$, whole-time convolution $P * xi$ diverges; instead, let $P_1(t, x) := e^(-t) P(t, x)$ be the massive heat kernel. Then the stationary solution $Z := P_1 * xi$ of the massive linear SHE $(partial_t - Delta + 1) Z = xi$ (equivalently the mean-zero projected stationary SHE or the zero-start SHE on $[0, T] times TT^d$) satisfies $Z in cal(C)^(1 - d / 2 -)_(frak(s), "loc")$ almost surely. In particular, $Z$ is a continuous function when $d = 1$ ($cal(C)^(1 / 2 -)_(frak(s), "loc")$), but is only a genuine distribution when $d >= 2$ ($cal(C)^(0 -)_(frak(s), "loc")$ for $d = 2$ and $cal(C)^(-1 / 2 -)_(frak(s), "loc")$ for $d = 3$).
] <p11-sle-prop-wn-reg>

#proof[
  For $lambda in (0, 1]$, the translates in $phi_z^lambda$ have disjoint supports on $TT^d$, so changing variables $(t', x') = (t + lambda^2 s, x + lambda y)$ gives $dif t' dif x' = lambda^(|frak(s)|) dif s dif y$ and the white-noise isometry yields
  $ EE[|chevron.l xi, phi_z^lambda chevron.r|^2] = ||phi_z^lambda||_(L^2(RR times TT^d))^2 = lambda^(-2 |frak(s)|) dot.c lambda^(|frak(s)|) ||phi||_(L^2)^2 = lambda^(-|frak(s)|) ||phi||_(L^2)^2. $
  Because $chevron.l xi, phi_z^lambda chevron.r$ is centered Gaussian, $EE[|chevron.l xi, phi_z^lambda chevron.r|^(2 p)] = (2 p - 1)!! dot.c lambda^(-p (d + 2)) ||phi||_(L^2)^(2 p)$. Expanding $xi$ in an $r$-regular compactly supported parabolic wavelet basis $(psi_(n, k))$ at dyadic scales $lambda_n = 2^(-n)$ (with $O(2^(n (d + 2)))$ basis elements meeting any compact $K$ and normalized in $L^1$ like $phi_z^(2^(-n))$), we obtain for any $epsilon > 0$ and $p >= 1$
  $ EE[sum_(n >= 0) 2^(2 p n (-(d + 2) / 2 - epsilon)) sum_k |chevron.l xi, psi_(n, k) chevron.r|^(2 p)] <= C_(p, K) sum_(n >= 0) 2^(n (d + 2 - 2 p epsilon)). $
  Choosing $p > (d + 2) / (2 epsilon)$ makes the series converge, so $sup_(n, k) 2^(n (-(d + 2) / 2 - epsilon)) |chevron.l xi, psi_(n, k) chevron.r| < infinity$ a.s., which is equivalent to $xi in cal(C)^(-(d + 2) / 2 - epsilon)_(frak(s), "loc")$ (cf. Kolmogorov's continuity criterion, #part-ref(<ps-xa-thm-kolmogorov-continuity>, [Part XI, Extended Note 1])).

  For (2), decompose the periodized massive heat kernel $P_1 = K + R$ into a compactly supported local singular kernel $K$ matching $(4 pi t)^(-d / 2) exp(-||x||_2^2 / (4 t)) bold(1)_(t > 0)$ near $(0, 0)$---hence homogeneous of parabolic degree $-d = -|frak(s)| + 2$ up to smooth cutoff---plus a smooth remainder $R$ decaying exponentially as $t -> infinity$ (ensuring $R * xi in C^infinity(RR times TT^d)$ a.s.). By parabolic Schauder estimates, convolution with $K$ maps $cal(C)^alpha_(frak(s), "loc") -> cal(C)^(alpha + 2)_(frak(s), "loc")$ whenever $alpha + 2 in.not ZZ$; applying this to $alpha = -(d + 2) / 2 - epsilon$ gives $Z = P_1 * xi in cal(C)^(1 - d / 2 - epsilon)_(frak(s), "loc")$ a.s.
] <p11-sle-proof-wn-reg>

#remark("Breakdown of classical multiplication and subcriticality")[
  By @p11-sle-thm-bony and @p11-sle-exer-bony-sharp below, the canonical Littlewood--Paley product $(f, g) |-> f g$ is bounded on $cal(C)^alpha times cal(C)^beta$ if and only if $alpha + beta > 0$. This threshold fails for two flagship nonlinear SPDEs:
  - *1D Kardar--Parisi--Zhang (KPZ) equation:* $partial_t h = partial_x^2 h + (partial_x h)^2 + xi$ on $RR times TT$. Since $h$ shares the local regularity $cal(C)^(1 / 2 -)_(frak(s), "loc")$ of the 1D SHE $Z$, its gradient obeys $partial_x h in cal(C)^(-1 / 2 -)_(frak(s), "loc")$, so $(partial_x h)^2$ multiplies distributions of regularity sum $-1 - < 0$.
  - *Dynamical $Phi^4_d$ equation:* $partial_t phi = Delta phi - phi^3 + xi$ on $RR times TT^d$. For $d >= 2$, $Z in cal(C)^(1 - d / 2 -)_(frak(s), "loc")$ has negative regularity, so $Z^2$ and $Z^3$ have regularity sum $2 - d - <= 0$ and are classically undefined.

  Nevertheless, 1D KPZ and $Phi^4_d$ for $d in {1, 2, 3}$ are *subcritical* (super-renormalizable): in $Phi^4_d$, the cubic term has formal regularity $3 (1 - d / 2 -)$, and $(partial_t - Delta)^(-1)$ raises this to $5 - 3 d / 2 -$, which strictly exceeds the linear regularity $1 - d / 2 -$ iff $d < 4$. Thus the linear heat operator dominates at small scales for $d <= 3$, while $Phi^4_4$ and 2D KPZ are critical.
] <p11-sle-rem-breakdown>

For 1D KPZ, an exponential substitution bypasses the ill-defined square $(partial_x h)^2$ by linearizing the equation---while exposing an explicit infinite counterterm.

#proposition("Cole\u{2013}Hopf transformation for 1D KPZ")[
  Let $h_0 in C(TT)$ be a deterministic continuous initial profile, and let $xi_epsilon = rho_epsilon * xi$ be a spatially mollified white noise on $RR times TT$ with spatial covariance $C_epsilon(x - y) = (rho_epsilon * tilde(rho)_epsilon)(x - y)$ ($C_epsilon(0) -> infinity$ as $epsilon -> 0$). Let $w_epsilon > 0$ solve the It#("\u{00F4}") multiplicative stochastic heat equation
  $ partial_t w_epsilon = partial_x^2 w_epsilon + w_epsilon dot.c xi_epsilon, quad w_epsilon(0, x) = exp(h_0(x)) > 0. $
  Then $h_epsilon := log w_epsilon$ satisfies the *renormalized 1D KPZ equation*
  $ partial_t h_epsilon = partial_x^2 h_epsilon + (partial_x h_epsilon)^2 - frac(1, 2) C_epsilon(0) + xi_epsilon. $
  As $epsilon -> 0$, for every $T > 0$ and $p >= 1$, $w_epsilon$ converges in $L^p(Omega; C([0, T] times TT))$ to the strictly positive Walsh--It#("\u{00F4}") solution $w > 0$ of $partial_t w = partial_x^2 w + w xi$, and consequently $h_epsilon = log w_epsilon -> h := log w$ in probability in $C([0, T] times TT)$, defining the *Cole--Hopf solution* of 1D KPZ.
] <p11-sle-prop-cole-hopf>

#proof[
  Write $dif W_epsilon(t, x) = xi_epsilon(t, x) dif t$, so at fixed $x in TT$ the quadratic variation obeys $dif chevron.l W_epsilon(dot.c, x) chevron.r_t = C_epsilon(0) dif t$, whence $dif chevron.l w_epsilon(dot.c, x) chevron.r_t = w_epsilon(t, x)^2 C_epsilon(0) dif t$. Applying It#("\u{00F4}")'s formula (#part-ref(<ps-u2-thm-ito>, [Part XI, Chapter 2])) to $h_epsilon = log w_epsilon$ gives
  $ dif h_epsilon = frac(dif w_epsilon, w_epsilon) - frac(1, 2) frac(dif chevron.l w_epsilon chevron.r, w_epsilon^2) = (frac(partial_x^2 w_epsilon, w_epsilon) - frac(1, 2) C_epsilon(0)) dif t + dif W_epsilon. $
  Substituting $w_epsilon = e^(h_epsilon)$ gives $partial_x w_epsilon = w_epsilon partial_x h_epsilon$ and $partial_x^2 w_epsilon = w_epsilon (partial_x^2 h_epsilon + (partial_x h_epsilon)^2)$, yielding the renormalized KPZ equation with the divergent It#("\u{00F4}") counterterm $-(1 / 2) C_epsilon(0)$. For the limit, writing the mild difference $w_epsilon - w = integral_0^t P(t - s) * (w_epsilon xi_epsilon - w xi)(s) dif s$ with $w_0 = e^(h_0) in C(TT)$ and applying Burkholder--Davis--Gundy, Gr#("\u{00F6}")nwall's inequality, and Kolmogorov's continuity theorem yields the standard stochastic-convolution stability $w_epsilon -> w$ in $L^p(Omega; C([0, T] times TT))$ (Bertini--Giacomin 1997; cf. #part-ref(<ps-xa-thm-spde>, [Part XI, Extended Note 1])). Since $w > 0$ a.s. on $[0, T] times TT$ by Mueller's comparison theorem, the continuity of $log$ on $(0, infinity)$ yields $h_epsilon = log w_epsilon -> log w$ in probability in $C([0, T] times TT)$.
] <p11-sle-proof-cole-hopf>

Unlike 1D KPZ, dynamical $Phi^4_d$ admits no linearizing Cole--Hopf map. In $d = 2$, however, subtracting the linear SHE solution $Z$ and renormalizing powers of $Z$ via Hermite polynomials completely resolves the singularity.

#definition("Hermite polynomials and Wick powers")[
  For $sigma^2 >= 0$, the *probabilists' Hermite polynomials* $H_n(x; sigma^2)$ ($n >= 0$) are defined by the generating function
  $ exp(t x - frac(1, 2) sigma^2 t^2) = sum_(n = 0)^infinity frac(t^n, n!) H_n(x; sigma^2). $
  Explicitly, $H_0 = 1$, $H_1(x; sigma^2) = x$, $H_2(x; sigma^2) = x^2 - sigma^2$, and $H_3(x; sigma^2) = x^3 - 3 sigma^2 x$. Given a regularized centered Gaussian field $Z_epsilon$ with pointwise variance $c_epsilon := EE[Z_epsilon(z)^2]$, its *$k$-th Wick power* is defined by $":" Z_epsilon^k ":" := H_k(Z_epsilon; c_epsilon)$.
] <p11-sle-def-wick>

#proposition("Hermite orthogonality and convergence of 2D Wick powers")[
  + If $(X, Y)$ is jointly centered Gaussian with variances $sigma_X^2, sigma_Y^2$, then for all $m, n >= 0$,
    $ EE[H_m(X; sigma_X^2) H_n(Y; sigma_Y^2)] = delta_(m, n) n! dot.c op("Cov")(X, Y)^n. $
  + Let $Z_epsilon := P_1 * xi_epsilon$ be the stationary massive 2D SHE solution on $RR times TT^2$ with spatial or parabolic mollification $xi_epsilon = rho_epsilon * xi$ at scale $epsilon > 0$ (whose pointwise variance obeys $c_epsilon := EE[Z_epsilon(z)^2] = (1 / (4 pi)) log(1 / epsilon) + O(1)$). Then for every $k >= 1$, $p >= 1$, $delta > 0$, and compact $K subset.eq RR times TT^2$, the Wick powers $":" Z_epsilon^k ":"$ converge in $L^p(Omega; cal(C)^(-delta)_(frak(s), "loc"))$ (in the $K$-seminorm) as $epsilon -> 0$ to a unique limit $":" Z^k ":" in cal(C)^(-delta)_(frak(s), "loc")$ independent of the mollifier.
] <p11-sle-prop-wick-2d>

#proof[
  For (1), multiply the two generating functions and evaluate the Gaussian moment-generating function $EE[exp(s X + t Y)] = exp((1 / 2) (s^2 sigma_X^2 + t^2 sigma_Y^2 + 2 s t op("Cov")(X, Y)))$ (equivalently by Wick's theorem, #part-ref(<p11-qr-thm-wick>, [Part XI, Extended Note 5])):
  $ EE[exp(s X - frac(1, 2) sigma_X^2 s^2) exp(t Y - frac(1, 2) sigma_Y^2 t^2)] = exp(s t op("Cov")(X, Y)) = sum_(n = 0)^infinity frac(s^n t^n, n!) op("Cov")(X, Y)^n. $
  Equating coefficients of $s^m t^n / (m! n!)$ proves $EE[H_m(X; sigma_X^2) H_n(Y; sigma_Y^2)] = delta_(m, n) n! op("Cov")(X, Y)^n$.

  For (2), in $d = 2$ the stationary massive covariance is $C(t - t', x - x') := EE[Z(t, x) Z(t', x')] = (1 / 2) (e^(-|t - t'| (1 - Delta)) (1 - Delta)^(-1))(x - x')$ (analogously $(1 / 2) e^(|t - t'| Delta) (-Delta)^(-1)$ for the mean-zero projected SHE), which has only a logarithmic singularity $|C(z - z')| <= C_0 (1 + log_+ ||z - z'||_frak(s)^(-1))$, uniformly shared by the mollified covariance $C_epsilon$ and mixed covariance $C_(epsilon, eta)(w - w') := EE[Z_epsilon(w) Z_eta(w')]$. By part (1), for any two scales $epsilon, eta > 0$ and any rescaled wavelet $psi_(n, j)$ at scale $2^(-n)$,
  $ EE[|chevron.l ":" Z_epsilon^k ":" - ":" Z_eta^k ":", psi_(n, j) chevron.r|^2] = k! integral integral psi_(n, j)(w) psi_(n, j)(w') (C_epsilon^k - 2 C_(epsilon, eta)^k + C_eta^k)(w - w') dif w dif w'. $
  Since $C_epsilon, C_(epsilon, eta) -> C$ pointwise off the diagonal $w = w'$ and the integrands are dominated by $C_0' (1 + log_+ ||w - w'||_frak(s)^(-1))^k in L^1_("loc")$, dominated convergence implies that every fixed-scale second moment (and hence every $2 p$-th moment by Wiener chaos equivalence) tends to $0$ as $epsilon, eta -> 0$. Meanwhile, the uniform single-scale chaos bound $EE[|chevron.l ":" Z_epsilon^k ":" - ":" Z_eta^k ":", psi_(n, j) chevron.r|^(2 p)] <= C_(k, p) (1 + n)^(k p)$ yields a uniformly summable high-scale tail when weighted by $2^(-2 p n delta)$ for $p > 2 / delta$. Combining fixed-scale convergence with uniform tail decay proves Cauchy convergence in $L^p(Omega; cal(C)^(-delta)_(frak(s), "loc"))$ (and independence of the mollifier follows identically by comparing two mollifiers in $C_(epsilon, eta)$).
] <p11-sle-proof-wick-2d>

#theorem("Da Prato\u{2013}Debussche decomposition for two-dimensional dynamical Phi^4")[
  Consider the renormalized massive dynamical $Phi^4_2$ equation on $[0, T] times TT^2$ with initial data $phi_0 in cal(C)^(-eta)(TT^2)$ ($0 < eta < 1 / 3$ small):
  $ partial_t phi_epsilon = (Delta - 1) phi_epsilon - (phi_epsilon^3 - 3 c_epsilon phi_epsilon) + xi_epsilon, quad phi_epsilon(0) = phi_0, $
  where $c_epsilon := EE[Z_epsilon(z)^2]$ is the time-independent variance of the stationary massive linear SHE $Z_epsilon = P_1 * xi_epsilon$ from @p11-sle-prop-wick-2d (the massless equation $partial_t phi_epsilon = Delta phi_epsilon - (phi_epsilon^3 - 3 c_epsilon phi_epsilon) + xi_epsilon$ adds only the benign linear term $+phi_epsilon$). Decomposing $phi_epsilon = Z_epsilon + v_epsilon$, the remainder $v_epsilon$ converges as $epsilon -> 0$ to the unique local-in-time mild solution $v$ of the random PDE
  $ partial_t v = (Delta - 1) v - (v^3 + 3 v^2 Z + 3 v ":" Z^2 ":" + ":" Z^3 ":"), quad v(0) = phi_0 - Z(0) in cal(C)^(-eta - delta)(TT^2), $
  in the time-weighted space $C([0, T_*]; cal(C)^(-eta - delta)(TT^2)) inter C_gamma((0, T_*]; cal(C)^beta(TT^2))$ (for small $delta > 0$, $beta in (2 delta, 1 / 2)$, and weight $gamma := (beta + eta + delta) / 2 < 1 / 3$, with norm $sup_(t in (0, T_*]) t^gamma ||v(t)||_(cal(C)^beta)$), and satisfies the positive-time regularity $v in C((0, T_*]; cal(C)^(2 - delta)(TT^2))$ (if $phi_0 - Z(0)$ is smoother, e.g. in $cal(C)^(2 - delta + eta)(TT^2)$, then $v in C([0, T_*]; cal(C)^(2 - delta)(TT^2))$ up to $t = 0$).
] <p11-sle-thm-dpd>

#proof-sketch[
  Because $Z_epsilon$ is stationary, $c_epsilon = EE[Z_epsilon(t, x)^2]$ is exact and independent of $t$ (whereas a zero-start $Z_epsilon(0) = 0$ would either require a $t$-dependent variance or differ from stationary subtraction by a finite shift). Expanding via the Hermite binomial identity (@p11-sle-exer-wick-binomial) gives
  $ (v_epsilon + Z_epsilon)^3 - 3 c_epsilon (v_epsilon + Z_epsilon) = v_epsilon^3 + 3 v_epsilon^2 Z_epsilon + 3 v_epsilon (Z_epsilon^2 - c_epsilon) + (Z_epsilon^3 - 3 c_epsilon Z_epsilon) = v_epsilon^3 + 3 v_epsilon^2 Z_epsilon + 3 v_epsilon ":" Z_epsilon^2 ":" + ":" Z_epsilon^3 ":". $
  By @p11-sle-prop-wick-2d, the stochastic inputs $Z, ":" Z^2 ":", ":" Z^3 ":"$ belong to $C([0, T]; cal(C)^(-delta)(TT^2))$ for arbitrarily small $delta > 0$. By parabolic Schauder estimates, $e^(t (Delta - 1)) v(0)$ lies in $C_gamma((0, T]; cal(C)^beta(TT^2))$, and the Duhamel integral lifts a nonlinearity in $cal(C)^(-delta)$ with singularity $t^(-3 gamma)$ ($3 gamma < 1$) back into $C_gamma((0, T_*]; cal(C)^beta(TT^2))$. Since $beta + (-delta) > delta > 0$, every product $v^2 Z$ and $v ":" Z^2 ":"$ is classically well-defined and locally Lipschitz in $v$ (@p11-sle-thm-bony). Banach's fixed-point theorem yields a unique local solution $v$ depending continuously on $(Z, ":" Z^2 ":", ":" Z^3 ":")$ (Da Prato--Debussche 2003), which bootstraps by Schauder to $C((0, T_*]; cal(C)^(2 - delta)(TT^2))$; global-in-time existence follows from a priori $L^p$ dissipativity bounds driven by the $-v^3$ damping term (Mourrat--Weber 2017).
] <p11-sle-sketch-dpd>

#remark("Why Da Prato\u{2013}Debussche fails in three dimensions")[
  In $d = 3$, @p11-sle-prop-wn-reg gives $Z in cal(C)^(-1 / 2 -)_(frak(s), "loc")$, whence $":" Z^2 ":" in cal(C)^(-1 -)_(frak(s), "loc")$ and $":" Z^3 ":" in cal(C)^(-3 / 2 -)_(frak(s), "loc")$. Even after subtracting $Z$, the best regularity $v$ inherits from $(partial_t - Delta + 1)^(-1)(-":" Z^3 ":")$ is $v in cal(C)^(1 / 2 -)_(frak(s), "loc")$, so the cross-term $v ":" Z^2 ":"$ has regularity sum $(1 / 2 -) + (-1 -) = -1 / 2 - < 0$ and remains classically ill-defined! Resolving $Phi^4_3$ and 1D KPZ intrinsically requires tracking the fine-scale structure of $v$ beyond a single additive shift.
] <p11-sle-rem-dpd-fail>

== Regularity Structures and Paracontrolled Distributions <p11-sle-sec-reg-para>

To solve subcritical singular SPDEs such as dynamical $Phi^4_3$ and 1D KPZ intrinsically, two general theories were introduced: Martin Hairer's *regularity structures* (working locally in physical space-time via generalized Taylor jets) and Gubinelli--Imkeller--Perkowski's *paracontrolled distributions* (working globally in frequency space via Bony paraproducts).

#definition("Regularity structure")[
  A *regularity structure* is a triple $cal(T) = (A, T, G)$ consisting of:
  + An *index set* $A subset.eq RR$ bounded from below ($inf A > -infinity$) and locally finite, with $0 in A$.
  + A *model space* $T = plus.o.big_(alpha in A) T_alpha$, where each homogeneous subspace $T_alpha$ is a Banach space with norm $||dot.c||_alpha$ (write $|tau| = alpha$ for $tau in T_alpha$ and $cal(Q)_alpha : T -> T_alpha$ for the projection); in applications to SPDEs, $T$ contains the polynomial sector $overline(T) = plus.o.big_m RR X^m$ with unit $bold(1) = X^0 in T_0$ spanning $T_0 inter overline(T)$.
  + A *structure group* $G subset.eq op("GL")(T)$ of continuous linear automorphisms fixing $bold(1)$ ($Gamma bold(1) = bold(1)$) such that for every $Gamma in G$, $alpha in A$, and $tau in T_alpha$,
    $ Gamma tau - tau in plus.o.big_(beta in A, beta < alpha) T_beta. $
] <p11-sle-def-reg-struct>

The prototype is the *polynomial regularity structure* with $A = NN$, $T_k = op("span"){X^m : |m|_frak(s) = k}$, and $G = (RR^(d + 1), +)$ acting by Taylor re-expansion $Gamma_h X^m = (X + h)^m$. For $Phi^4_3$, one enlarges $overline(T)$ by adjoining a noise symbol $Xi$ ($|Xi| = -5 / 2 - kappa$) and an *abstract integration map* $cal(I) : T -> T$ of order $+2$ (satisfying $cal(I)(T_alpha) subset.eq T_(alpha + 2)$, $cal(I)(X^m) = 0$, and $Gamma cal(I)(tau) - cal(I)(Gamma tau) in overline(T)$), retaining *only* the decorated rooted trees generated by the $Phi^4_3$ equation grammar $U = cal(I)(-U^3 + Xi) + overline(T)$ (rather than unrestricted powers $Xi^n$, which would be unbounded below). The lowest-homogeneity trees are $Xi$ ($-5 / 2 -$), $tau_1 = cal(I)(Xi)$ ($-1 / 2 -$), $tau_2 = cal(I)(Xi)^2$ ($-1 -$), $tau_3 = cal(I)(Xi)^3$ ($-3 / 2 -$), $cal(I)(tau_3)$ ($+1 / 2 -$), and $cal(I)(tau_3) tau_2$ ($-1 / 2 -$). Subcriticality guarantees that every recursive insertion strictly raises homogeneity above $|Xi|$, so only finitely many generated trees have homogeneity $< gamma$ for each $gamma in RR$, ensuring $inf A > -infinity$ and local finiteness; $G$ acts as a Connes--Kreimer Hopf-algebraic character group re-centering trees from one basepoint to another by subtracting lower-order Taylor jets.

#definition("Admissible models and modelled distributions")[
  Fix a regularity structure $(A, T, G)$ with scaling $frak(s)$ and integer $r > -min A$.
  + A *model* is a pair $(Pi, Gamma)$ of maps $x |-> (Pi_x : T -> cal(S)'(RR^(d + 1)))$ and $(x, y) |-> Gamma_(x y) in G$ obeying the algebraic identities $Gamma_(x x) = op("id")$, $Gamma_(x y) Gamma_(y z) = Gamma_(x z)$, and $Pi_x Gamma_(x y) = Pi_y$, together with the analytic bounds on every compact $K$ and every $gamma > 0$:
    $ |chevron.l Pi_x tau, phi_x^lambda chevron.r| <= C_K ||tau|| lambda^(|tau|), quad ||Gamma_(x y) tau||_beta <= C_K ||tau|| dot.c ||x - y||_frak(s)^(|tau| - beta) $
    for all $tau in T_alpha$ ($alpha < gamma$), $beta < alpha$, $lambda in (0, 1]$, $x, y in K$, and all $phi in C_c^r$ supported in the unit parabolic ball ${||z||_frak(s) <= 1}$ with $||phi||_(C^r) <= 1$. A model is *admissible* if $Pi_x(X^m)(y) = (y - x)^m$ and $Pi_x(cal(I)(tau))$ realizes convolution with the compactly supported singular heat kernel $K$ modulo its Taylor polynomial of degree $< |tau| + 2$ at $x$: $Pi_x(cal(I) tau)(y) = (K * Pi_x tau)(y) - sum_(|m|_frak(s) < |tau| + 2) ((y - x)^m / m!) (D^m K * Pi_x tau)(x)$.
  + For $gamma in RR$, the space $cal(D)^gamma = cal(D)^gamma(Gamma)$ of *modelled distributions* consists of maps $f : RR^(d + 1) -> T_(< gamma) := plus.o.big_(alpha < gamma) T_alpha$ such that on every compact $K$,
    $ ||f||_(cal(D)^gamma; K) := sup_(x in K) sup_(alpha < gamma) ||f(x)||_alpha + sup_(x, y in K, x != y) sup_(alpha < gamma) frac(||f(x) - Gamma_(x y) f(y)||_alpha, ||x - y||_frak(s)^(gamma - alpha)) < infinity. $
] <p11-sle-def-model>

Intuitively, $f in cal(D)^gamma$ assigns to each basepoint $x$ a generalized Taylor jet $f(x) in T_(< gamma)$ whose coefficients transform coherently under $Gamma_(x y)$ up to order $gamma$. Hairer's Reconstruction Theorem stitches these local germs $Pi_x f(x)$ into a single global distribution.

#theorem("Hairer's Reconstruction Theorem")[
  Let $(Pi, Gamma)$ be a model for $(A, T, G)$ and set $alpha_0 := min A$. For any compact $K subset.eq RR^(d + 1)$, write $K^+ := {y in RR^(d + 1) : op("dist")_frak(s)(y, K) <= 2}$ for its compact $2$-neighborhood.
  + If $gamma > 0$, there exists a *unique* continuous linear operator $cal(R) : cal(D)^gamma -> cal(C)^(alpha_0)_(frak(s), "loc")$ (the *reconstruction operator*) such that for every $f in cal(D)^gamma$, every compact $K$, every $x in K$, and all $lambda in (0, 1]$ and $phi in C_c^r$ supported in the unit parabolic ball with $||phi||_(C^r) <= 1$,
    $ |chevron.l cal(R) f - Pi_x f(x), phi_x^lambda chevron.r| <= C_K ||f||_(cal(D)^gamma; K^+) lambda^gamma. $
  + If $gamma < 0$ and $gamma in.not A$, a continuous linear map $cal(R) : cal(D)^gamma -> cal(C)^(alpha_0)_(frak(s), "loc")$ obeying the same bound still exists, unique modulo $cal(C)^gamma_(frak(s), "loc")$.
] <p11-sle-thm-reconstruction>

#proof-sketch[
  Choose an $r$-regular compactly supported parabolic multiresolution analysis with $L^2$-normalized scaling functions $phi_(n, k)$ and wavelets $psi_(n, k)$ localized at scale $2^(-n)$ around dyadic grid points $x_(n, k)$ (Hairer 2014, Theorem 3.10). Define the scale-$n$ approximation $cal(R)_n f := sum_k chevron.l Pi_(x_(n, k)) f(x_(n, k)), phi_(n, k) chevron.r phi_(n, k)$. Because $phi_(n, k)$ is a finite linear combination of translates $phi_(n + 1, ell)$ at scale $2^(-(n + 1))$, the telescoping difference between scales $n$ and $n + 1$ reduces via $Pi_x = Pi_y Gamma_(y x)$ to pairings of the form
  $ chevron.l Pi_(x_(n, k)) f(x_(n, k)) - Pi_(x_(n + 1, ell)) f(x_(n + 1, ell)), phi_(n + 1, ell) chevron.r = chevron.l Pi_(x_(n + 1, ell)) (Gamma_(x_(n + 1, ell), x_(n, k)) f(x_(n, k)) - f(x_(n + 1, ell))), phi_(n + 1, ell) chevron.r. $
  Because $phi_(n + 1, ell)$ is $L^2$-normalized (carrying a factor $2^(-n |frak(s)| / 2)$ relative to $L^1$-normalized $phi_y^(2^(-n))$), the model bound on $Pi_y$ and the $cal(D)^gamma$ bound on $Gamma_(y x) f(x) - f(y)$ with $||x_(n + 1, ell) - x_(n, k)||_frak(s) <= C 2^(-n)$ show that each homogeneous component $alpha < gamma$ contributes at most
  $ C ||f||_(cal(D)^gamma; K^+) (2^(-n))^(gamma - alpha) dot.c (2^(-n))^(alpha + |frak(s)| / 2) = C ||f||_(cal(D)^gamma; K^+) 2^(-n (gamma + |frak(s)| / 2)). $
  The homogeneity $alpha$ cancels identically! When pairing $cal(R)_(n + 1) f - cal(R)_n f$ against an $L^1$-normalized test function $phi_x^lambda$ ($2^(-n) <= lambda$), there are $O((lambda 2^n)^(|frak(s)|))$ grid points $x_(n + 1, ell)$ in $op("supp")(phi_x^lambda)$ and each satisfies $|chevron.l phi_(n + 1, ell), phi_x^lambda chevron.r| <= C lambda^(-|frak(s)|) 2^(-n |frak(s)| / 2)$, so the volume count cancels: $(lambda 2^n)^(|frak(s)|) dot.c lambda^(-|frak(s)|) 2^(-n |frak(s)| / 2) dot.c 2^(-n (gamma + |frak(s)| / 2)) = 2^(-n gamma)$. Starting the telescoping sum at the coarse scale $n_0$ with $2^(-n_0) asymp lambda$, the initial difference $chevron.l cal(R)_(n_0) f - Pi_x f(x), phi_x^lambda chevron.r$ is bounded by $O(||f||_(cal(D)^gamma; K^+) lambda^gamma)$ via $Pi_(x_(n_0, k)) f(x_(n_0, k)) - Pi_x f(x) = Pi_x(Gamma_(x, x_(n_0, k)) f(x_(n_0, k)) - f(x))$, and for $gamma > 0$ summing $sum_(n >= n_0) 2^(-n gamma) asymp lambda^gamma$ yields both existence of $cal(R) f := lim_(n -> infinity) cal(R)_n f$ and the desired bound. Uniqueness for $gamma > 0$ follows because any difference $u = cal(R)_1 f - cal(R)_2 f$ obeys $|chevron.l u, phi_x^lambda chevron.r| <= C lambda^gamma -> 0$, forcing $u = 0$. For $gamma < 0$, one projects directly against high-scale wavelets $psi_(n, k)$ (with a non-canonical low-frequency component).
] <p11-sle-sketch-reconstruction>

Within regularity structures, a singular SPDE such as $Phi^4_3$ lifts to a deterministic fixed-point equation $U = cal(P) bold(1)_(t > 0)(-U^3 + Xi) + cal(J)(P phi_0)$ in a space of *singular (time-weighted) modelled distributions* $cal(D)^(gamma, eta)$ ($gamma > 3 / 2$) accommodating controlled blowup at the initial hyperplane ${t = 0}$, where products are purely algebraic inside $T$, $cal(P)$ is the abstract heat-kernel lift, and $cal(J)(P phi_0)$ lifts the harmonic extension $P_t phi_0$ into the polynomial sector via its Taylor jet at $t > 0$. Solving this fixed-point equation deterministically and setting $u := cal(R) U$ produces the physical solution, while all stochastic renormalization (Wick ordering plus the logarithmic mass counterterm of $Phi^4_3$) lives entirely inside the BPHZ construction of the renormalized random model $(hat(Pi), hat(Gamma))$.

We now develop the complementary Fourier-analytic framework of Gubinelli--Imkeller--Perkowski (2015), built on Littlewood--Paley theory (#part-ref(<cha-c05-thm-plancherel-l2>, [Part VII, Chapter 5]); #part-ref(<cha-c06-def-sobolev>, [Part VII, Chapter 6])) and Bony's paraproduct decomposition.

#definition("Littlewood\u{2013}Paley blocks and Bony's paraproduct decomposition")[
  Fix a smooth dyadic partition of unity $(chi, rho)$ on $RR^d$ ($op("supp")(chi) subset.eq B_(4 / 3)(0)$, $op("supp")(rho) subset.eq {3 / 4 <= |xi| <= 8 / 3}$, and $chi(xi) + sum_(j >= 0) rho(2^(-j) xi) = 1$). For $f in cal(S)'(TT^d)$, define the *Littlewood--Paley blocks* $Delta_(-1) f := cal(F)^(-1)(chi hat(f))$ and $Delta_j f := cal(F)^(-1)(rho(2^(-j) dot.c) hat(f))$ ($j >= 0$), and partial sums $S_j f := sum_(i = -1)^(j - 1) Delta_i f$. The Besov--H#("\u{00F6}")lder norm on $cal(C)^alpha = B^alpha_(infinity, infinity)(TT^d)$ is $||f||_(cal(C)^alpha) := sup_(j >= -1) 2^(j alpha) ||Delta_j f||_(L^infinity)$. *Bony's paraproduct decomposition* splits the formal product $f g = sum_(i, j >= -1) Delta_i f dot.c Delta_j g$ into
  $ f g = f prec g + f compose g + f succ g, $
  with *paraproducts* $f prec g := sum_(j >= 1) S_(j - 1) f dot.c Delta_j g$, $f succ g := g prec f$, and *resonant product* $f compose g := sum_(|i - j| <= 1) Delta_i f dot.c Delta_j g$.
] <p11-sle-def-bony>

#theorem("Bony's paraproduct and resonant product estimates")[
  Let $alpha, beta in RR$.
  + *Paraproduct:* The series $f prec g = sum_(j >= 1) S_(j - 1) f dot.c Delta_j g$ converges in $cal(S)'(TT^d)$ and defines a canonical bounded bilinear map:
    - $||f prec g||_(cal(C)^beta) <= C ||f||_(L^infinity) ||g||_(cal(C)^beta)$ for $f in L^infinity$ (in particular $||f prec g||_(cal(C)^beta) <= C ||f||_(cal(C)^alpha) ||g||_(cal(C)^beta)$ when $alpha > 0$),
    - $||f prec g||_(cal(C)^(beta - epsilon)) <= C_epsilon ||f||_(cal(C)^0) ||g||_(cal(C)^beta)$ for $alpha = 0$ and every $epsilon > 0$,
    - $||f prec g||_(cal(C)^(alpha + beta)) <= C ||f||_(cal(C)^alpha) ||g||_(cal(C)^beta)$ for $alpha < 0$.
  + *Resonant product:* If $alpha + beta > 0$, the series $f compose g = sum_(|i - j| <= 1) Delta_i f dot.c Delta_j g$ converges in $cal(S)'(TT^d)$ and defines a canonical bounded bilinear map $cal(C)^alpha times cal(C)^beta -> cal(C)^(alpha + beta)$ agreeing with the classical resonant product on smooth functions (and uniquely determined by continuous extension on the little H#("\u{00F6}")lder subspaces where smooth functions are dense).
  + *Multiplication threshold:* Consequently, whenever $alpha + beta > 0$, the canonical product $(f, g) |-> f g := f prec g + f compose g + f succ g$ is bounded from $cal(C)^alpha times cal(C)^beta -> cal(C)^(min(alpha, beta))$.
] <p11-sle-thm-bony>

#proof[
  By Fourier convolution, $op("supp")(cal(F)(S_(j - 1) f dot.c Delta_j g)) subset.eq op("supp")(cal(F)(S_(j - 1) f)) + op("supp")(cal(F)(Delta_j g))$. Since $op("supp")(cal(F)(S_(j - 1) f)) subset.eq {|xi| <= (2 / 3) 2^j}$ while $op("supp")(cal(F)(Delta_j g)) subset.eq {(3 / 4) 2^j <= |xi| <= (8 / 3) 2^j}$, their Minkowski sum lies inside the annulus ${(1 / 12) 2^j <= |xi| <= (10 / 3) 2^j}$. Hence $Delta_k(f prec g)$ receives nonzero contributions only from $|j - k| <= 4$. Using uniform $L^infinity$ boundedness $||Delta_k||_(L^infinity -> L^infinity) <= C$ and $||S_(j - 1)||_(L^infinity -> L^infinity) <= C$ (convolution with rescaled $L^1$ Schwartz kernels):
  - For $f in L^infinity$, $||S_(j - 1) f||_(L^infinity) <= C ||f||_(L^infinity)$, giving $||Delta_k(f prec g)||_(L^infinity) <= C 2^(-k beta) ||f||_(L^infinity) ||g||_(cal(C)^beta)$ (and when $alpha > 0$, $||f||_(L^infinity) <= C ||f||_(cal(C)^alpha)$).
  - For $alpha = 0$, $||S_(j - 1) f||_(L^infinity) <= sum_(i = -1)^(j - 2) ||Delta_i f||_(L^infinity) <= (j + 1) ||f||_(cal(C)^0)$, so $2^(k (beta - epsilon)) ||Delta_k(f prec g)||_(L^infinity) <= C (k + 5) 2^(-k epsilon) ||f||_(cal(C)^0) ||g||_(cal(C)^beta) <= C_epsilon ||f||_(cal(C)^0) ||g||_(cal(C)^beta)$.
  - For $alpha < 0$, $||S_(j - 1) f||_(L^infinity) <= sum_(i = -1)^(j - 2) 2^(-i alpha) ||f||_(cal(C)^alpha) <= C 2^(-j alpha) ||f||_(cal(C)^alpha)$, giving $||Delta_k(f prec g)||_(L^infinity) <= C 2^(-k (alpha + beta)) ||f||_(cal(C)^alpha) ||g||_(cal(C)^beta)$.

  For the resonant product $f compose g$, the Fourier support of $Delta_i f dot.c Delta_j g$ ($|i - j| <= 1$) lies in the *ball* ${|xi| <= 8 dot.c 2^j}$ rather than an annulus, because comparable high frequencies can cancel down to low frequencies. Thus $Delta_k(f compose g)$ sums over *all* $j >= k - 3$:
  $ ||Delta_k(f compose g)||_(L^infinity) <= C sum_(j >= k - 3) sum_(|i - j| <= 1) ||Delta_i f||_(L^infinity) ||Delta_j g||_(L^infinity) <= C ||f||_(cal(C)^alpha) ||g||_(cal(C)^beta) sum_(j >= k - 3) 2^(-j (alpha + beta)). $
  When $alpha + beta > 0$, the geometric tail sums to $C' 2^(-k (alpha + beta))$, proving (2). Combining (1) and (2) for $f prec g$, $f compose g$, and $f succ g = g prec f$ gives (3): even at the endpoint $alpha = 0 < beta$, choosing $epsilon in (0, beta)$ yields $f prec g in cal(C)^(beta - epsilon) subset.eq cal(C)^0$, $f compose g in cal(C)^beta subset.eq cal(C)^0$, and $f succ g = g prec f in cal(C)^0$ (since $g in cal(C)^beta subset.eq L^infinity$).
] <p11-sle-proof-bony>

Because $f prec g$ is always well-defined and captures high-frequency oscillations of $g$ modulated by a low-frequency amplitude $f$, Gubinelli--Imkeller--Perkowski isolate singular resonant products $u compose Y$ via a *paracontrolled ansatz*.

#definition("Paracontrolled distribution")[
  Fix a reference distribution $X in cal(C)^alpha$ ($alpha > 0$) and $beta > 0$. A distribution $u in cal(C)^alpha$ is *paracontrolled by $X$* if there exist a *Gubinelli derivative* $u' in cal(C)^beta$ and a smoother remainder $R in cal(C)^(alpha + beta)$ such that
  $ u = u' prec X + R. $
] <p11-sle-def-paracontrolled>

#lemma("Gubinelli\u{2013}Imkeller\u{2013}Perkowski commutator lemma")[
  Let $alpha in (0, 1)$ and $beta, gamma in RR$ satisfy $beta + gamma < 0$ and $alpha + beta + gamma > 0$. Then the canonical Littlewood--Paley block operator
  $ op("com")(f, g, h) := (f prec g) compose h - f (g compose h) $
  is bounded trilinear from $cal(C)^alpha times cal(C)^beta times cal(C)^gamma -> cal(C)^(alpha + beta + gamma)$ (agreeing with the right-hand side on smooth functions, and uniquely determined by continuity on the little H#("\u{00F6}")lder subspaces).
] <p11-sle-lem-commutator>

#proof-sketch[
  Using $Delta_i(f prec g) = sum_(|j - i| <= 4) Delta_i(S_(j - 1) f dot.c Delta_j g)$ and $Delta_i g = sum_(|j - i| <= 4) Delta_i Delta_j g$, expand $op("com")(f, g, h) = sum_(|i - ell| <= 1) sum_(|j - i| <= 4) ([Delta_i(S_(j - 1) f dot.c Delta_j g) - S_(j - 1) f dot.c Delta_i Delta_j g] + (S_(j - 1) f - f) Delta_i Delta_j g) Delta_ell h$ (up to finite low-frequency boundary terms). For the first bracket, since $Delta_i$ convolves with a scale-$2^(-i)$ kernel $K_i$, writing $S_(j - 1) f(y) - S_(j - 1) f(x)$ gains $2^(-i alpha) ||f||_(cal(C)^alpha)$ on $|x - y| asymp 2^(-i)$, producing blocks supported in balls of radius $O(2^i)$ of $L^infinity$ norm $O(2^(-i (alpha + beta + gamma)))$, which sum over $i >= k - O(1)$ since $alpha + beta + gamma > 0$. For the high-frequency tail $f - S_(j - 1) f = sum_(m >= j - 1) Delta_m f$, the product $Delta_m f dot.c Delta_i Delta_j g dot.c Delta_ell h$ can reach frequency $2^m >> 2^i$, so $Delta_k$ vanishes unless $m >= k - O(1)$; each $(m, i)$ term is bounded by $C 2^(-m alpha) 2^(-i (beta + gamma))$, and summing first over $i <= m + O(1)$ (using $beta + gamma < 0$) gives $O(2^(-m (alpha + beta + gamma)))$, which then sums over $m >= k - O(1)$ (using $alpha + beta + gamma > 0$) to yield $O(2^(-k (alpha + beta + gamma)))$ (Gubinelli--Imkeller--Perkowski 2015, Lemma 2.4).
] <p11-sle-sketch-commutator>

Suppose now an SPDE multiplies $u in cal(C)^alpha$ by a rough object $Y in cal(C)^gamma$ where $alpha + gamma <= 0 < 2 alpha + gamma$---the prototype being the 2D *parabolic Anderson model* (PAM) $partial_t u = Delta u + u xi$ driven by *spatial* white noise $xi in cal(C)^(-1 -)(TT^2)$, with massive reference $X := (1 - Delta)^(-1) xi in cal(C)^(1 -)(TT^2)$ (or projected $(-Delta)^(-1) Pi_(!= 0) xi$). Writing $u = u' prec X + R$ ($u' in cal(C)^alpha$, $R in cal(C)^(2 alpha)$) decomposes the singular resonant product as
$ u compose Y = (u' prec X) compose Y + R compose Y = u' (X compose Y) + op("com")(u', X, Y) + R compose Y. $
Since $2 alpha + gamma > 0$, both $R compose Y$ (@p11-sle-thm-bony) and $op("com")(u', X, Y)$ (@p11-sle-lem-commutator) are well-defined and continuous in $(u', R)$. The *sole* singular term is $X compose Y$, which depends *exclusively on the known stochastic objects* and is constructed once by probabilistic Wick renormalization ($X compose Y := lim_(epsilon -> 0) (X_epsilon compose Y_epsilon - c'_epsilon)$), closing the SPDE as a deterministic contraction for $(u', R)$. (For dynamical $Phi^4_3$, one first subtracts both $Z$ and the cubic tree $Z^((3)) := (partial_t - Delta + 1)^(-1)(-":" Z^3 ":") in cal(C)^(1 / 2 -)_frak(s)$, then imposes the paracontrolled ansatz $u = -3 (u + Z^((3))) prec X + R$ with $X := (partial_t - Delta + 1)^(-1)(":" Z^2 ":") in cal(C)^(1 -)_frak(s)$ and additional renormalized stochastic symbols such as $Z^((3)) compose ":" Z^2 ":"$ and $X compose ":" Z^2 ":"$; Catellier--Chouk 2018.)

#key-idea[
  Regularity structures and paracontrolled distributions share one unifying architecture: both factor a subcritical singular SPDE into (1) a *probabilistic renormalization step* constructing finitely many multilinear stochastic objects (the renormalized model $(hat(Pi), hat(Gamma))$ or enhanced noise $(X, X compose Y, dots.c)$) via Wiener chaos and Wick counterterms, and (2) a *deterministic continuous solution map* (fixed point in $cal(D)^gamma$ followed by Hairer's Reconstruction Theorem, or fixed point for $(u', R)$ via Bony commutators). Regularity structures operate locally in physical space-time and apply systematically to *every* subcritical SPDE; paracontrolled distributions operate globally in Fourier space and excel at global-in-time energy estimates.
] <p11-sle-key-unification>

#reference-note[
  For SLE, see G. F. Lawler, *Conformally Invariant Processes in the Plane* (AMS, 2005), W. Werner, *Random Planar Curves and Schramm--Loewner Evolutions* (LNM 1840, Springer, 2004), S. Rohde and O. Schramm, *Ann. of Math.* 161 (2005), V. Beffara, *The dimension of the SLE curves*, *Ann. Probab.* 36 (2008), 1421--1452, and M. Bauer and D. Bernard, *Comm. Math. Phys.* 239 (2003). For singular SPDEs, see G. Da Prato and A. Debussche, *Ann. Probab.* 31 (2003), M. Hairer, *A Theory of Regularity Structures*, *Invent. Math.* 198 (2014), M. Gubinelli, P. Imkeller, and N. Perkowski, *Forum Math. Pi* 3 (2015), and H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential Equations* (Springer, 2011) for Littlewood--Paley theory and Bony paraproducts.
] <p11-sle-ref-note>

== Exercises <p11-sle-sec-exercises>

#exercise("Vertical slit and half-plane capacity scaling")[
  Verify directly that the unique holomorphic branch $g_t(z) = sqrt(z^2 + 4 t)$ on $HH without (0, 2 sqrt(t) i]$ normalized by $g_t(z) asymp z$ as $z -> infinity$ (equivalently $op("Im")(g_t(z)) > 0$, *not* the principal branch on $op("Re") z < 0$) solves the chordal Loewner equation (@p11-sle-thm-loewner) with constant driving function $W_t equiv 0$. Identify the hull $K_t = (0, 2 sqrt(t) i]$, compute its Laurent expansion as $z -> infinity$ to verify $op("hcap")(K_t) = 2 t$, and check the scaling law $op("hcap")(r K_t) = r^2 op("hcap")(K_t)$.
] <p11-sle-exer-slit>

#exercise("Bessel scale function and SLE duality")[
  + For $kappa > 0$, $x > 0$, and $X_t := g_t(x) - W_t$ under chordal $"SLE"_kappa$, apply It#("\u{00F4}")'s formula to verify that $M_t := X_t^(1 - 4 / kappa)$ is a local martingale on $[0, tau(x))$ when $kappa != 4$ (and $log X_t$ when $kappa = 4$). Deduce that $PP(tau(x) < infinity) = 1$ if $kappa > 4$ and $0$ if $0 < kappa <= 4$ (note separately that $kappa = 0$ is deterministic with $X_t = sqrt(x^2 + 4 t) > 0$ for all $t >= 0$).
  + For $kappa > 0$, verify algebraically that the 2D CFT central charge $c(kappa) = (6 - kappa)(3 kappa - 8) / (2 kappa)$ is invariant under *SLE duality* $kappa |-> 16 / kappa$, and find the unique self-dual parameter $kappa > 0$ and its central charge.
] <p11-sle-exer-bessel-duality>

#exercise("Hermite binomial identity and 2D logarithmic UV divergence")[
  + Using @p11-sle-def-wick, prove the binomial identity $H_n(x + y; sigma^2) = sum_(k = 0)^n binom(n, k) x^(n - k) H_k(y; sigma^2)$ used in @p11-sle-thm-dpd.
  + For the *mean-zero projected* stationary linear SHE $partial_t Z = Delta Z + Pi_(!= 0) xi$ on $TT^2 = (RR / (2 pi ZZ))^2$ expanded in the orthonormal Fourier basis $e_k(x) = (2 pi)^(-1) e^(i k dot.c x)$ ($k in ZZ^2 without {0}$) with Fourier UV cutoff $0 < |k| <= N$, show that each mode $hat(Z)_k(t)$ is an Ornstein--Uhlenbeck process of stationary variance $(2 |k|^2)^(-1)$ and deduce that the pointwise variance satisfies $c_N := EE[Z_N(t, x)^2] = (2 pi)^(-2) sum_(0 < |k| <= N) (2 |k|^2)^(-1) = (1 / (4 pi)) log N + O(1)$ as $N -> infinity$.
] <p11-sle-exer-wick-binomial>

#exercise("Sharpness of Bony's resonant multiplication threshold")[
  On the one-dimensional torus $TT = RR / (2 pi ZZ)$, consider the lacunary Fourier series $f(x) = sum_(j = 1)^infinity 2^(-j alpha) cos(2^j x)$ and $g(x) = sum_(j = 1)^infinity 2^(-j beta) cos(2^j x)$. Show that $f in cal(C)^alpha(TT)$ and $g in cal(C)^beta(TT)$, and compute the zero Fourier mode of the truncated resonant product $f_N compose g_N$ (summing $1 <= j <= N$) to show that it diverges as $N -> infinity$ whenever $alpha + beta <= 0$. Conclude that the condition $alpha + beta > 0$ in @p11-sle-thm-bony is sharp.
] <p11-sle-exer-bony-sharp>
