#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Continuous-Time Stochastic Calculus, SDEs, and Malliavin Calculus <p11-note-stochastic-malliavin>

Core stochastic analysis (#part-ref(<ps-u2-thm-ito-integral>, [Part XI, Chapter 2]) and #part-ref(<ps-u2-thm-sde-existence>, [Part XI, Chapter 2])) constructs the Brownian It#("\u{00F4}") integral in $L^2$ and solves stochastic differential equations (SDEs) under global Lipschitz hypotheses. Modern stochastic analysis extends this foundation in four interlocking directions. First, *continuous local martingales and semimartingales* localize square-integrability by stopping times, yielding the Kunita--Watanabe and Burkholder--Davis--Gundy (BDG) inequalities, L#("\u{00E9}")vy's martingale characterization of Brownian motion, and Brownian martingale representation. Second, *Girsanov's theorem* removes drifts via Dol#("\u{00E9}")ans--Dade measure changes, while the *Feynman--Kac formula* and the *Stroock--Varadhan martingale problem* bind diffusions tightly to parabolic PDEs. Third, *Yamada--Watanabe theory* resolves the subtle hierarchy between strong solutions, weak solutions, pathwise uniqueness, and uniqueness in law---sharply illustrated by Tanaka's SDE and H#("\u{00F6}")lder-$1 / 2$ diffusions. Fourth, *Malliavin calculus* builds an infinite-dimensional Sobolev differential calculus on Wiener space whose adjoint extends the It#("\u{00F4}") integral to anticipating integrands, makes martingale representation explicit via the Clark--Ocone formula, and yields a probabilistic proof of H#("\u{00F6}")rmander's hypoellipticity theorem.

== Continuous Local Martingales, Semimartingales, and BDG Inequalities <p11-scm-sec-martingales>

Throughout, we work on a filtered probability space $(Omega, cal(F), (FF_t)_(t >= 0), PP)$ (#part-ref(<ps-u2-def-filtered-space>, [Part XI, Chapter 2])) assumed to satisfy the *usual conditions* defined below.

#definition("Usual conditions, continuous local martingales, and semimartingales")[
  1. A filtered probability space $(Omega, cal(F), (FF_t)_(t >= 0), PP)$ satisfies the *usual conditions* if $(Omega, cal(F), PP)$ is complete, $FF_0$ contains all $PP$-null sets of $cal(F)$, and $(FF_t)$ is right-continuous: $FF_t = inter.big_(s > t) FF_s$ for all $t >= 0$.
  2. An adapted continuous process $M = (M_t)_(t >= 0)$ is a *continuous local martingale* (written $M in cal(M)^c_"loc"$, and $M in cal(M)^c_("loc", 0)$ if $M_0 = 0$) if there exists a nondecreasing sequence of stopping times $tau_n arrow.t infinity$ a.s. (a *localizing sequence*) such that for each $n$, the stopped process $M^(tau_n)_t - M_0 := M_(t and tau_n) - M_0$ is a uniformly integrable martingale.
  3. A *continuous semimartingale* is an adapted continuous process admitting a decomposition $X_t = X_0 + M_t + A_t$, where $M in cal(M)^c_("loc", 0)$ and $A$ is a continuous adapted process of locally finite variation with $A_0 = 0$.
] <p11-scm-def-loc-mart>

The canonical decomposition $X = X_0 + M + A$ is unique up to indistinguishability because any continuous local martingale of locally finite variation starting at $0$ vanishes identically. Every nonnegative continuous local martingale with $EE[M_0] < infinity$ is a supermartingale by Fatou's lemma, and every bounded continuous local martingale is a true martingale by dominated convergence.

#proposition("Quadratic variation and covariation of continuous local martingales")[
  1. For each $M in cal(M)^c_"loc"$, there exists a unique (up to indistinguishability) continuous, adapted, nondecreasing process $chevron.l M chevron.r = (chevron.l M chevron.r_t)_(t >= 0)$ with $chevron.l M chevron.r_0 = 0$ such that $M_t^2 - chevron.l M chevron.r_t in cal(M)^c_"loc"$. For every $t >= 0$, $chevron.l M chevron.r_t$ is the limit in probability of $sum_k (M_(t_(k+1)) - M_(t_k))^2$ as the mesh of partitions of $[0, t]$ tends to $0$.
  2. For $M, N in cal(M)^c_"loc"$, the *quadratic covariation* defined by polarization,
     $ chevron.l M, N chevron.r_t := (1 / 4) (chevron.l M + N chevron.r_t - chevron.l M - N chevron.r_t), $
     is the unique continuous adapted process of locally finite variation with $chevron.l M, N chevron.r_0 = 0$ such that $M_t N_t - chevron.l M, N chevron.r_t in cal(M)^c_"loc"$. The map $(M, N) |-> chevron.l M, N chevron.r$ is symmetric and bilinear.
] <p11-scm-prop-qv>

#proof-sketch[
  Localize $M$ by $tau_n := inf{t >= 0 : |M_t - M_0| >= n} arrow.t infinity$ so $Y := M^(tau_n) - M_0$ is a bounded continuous martingale. Then $Y^2$ is a bounded continuous submartingale, so the Doob--Meyer decomposition supplies a unique continuous nondecreasing predictable compensator $A^((n))$ with $Y^2 - A^((n))$ a martingale; uniqueness on $[0, tau_n]$ patches the $A^((n))$ into $chevron.l M chevron.r$, and uniqueness of finite-variation local martingales guarantees global uniqueness. For the partition limit, the compensator $A^((n))$ yields the $L^2$-isometry for simple predictable integrals against $Y$, so $sum_k Y_(t_k) (Y_(t_(k+1)) - Y_(t_k)) -> integral_0^t Y_s dif Y_s$ in $L^2$ as the mesh tends to $0$, whence $sum_k (Y_(t_(k+1)) - Y_(t_k))^2 = Y_t^2 - 2 sum_k Y_(t_k) (Y_(t_(k+1)) - Y_(t_k))$ converges in probability to $F_t := Y_t^2 - 2 integral_0^t Y_s dif Y_s$. Applying the same limit on rational subintervals shows $F$ is continuous and nondecreasing, so $F - A^((n))$ is a continuous finite-variation martingale starting at $0$ and thus $F = A^((n))$; removing localization for each fixed $t$ (as $PP(tau_n < t) -> 0$) gives the partition limit for $M$. For (2), $(M + N)^2 - (M - N)^2 = 4 M N$ gives $M N - chevron.l M, N chevron.r in cal(M)^c_"loc"$ immediately, and uniqueness of the finite-variation compensator implies symmetry and bilinearity (Revuz--Yor, Ch. IV, Theorem 1.8).
]

With respect to the dominating measure $lambda := dif chevron.l M chevron.r + dif chevron.l N chevron.r$, the pathwise total-variation density of $dif chevron.l M, N chevron.r$ satisfies $(dif |dif chevron.l M, N chevron.r|) / (dif lambda) <= ((dif chevron.l M chevron.r) / (dif lambda))^(1 / 2) ((dif chevron.l N chevron.r) / (dif lambda))^(1 / 2)$, yielding the pathwise Cauchy--Schwarz inequality that underpins all stochastic integration with respect to continuous local martingales.

#theorem("Kunita--Watanabe inequality")[
  Let $M, N in cal(M)^c_"loc"$, let $|chevron.l M, N chevron.r|_t$ denote the total variation of $s |-> chevron.l M, N chevron.r_s$ on $[0, t]$, and let $H, K$ be measurable processes. Then almost surely, for every $t >= 0$ (including $t = infinity$, with the convention $0 dot.c infinity = 0$),
  $ integral_0^t |H_s K_s| dif |chevron.l M, N chevron.r|_s <= (integral_0^t H_s^2 dif chevron.l M chevron.r_s)^(1 / 2) (integral_0^t K_s^2 dif chevron.l N chevron.r_s)^(1 / 2). $
] <p11-scm-thm-kw>

#proof[
  For any rational $r in QQ$ and rationals $0 <= u < v$, bilinearity and monotonicity of $chevron.l M + r N chevron.r$ give
  $ 0 <= Delta_(u, v) chevron.l M + r N chevron.r = Delta_(u, v) chevron.l M chevron.r + 2 r Delta_(u, v) chevron.l M, N chevron.r + r^2 Delta_(u, v) chevron.l N chevron.r quad "a.s.", $
  where $Delta_(u, v) A := A_v - A_u$. Intersecting over the countable set of triples $(r, u, v) in QQ times QQ_(>= 0)^2$ with $u < v$ produces a single event $Omega_0$ with $PP(Omega_0) = 1$ on which the quadratic polynomial in $r$ is nonnegative for all $r in QQ$, hence by continuity for all $r in RR$, and by path continuity for all real $0 <= u <= v$. Nonpositivity of its discriminant on $Omega_0$ gives
  $ |Delta_(u, v) chevron.l M, N chevron.r| <= (Delta_(u, v) chevron.l M chevron.r)^(1 / 2) (Delta_(u, v) chevron.l N chevron.r)^(1 / 2) quad forall 0 <= u <= v. $
  Fix $omega in Omega_0$. For any finite partition $u = s_0 < s_1 < dots.c < s_m = v$, discrete Cauchy--Schwarz yields
  $ sum_(j=0)^(m-1) |Delta_(s_j, s_(j+1)) chevron.l M, N chevron.r| <= sum_(j=0)^(m-1) (Delta_(s_j, s_(j+1)) chevron.l M chevron.r)^(1 / 2) (Delta_(s_j, s_(j+1)) chevron.l N chevron.r)^(1 / 2) <= (Delta_(u, v) chevron.l M chevron.r)^(1 / 2) (Delta_(u, v) chevron.l N chevron.r)^(1 / 2). $
  Taking the supremum over partitions shows that the total variation measure $mu_(|chevron.l M, N chevron.r|)$ satisfies $mu_(|chevron.l M, N chevron.r|)(I) <= mu_(chevron.l M chevron.r)(I)^(1 / 2) mu_(chevron.l N chevron.r)(I)^(1 / 2)$ on every interval $I = (u, v]$, hence by discrete Cauchy--Schwarz on every finite disjoint union of intervals, and by outer-measure approximation on every Borel set $B subset.eq [0, infinity)$:
  $ mu_(|chevron.l M, N chevron.r|)(B) <= mu_(chevron.l M chevron.r)(B)^(1 / 2) mu_(chevron.l N chevron.r)(B)^(1 / 2). $
  If $H = sum_(i=1)^k a_i 1_(B_i)$ and $K = sum_(i=1)^k b_i 1_(B_i)$ are nonnegative simple measurable functions on a common finite Borel partition ${B_i}$ of $[0, t]$, then Cauchy--Schwarz again yields
  $ integral_0^t H_s K_s dif |chevron.l M, N chevron.r|_s = sum_(i=1)^k a_i b_i mu_(|chevron.l M, N chevron.r|)(B_i) <= (sum_(i=1)^k a_i^2 mu_(chevron.l M chevron.r)(B_i))^(1 / 2) (sum_(i=1)^k b_i^2 mu_(chevron.l N chevron.r)(B_i))^(1 / 2). $
  In the zero-norm case, if $integral_0^t H_s^2 dif chevron.l M chevron.r_s = 0$, then $B := {s in [0, t] : H_s != 0}$ satisfies $mu_(chevron.l M chevron.r)(B) = 0$, hence $mu_(|chevron.l M, N chevron.r|)(B) = 0$ by the Borel set bound, so the left-hand side vanishes even if $integral_0^t K_s^2 dif chevron.l N chevron.r_s = infinity$ (and symmetrically for $K$). Otherwise, approximating $|H|$ and $|K|$ from below by nondecreasing sequences of nonnegative simple functions and applying the monotone convergence theorem completes the proof on $Omega_0$.
]

By @p11-scm-thm-kw, for any $M in cal(M)^c_("loc", 0)$ and any progressively measurable $H$ with $integral_0^t H_s^2 dif chevron.l M chevron.r_s < infinity$ a.s., the stochastic integral $(H dot.c M)_t := integral_0^t H_s dif M_s$ is uniquely defined in $cal(M)^c_("loc", 0)$ by the characterization $chevron.l H dot.c M, N chevron.r_t = integral_0^t H_s dif chevron.l M, N chevron.r_s$ for all $N in cal(M)^c_"loc"$. Extending $L^2$ isometry to all exponents $p > 0$ gives the sharp moment equivalence between running suprema and quadratic variation.

#theorem("Burkholder--Davis--Gundy (BDG) inequalities")[
  For every $p in (0, infinity)$, there exist universal constants $0 < c_p <= C_p < infinity$ (depending only on $p$) such that for every continuous local martingale $M in cal(M)^c_("loc", 0)$ and every stopping time $T$ (including deterministic $T in [0, infinity]$),
  $ c_p EE[chevron.l M chevron.r_T^(p / 2)] <= EE[(sup_(0 <= t <= T) |M_t|)^p] <= C_p EE[chevron.l M chevron.r_T^(p / 2)]. $
] <p11-scm-thm-bdg>

#proof-sketch[
  Put $M_t^* := sup_(0 <= s <= t) |M_s|$. We give the complete upper bound for $p >= 2$ (for $p = 2$, Doob's $L^2$ maximal inequality and It#("\u{00F4}")'s isometry already yield $EE[(M_T^*)^2] <= 4 EE[chevron.l M chevron.r_T]$). Localizing by $tau_n := inf{t >= 0 : |M_t| + chevron.l M chevron.r_t >= n} arrow.t infinity$, we may assume $M^*$ and $chevron.l M chevron.r$ are bounded on $[0, T]$. Since $x |-> |x|^p$ is $C^2$ for $p >= 2$, It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi below) gives
  $ |M_T|^p = p integral_0^T |M_s|^(p - 1) op("sgn")(M_s) dif M_s + (p (p - 1)) / 2 integral_0^T |M_s|^(p - 2) dif chevron.l M chevron.r_s. $
  Under localization the stochastic integral is a true martingale, so taking expectations and applying Doob's $L^p$ maximal inequality $EE[(M_T^*)^p] <= (p / (p - 1))^p EE[|M_T|^p]$ gives
  $ EE[(M_T^*)^p] <= ((p (p - 1)) / 2) (p / (p - 1))^p EE[(M_T^*)^(p - 2) chevron.l M chevron.r_T]. $
  For $p > 2$, H#("\u{00F6}")lder's inequality with conjugate exponents $p / (p - 2)$ and $p / 2$ bounds the expectation on the right by $(EE[(M_T^*)^p])^((p - 2) / p) (EE[chevron.l M chevron.r_T^(p / 2)])^(2 / p)$. Dividing by the finite factor $(EE[(M_T^*)^p])^((p - 2) / p)$ and raising to power $p / 2$ yields $EE[(M_T^*)^p] <= C_p EE[chevron.l M chevron.r_T^(p / 2)]$; monotone convergence removes the localization $tau_n$. The lower bound and the full range $p in (0, infinity)$ follow from the Burkholder--Gundy good-$lambda$ inequalities controlling $PP(M_T^* > beta lambda, chevron.l M chevron.r_T^(1 / 2) <= delta lambda)$ and the symmetric event with $M_T^*$ and $chevron.l M chevron.r_T^(1 / 2)$ exchanged (Revuz--Yor, Ch. IV, Theorem 4.1).
]

The multidimensional chain rule for continuous semimartingales generalizes #part-ref(<ps-u2-thm-ito-semimartingale>, [Part XI, Chapter 2]) to arbitrary continuous local-martingale drivers.

#theorem("It\u{00F4}'s formula for continuous semimartingales")[
  Let $X = (X^1, dots.c, X^d)$ be a vector of continuous semimartingales with canonical decompositions $X^i = X_0^i + M^i + A^i$, and let $f in C^2(RR^d)$. Then almost surely, for all $t >= 0$,
  $ f(X_t) = f(X_0) + sum_(i=1)^d integral_0^t partial_i f(X_s) dif X_s^i + (1 / 2) sum_(i, j = 1)^d integral_0^t partial_i partial_j f(X_s) dif chevron.l M^i, M^j chevron.r_s, $
  where $integral_0^t H_s dif X_s^i := integral_0^t H_s dif M_s^i + integral_0^t H_s dif A_s^i$. In particular, $f(X)$ is again a continuous semimartingale. More generally, for time-dependent $f in C^(1, 2)([0, infinity) times RR^d)$, the same identity holds with an additional $integral_0^t partial_s f(s, X_s) dif s$ term (only $C^1$ regularity in $t$ is required since $t$ has zero quadratic variation).
] <p11-scm-thm-ito-semi>

#proof-sketch[
  Work on the increasing $FF_0$-measurable events $E_n := {||X_0||_2 <= n}$ together with $tau_n := inf{t >= 0 : ||X_t||_2 + sum_i (chevron.l M^i chevron.r_t + |A^i|_t) >= n}$, so on $E_n$ the stopped process $X^(tau_n)$ stays inside the deterministic compact ball ${||x||_2 <= n}$ where $f, D f, D^2 f$ are bounded and uniformly continuous. Expanding $f(X_(t and tau_n)) - f(X_0) = sum_k (f(X_(t_(k+1) and tau_n)) - f(X_(t_k and tau_n)))$ via second-order Taylor expansion along partitions of $[0, t]$ with mesh going to $0$, the first-order terms converge in probability to $sum_i integral_0^(t and tau_n) partial_i f(X_s) dif X_s^i$, cross terms involving $Delta A^i$ vanish by boundedness of $D^2 f$ and path continuity, the second-order martingale increments converge in probability to $(1 / 2) sum_(i, j) integral_0^(t and tau_n) partial_i partial_j f(X_s) dif chevron.l M^i, M^j chevron.r_s$, and the Taylor remainder is bounded by a constant times $omega_(D^2 f)(max_k ||Delta X_k||_2) sum_k ||Delta X_k||_2^2 = o_PP (1)$ (where $omega_(D^2 f)$ is the modulus of continuity of $D^2 f$ on ${||x||_2 <= n}$). Letting $n -> infinity$ removes the cutoff on $union.big_n E_n = Omega$; the $C^(1, 2)$ extension expands the finite-variation time increment to first order using only the modulus of continuity of $partial_t f$ (Karatzas--Shreve, Theorem 3.3.6).
]

As an immediate yet profound consequence of @p11-scm-thm-ito-semi, standard Brownian motion (#part-ref(<ps-u2-def-brownian>, [Part XI, Chapter 2])) is completely characterized by its martingale property and deterministic linear quadratic covariation---without ever assuming Gaussianity or independent increments.

#theorem("L\u{00E9}vy's characterization of Brownian motion")[
  Let $M = (M^1, dots.c, M^d)$ be a $d$-dimensional continuous local martingale with $M_0 = 0$ on $(Omega, cal(F), (FF_t)_(t >= 0), PP)$. Then $M$ is a standard $d$-dimensional $FF_t$-Brownian motion if and only if
  $ chevron.l M^i, M^j chevron.r_t = delta_(i j) t quad "a.s. for all" t >= 0 "and" 1 <= i, j <= d. $
] <p11-scm-thm-levy>

#proof[
  ($==>$) If $M$ is a standard $d$-dimensional $FF_t$-Brownian motion, independent stationary $N(0, t - s)$ increments imply that $M_t^i$, $(M_t^i)^2 - t$, and $M_t^i M_t^j$ ($i != j$) are martingales, so uniqueness in @p11-scm-prop-qv yields $chevron.l M^i, M^j chevron.r_t = delta_(i j) t$.

  ($<==$) Assume $chevron.l M^i, M^j chevron.r_t = delta_(i j) t$. Fix $xi in RR^d$ and define the complex-valued continuous semimartingale
  $ Z_t^xi := exp(i chevron.l xi, M_t chevron.r + (1 / 2) ||xi||_2^2 t). $
  Applying It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi) to the real and imaginary parts of $g(t, x) := exp(i chevron.l xi, x chevron.r + (1 / 2) ||xi||_2^2 t)$ gives
  $ dif Z_t^xi = Z_t^xi ((1 / 2) ||xi||_2^2 dif t + i sum_(j=1)^d xi_j dif M_t^j - (1 / 2) sum_(j, k = 1)^d xi_j xi_k dif chevron.l M^j, M^k chevron.r_t) = i Z_t^xi sum_(j=1)^d xi_j dif M_t^j, $
  because $sum_(j, k) xi_j xi_k delta_(j k) = ||xi||_2^2$ cancels the $dif t$ drift identically. Hence the real and imaginary parts of $Z^xi$ are continuous local martingales. Moreover, on every finite horizon $[0, T]$, $|Z_t^xi| = exp((1 / 2) ||xi||_2^2 t) <= exp((1 / 2) ||xi||_2^2 T)$ is deterministically bounded, so $Z^xi$ is a true martingale on $[0, T]$. Consequently, for every $0 <= s < t$ and every $A in FF_s$, $EE[1_A Z_t^xi] = EE[1_A Z_s^xi]$. Multiplying inside the conditional expectation by the nonzero $FF_s$-measurable factor $(Z_s^xi)^(-1)$ gives
  $ EE[1_A exp(i chevron.l xi, M_t - M_s chevron.r)] = exp(-(1 / 2) ||xi||_2^2 (t - s)) PP(A). $
  Since this holds for all $xi in RR^d$ and all $A in FF_s$, uniqueness of characteristic functions implies that $M_t - M_s$ is independent of $FF_s$ and distributed as $N(0, (t - s) I_d)$. Together with $M_0 = 0$ and continuous sample paths, $M$ is a standard $d$-dimensional $FF_t$-Brownian motion.
]

On the filtration generated by Brownian motion itself, stochastic integrals exhaust *every* martingale.

#theorem("Brownian martingale representation theorem")[
  Let $W$ be a standard $d$-dimensional Brownian motion on $[0, T]$ and let $(FF_t^W)_(0 <= t <= T)$ be its augmented natural filtration.
  1. For every $F in L^2(Omega, FF_T^W, PP)$, there exists a unique (up to $dif t times.o PP$-null sets) progressively measurable process $H in L^2([0, T] times Omega; RR^d)$ such that
     $ F = EE[F] + integral_0^T chevron.l H_s, dif W_s chevron.r. $
  2. Every continuous $FF_t^W$-local martingale $M$ admits a representation $M_t = M_0 + integral_0^t chevron.l H_s, dif W_s chevron.r$ with $H$ progressively measurable and $integral_0^t ||H_s||_2^2 dif s < infinity$ a.s. for all $t in [0, T]$.
] <p11-scm-thm-mrt>

#proof[
  (1) Let $cal(K) := {c + integral_0^T chevron.l H_s, dif W_s chevron.r : c in RR, H in L^2_"prog"([0, T] times Omega; RR^d)} subset.eq L^2(FF_T^W)$. By the It#("\u{00F4}") isometry (#part-ref(<ps-u2-thm-ito-integral>, [Part XI, Chapter 2])), $EE[(c + integral_0^T chevron.l H_s, dif W_s chevron.r)^2] = c^2 + EE[integral_0^T ||H_s||_2^2 dif s]$, so $cal(K)$ is a closed linear subspace of $L^2(FF_T^W)$ and $H$ is uniquely determined whenever $F in cal(K)$. For any deterministic $f in L^2([0, T]; RR^d)$, define the complex exponential $E_t^f := exp(i integral_0^t chevron.l f(s), dif W_s chevron.r + (1 / 2) integral_0^t ||f(s)||_2^2 dif s)$. By It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi), $E_T^f = 1 + i integral_0^T E_s^f chevron.l f(s), dif W_s chevron.r$, where $|E_s^f| <= exp((1 / 2) ||f||_(L^2)^2)$ is bounded, so $E_s^f f(s) in L^2_"prog"$ and therefore both real and imaginary parts of $E_T^f$ (and hence of $exp(i integral_0^T chevron.l f(s), dif W_s chevron.r)$) lie in $cal(K)$.

  Now suppose $Y in cal(K)^perp subset.eq L^2(FF_T^W)$. Choosing piecewise-constant $f = sum_(k=1)^n xi_k 1_((t_(k-1), t_k])$ for any partition $0 = t_0 < t_1 < dots.c < t_n <= T$ and any $xi_1, dots.c, xi_n in RR^d$ yields
  $ EE[Y exp(i sum_(k=1)^n chevron.l xi_k, W_(t_k) - W_(t_(k-1)) chevron.r)] = 0. $
  By Fourier uniqueness for the finite signed measure $B |-> EE[Y 1_((W_(t_1) - W_(t_0), dots.c, W_(t_n) - W_(t_(n-1))) in B)]$ on $RR^(n d)$, we get $EE[Y 1_A] = 0$ for every cylinder event $A$ generated by $(W_(t_1), dots.c, W_(t_n))$. Since cylinder events form a $pi$-system generating $sigma(W_t : 0 <= t <= T)$ and $FF_T^W$ differs only by $PP$-null sets, Dynkin's $pi$-$lambda$ theorem yields $EE[Y 1_A] = 0$ for all $A in FF_T^W$, forcing $Y = 0$ a.s. Hence $cal(K) = L^2(FF_T^W)$.

  (2) If $M$ is a bounded continuous $FF_t^W$-martingale, applying (1) to $M_T$ and conditioning on $FF_t^W$ yields $M_t = M_0 + integral_0^t chevron.l H_s, dif W_s chevron.r$. For a general continuous $FF_t^W$-local martingale $M$, set $tau_n := T and inf{t in [0, T] : |M_t - M_0| >= n}$. Then $M^(tau_n) - M_0$ is a bounded continuous $FF_t^W$-martingale, so $M^(tau_n)_t = M_0 + integral_0^t chevron.l H_s^((n)), dif W_s chevron.r$ with $H_s^((n)) = H_s^((n+1))$ a.e. on $[0, tau_n]$ by uniqueness on $M^(tau_n)$, patching to a single $H$. By path continuity of $M$ on the compact interval $[0, T]$, almost every sample path satisfies $tau_n = T$ for all sufficiently large $n$; hence $integral_0^T ||H_s||_2^2 dif s = integral_0^(tau_n) ||H_s^((n))||_2^2 dif s < infinity$ on ${tau_n = T}$, giving $integral_0^T ||H_s||_2^2 dif s < infinity$ a.s.
]

== Girsanov's Theorem, Feynman--Kac Formula, and the Martingale Problem <p11-scm-sec-girsanov-fk>

Equivalent changes of probability measure on path space are governed by positive local martingales solving the linear exponential SDE.

#definition("Dol\u{00E9}ans--Dade stochastic exponential")[
  For $M in cal(M)^c_("loc", 0)$, its *Dol#("\u{00E9}")ans--Dade stochastic exponential* is the positive continuous process
  $ cal(E)(M)_t := exp(M_t - (1 / 2) chevron.l M chevron.r_t). $
  By It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi), $cal(E)(M)$ is the unique continuous semimartingale solving $dif cal(E)(M)_t = cal(E)(M)_t dif M_t$ with $cal(E)(M)_0 = 1$. In particular, $cal(E)(M)$ is a positive continuous local martingale, hence a supermartingale, and is a true martingale on $[0, T]$ if and only if $EE[cal(E)(M)_T] = 1$.
] <p11-scm-def-dd-exp>

Because strict local martingales exist (see @p11-scm-exer-strict-loc), verifying that $EE[cal(E)(M)_T] = 1$ requires a quantitative integrability criterion.

#proposition("Novikov's condition")[
  Let $M in cal(M)^c_("loc", 0)$ satisfy $EE[exp((1 / 2) chevron.l M chevron.r_T)] < infinity$ for a deterministic horizon $T > 0$. Then $cal(E)(M)$ is a uniformly integrable martingale on $[0, T]$; in particular, $EE[cal(E)(M)_T] = 1$.
] <p11-scm-prop-novikov>

#proof[
  Since $cal(E)(M)$ is a nonnegative supermartingale with $cal(E)(M)_0 = 1$, we have $EE[cal(E)(M)_tau] <= 1$ for every stopping time $tau <= T$. Fix $alpha in (0, 1)$ and set $r := (alpha (2 - alpha))^(-1) > 1$. Observe that $p := (r alpha)^(-1) = 2 - alpha > 1$ has H#("\u{00F6}")lder conjugate $q := (1 - r alpha)^(-1) = (2 - alpha) / (1 - alpha)$, and algebraically
  $ cal(E)(alpha M)_tau^r = exp(r alpha M_tau - (r alpha^2 / 2) chevron.l M chevron.r_tau) = cal(E)(M)_tau^(r alpha) exp((r alpha (1 - alpha) / 2) chevron.l M chevron.r_tau). $
  Since $q dot.c (r alpha (1 - alpha) / 2) = 1 / 2$ and $chevron.l M chevron.r_tau <= chevron.l M chevron.r_T$, H#("\u{00F6}")lder's inequality gives
  $ EE[cal(E)(alpha M)_tau^r] <= (EE[cal(E)(M)_tau])^(1 / p) (EE[exp((1 / 2) chevron.l M chevron.r_T)])^(1 / q) <= (EE[exp((1 / 2) chevron.l M chevron.r_T)])^(1 / q) < infinity $
  uniformly over all stopping times $tau <= T$. Along a localizing sequence $tau_n arrow.t T$ for $cal(E)(alpha M)$, uniform $L^r$-boundedness ($r > 1$) implies uniform integrability of ${cal(E)(alpha M)_(T and tau_n)}$, so $EE[cal(E)(alpha M)_T] = lim_(n -> infinity) EE[cal(E)(alpha M)_(T and tau_n)] = 1$. Now write $cal(E)(alpha M)_T = cal(E)(M)_T^alpha exp((alpha (1 - alpha) / 2) chevron.l M chevron.r_T)$ and apply H#("\u{00F6}")lder's inequality with exponents $1 / alpha$ and $1 / (1 - alpha)$:
  $ 1 = EE[cal(E)(alpha M)_T] <= (EE[cal(E)(M)_T])^alpha (EE[exp((alpha / 2) chevron.l M chevron.r_T)])^(1 - alpha) <= (EE[cal(E)(M)_T])^alpha (EE[exp((1 / 2) chevron.l M chevron.r_T)])^(1 - alpha). $
  Letting $alpha arrow.t 1$ yields $1 <= EE[cal(E)(M)_T]$, hence $EE[cal(E)(M)_T] = 1$. Since $cal(E)(M)_t - EE[cal(E)(M)_T | FF_t] >= 0$ a.s. has expectation $0$, $cal(E)(M)_t = EE[cal(E)(M)_T | FF_t]$ a.s. for all $t in [0, T]$, proving uniform integrability and the martingale property.
]

#theorem("Girsanov's theorem")[
  Let $L in cal(M)^c_("loc", 0)$ be such that $Z_t := cal(E)(L)_t$ is a true $PP$-martingale on $[0, T]$, and define the equivalent probability measure $QQ$ on $FF_T$ by $dif QQ / dif PP = Z_T$ (#part-ref(<ra-u07-sec-rn>, [Part VI, Chapter 9])).
  1. For every $M in cal(M)^c_"loc"(PP)$, the shifted process $tilde(M)_t := M_t - chevron.l M, L chevron.r_t$ belongs to $cal(M)^c_"loc"(QQ)$, and $chevron.l tilde(M), tilde(N) chevron.r = chevron.l M, N chevron.r$ a.s. for all $M, N in cal(M)^c_"loc"(PP)$.
  2. (*Drift removal.*) If $W$ is a standard $d$-dimensional $PP$-Brownian motion and $theta = (theta^1, dots.c, theta^d)$ is progressively measurable with $integral_0^T ||theta_s||_2^2 dif s < infinity$ a.s. such that $Z_t := cal(E)(-integral_0^(dot.c) chevron.l theta_s, dif W_s chevron.r)_t$ is a $PP$-martingale (e.g., under Novikov's condition $EE[exp((1 / 2) integral_0^T ||theta_s||_2^2 dif s)] < infinity$), then
     $ tilde(W)_t := W_t + integral_0^t theta_s dif s $
     is a standard $d$-dimensional $QQ$-Brownian motion on $[0, T]$.
] <p11-scm-thm-girsanov>

#proof[
  First recall Bayes' rule for conditional expectations: for any $X in L^1(FF_t, QQ)$ and $0 <= s <= t <= T$, $EE_QQ [X | FF_s] = Z_s^(-1) EE_PP [X Z_t | FF_s]$ a.s., verified by integrating both sides over $A in FF_s$ against $Z_s dif PP$ and using $EE_PP [Z_t | FF_s] = Z_s$. Now let $Y$ be a continuous adapted process with $Y_0 = 0$ and let $tau <= T$ be a stopping time. Because $|Y^tau_t|$ is $FF_(t and tau)$-measurable and $EE_PP [Z_T | FF_(t and tau)] = Z^tau_t$, we have $EE_QQ [|Y^tau_t|] = EE_PP [|Y^tau_t| Z_T] = EE_PP [|(Y Z)^tau_t|]$, so $Y^tau_t in L^1(QQ)$ if and only if $(Y Z)^tau_t in L^1(PP)$. Splitting any $A in FF_s$ into $A_1 := A inter {tau <= s}$ (where $Y^tau_t = Y^tau_s$) and $A_2 := A inter {tau > s} in FF_(s and tau) subset.eq FF_(t and tau)$ (where $EE_QQ [1_(A_2) Y^tau_t] = EE_PP [1_(A_2) (Y Z)^tau_t]$ and $EE_QQ [1_(A_2) Y^tau_s] = EE_PP [1_(A_2) (Y Z)^tau_s]$) shows that $Y^tau$ is a $QQ$-martingale on $[0, T]$ if and only if $(Y Z)^tau$ is a $PP$-martingale on $[0, T]$. Since $QQ$ and $PP$ are equivalent ($Z_T > 0$ $PP$-a.s.), stopping times satisfy $tau_n arrow.t T$ $QQ$-a.s. if and only if $tau_n arrow.t T$ $PP$-a.s., whence $Y in cal(M)^c_("loc", 0)(QQ)$ if and only if $Y Z in cal(M)^c_("loc", 0)(PP)$. (For general $Y_0$, center first: $Y - Y_0 in cal(M)^c_("loc", 0)(QQ) <==> (Y - Y_0) Z in cal(M)^c_("loc", 0)(PP)$, and the $FF_0$-multiplier term $Y_0 (Z - 1)$ lies in $cal(M)^c_("loc", 0)(PP)$ via the localizing times $sigma_n := T dot.c 1_({|Y_0| <= n})$.)

  (1) Applying It#("\u{00F4}")'s product rule (@p11-scm-thm-ito-semi) to $tilde(M)_t Z_t$ with $dif tilde(M)_t = dif M_t - dif chevron.l M, L chevron.r_t$ and $dif Z_t = Z_t dif L_t$ gives
  $ dif (tilde(M)_t Z_t) = tilde(M)_t Z_t dif L_t + Z_t (dif M_t - dif chevron.l M, L chevron.r_t) + Z_t dif chevron.l M, L chevron.r_t = Z_t (tilde(M)_t dif L_t + dif M_t). $
  The finite-variation drift terms cancel identically, so $tilde(M) Z in cal(M)^c_"loc"(PP)$ and therefore $tilde(M) in cal(M)^c_"loc"(QQ)$. Since quadratic covariation is the limit in probability of discrete cross-variation sums---which is preserved under equivalent measures and unaffected by continuous finite-variation shifts---$chevron.l tilde(M), tilde(N) chevron.r = chevron.l M, N chevron.r$ a.s.

  (2) Take $L_t := -integral_0^t chevron.l theta_s, dif W_s chevron.r$. Then $chevron.l W^i, L chevron.r_t = -integral_0^t theta_s^i dif s$, so by (1), $tilde(W)_t = W_t - chevron.l W, L chevron.r_t = W_t + integral_0^t theta_s dif s$ is a $d$-dimensional continuous $QQ$-local martingale with $tilde(W)_0 = 0$ and $chevron.l tilde(W)^i, tilde(W)^j chevron.r_t = chevron.l W^i, W^j chevron.r_t = delta_(i j) t$. By L#("\u{00E9}")vy's characterization (@p11-scm-thm-levy) under $QQ$, $tilde(W)$ is a standard $d$-dimensional $QQ$-Brownian motion on $[0, T]$.
]

Specializing @p11-scm-thm-girsanov to deterministic shifts identifies the exact directions of quasi-invariance of Wiener measure.

#corollary("Cameron--Martin theorem on Wiener space")[
  Let $mu_W$ be Wiener measure on $C_0([0, T]; RR^d)$, and let the *Cameron--Martin space* $H_0^1([0, T]; RR^d)$ consist of all absolutely continuous paths $h(t) = integral_0^t dot(h)(s) dif s$ with $||h||_(H^1)^2 := integral_0^T ||dot(h)(s)||_2^2 dif s < infinity$. For every $h in H_0^1([0, T]; RR^d)$, the translated measure $(T_h)_* mu_W$ (the law of $W + h$) is equivalent to $mu_W$ with Radon--Nikodym density
  $ (dif (T_h)_* mu_W) / (dif mu_W) (w) = exp(integral_0^T chevron.l dot(h)(s), dif w_s chevron.r - (1 / 2) integral_0^T ||dot(h)(s)||_2^2 dif s). $
  Conversely, if $h in C_0([0, T]; RR^d) without H_0^1([0, T]; RR^d)$, then $(T_h)_* mu_W perp mu_W$ (Feldman--H#("\u{00E1}")jek dichotomy).
] <p11-scm-cor-cm>

#proof[
  Take deterministic $theta_s := -dot(h)(s)$ in @p11-scm-thm-girsanov(2). Novikov's condition (@p11-scm-prop-novikov) holds trivially because $integral_0^T ||dot(h)(s)||_2^2 dif s < infinity$ is deterministic. Under $dif QQ / dif PP = cal(E)(integral chevron.l dot(h), dif W chevron.r)_T$, the process $tilde(W) = W - h$ has law $mu_W$. Hence for every bounded measurable $Phi : C_0([0, T]; RR^d) -> RR$,
  $ EE_PP [Phi(W + h)] = EE_QQ [Phi(tilde(W) + h)] = EE_QQ [Phi(W)] = EE_PP [Phi(W) cal(E)(integral_0^(dot.c) chevron.l dot(h)(s), dif W_s chevron.r)_T], $
  which establishes the Radon--Nikodym formula. Conversely, for any $h in C_0([0, T]; RR^d)$, define the linear functional $ell_h(g) := sum_(k=0)^(m-1) chevron.l c_k, h(t_(k+1)) - h(t_k) chevron.r$ on deterministic step functions $g = sum_(k=0)^(m-1) c_k 1_((t_k, t_(k+1)])$. If $ell_h$ were bounded on the $L^2$-unit ball, the Riesz representation theorem (tested on interval indicators $1_((0, t]) e_j$) would give $h(t) = integral_0^t k(s) dif s$ for some $k in L^2$, i.e., $h in H_0^1$. Hence when $h in.not H_0^1$, there exist unit $L^2$-norm step functions $g_n$ with $ell_h(g_n) >= n^2$. For each $n$, the linear functional $I(g_n)(w) := sum_k chevron.l c_k^((n)), w(t_(k+1)^((n))) - w(t_k^((n))) chevron.r$ is $N(0, 1)$ under $mu_W$ and satisfies $I(g_n)(w + h) = I(g_n)(w) + ell_h(g_n)$. Putting $a_n := ell_h(g_n) / 2 >= n^2 / 2$, Gaussian tail bounds give $mu_W(I(g_n) > a_n) = ((T_h)_* mu_W)(I(g_n) <= a_n) <= exp(-a_n^2 / 2) <= exp(-n^4 / 8)$, which is summable in $n$. By Borel--Cantelli, the event $A := {I(g_n) <= a_n "for all sufficiently large" n}$ satisfies $mu_W(A) = 1$ and $((T_h)_* mu_W)(A) = 0$, proving $(T_h)_* mu_W perp mu_W$.
]

We now link It#("\u{00F4}") diffusions $dif X_t = b(t, X_t) dif t + sigma(t, X_t) dif W_t$ with second-order parabolic PDEs (#part-ref(<de-pde-models>, [Part VIII, Chapter 4])). Associate to $(b, sigma)$ the diffusion matrix $a(t, x) := sigma(t, x) sigma(t, x)^top$ and the *infinitesimal generator*
$ (cal(L)_t f)(x) := sum_(i=1)^d b^i(t, x) partial_i f(x) + (1 / 2) sum_(i, j = 1)^d a^(i j)(t, x) partial_i partial_j f(x). $

#theorem("Feynman--Kac formula")[
  Suppose $b : [0, T] times RR^d -> RR^d$ and $sigma : [0, T] times RR^d -> RR^(d times m)$ are continuous and globally Lipschitz in $x$ with linear growth (so $dif X_s = b(s, X_s) dif s + sigma(s, X_s) dif W_s$ has a unique strong solution $X^(t, x)$ from $X_t = x$ with finite moments of all orders). Let $V : [0, T] times RR^d -> RR$ be continuous and bounded below ($V >= -K$), and let $u in C^(1, 2)([0, T) times RR^d) inter C([0, T] times RR^d)$ solve the backward parabolic PDE
  $ partial_t u + cal(L)_t u - V u = 0 quad "on" [0, T) times RR^d, quad u(T, x) = g(x), $
  with polynomial growth $|u(t, x)| + ||sigma(t, x)^top nabla_x u(t, x)||_2 <= C (1 + ||x||_2^q)$ for some $C, q >= 0$. Then for every $(t, x) in [0, T] times RR^d$,
  $ u(t, x) = EE[exp(-integral_t^T V(r, X_r^(t, x)) dif r) g(X_T^(t, x))]. $
] <p11-scm-thm-feynman-kac>

#proof[
  Fix $(t, x) in [0, T) times RR^d$ and write $X := X^(t, x)$ and $E_s := exp(-integral_t^s V(r, X_r) dif r)$ for $s in [t, T]$. Because $E_s$ is continuously differentiable with $dif E_s = -V(s, X_s) E_s dif s$, applying the time-dependent $C^(1, 2)$ It#("\u{00F4}") formula (@p11-scm-thm-ito-semi) on $[t, T - epsilon]$ ($epsilon > 0$) to $Y_s := E_s u(s, X_s)$ yields
  $ dif Y_s = E_s (partial_s u + cal(L)_s u - V u)(s, X_s) dif s + E_s chevron.l sigma(s, X_s)^top nabla_x u(s, X_s), dif W_s chevron.r. $
  The PDE annihilates the $dif s$ drift identically. Because $0 < E_s <= e^(K (T - t))$ and $EE[sup_(t <= s <= T) ||X_s||_2^(2 q)] < infinity$ (by BDG @p11-scm-thm-bdg and Gr#("\u{00F6}")nwall's inequality, #part-ref(<de-ode-dependence>, [Part VIII, Chapter 1])), the polynomial growth hypothesis gives $EE[integral_t^T E_s^2 ||sigma(s, X_s)^top nabla_x u(s, X_s)||_2^2 dif s] < infinity$. Hence the stochastic integral is a true martingale on $[t, T - epsilon]$, so $u(t, x) = Y_t = EE[Y_(T - epsilon)]$. As $epsilon arrow.b 0$, $Y_(T - epsilon) -> E_T g(X_T)$ pointwise and $|Y_(T - epsilon)| <= C e^(K (T - t)) (1 + sup_(t <= s <= T) ||X_s||_2^q) in L^1(PP)$, so dominated convergence yields $u(t, x) = EE[E_T g(X_T)]$.
]

#remark("Kolmogorov backward and forward (Fokker--Planck) equations")[
  Setting $V equiv 0$ in @p11-scm-thm-feynman-kac shows that the transition evolution family $(P_(t, T) g)(x) := EE[g(X_T^(t, x))]$ (a time-homogeneous semigroup when $b, sigma$ do not depend on $t$) *represents any classical $C^(1, 2)$ solution* (with the stated growth bounds) to the *Kolmogorov backward equation* $partial_t u + cal(L)_t u = 0$, $u(T, x) = g(x)$ (though $P_(t, T) g$ itself need not be classical for rough $g$ or degenerate $sigma$, e.g., $b = sigma = 0$, $g(x) = |x|$). Dually, taking expectations in It#("\u{00F4}")'s formula for any $f in C_c^infinity(RR^d)$ gives $(dif / dif t) EE[f(X_t)] = EE[(cal(L)_t f)(X_t)]$; integrating by parts when $X_t$ admits a density $p(t, y)$ produces the *Kolmogorov forward (Fokker--Planck) equation* in the distributional sense:
  $ partial_t p = cal(L)_t^* p := -sum_(i=1)^d partial_i (b^i p) + (1 / 2) sum_(i, j = 1)^d partial_i partial_j (a^(i j) p). $
] <p11-scm-rem-kolmogorov>

Stroock and Varadhan turned the martingale identity in the preceding remark into an intrinsic, coordinate-free characterization of diffusions that depends only on $(b, a)$ rather than a chosen square root $sigma$ of $a$.

#definition("Stroock--Varadhan martingale problem")[
  Let $Omega_c := C([0, infinity); RR^d)$ carry its canonical process $X_t(omega) := omega(t)$ and canonical filtration $cal(B)_t := sigma(X_s : 0 <= s <= t)$. Given measurable $(b, a)$ that are locally bounded on compact space--time sets with $a(t, x)$ symmetric positive semidefinite, and an initial law $mu$ on $RR^d$, a probability measure $PP$ on $(Omega_c, cal(B)_infinity)$ *solves the martingale problem for $(cal(L), mu)$* if $PP compose X_0^(-1) = mu$ and for every $f in C_c^2(RR^d)$,
  $ M_t^f := f(X_t) - f(X_0) - integral_0^t (cal(L)_s f)(X_s) dif s $
  is a $(PP, cal(B)_t)$-martingale (for merely measurable coefficients without local boundedness, one instead requires $M^f$ to be a continuous local martingale under pathwise local integrability of $b$ and $a$). The martingale problem is *well-posed* if it admits a unique solution for every initial time $s >= 0$ and initial law $mu$.
] <p11-scm-def-mart-prob>

#proposition("Equivalence with weak SDEs and Stroock--Varadhan well-posedness")[
  1. For locally bounded measurable $(b, sigma)$ with $a = sigma sigma^top$, a measure $PP$ on $Omega_c$ solves the martingale problem for $(cal(L), mu)$ if and only if $PP$ is the law of a weak solution (@p11-scm-def-sde-notions below) to $dif X_t = b(t, X_t) dif t + sigma(t, X_t) dif W_t$ with initial law $mu$.
  2. (*Stroock--Varadhan theorem.*) If $b$ is bounded measurable and $a$ is bounded, continuous, and uniformly elliptic ($chevron.l xi, a(t, x) xi chevron.r >= lambda ||xi||_2^2$ for some $lambda > 0$), then the martingale problem for $(cal(L), mu)$ is well-posed and the solutions $(PP_(s, x))_(s >= 0, x in RR^d)$ starting from $X_s = x$ form a strong Markov family (equivalently, a time-homogeneous strong Markov family for the space--time process with generator $partial_s + cal(L)_s$).
] <p11-scm-prop-sv>

#proof-sketch[
  (1) If $(X, W)$ is a weak solution, It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi) shows that $M^f$ is a local martingale, and local boundedness of $(b, sigma)$ on $[0, T] times op("supp")(f)$ bounds $||sigma^top nabla f||_2$, making $M^f$ a true $L^2$-martingale. Conversely, if $PP$ solves the martingale problem, localizing $f(x) = x^i$ and $f(x) = x^i x^j$ shows that $M_t := X_t - X_0 - integral_0^t b(s, X_s) dif s$ is a continuous local martingale with $chevron.l M^i, M^j chevron.r_t = integral_0^t a^(i j)(s, X_s) dif s$. When $a$ is uniformly elliptic, the $d times m$ matrix $sigma$ has full row rank and right pseudoinverse $sigma^+ := sigma^top a^(-1)$; on an enlarged space carrying an independent $m$-dimensional Brownian motion $B$, setting $W_t := integral_0^t sigma^+(s, X_s) dif M_s + integral_0^t (I_m - sigma^+ sigma)(s, X_s) dif B_s$ yields $chevron.l W^i, W^j chevron.r_t = delta_(i j) t$ (hence $W$ is a Brownian motion by L#("\u{00E9}")vy's characterization @p11-scm-thm-levy) and $integral_0^t sigma(s, X_s) dif W_s = M_t$. A measurable SVD pseudoinverse handles general degenerate $sigma$.
  (2) For existence, first construct a driftless solution ($b = 0$) by tightness of Euler approximations using continuity and boundedness of $a$, then insert the bounded measurable drift $b$ via Girsanov's theorem (@p11-scm-thm-girsanov, with Novikov holding since $a^(-1 / 2) b$ is bounded). Uniqueness reduces via localization and Girsanov drift removal to $b = 0$ with $a$ close to constant, where $L^p$ parabolic Calder#("\u{00F3}")n--Zygmund estimates control the resolvent $(lambda - partial_s - cal(L)_s)^(-1)$ uniquely on $C_c^infinity$ (Stroock--Varadhan, Ch. 7, Theorem 7.2.1).
]

== Strong vs. Weak SDE Solutions and Yamada--Watanabe Theory <p11-scm-sec-yamada-watanabe>

When coefficients fail to be Lipschitz, the Picard iteration of #part-ref(<ps-u2-thm-sde-existence>, [Part XI, Chapter 2]) breaks down, and four distinct existence/uniqueness properties separate cleanly.

#definition("Strong vs. weak solutions and uniqueness notions")[
  Consider the SDE $dif X_t = b(t, X_t) dif t + sigma(t, X_t) dif W_t$ on $RR^d$ with $m$-dimensional Brownian driver.
  1. A *weak solution* is a tuple $(Omega, cal(F), (FF_t)_(t >= 0), PP, X, W)$ where $(Omega, cal(F), (FF_t), PP)$ satisfies the usual conditions, $W$ is an $FF_t$-Brownian motion, and $X$ is a continuous $FF_t$-adapted process satisfying $X_t = X_0 + integral_0^t b(s, X_s) dif s + integral_0^t sigma(s, X_s) dif W_s$ a.s. (with the integrals well-defined).
  2. A *strong solution* (#part-ref(<ps-u2-def-strong-solution>, [Part XI, Chapter 2])) is a solution defined on a *prescribed* filtered probability space carrying a given $(X_0, W)$ such that $X$ is adapted to the augmented filtration $(FF_t^(X_0, W))_(t >= 0)$ generated by $(X_0, W)$---equivalently, $X = Phi(X_0, W)$ a.s. for a measurable non-anticipating functional $Phi$.
  3. *Pathwise uniqueness* holds if whenever $(X, W)$ and $(tilde(X), W)$ are two weak solutions on the *same* filtered probability space with the *same* Brownian motion $W$ and $X_0 = tilde(X)_0$ a.s., then $PP(X_t = tilde(X)_t "for all" t >= 0) = 1$.
  4. *Uniqueness in law* holds if any two weak solutions with the same initial distribution induce the same law on $C([0, infinity); RR^d)$.
] <p11-scm-def-sde-notions>

Tanaka's SDE is the canonical counterexample demonstrating that weak existence and uniqueness in law do *not* imply pathwise uniqueness or strong existence.

#theorem("Tanaka's SDE")[
  Define $op("sgn")(x) := +1$ for $x > 0$ and $op("sgn")(x) := -1$ for $x <= 0$, and consider the one-dimensional SDE
  $ dif X_t = op("sgn")(X_t) dif B_t, quad X_0 = 0. $
  1. (*Weak existence and uniqueness in law.*) For every weak solution $(X, B)$, $X$ is a standard Brownian motion; conversely, for any standard Brownian motion $X$, setting $B_t := integral_0^t op("sgn")(X_s) dif X_s$ yields a weak solution $(X, B)$.
  2. (*Failure of pathwise uniqueness.*) If $(X, B)$ is a weak solution, then $(-X, B)$ is a distinct weak solution driven by the same Brownian motion $B$.
  3. (*No strong solution.*) For every weak solution $(X, B)$, $FF_t^B subset.eq FF_t^(|X|) subset.neq FF_t^X$ for all $t > 0$; in particular, no strong solution exists.
] <p11-scm-thm-tanaka>

#proof[
  (1) If $(X, B)$ is any weak solution, then $X_t = integral_0^t op("sgn")(X_s) dif B_s in cal(M)^c_("loc", 0)$ has quadratic variation $chevron.l X chevron.r_t = integral_0^t op("sgn")(X_s)^2 dif s = t$ (as $op("sgn")(x)^2 equiv 1$ everywhere). By L#("\u{00E9}")vy's characterization (@p11-scm-thm-levy), $X$ is a standard Brownian motion, establishing uniqueness in law. Conversely, given any standard Brownian motion $X$, define $B_t := integral_0^t op("sgn")(X_s) dif X_s$. Then $B in cal(M)^c_("loc", 0)$ with $chevron.l B chevron.r_t = integral_0^t op("sgn")(X_s)^2 dif s = t$, so $B$ is a standard Brownian motion by @p11-scm-thm-levy, and $integral_0^t op("sgn")(X_s) dif B_s = integral_0^t op("sgn")(X_s)^2 dif X_s = X_t$, proving weak existence.

  (2) Since $X$ is a Brownian motion, Tonelli's theorem gives $EE[integral_0^t 1_({X_s = 0}) dif s] = integral_0^t PP(X_s = 0) dif s = 0$, so $X_s != 0$ for $dif s times.o PP$-a.e. $(s, omega)$. Because $op("sgn")(-x) = -op("sgn")(x)$ for all $x != 0$, we obtain $integral_0^t op("sgn")(-X_s) dif B_s = -integral_0^t op("sgn")(X_s) dif B_s = -X_t$ a.s. Thus $(-X, B)$ solves the same SDE with $(-X)_0 = 0 = X_0$, while $PP(X equiv -X) = PP(X equiv 0) = 0$.

  (3) For $epsilon > 0$, set $f_epsilon(x) := sqrt(x^2 + epsilon^2) - epsilon in C^2(RR)$, so $f_epsilon'(x) = x / sqrt(x^2 + epsilon^2)$ and $f_epsilon''(x) = epsilon^2 (x^2 + epsilon^2)^(-3 / 2) >= 0$. By It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi) applied to the Brownian motion $X$,
  $ f_epsilon(X_t) = integral_0^t f_epsilon'(X_s) dif X_s + L_t^epsilon, quad L_t^epsilon := (1 / 2) integral_0^t epsilon^2 (|X_s|^2 + epsilon^2)^(-3 / 2) dif s. $
  As $epsilon arrow.b 0$, $f_epsilon(X_t) -> |X_t|$ uniformly (since $0 <= |x| - f_epsilon(x) <= epsilon$), while $|f_epsilon'(x) - op("sgn")(x)| <= 2$ and $f_epsilon'(x) -> op("sgn")(x)$ for all $x != 0$. Because $integral_0^t 1_({X_s = 0}) dif s = 0$ a.s., dominated convergence and the It#("\u{00F4}") isometry give $integral_0^t f_epsilon'(X_s) dif X_s -> integral_0^t op("sgn")(X_s) dif X_s = B_t$ in $L^2(PP)$. Consequently, $L_t^epsilon -> L_t^0(X) := |X_t| - B_t$ in $L^2(PP)$. Passing to a subsequence $epsilon_k arrow.b 0$ converging a.s. at all rationals $q >= 0$ shows that the continuous limit $L_t^0(X)$ is a.s. nondecreasing with $L_0^0(X) = 0$ and constant on every open interval where $|X_s| > 0$ (since $f_epsilon''(x) <= epsilon^2 delta^(-3) -> 0$ uniformly on ${|x| >= delta}$). Thus $L_t^0(X)$ satisfies the Skorokhod reflection conditions for $|X_t| = B_t + L_t^0(X) >= 0$ (identifying $L_t^0(X) = sup_(0 <= s <= t) (-B_s)^+$ as the Brownian local time at $0$ and showing $FF_t^(|X|) subset.eq FF_t^B$). Crucially, $L_t^epsilon$ depends on $X$ solely through $|X|$, so each $L_t^epsilon$---and therefore its $L^2$-limit $L_t^0(X)$---is measurable with respect to the augmented filtration $FF_t^(|X|)$. Hence $B_t = |X_t| - L_t^0(X)$ is $FF_t^(|X|)$-measurable for every $t >= 0$, giving $FF_t^B = FF_t^(|X|)$. Finally, by symmetry of Brownian motion, $(X_t, (|X_s|)_(0 <= s <= t))$ and $(-X_t, (|X_s|)_(0 <= s <= t))$ have identical joint laws, so $EE[X_t | FF_t^(|X|)] = -EE[X_t | FF_t^(|X|)] = 0$ a.s. If $X_t$ were $FF_t^B$-measurable (hence $FF_t^(|X|)$-measurable) for some $t > 0$, this would force $X_t = 0$ a.s., contradicting $X_t tilde.op N(0, t)$.
]

The Yamada--Watanabe theorem reveals that pathwise uniqueness is the exact bridge converting weak existence into strong existence and uniqueness in law.

#theorem("Yamada--Watanabe theorem")[
  For the SDE $dif X_t = b(t, X_t) dif t + sigma(t, X_t) dif W_t$ with measurable coefficients and a fixed initial law $nu$ on $RR^d$:
  1. Pathwise uniqueness (for initial law $nu$) implies uniqueness in law among weak solutions with initial law $nu$.
  2. Weak existence for initial law $nu$ and pathwise uniqueness together imply strong existence and uniqueness in law for initial law $nu$: there exists a measurable non-anticipating functional $Phi_nu : RR^d times C_0([0, infinity); RR^m) -> C([0, infinity); RR^d)$ such that for every Brownian motion $W$ and independent initial datum $X_0 tilde.op nu$, $X := Phi_nu(X_0, W)$ is the unique strong solution. If weak existence holds for *every* initial law (equivalently, every deterministic $x_0 in RR^d$) together with pathwise uniqueness, then a single universal Borel functional $Phi$ serves all initial laws simultaneously.
] <p11-scm-thm-yw>

#proof-sketch[
  Fix an initial law $nu$ on $RR^d$, and suppose $(X^1, W^1)$ and $(X^2, W^2)$ are two weak solutions with $X_0^i tilde.op nu$ and joint laws $mu_1, mu_2$ of $(X^i, X_0^i, W^i)$ on the Polish space $E times RR^d times W_0 := C([0, infinity); RR^d) times RR^d times C_0([0, infinity); RR^m)$. Since $X_0^i$ and $W^i$ are independent (as $W^i$ is an $FF_t$-Brownian motion), the marginal of $(X_0^i, W^i)$ is $nu times.o mu_W$. By regular conditional disintegration (#part-ref(<p11-cpr-thm-disintegration>, [Part XI, Extended Note 2])), write $mu_i(dif x, dif x_0, dif w) = K_i(x_0, w, dif x) nu(dif x_0) mu_W(dif w)$. Define the fibered product coupling on $E times E times RR^d times W_0$ by
  $ Pi(dif x_1, dif x_2, dif x_0, dif w) := K_1(x_0, w, dif x_1) K_2(x_0, w, dif x_2) nu(dif x_0) mu_W(dif w). $
  Under $Pi$, both solutions share the same initial datum $X_0^1 = X_0^2 = X_0$ and driver $W$, with $(X^i, X_0, W) tilde.op mu_i$. Crucially, under $mu_i$ the future increments $(W_(t + h) - W_t)_(h >= 0)$ are independent of $(X^i_(<= t), X_0, W_(<= t))$, so the conditional law of $X^i_(<= t)$ given $(X_0, W)$ depends only on $(X_0, W_(<= t))$; conditional independence of $X^1, X^2$ given $(X_0, W)$ therefore preserves independence of $(W_(t + h) - W_t)_(h >= 0)$ from $(X^1_(<= t), X^2_(<= t), X_0, W_(<= t))$, showing that $W$ remains a Brownian motion in the joint filtration $FF_t^(X^1, X^2, W)$. Hence $(X^1, W)$ and $(X^2, W)$ solve the SDE on the same space with the same $(X_0, W)$. Pathwise uniqueness forces $Pi(X^1 = X^2) = 1$, which implies: (a) $mu_1 = mu_2$ (uniqueness in law); (b) taking $mu_2 = mu_1$ gives $(K_1(x_0, w, dot.c) times.o K_1(x_0, w, dot.c))({x_1 = x_2}) = 1$ for $(nu times.o mu_W)$-a.e. $(x_0, w)$, forcing $K_1(x_0, w, dot.c) = delta_(Phi_nu(x_0, w))$ to be a Dirac mass and constructing the adapted measurable solution map $Phi_nu$ (when weak existence holds for every $x_0 in RR^d$, patching the Borel kernels $x_0 |-> K_(delta_(x_0))$ yields a universal map $Phi$; Yamada--Watanabe 1971; Revuz--Yor, Ch. IX, Theorem 1.7).
]

In one dimension, pathwise uniqueness holds far below Lipschitz regularity---down to the sharp H#("\u{00F6}")lder-$1 / 2$ threshold covering squared Bessel and Cox--Ingersoll--Ross diffusions (see @p11-scm-exer-bessel-yw for sharpness).

#theorem("1D Yamada--Watanabe H\u{00F6}lder-1/2 uniqueness")[
  Consider the one-dimensional SDE $dif X_t = b(t, X_t) dif t + sigma(t, X_t) dif W_t$ where:
  1. $b$ is globally Lipschitz in $x$ uniformly in $t$: $|b(t, x) - b(t, y)| <= K |x - y|$;
  2. $|sigma(t, x) - sigma(t, y)| <= rho(|x - y|)$ for a continuous strictly increasing function $rho : [0, infinity) -> [0, infinity)$ with $rho(0) = 0$ and $integral_(0+) rho(u)^(-2) dif u = infinity$ (in particular, H#("\u{00F6}")lder-$1 / 2$ regularity $rho(u) = C u^(1 / 2)$).
  Then pathwise uniqueness holds.
] <p11-scm-thm-yw-1d>

#proof[
  Since $integral_(0+) rho(u)^(-2) dif u = infinity$, select a strictly decreasing sequence $1 = a_0 > a_1 > a_2 > dots.c arrow.b 0$ with $integral_(a_n)^(a_(n-1)) rho(u)^(-2) dif u = n$. For each $n >= 1$, choose a continuous function $psi_n : [0, infinity) -> [0, infinity)$ supported in $(a_n, a_(n-1))$ such that $0 <= psi_n(u) <= 2 / (n rho(u)^2)$ and $integral_(a_n)^(a_(n-1)) psi_n(u) dif u = 1$. Define the even $C^2(RR)$ function
  $ phi_n(x) := integral_0^(|x|) integral_0^y psi_n(u) dif u dif y. $
  Then $phi_n(0) = phi_n'(0) = 0$, $|phi_n'(x)| <= 1$, $phi_n(x) arrow.t |x|$ with $0 <= |x| - phi_n(x) <= a_(n-1)$, and $phi_n''(x) = psi_n(|x|)$ vanishes on $|x| <= a_n$ while satisfying $phi_n''(x) <= 2 / (n rho(|x|)^2)$ for all $x != 0$.

  Let $(X, W)$ and $(tilde(X), W)$ be two solutions on the same space with $X_0 = tilde(X)_0$ a.s., set $Delta_t := X_t - tilde(X)_t$, and localize by $tau_R := inf{t >= 0 : |X_t| + |tilde(X)_t| >= R} arrow.t infinity$. Applying It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi) to $phi_n(Delta_(t and tau_R))$, the stochastic integral has integrand bounded by $rho(2 R)$ and hence vanishes in expectation, leaving
  $ EE[phi_n(Delta_(t and tau_R))] = EE[integral_0^(t and tau_R) phi_n'(Delta_s) (b(s, X_s) - b(s, tilde(X)_s)) dif s] + (1 / 2) EE[integral_0^(t and tau_R) phi_n''(Delta_s) (sigma(s, X_s) - sigma(s, tilde(X)_s))^2 dif s]. $
  Using $|phi_n'| <= 1$, the Lipschitz bound on $b$, and $|Delta_s| 1_({s <= tau_R}) <= |Delta_(s and tau_R)|$, the first expectation is bounded by $K integral_0^t EE[|Delta_(s and tau_R)|] dif s$. In the second expectation, $phi_n''(Delta_s) = 0$ on ${|Delta_s| <= a_n}$, while on ${|Delta_s| > a_n}$ we have $phi_n''(Delta_s) (sigma(s, X_s) - sigma(s, tilde(X)_s))^2 <= (2 / (n rho(|Delta_s|)^2)) rho(|Delta_s|)^2 = 2 / n$, so the second term is at most $t / n$. Therefore
  $ EE[phi_n(Delta_(t and tau_R))] <= K integral_0^t EE[|Delta_(s and tau_R)|] dif s + t / n. $
  Letting $n -> infinity$ via monotone convergence gives $EE[|Delta_(t and tau_R)|] <= K integral_0^t EE[|Delta_(s and tau_R)|] dif s$ (where $EE[|Delta_(s and tau_R)|] <= 2 R$). Gr#("\u{00F6}")nwall's inequality (#part-ref(<de-ode-dependence>, [Part VIII, Chapter 1])) forces $EE[|Delta_(t and tau_R)|] = 0$ for all $t >= 0$ and $R > 0$. Letting $R -> infinity$ shows $Delta_t = 0$ a.s. for every rational $t >= 0$, hence $X = tilde(X)$ indistinguishably by path continuity.
]

== Malliavin Calculus on Wiener Space and H#("\u{00F6}")rmander's Theorem <p11-scm-sec-malliavin>

Malliavin calculus builds an infinite-dimensional differential calculus along the Cameron--Martin directions of @p11-scm-cor-cm, allowing one to integrate by parts directly on Wiener space and deduce smoothness of laws of nonlinear Wiener functionals (such as SDE solutions).

#definition("Isonormal Gaussian process and Wiener--It\u{00F4} chaos")[
  Let $H$ be a real separable Hilbert space with inner product $chevron.l dot.c, dot.c chevron.r_H$.
  1. An *isonormal Gaussian process* over $H$ is a centered Gaussian family ${W(h) : h in H}$ on a complete probability space $(Omega, cal(F), PP)$ (where $cal(F)$ is the $PP$-completion of $sigma(W(h) : h in H)$) satisfying $EE[W(h) W(g)] = chevron.l h, g chevron.r_H$. The canonical white-noise realization takes $H = L^2([0, T]; RR^d)$ and $W(h) := integral_0^T chevron.l h(s), dif W_s chevron.r$.
  2. Let $H_n(x) := (-1)^n e^(x^2 / 2) (dif^n / dif x^n) (e^(-x^2 / 2))$ be the $n$-th probabilist's Hermite polynomial ($H_0 = 1$, $H_1(x) = x$, $H_2(x) = x^2 - 1$, $H_n' = n H_(n-1)$). Set $cal(H)_0 := RR dot.c 1$ (so $cal(H)_0$ is well-defined even when $H = {0}$), and for each $n >= 1$ define the *$n$-th Wiener chaos* as the closed subspace
     $ cal(H)_n := overline(op("span")){H_n(W(h)) : h in H, ||h||_H = 1} subset.eq L^2(Omega, cal(F), PP). $
] <p11-scm-def-isonormal>

#proposition("Wiener--It\u{00F4} chaos decomposition and Fock isomorphism")[
  1. The Wiener chaoses form an orthogonal direct-sum decomposition
     $ L^2(Omega, cal(F), PP) = plus.o.big_(n = 0)^infinity cal(H)_n. $
  2. For $H = L^2([0, T]; RR)$, the multiple Wiener--It#("\u{00F4}") integral $I_n(f) := n! integral_(0 < t_1 < dots.c < t_n < T) f(t_1, dots.c, t_n) dif W_(t_1) dots.c dif W_(t_n)$ satisfies $EE[I_n(f) I_m(g)] = 0$ for $n != m$ and $EE[I_n(f) I_n(g)] = n! chevron.l f, g chevron.r_(L^2([0, T]^n))$ for $f, g in L^2_"sym"([0, T]^n)$. The rescaled maps $f |-> (n!)^(-1 / 2) I_n(f)$ therefore define a unitary isomorphism from the unweighted bosonic Fock space $plus.o.big_(n=0)^infinity L^2_"sym"([0, T]^n)$ (#part-ref(<co4-xg-def-fock>, [Part VI, Extended Note on Fock spaces])) onto $L^2(Omega, cal(F), PP)$.
] <p11-scm-prop-chaos>

#proof-sketch[
  Expanding the Gaussian generating identity $EE[exp(t W(h) - t^2 / 2) exp(s W(g) - s^2 / 2)] = exp(t s chevron.l h, g chevron.r_H)$ for unit vectors $h, g in H$ via $exp(t x - t^2 / 2) = sum_(n >= 0) (t^n / n!) H_n(x)$ yields $EE[H_n(W(h)) H_m(W(g))] = delta_(n m) n! chevron.l h, g chevron.r_H^n$, proving pairwise orthogonality of the chaoses. To prove completeness, if $Y in L^2(Omega)$ is orthogonal to $op("span"){exp(W(h) - ||h||_H^2 / 2) : h in H}$, then for any $h_1, dots.c, h_k in H$ the entire function $z in CC^k |-> EE[Y exp(sum_(j=1)^k z_j W(h_j))]$ vanishes on $RR^k$ and hence on $i RR^k$ by analytic continuation, so Fourier uniqueness as in @p11-scm-thm-mrt forces $Y = 0$ a.s.; thus the linear span of the Wick exponentials is dense in $L^2(Omega)$. For (2), It#("\u{00F4}") induction verifies $I_n(h^(times.o n)) = ||h||_H^n H_n(W(h / ||h||_H))$, and polarization extends the isometry to all symmetric kernels (Nualart, Theorem 1.1.1--1.1.2).
]

#definition("Malliavin derivative, Sobolev spaces, and Skorokhod integral")[
  1. Let $cal(S)$ be the algebra of *smooth cylindrical functionals* $F = f(W(h_1), dots.c, W(h_n))$, where $h_1, dots.c, h_n in H$ and $f in C_p^infinity(RR^n)$ is smooth with all partial derivatives of polynomial growth. The *Malliavin derivative* $D F in L^2(Omega; H)$ is defined by
     $ D F := sum_(i=1)^n partial_i f(W(h_1), dots.c, W(h_n)) h_i. $
  2. For $p >= 1$, the *Malliavin--Sobolev space* $DD^(1, p)$ is the closure of $cal(S)$ under the norm $||F||_(1, p) := (EE[|F|^p] + EE[||D F||_H^p])^(1 / p)$ (justified by closability in @p11-scm-thm-ibp below). Iterating $D$ yields higher Sobolev spaces $DD^(k, p)$ and $DD^infinity := inter.big_(k, p >= 1) DD^(k, p)$. When $H = L^2([0, T]; RR^d)$, for $F in DD^(1, p)$ the derivative $D F in L^p(Omega; L^2([0, T]; RR^d))$ is represented by a measurable process $(D_t F)_(t in [0, T])$ satisfying $EE[(integral_0^T ||D_t F||_2^2 dif t)^(p / 2)] < infinity$ (which coincides with $L^2([0, T] times Omega; RR^d)$ when $p = 2$).
  3. The *Skorokhod integral (divergence operator)* $delta := D^*$ is the $L^2$-adjoint of $D : DD^(1, 2) -> L^2(Omega; H)$: its domain $op("Dom")(delta)$ consists of all $u in L^2(Omega; H)$ for which there exists $C_u < infinity$ with $|EE[chevron.l D F, u chevron.r_H]| <= C_u ||F||_(L^2)$ for all $F in DD^(1, 2)$, and $delta(u) in L^2(Omega)$ is uniquely characterized by
     $ EE[F delta(u)] = EE[chevron.l D F, u chevron.r_H] quad forall F in DD^(1, 2). $
] <p11-scm-def-malliavin>

On Wiener space with $H = L^2([0, T]; RR^d)$, associating to $h in H$ its Cameron--Martin path $k_h(t) := integral_0^t h(s) dif s in H_0^1([0, T]; RR^d)$, the directional derivative $chevron.l D F, h chevron.r_H$ equals the G#("\u{00E2}")teaux derivative $(dif / dif epsilon)_(epsilon = 0) F(omega + epsilon k_h)$, so $D F$ is independent of the cylindrical representation of $F$. The next theorem establishes the integration-by-parts formula on Wiener space, proves closability of $D$ for all $p >= 1$, and shows that $delta$ strictly extends the It#("\u{00F4}") integral to anticipating integrands.

#theorem("Malliavin integration by parts, closability, and extension of the It\u{00F4} integral")[
  1. (*Basic Gaussian integration by parts.*) For every $F in cal(S)$ and $h in H$, $EE[chevron.l D F, h chevron.r_H] = EE[F W(h)]$.
  2. (*Divergence formula and closability.*) For every $F in cal(S)$ and every elementary process $u = sum_(j=1)^m G_j h_j$ ($G_j in cal(S)$, $h_j in H$),
     $ EE[chevron.l D F, u chevron.r_H] = EE[F delta(u)], quad delta(u) = sum_(j=1)^m (G_j W(h_j) - chevron.l D G_j, h_j chevron.r_H). $
     Consequently, $D : cal(S) subset.eq L^p(Omega) -> L^p(Omega; H)$ is closable for every $p >= 1$, and $EE[F delta(u)] = EE[chevron.l D F, u chevron.r_H]$ holds for all $F in DD^(1, 2)$ and $u in op("Dom")(delta)$.
  3. (*Extension of the It#("\u{00F4}") integral.*) When $H = L^2([0, T]; RR^d)$, every $u in L^2_"prog"([0, T] times Omega; RR^d)$ belongs to $op("Dom")(delta)$ and satisfies $delta(u) = integral_0^T chevron.l u_s, dif W_s chevron.r$.
] <p11-scm-thm-ibp>

#proof[
  (1) By linearity assume $||h||_H = 1$. Given $F = f(W(h_1), dots.c, W(h_n)) in cal(S)$, apply Gram--Schmidt to ${h, h_1, dots.c, h_n}$ to obtain an orthonormal set ${e_1, dots.c, e_k} subset.eq H$ with $e_1 = h$ and rewrite $F = tilde(f)(W(e_1), dots.c, W(e_k))$ with $tilde(f) in C_p^infinity(RR^k)$. Then $(W(e_1), dots.c, W(e_k)) tilde.op N(0, I_k)$ with density $gamma_k(x) = (2 pi)^(-k / 2) e^(-||x||_2^2 / 2)$ satisfying $partial_1 gamma_k(x) = -x_1 gamma_k(x)$, and $chevron.l D F, h chevron.r_H = partial_1 tilde(f)(W(e_1), dots.c, W(e_k))$. Integrating by parts in $x_1$ (polynomial growth of $tilde(f)$ annihilates boundary terms at $plus.minus infinity$) gives
  $ EE[chevron.l D F, h chevron.r_H] = integral_(RR^k) (partial_1 tilde(f))(x) gamma_k(x) dif x = integral_(RR^k) tilde(f)(x) x_1 gamma_k(x) dif x = EE[F W(e_1)] = EE[F W(h)]. $

  (2) For $F, G_j in cal(S)$, the Leibniz rule $D(F G_j) = F D G_j + G_j D F$ combined with (1) applied to $F G_j in cal(S)$ gives
  $ EE[chevron.l D F, u chevron.r_H] = sum_(j=1)^m (EE[chevron.l D(F G_j), h_j chevron.r_H] - EE[F chevron.l D G_j, h_j chevron.r_H]) = EE[F sum_(j=1)^m (G_j W(h_j) - chevron.l D G_j, h_j chevron.r_H)]. $
  To prove closability of $D$ on $L^p(Omega)$ for any $p >= 1$, suppose $F_n in cal(S)$ satisfies $F_n -> 0$ in $L^p(Omega)$ and $D F_n -> eta$ in $L^p(Omega; H)$. Fix any nonzero $h in H$ (put $e_1 := h / ||h||_H$) and any compactly supported cylindrical $G = g(W(e_1), dots.c, W(e_k))$ with $g in C_c^infinity(RR^k)$ and ${e_1, dots.c, e_k}$ orthonormal. Then $delta(G h) = ||h||_H (W(e_1) g(W(e)) - partial_1 g(W(e)))$ is bounded in $L^infinity(Omega)$ because $g in C_c^infinity(RR^k)$. Hence
  $ EE[G chevron.l eta, h chevron.r_H] = lim_(n -> infinity) EE[chevron.l D F_n, G h chevron.r_H] = lim_(n -> infinity) EE[F_n delta(G h)] = 0, $
  because $F_n -> 0$ in $L^1(Omega)$ and $delta(G h) in L^infinity(Omega)$. Since such compactly supported $G$ separate elements of $L^1(Omega, cal(F), PP)$, we obtain $chevron.l eta, h chevron.r_H = 0$ a.s. for every $h$ in a countable dense subset of $H$, whence $eta = 0$ a.s. Thus $D$ is closable, and the duality identity extends from $cal(S)$ to $DD^(1, 2)$ by definition of $D^*$.

  (3) First consider an elementary adapted process $u_s = sum_(j=0)^(m-1) sum_(ell=1)^d G_(j, ell) 1_((t_j, t_(j+1)])(s) e_ell$, where ${e_1, dots.c, e_d}$ is the standard basis of $RR^d$ and each scalar $G_(j, ell) in cal(S)$ is $FF_(t_j)^W$-measurable (depending only on test functions supported in $[0, t_j]$). Setting $h_(j, ell) := 1_((t_j, t_(j+1)]) e_ell in H$, we have $D_s G_(j, ell) = 0$ on $(t_j, t_(j+1)]$, so $chevron.l D G_(j, ell), h_(j, ell) chevron.r_H = integral_(t_j)^(t_(j+1)) (D_s G_(j, ell))^ell dif s = 0$ identically. Formula (2) therefore collapses to
  $ delta(u) = sum_(j=0)^(m-1) sum_(ell=1)^d G_(j, ell) (W_(t_(j+1))^ell - W_(t_j)^ell) = integral_0^T chevron.l u_s, dif W_s chevron.r. $
  Any $u in L^2_"prog"([0, T] times Omega; RR^d)$ is the $L^2([0, T] times Omega; RR^d)$-limit of such elementary adapted processes $u^((n))$. By the It#("\u{00F4}") isometry, $delta(u^((n))) = integral_0^T chevron.l u_s^((n)), dif W_s chevron.r -> integral_0^T chevron.l u_s, dif W_s chevron.r$ in $L^2(Omega)$. Because $delta = D^*$ is a closed operator (as the adjoint of a densely defined operator), $u in op("Dom")(delta)$ and $delta(u) = integral_0^T chevron.l u_s, dif W_s chevron.r$.
]

Combining Brownian martingale representation (@p11-scm-thm-mrt) with Malliavin integration by parts (@p11-scm-thm-ibp) turns the abstract existence of the representing integrand into an explicit formula.

#theorem("Clark--Ocone formula")[
  Let $H = L^2([0, T]; RR^d)$ and let $F in DD^(1, 2)$ be measurable with respect to the augmented Brownian filtration $FF_T^W$. Then
  $ F = EE[F] + integral_0^T chevron.l EE[D_t F | FF_t^W], dif W_t chevron.r, $
  where $t |-> EE[D_t F | FF_t^W]$ denotes the progressively measurable projection of $D F$.
] <p11-scm-thm-clark-ocone>

#proof[
  By @p11-scm-thm-mrt, there exists a unique $eta in L^2_"prog"([0, T] times Omega; RR^d)$ such that $F = EE[F] + integral_0^T chevron.l eta_t, dif W_t chevron.r$. For any test process $u in L^2_"prog"([0, T] times Omega; RR^d)$, the It#("\u{00F4}") isometry gives
  $ EE[F integral_0^T chevron.l u_t, dif W_t chevron.r] = EE[integral_0^T chevron.l eta_t, u_t chevron.r dif t]. $
  On the other hand, @p11-scm-thm-ibp(3) identifies $integral_0^T chevron.l u_t, dif W_t chevron.r = delta(u)$, so @p11-scm-thm-ibp(2), Fubini's theorem, and the projection property of conditional expectation (#part-ref(<ps-u1-def-condexp>, [Part XI, Chapter 1])) yield
  $ EE[F integral_0^T chevron.l u_t, dif W_t chevron.r] = EE[F delta(u)] = EE[integral_0^T chevron.l D_t F, u_t chevron.r dif t] = EE[integral_0^T chevron.l EE[D_t F | FF_t^W], u_t chevron.r dif t], $
  since $u_t$ is $FF_t^W$-measurable. As this holds for all $u in L^2_"prog"([0, T] times Omega; RR^d)$ and both $eta_t$ and $EE[D_t F | FF_t^W]$ lie in $L^2_"prog"$, we conclude $eta_t = EE[D_t F | FF_t^W]$ $dif t times.o PP$-a.e.
]

Malliavin's original motivation for the calculus above was a probabilistic proof of H#("\u{00F6}")rmander's hypoellipticity theorem: even when an SDE diffusion matrix $a = sigma sigma^top$ is degenerate, Lie brackets between the drift and diffusion vector fields propagate randomness into all directions of $RR^d$ and make the law of $X_t$ infinitely smooth.

#definition("Malliavin covariance matrix and nondegeneracy")[
  For a random vector $F = (F^1, dots.c, F^d) in (DD^(1, 2))^d$, its *Malliavin covariance matrix* is the symmetric positive semidefinite $d times d$ random matrix
  $ gamma_F^(i j) := chevron.l D F^i, D F^j chevron.r_H quad (1 <= i, j <= d). $
  A vector $F in (DD^infinity)^d$ is *Malliavin nondegenerate* if $gamma_F$ is a.s. invertible and $(det gamma_F)^(-1) in inter.big_(p >= 1) L^p(Omega)$.
] <p11-scm-def-malliavin-cov>

#proposition("Malliavin's criterion for smooth densities")[
  If $F in (DD^infinity)^d$ is Malliavin nondegenerate, then the law $mu_F$ of $F$ on $RR^d$ possesses a $C^infinity(RR^d)$ Lebesgue density $p_F$ (in fact $p_F in cal(S)(RR^d)$).
] <p11-scm-prop-malliavin-smooth>

#proof-sketch[
  First, differentiating the smooth regularizations $(det gamma_F + epsilon)^(-1)$ via $F in (DD^infinity)^d$ and letting $epsilon arrow.b 0$ using $(det gamma_F)^(-1) in inter.big_(p >= 1) L^p(Omega)$ shows $(det gamma_F)^(-1) in DD^infinity$, whence $gamma_F^(-1) = (det gamma_F)^(-1) op("adj")(gamma_F) in (DD^infinity)^(d times d)$. For any $phi in C_b^infinity(RR^d)$, the Malliavin chain rule $D(phi(F)) = sum_(j=1)^d (partial_j phi)(F) D F^j$ gives $chevron.l D(phi(F)), D F^k chevron.r_H = sum_j (partial_j phi)(F) gamma_F^(j k)$, hence $(partial_i phi)(F) = sum_(k=1)^d (gamma_F^(-1))^(i k) chevron.l D(phi(F)), D F^k chevron.r_H$. Multiplying by any weight $G in DD^infinity$ and integrating by parts via @p11-scm-thm-ibp yields
  $ EE[(partial_i phi)(F) G] = EE[phi(F) Psi_i(F, G)], quad Psi_i(F, G) := sum_(k=1)^d delta(G (gamma_F^(-1))^(i k) D F^k) in DD^infinity, $
  where membership in $DD^infinity$ follows from Meyer's inequalities controlling $||delta(u)||_(k, p)$. Iterating over any multi-indices $alpha, beta$ with polynomial weight $G = F^beta in DD^infinity$ produces $Psi_alpha(F, F^beta) in inter.big_(p >= 1) L^p(Omega)$ such that $EE[(partial^alpha phi)(F) F^beta] = EE[phi(F) Psi_alpha(F, F^beta)]$. Taking $phi(x) = e^(i chevron.l xi, x chevron.r)$ bounds $|xi^alpha partial_xi^beta hat(mu)_F(xi)| <= EE[|Psi_alpha(F, F^beta)|] < infinity$ for all $alpha, beta$, so $hat(mu)_F in cal(S)(RR^d)$ and Fourier inversion yields a Schwartz density $p_F in cal(S)(RR^d)$ (Nualart, Theorem 2.1.4).
]

#theorem("H\u{00F6}rmander's theorem via Malliavin calculus")[
  Consider the Stratonovich SDE on $RR^d$
  $ dif X_t = V_0(X_t) dif t + sum_(k=1)^m V_k(X_t) compose dif W_t^k, quad X_0 = x_0, $
  (equivalent to the It#("\u{00F4}") SDE with drift $b = V_0 + (1 / 2) sum_(k=1)^m (V_k dot.c nabla) V_k$ and diffusion columns $V_1, dots.c, V_m$), where $V_0, V_1, dots.c, V_m in C_b^infinity(RR^d; RR^d)$ have bounded derivatives of all orders. Recursively define the Lie-bracket families (#part-ref(<dg-ch01-sec-tensors>, [Part IX, Chapter 1]))
  $ cal(V)_0 := {V_1, dots.c, V_m}, quad cal(V)_(n + 1) := cal(V)_n union {[V_k, U] : U in cal(V)_n, 0 <= k <= m}. $
  If *H#("\u{00F6}")rmander's bracket condition* holds at $x_0$, namely
  $ op("span"){U(x_0) : U in union.big_(n >= 0) cal(V)_n} = RR^d, $
  then for every $t > 0$, $X_t in (DD^infinity)^d$ is Malliavin nondegenerate, and consequently the transition law of $X_t$ admits a $C^infinity(RR^d)$ Lebesgue density $p_t(x_0, y)$.
] <p11-scm-thm-hormander>

#proof-sketch[
  Differentiating the SDE along Cameron--Martin perturbations shows $X_t in (DD^infinity)^d$ and $D_s^k X_t = J_t J_s^(-1) V_k(X_s) 1_({s <= t})$, where $J_t := partial X_t / partial x_0$ is the Jacobian flow solving $dif J_t = D V_0(X_t) J_t dif t + sum_(k=1)^m D V_k(X_t) J_t compose dif W_t^k$ with $J_0 = I_d$. Thus the Malliavin covariance matrix factors as $gamma_(X_t) = J_t C_t J_t^top$, where the *reduced Malliavin matrix* is
  $ C_t := sum_(k=1)^m integral_0^t (J_s^(-1) V_k(X_s)) (J_s^(-1) V_k(X_s))^top dif s. $
  Because $J_t$ and $J_t^(-1)$ have finite moments of all orders, nondegeneracy $(det gamma_(X_t))^(-1) in inter.big_(p >= 1) L^p$ reduces to the super-polynomial small-eigenvalue bound $PP(inf_(||v||_2 = 1) chevron.l v, C_t v chevron.r <= epsilon) = O(epsilon^q)$ for every $q > 0$. For any smooth vector field $U$, applying Stratonovich calculus to $J_s^(-1) U(X_s)$ yields the transport identity
  $ dif (J_s^(-1) U(X_s)) = J_s^(-1) [V_0, U](X_s) dif s + sum_(k=1)^m J_s^(-1) [V_k, U](X_s) compose dif W_s^k. $
  Passing to It#("\u{00F4}") form, the semimartingale $Z_s^U := chevron.l v, J_s^(-1) U(X_s) chevron.r$ has diffusion coefficients $Z_s^([V_k, U])$ ($1 <= k <= m$) and It#("\u{00F4}") drift $Z_s^([V_0, U]) + (1 / 2) sum_(k=1)^m Z_s^([V_k, [V_k, U]])$. *Norris's lemma*---a quantitative non-cancellation estimate for continuous It#("\u{00F4}") semimartingales---implies that if $integral_0^t (Z_s^U)^2 dif s <= epsilon$, then outside an event of probability $O(epsilon^q)$ (for all $q > 0$), both the diffusion terms $integral_0^t (Z_s^([V_k, U]))^2 dif s$ and the total It#("\u{00F4}") drift $integral_0^t (Z_s^([V_0, U]) + (1 / 2) sum_k Z_s^([V_k, [V_k, U]]))^2 dif s$ are bounded by a power $epsilon^r$; applying Norris's lemma a second time to each $Z^([V_k, U])$ controls $Z^([V_k, [V_k, U]])$ and thereby isolates $integral_0^t (Z_s^([V_0, U]))^2 dif s$. Inducting from $cal(V)_0$ through $cal(V)_N$, short-time H#("\u{00F6}")lder interpolation (using all-order moment bounds on the H#("\u{00F6}")lder seminorms of $s |-> Z_s^U$) turns small time-$L^2$ norms into small evaluations $|Z_0^U| = |chevron.l v, U(x_0) chevron.r|$ at $s = 0$, contradicting H#("\u{00F6}")rmander's spanning lower bound $inf_(||v||_2 = 1) sum_(U in cal(V)_N) chevron.l v, U(x_0) chevron.r^2 >= c > 0$. Finally, upgrading this fixed-direction $O(epsilon^q)$ estimate to $inf_(||v||_2 = 1) chevron.l v, C_t v chevron.r$ via a polynomial-size sphere net on ${||C_t|| <= epsilon^(-a)}$ (whose complement has probability $O(epsilon^q)$ by moment bounds on $C_t$) completes the proof via @p11-scm-prop-malliavin-smooth (Kusuoka--Stroock 1985; Norris 1986; Nualart, Theorem 2.3.2; Hairer 2011).
]

#key-idea[
  Continuous-time stochastic analysis unifies four dual perspectives on noisy dynamics: (1) *martingale-calculus estimates* (Kunita--Watanabe, BDG, L#("\u{00E9}")vy) control pathwise fluctuations by quadratic variation; (2) *measure changes and PDE generators* (Girsanov, Feynman--Kac, Stroock--Varadhan) translate between path-space laws and parabolic operators; (3) *Yamada--Watanabe theory* separates pathwise causality from distributional uniqueness; and (4) *Malliavin calculus* differentiates directly on Wiener space, turning non-adapted integration, explicit martingale representation (Clark--Ocone), and geometric hypoellipticity (H#("\u{00F6}")rmander) into Hilbert-space duality and integration by parts. These tools also form the analytical backbone of SLE and singular SPDEs (#part-ref(<p11-note-sle-singular-spde>, [Part XI, Extended Note 7])).
] <p11-scm-key-synthesis>

#reference-note[
  For continuous local martingales, BDG inequalities, Girsanov's theorem, and Yamada--Watanabe theory, see D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion* (3rd ed., Springer, 1999), I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., Springer, 1991), and J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus* (Springer, 2016). For the martingale problem, see D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes* (Springer, 1979). For Malliavin calculus and H#("\u{00F6}")rmander's theorem, see D. Nualart, *The Malliavin Calculus and Related Topics* (2nd ed., Springer, 2006), J. Norris, *Simplified Malliavin Calculus* (LNM 1204, Springer, 1986), and M. Hairer, *On Malliavin's Proof of H#("\u{00F6}")rmander's Theorem*, *Bull. Sci. Math.* 135 (2011).
] <p11-scm-ref-note>

== Exercises <p11-scm-sec-exercises>

#exercise("A strict positive local martingale and failure of Novikov")[
  Let $W$ be a standard three-dimensional Brownian motion starting at $x_0 in RR^3 without {0}$ (which a.s. never hits $0$), and set $Z_t := ||x_0||_2 / ||W_t||_2$.
  1. Apply It#("\u{00F4}")'s formula (@p11-scm-thm-ito-semi) to $f(x) = ||x||_2^(-1)$ on $RR^3 without {0}$ to show that $Z$ is a positive continuous local martingale with $Z_0 = 1$, and express $Z_t = cal(E)(L)_t$ by identifying the stochastic logarithm $L_t = -integral_0^t ||W_s||_2^(-2) chevron.l W_s, dif W_s chevron.r$.
  2. Use Brownian scaling to show that $EE[Z_t] -> 0$ as $t -> infinity$, proving that $Z$ is a *strict* local martingale (not a true martingale on $[0, infinity)$) and deduce via @p11-scm-prop-novikov that $EE[exp((1 / 2) integral_0^t ||W_s||_2^(-2) dif s)] = infinity$ for sufficiently large $t$ (in fact for every $t > 0$).
] <p11-scm-exer-strict-loc>

#exercise("Girsanov density for Ornstein--Uhlenbeck and quadratic Feynman--Kac")[
  1. Let $dif X_t = -lambda X_t dif t + dif W_t$ ($X_0 = 0$, $lambda > 0$) be the Ornstein--Uhlenbeck process on $[0, T]$. Using @p11-scm-thm-girsanov, compute the Radon--Nikodym derivative $dif mu_X / dif mu_W$ on $C_0([0, T]; RR)$ in closed form (rewriting $integral_0^T W_s dif W_s$ via It#("\u{00F4}")'s formula), and verify that the density has expectation $1$ by directly evaluating $EE[exp(-(lambda / 2) (W_T^2 - T) - (lambda^2 / 2) integral_0^T W_s^2 dif s)]$ or via a localization/Novikov argument on small subintervals.
  2. Apply the Feynman--Kac formula (@p11-scm-thm-feynman-kac) to the PDE $partial_t u + (1 / 2) partial_x^2 u - (mu^2 / 2) x^2 u = 0$, $u(T, x) = 1$, with ansatz $u(t, x) = exp(-a(t) x^2 - c(t))$ to compute $EE[exp(-(mu^2 / 2) integral_0^T W_s^2 dif s)] = (cosh(mu T))^(-1 / 2)$ (Cameron--Martin formula).
] <p11-scm-exer-girsanov-fk>

#exercise("Sharpness of the H\u{00F6}lder-1/2 threshold in Yamada--Watanabe")[
  Consider the one-dimensional SDE $dif X_t = |X_t|^alpha dif W_t$ with $X_0 = 0$ and $alpha in (0, 1)$.
  1. Apply @p11-scm-thm-yw-1d to prove that when $alpha >= 1 / 2$, pathwise uniqueness holds and $X equiv 0$ is the unique solution.
  2. When $0 < alpha < 1 / 2$, let $B$ be a standard Brownian motion starting at $0$ and define $A_t := integral_0^t |B_s|^(-2 alpha) dif s$. Show via Tonelli's theorem that $EE[A_t] < infinity$ for all $t >= 0$, that $A_t$ is strictly increasing with $A_infinity = infinity$ a.s., and that the time-changed process $X_u := B_(tau_u)$ (where $tau_u := inf{t >= 0 : A_t > u}$) is a nonzero weak solution to $dif X_u = |X_u|^alpha dif W_u$ with $X_0 = 0$, proving failure of both pathwise uniqueness and uniqueness in law.
] <p11-scm-exer-bessel-yw>

#exercise("Clark--Ocone calculations and Kolmogorov's hypoelliptic diffusion")[
  1. For a one-dimensional Brownian motion $W$ on $[0, T]$, compute $D_t F$ and apply @p11-scm-thm-clark-ocone to obtain explicit martingale representations for $F_1 = W_T^3$ and $F_2 = exp(sigma W_T)$.
  2. Consider Kolmogorov's degenerate two-dimensional diffusion $dif X_t = Y_t dif t$, $dif Y_t = dif W_t$ starting from $(x_0, y_0) in RR^2$, corresponding to $V_0(x, y) = (y, 0)^top$ and $V_1(x, y) = (0, 1)^top$. Verify that $a = V_1 V_1^top$ has rank $1$ everywhere, compute the Lie bracket $[V_1, V_0]$ to confirm H#("\u{00F6}")rmander's bracket condition (@p11-scm-thm-hormander), and compute the Malliavin covariance matrix $gamma_((X_t, Y_t))$ directly from $X_t = x_0 + y_0 t + integral_0^t (t - s) dif W_s$ and $Y_t = y_0 + W_t$ to verify $det gamma_((X_t, Y_t)) = t^4 / 12 > 0$ for all $t > 0$.
] <p11-scm-exer-clark-kolmogorov>
