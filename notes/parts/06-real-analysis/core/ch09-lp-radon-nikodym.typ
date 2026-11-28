#import "/notes/common/references.typ": note-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

= $L^p$ Spaces, Signed Measures, and Radon--Nikodym <ra-u07>

In Chapter 8, equipping $C[0, 1]$ with the mean norm $norm(f)_1 = integral_0^1 abs(f(t)) dif t$
produced an incomplete normed space (@co4-u4-ex-inverse-map): a sequence of continuous
functions can converge in $L^1$-distance toward a discontinuous step function outside
$C[0, 1]$. Even among all Lebesgue measurable functions, $integral abs(f)^p dif mu = 0$
only forces $f = 0$ almost everywhere rather than pointwise everywhere, violating the
positive-definiteness axiom (N1) of a norm (@co4-u4-def-norm).

At the same time, probability and analysis continually compare two measures $nu$ and $mu$ on
the same measurable space, asking when $nu(E)$ can be written as an integral density
$integral_E f dif mu$ against $mu$ and what happens when $nu$ places mass on $mu$-null sets.
In this chapter we construct the complete $L^p (mu)$ Banach spaces (and the Hilbert space
$L^2(mu)$), then leverage Hilbert-space Riesz representation from Chapter 8 to prove the
Hahn--Jordan, Radon--Nikodym, and Lebesgue decomposition theorems in full.

#prerequisites[
  - *Formal Part VI Core:* Series convergence and real completeness (@ra-u01-def-cauchy,
    @ra-u01-thm-absolute); derivative monotonicity (@ra-u03-cor-mvt); measures, null sets,
    and simple approximation (@ra-u05-def-measure, @ra-u05-cor-null-union,
    @ra-u05-thm-simple-approx); Lebesgue integration, monotone convergence, Beppo Levi,
    Fatou, and dominated convergence (@ra-u06-def-integral, @ra-u06-prop-signed-integral,
    @ra-u06-thm-mct, @ra-u06-cor-beppo-levi, @ra-u06-thm-fatou, @ra-u06-thm-dct); and
    normed, Banach, and Hilbert spaces including Riesz representation (@co4-u4-def-norm,
    @co4-u4-def-inner, @co4-u4-thm-riesz).
  - *Informal intuition (for motivation only):* Density curves, probability distributions, and
    Euclidean $ell^p$ norms motivate definitions and are never invoked inside Core proofs.
]

#reading-guide((
  ([$L^p$ spaces, H#("\u{00F6}")lder and Minkowski], [Axler, *Measure, Integration & Real Analysis*, Ch. 7], [Chapter 8 for Banach/Hilbert spaces], [#("\u{00A7}")9.1]),
  ([Completeness of $L^p$], [Axler, Ch. 7, Riesz--Fischer], [Complete proof in this chapter], [#("\u{00A7}")9.1]),
  ([Signed measures, decomposition and Radon--Nikodym], [Axler, *Real and Complex Measures*, Ch. 9], [Tao for measure foundations, linked only], [#("\u{00A7}")9.2--9.3]),
))

== The spaces $L^p$ <ra-u07-sec-lp>

Fix a measure space $(Omega, Sigma, mu)$ and a scalar field $K in {RR, CC}$. Measurable
functions take values in $K$, and $abs(dot)$ denotes absolute value or complex modulus.
A $K$-valued _simple function_ is a measurable function with finite range, equivalently
a finite linear combination of measurable indicators with coefficients in $K$.
This extends the real-valued definition in @ra-u05-def-simple to complex scalars.

#definition([The spaces $L^p$])[
  For $1 <= p < infinity$, let $cal(L)^p (mu)$ consist of measurable functions
  $f : Omega -> K$ satisfying
  $
    integral_Omega abs(f)^p dif mu < infinity,
    quad text("with") quad
    norm(f)_p := (integral_Omega abs(f)^p dif mu)^(1/p).
  $
  Let $cal(L)^infinity (mu)$ consist of measurable functions that are _essentially bounded_,
  equipped with the _essential supremum norm_:
  $
    f in cal(L)^infinity (mu) &<=> (f text("measurable and") exists c >= 0, mu({x in Omega : abs(f(x)) > c}) = 0), \
    norm(f)_infinity &:= op("ess sup") abs(f) := inf {c >= 0 : mu({x in Omega : abs(f(x)) > c}) = 0}.
  $
  For every $1 <= p <= infinity$, $L^p (mu)$ is the quotient vector space
  $cal(L)^p (mu) slash ~$, where $f ~ g <=> mu({x in Omega : f(x) != g(x)}) = 0$ ($f = g$
  $mu$-almost everywhere).
] <ra-u07-def-lp>

Quotienting by almost-everywhere equality is essential for (N1) of @co4-u4-def-norm: if
$norm(f)_p = 0$ for $1 <= p < infinity$, then @ra-u06-ex-zero applied to $|f|^p$ forces
$f = 0$ $mu$-a.e.; similarly, if $norm(f)_infinity = 0$, then
${|f| > 0} = union.big_(n=1)^infinity {|f| > 1/n}$ is a countable union of null sets
(@ra-u05-cor-null-union), so $f = 0$ $mu$-a.e. Passing to equivalence classes turns
$norm(dot)_p$ into a genuine norm on $L^p (mu)$ once the triangle inequality
(@ra-u07-thm-minkowski) is established below. Note also that for $p = infinity$,
$abs(f) <= norm(f)_infinity$ $mu$-a.e., since ${|f| > norm(f)_infinity} = union.big_(n=1)^infinity
{|f| > norm(f)_infinity + 1/n}$ is null.

#example([A density may belong to some $L^p$ spaces but not others])[
  On $[0, 1]$ with Lebesgue measure, set $f(x) = x^(-1/2)$ for $x > 0$ and $f(0) = 0$. Then
  $f in L^p ([0, 1])$ exactly when $1 <= p < 2$, because
  $
    integral_0^1 abs(f(x))^p dif x = integral_0^1 x^(-p/2) dif x
  $
  is finite iff $p/2 < 1$ (evaluating on $[epsilon, 1]$ and letting $epsilon -> 0^+$ via
  @ra-u06-thm-mct). Since $f$ takes arbitrarily large values on intervals $(0, delta)$ of
  positive measure, $f in.not L^infinity ([0, 1])$. On $[0, 1]$---and on every finite measure
  space, by #ref(<ra-u07-thm-holder>)---one has the one-way embedding $L^q ([0, 1]) subset.eq
  L^p ([0, 1])$ for $1 <= p < q <= infinity$.

  On the infinite-measure half-line $[1, infinity)$, by contrast, $L^1$ and $L^2$ are
  incomparable (neither contains the other). Indeed, $g(x) = x^(-1)$ belongs to
  $L^p ([1, infinity))$ iff $p > 1$ (so $g in L^2([1, infinity)) without L^1([1, infinity))$),
  whereas $h(x) = (x - 1)^(-1/2)$ on $(1, 2)$ and $h(x) = 0$ elsewhere satisfies
  $integral_1^infinity abs(h(x))^p dif x = integral_0^1 u^(-p/2) dif u < infinity$ iff
  $1 <= p < 2$ (so $h in L^1([1, infinity)) without L^2([1, infinity))$).
] <ra-u07-ex-lp>

#theorem("Density of simple functions in Lp")[
  For $1 <= p < infinity$, measurable simple functions supported on sets of finite measure
  are dense in $L^p (mu)$ (meaning for every $f in L^p (mu)$ and $epsilon > 0$ there is such a
  simple function $phi$ with $norm(f - phi)_p < epsilon$). For $p = infinity$, measurable
  simple functions (with no finite-measure support restriction) are dense in $L^infinity (mu)$.
] <ra-u07-thm-simple-density>

#proof[
  *Case $1 <= p < infinity$.* Let $f in L^p (mu)$ and fix $epsilon > 0$. Set
  $eta = epsilon / 2^(1 + 1/p)$, so $2^(p+1) eta^p = epsilon^p$. For each integer $n >= 1$,
  the measurable set $E_n := {x in Omega : 1/n < abs(f(x)) <= n}$ has finite measure:
  $
    mu(E_n) / n^p <= integral_(E_n) abs(f)^p dif mu <= norm(f)_p^p < infinity.
  $
  Set $f_n = f bold(1)_(E_n)$. Then $abs(f - f_n)^p <= abs(f)^p in L^1(mu)$ and
  $f_n (x) -> f(x)$ pointwise wherever $abs(f(x)) < infinity$ (hence $mu$-a.e., since
  $integral abs(f)^p < infinity$ forces $|f| < infinity$ a.e.). By dominated convergence
  (@ra-u06-thm-dct), $norm(f - f_n)_p^p = integral abs(f - f_n)^p dif mu -> 0$. Choose $N$
  so that $norm(f - f_N)_p < eta$.

  On $E_N$, $f_N$ is bounded ($abs(f_N) <= N$). Applying @ra-u05-thm-simple-approx to the
  positive and negative pieces of $Re f_N$ and $Im f_N$ (or $f_N^+$, $f_N^-$ over $RR$)
  yields a simple measurable function $phi$ supported on $E_N$ satisfying
  $abs(phi(x) - f_N (x)) < eta / (mu(E_N) + 1)^(1/p)$ for all $x in E_N$ and $phi = 0$
  outside $E_N$. Then $norm(f_N - phi)_p^p = integral_(E_N) abs(f_N - phi)^p dif mu <= eta^p$.
  Because $abs(f - phi)^p <= (2 max(abs(f - f_N), abs(f_N - phi)))^p <= 2^p (abs(f - f_N)^p
  + abs(f_N - phi)^p)$, integrating yields
  $
    norm(f - phi)_p^p <= 2^p (norm(f - f_N)_p^p + norm(f_N - phi)_p^p) < 2^p (eta^p + eta^p) = epsilon^p,
  $
  so $norm(f - phi)_p < epsilon$.

  *Case $p = infinity$.* Given $f in L^infinity (mu)$ and $epsilon > 0$, modify $f$ on the null
  set where $abs(f) > norm(f)_infinity$ so that $abs(f(x)) <= M := norm(f)_infinity$
  everywhere. Partition the square $[-M, M] times [-M, M] subset.eq CC$ (or $[-M, M]
  subset.eq RR$) into finitely many Borel sub-boxes $Q_1, dots, Q_m$ of diameter $< epsilon$
  and pick $c_j in Q_j$. Setting $phi = sum_(j=1)^m c_j bold(1)_(f^(-1)(Q_j))$ gives a
  simple measurable function with $norm(f - phi)_infinity <= epsilon$.
]

#example("Finite support is not required in L-infinity")[
  On $[0, infinity)$ with Lebesgue measure, the constant function $1$ belongs to
  $L^infinity (lambda)$. Any simple function supported on a set of finite measure vanishes on
  a complement of infinite measure, so its essential-sup distance from $1$ is at least $1$.
  Thus finite-measure support cannot be required for density in $L^infinity$; the
  finite-valued simple function $1$ itself is the approximant.
] <ra-u07-ex-linfty-density>

To prove the triangle inequality for $norm(dot)_p$ ($1 < p < infinity$), we first prove
Young's scalar inequality via Chapter 3 differentiation and deduce H#("\u{00F6}")lder's inequality.

#theorem("Young's inequality")[
  If $1 < p < infinity$, $q = p / (p - 1)$ (so $1/p + 1/q = 1$), and $a, b >= 0$, then
  $
    a b <= a^p / p + b^q / q.
  $
] <ra-u07-thm-young>

#proof[
  If $a = 0$ or $b = 0$, both sides are nonnegative with $a b = 0$, so the inequality is
  immediate. Assume $a, b > 0$. Consider $h : (0, infinity) -> RR$ defined by
  $h(t) = t^p / p + 1/q - t$ (with $t^p = e^(p log t)$). Since $h'(t) = t^(p-1) - 1$ is
  negative on $(0, 1)$ and positive on $(1, infinity)$, @ra-u03-cor-mvt implies $h(t) >=
  h(1) = 1/p + 1/q - 1 = 0$ for all $t > 0$, so $t <= t^p / p + 1/q$. Substituting
  $t = a b^(1 - q)$ (noting $(1 - q) p = -q$ because $1/p + 1/q = 1$) gives
  $a b^(1 - q) <= a^p b^(-q) / p + 1/q$, and multiplying through by $b^q$ yields
  $a b <= a^p / p + b^q / q$.
]

#theorem("H\u{00F6}lder's inequality")[
  Let $1 <= p <= infinity$ and let $q$ be its conjugate exponent ($1/p + 1/q = 1$, taking
  $q = infinity$ when $p = 1$ and $q = 1$ when $p = infinity$). If $f in L^p (mu)$ and
  $g in L^q (mu)$, then $f g in L^1(mu)$ and
  $
    integral_Omega abs(f g) dif mu <= norm(f)_p norm(g)_q.
  $
] <ra-u07-thm-holder>

#proof[
  If $p = 1, q = infinity$, then $abs(f g) <= norm(g)_infinity abs(f)$ $mu$-a.e., so
  integrating gives $integral abs(f g) dif mu <= norm(f)_1 norm(g)_infinity$; the case
  $p = infinity, q = 1$ is symmetric. Assume $1 < p < infinity$. If $norm(f)_p = 0$ or
  $norm(g)_q = 0$, then $f g = 0$ $mu$-a.e. and both sides equal $0$. Otherwise set
  $u = abs(f) / norm(f)_p$ and $v = abs(g) / norm(g)_q$, so $integral u^p dif mu = 1$ and
  $integral v^q dif mu = 1$. Applying @ra-u07-thm-young pointwise gives
  $u(x) v(x) <= u(x)^p / p + v(x)^q / q$, and integrating over $Omega$ yields
  $
    1/(norm(f)_p norm(g)_q) integral_Omega abs(f g) dif mu <= 1/p integral_Omega u^p dif mu + 1/q integral_Omega v^q dif mu = 1/p + 1/q = 1.
  $
  Multiplying by $norm(f)_p norm(g)_q$ completes the proof.
]

#theorem("Minkowski's inequality")[
  For $1 <= p <= infinity$ and $f, g in L^p (mu)$, we have $f + g in L^p (mu)$ and
  $
    norm(f + g)_p <= norm(f)_p + norm(g)_p.
  $
] <ra-u07-thm-minkowski>

#proof[
  For $p = 1$, $abs(f + g) <= abs(f) + abs(g)$ integrates immediately; for $p = infinity$,
  $abs(f + g) <= norm(f)_infinity + norm(g)_infinity$ $mu$-a.e. gives the bound. For
  $1 < p < infinity$, the bound $abs(f + g)^p <= 2^p (abs(f)^p + abs(g)^p)$ first ensures
  $f + g in L^p (mu)$. If $norm(f + g)_p = 0$ the inequality is trivial. Otherwise write
  $abs(f + g)^p <= abs(f + g)^(p-1) abs(f) + abs(f + g)^(p-1) abs(g)$. Because
  $(p - 1) q = p$ for $q = p/(p - 1)$, $abs(f + g)^(p-1) in L^q (mu)$ with
  $norm(abs(f + g)^(p-1))_q = norm(f + g)_p^(p/q) = norm(f + g)_p^(p-1)$. Applying
  @ra-u07-thm-holder to each term gives
  $
    norm(f + g)_p^p <= norm(abs(f + g)^(p-1))_q (norm(f)_p + norm(g)_p) = norm(f + g)_p^(p-1) (norm(f)_p + norm(g)_p).
  $
  Dividing through by $norm(f + g)_p^(p-1) > 0$ yields $norm(f + g)_p <= norm(f)_p + norm(g)_p$.
]

Thus $(L^p (mu), norm(dot)_p)$ is a normed vector space for every $1 <= p <= infinity$. To
prove completeness, we extract a rapidly convergent subsequence whose absolute differences
are summable almost everywhere.

*Proof strategy.* An $L^p$-Cauchy sequence need not converge pointwise everywhere (sliding
"typewriter" indicator blocks converge to $0$ in $L^1[0, 1]$ while oscillating between $0$
and $1$ at every point). Instead, pass to a subsequence with $norm(f_(n_(k+1)) - f_(n_k))_p
< 2^(-k)$. By Minkowski and monotone convergence, $sum_k abs(f_(n_(k+1)) - f_(n_k))$ lies
in $L^p (mu)$ and is finite a.e., forcing $f_(n_k)$ to converge a.e. to a measurable limit
$f$; Fatou's lemma then upgrades a.e. convergence of the subsequence to $L^p$-convergence
of the whole sequence.

#theorem([Riesz--Fischer: completeness of $L^p$])[
  For $K in {RR, CC}$, every measure space $(Omega, Sigma, mu)$, and every
  $1 <= p <= infinity$, $L^p (mu)$ is a Banach space under $norm(dot)_p$.
] <ra-u07-thm-riesz-fischer>

#proof[
  *Case $1 <= p < infinity$.* Let $(f_n)$ be Cauchy in $L^p (mu)$ (fixing a measurable
  representative for each class). Choose strictly increasing indices $n_1 < n_2 < dots$
  such that $norm(f_(n_(k+1)) - f_(n_k))_p < 2^(-k)$ for all $k >= 1$. Define nonnegative
  measurable functions
  $
    G_m = sum_(k=1)^m abs(f_(n_(k+1)) - f_(n_k)),
    quad
    G = sum_(k=1)^infinity abs(f_(n_(k+1)) - f_(n_k)).
  $
  By Minkowski's inequality (@ra-u07-thm-minkowski), $norm(G_m)_p <= sum_(k=1)^m
  norm(f_(n_(k+1)) - f_(n_k))_p < 1$ for every $m >= 1$. Since $G_m^p arrow.t G^p$, monotone
  convergence (@ra-u06-thm-mct) gives
  $
    integral_Omega G^p dif mu = lim_(m -> infinity) integral_Omega G_m^p dif mu <= 1 < infinity.
  $
  Hence $G < infinity$ outside a measurable null set $N in Sigma$ ($mu(N) = 0$).

  For every $x in Omega without N$, the telescoping series $f_(n_1)(x) + sum_(k=1)^infinity
  (f_(n_(k+1))(x) - f_(n_k)(x))$ converges absolutely (@ra-u01-thm-absolute), so
  $f_(n_k)(x)$ converges to a limit $f(x) in K$. Setting $f(x) = 0$ on $N$ makes $f$
  measurable (@ra-u05-prop-limits). For any fixed $j >= 1$,
  $abs(f - f_(n_j)) = lim_(k -> infinity) abs(f_(n_k) - f_(n_j))$ a.e., so Fatou's lemma
  (@ra-u06-thm-fatou) and Minkowski give
  $
    integral_Omega abs(f - f_(n_j))^p dif mu
    <= liminf_(k -> infinity) integral_Omega abs(f_(n_k) - f_(n_j))^p dif mu
    <= (sum_(k=j)^infinity 2^(-k))^p = 2^(-(j-1) p).
  $
  Hence $f - f_(n_j) in L^p (mu)$, so $f = f_(n_j) + (f - f_(n_j)) in L^p (mu)$ and
  $norm(f - f_(n_j))_p -> 0$. Because $(f_n)$ is Cauchy and a subsequence converges to $f$
  in $L^p (mu)$, the triangle inequality gives $norm(f - f_n)_p -> 0$.

  *Case $p = infinity$.* Choose representatives $f_n$ and for each $n, m >= 1$ let
  $E_(n, m) = {x : abs(f_n (x) - f_m (x)) > norm(f_n - f_m)_infinity}$ and
  $F_n = {x : abs(f_n (x)) > norm(f_n)_infinity}$, all null sets. Their countable union
$Z = (union.big_n F_n) union (union.big_(n, m) E_(n, m))$ is null (@ra-u05-cor-null-union).
  On $Omega without Z$, $(f_n)$ is uniformly Cauchy and bounded, hence converges uniformly
  to a bounded measurable function $f$ (setting $f = 0$ on $Z$). Thus
  $norm(f_n - f)_infinity <= sup_(x in Omega without Z) abs(f_n (x) - f(x)) -> 0$.
]

#corollary([$L^2(mu)$ is a Hilbert space])[
  For $p = 2$, the pairing $lr(chevron.l f, g chevron.r) = integral_Omega f overline(g) dif mu$
  (or $integral_Omega f g dif mu$ over $RR$) is a well-defined inner product on $L^2(mu)$
  inducing $norm(dot)_2$, making $L^2(mu)$ a Hilbert space (@co4-u4-def-inner).
] <ra-u07-cor-l2-hilbert>

#proof[
  By H#("\u{00F6}")lder's inequality (@ra-u07-thm-holder) with $p = q = 2$, $f overline(g) in L^1(mu)$
  whenever $f, g in L^2(mu)$. Linearity in $f$, conjugate symmetry, and positive
  definiteness (modulo a.e. equality) follow from @ra-u06-prop-signed-integral and
  @ra-u06-ex-zero, and completeness is @ra-u07-thm-riesz-fischer.
]

#remark("Counting-measure case for sequence spaces")[
  With counting measure on $NN$, $L^p (NN)$ identifies with $ell^p$ for $1 <= p <= infinity$,
  so @ra-u07-thm-riesz-fischer directly yields completeness of the sequence spaces
  introduced in @co4-u4-ex-standard-banach.
]

== Signed measures and absolute continuity <ra-u07-sec-signed>

Integrating a signed density $f in L^1(mu)$ via $nu(E) = integral_E f dif mu$ produces a
set function that remains countably additive while taking both positive and negative values.

#definition("Signed measure, variation and absolute continuity")[
  A finite _signed measure_ on $(Omega, Sigma)$ is a countably additive function
  $nu : Sigma -> RR$ ($nu(emptyset) = 0$ and $nu(union.big_(n=1)^infinity E_n) =
  sum_(n=1)^infinity nu(E_n)$ converges in $RR$ for every pairwise disjoint sequence in
  $Sigma$) of finite total variation. Its _total variation_ is the positive set function
  $|nu|$ defined for $E in Sigma$ by
  $
    |nu|(E) = sup {sum_(i=1)^m abs(nu(E_i)) : E = E_1 union dots union E_m text("disjoint measurable partition")}.
  $
  For positive measures $alpha, mu$, _absolute continuity_ ($alpha << mu$) and _mutual
  singularity_ ($alpha perp mu$) are defined by:
  $
    alpha << mu &<=> forall E in Sigma, (mu(E) = 0 ==> alpha(E) = 0), \
    alpha perp mu &<=> exists A in Sigma, (alpha(A) = 0 and mu(Omega without A) = 0).
  $
  For a finite signed measure $nu$ and positive measure $mu$, define $nu << mu$ to mean
  $|nu| << mu$.
] <ra-u07-def-signed>

#example("A signed density and a singular point mass")[
  + On $[0, 1]$ with Lebesgue measure $lambda$, $nu(E) = integral_E (2 x - 1) dif lambda(x)$
    is a finite signed measure positive on $[1/2, 1]$, negative on $[0, 1/2)$, and
    satisfying $nu << lambda$ with $|nu|(E) = integral_E abs(2 x - 1) dif lambda(x)$.
  + By contrast, the Dirac mass $delta_0$ on $[0, 1]$ satisfies $delta_0 perp lambda$,
    because $lambda({0}) = 0$ while $delta_0([0, 1] without {0}) = 0$.
] <ra-u07-ex-signed-toy>

Just as a real function splits into $f = f^+ - f^-$, every finite signed measure partitions
$Omega$ into a positive region $P$ and a negative region $N$.

*Proof strategy.* Call $E in Sigma$ _negative_ if $nu(F) <= 0$ for every measurable
$F subset.eq E$. First prove that any $A in Sigma$ with $nu(A) < 0$ contains a negative
subset $B subset.eq A$ with $nu(B) <= nu(A) < 0$ by greedily removing subsets of measure
$>= 1/k_j$. Then take a minimizing sequence of negative sets approaching
$s = inf {nu(E) : E text("negative")}$: their union $N$ is negative with $nu(N) = s$, and
maximality forces $P = Omega without N$ to be positive.

#theorem("Hahn and Jordan decomposition")[
  Every finite signed measure $nu$ on $(Omega, Sigma)$ admits a measurable partition
  $Omega = P union N$ ($P inter N = emptyset$) such that $nu(E) >= 0$ for every measurable
  $E subset.eq P$ and $nu(E) <= 0$ for every measurable $E subset.eq N$. Consequently there
  exist unique finite positive measures $nu^+$ and $nu^-$ such that $nu = nu^+ - nu^-$,
  $nu^+ perp nu^-$, and $|nu| = nu^+ + nu^-$.
] <ra-u07-thm-jordan>

#proof[
  Call $E in Sigma$ _positive_ if $nu(F) >= 0$ for all measurable $F subset.eq E$, and
  _negative_ if $nu(F) <= 0$ for all measurable $F subset.eq E$. Any measurable subset of a
  negative set is negative, and any countable union of negative sets
  $B = union.big_(j=1)^infinity B_j$ is negative (any $F subset.eq B$ splits into disjoint
  pieces $F_j = (F inter B_j) without union.big_(i=1)^(j-1) B_i subset.eq B_j$, so
  $nu(F) = sum_j nu(F_j) <= 0$).

  *Step 1 (Negative-set extraction).* We claim every $A in Sigma$ with $nu(A) < 0$ contains
  a negative subset $B subset.eq A$ with $nu(B) <= nu(A) < 0$. Inductively construct
  pairwise disjoint sets $C_1, C_2, dots subset.eq A$ as follows: if
  $A without union.big_(i=1)^(j-1) C_i$ is already negative, stop and take it as $B$.
  Otherwise let $k_j >= 1$ be the least positive integer for which there exists
  $C_j subset.eq A without union.big_(i=1)^(j-1) C_i$ with $nu(C_j) >= 1/k_j$. If the
  process never stops, put $B = A without union.big_(j=1)^infinity C_j$. Because
  $sum_(j=1)^infinity 1/k_j <= sum_(j=1)^infinity nu(C_j) <= |nu|(Omega) < infinity$, we have
  $k_j -> infinity$. If $B$ contained a subset $D subset.eq B$ with $nu(D) > 0$, choosing
  $m$ with $1/m < nu(D)$ and $j$ with $k_j > m$ would place $D subset.eq
  A without union.big_(i=1)^(j-1) C_i$ with $nu(D) > 1/m$, contradicting minimality of
  $k_j$. Thus $B$ is negative, and $nu(B) = nu(A) - sum_j nu(C_j) <= nu(A) < 0$.

  *Step 2 (Hahn partition).* Set $s = inf {nu(E) : E in Sigma text("is negative")}$. Since
  $nu(E) >= -|nu|(Omega) > -infinity$ for all $E$ and $emptyset$ is negative,
  $s in (-infinity, 0]$. Choose negative sets $N_k$ with $nu(N_k) -> s$, and put
  $N = union.big_(k=1)^infinity N_k$. Then $N$ is negative, and for every $k$,
  $N = N_k union (N without N_k)$ with $N without N_k$ negative, so $nu(N) <= nu(N_k)$;
  hence $nu(N) = s$. Put $P = Omega without N$. If $P$ were not positive, there would exist
  $A subset.eq P$ with $nu(A) < 0$. By Step 1, $A$ contains a negative set $B subset.eq P$
  with $nu(B) < 0$; then $N union B$ is negative with $nu(N union B) = nu(N) + nu(B) < s$,
  contradicting the definition of $s$. Thus $Omega = P union N$ is a Hahn partition.

  *Step 3 (Jordan decomposition and uniqueness).* Define finite positive measures
  $nu^+(E) = nu(E inter P)$ and $nu^-(E) = -nu(E inter N)$. Clearly $nu = nu^+ - nu^-$ and
  $nu^+ perp nu^-$. For any finite measurable partition $E = union.big_i E_i$,
  $sum_i |nu(E_i)| <= sum_i (nu^+(E_i) + nu^-(E_i)) = nu^+(E) + nu^-(E)$, so
  $|nu|(E) <= nu^+(E) + nu^-(E)$; conversely testing $(E inter P) union (E inter N)$ gives
  $|nu|(E) >= |nu(E inter P)| + |nu(E inter N)| = nu^+(E) + nu^-(E)$, proving
  $|nu| = nu^+ + nu^-$ (so $|nu|$ is a finite positive measure). Finally, if $nu = alpha - beta$
  with $alpha perp beta$ on $Omega = P' union N'$ ($alpha(N') = 0$, $beta(P') = 0$), then
  for every $E in Sigma$ we have $nu(E inter P) = alpha(E inter P) - beta(E inter P) <= alpha(E)$,
  giving $nu^+ <= alpha$; similarly $nu^- <= beta$. On $N'$, $0 <= nu^+(E inter N') <=
  alpha(E inter N') = 0$ forces $nu^+(E inter N') = 0$, while on $P'$ the condition
  $beta(E inter P') = 0$ gives
  $
    alpha(E inter P') = nu(E inter P')
    &= nu^+(E inter P') - nu^-(E inter P') \
    &<= nu^+(E).
  $
  Therefore $alpha(E) = alpha(E inter P') + alpha(E inter N') <= nu^+(E)$, yielding
  $alpha = nu^+$ and hence $beta = nu^-$.
]

Thus $nu << mu$ iff both Jordan parts satisfy $nu^+ << mu$ and $nu^- << mu$, since
$|nu| = nu^+ + nu^-$. Defining absolute continuity through $|nu|$ ensures that neither
positive nor negative mass can be hidden by cancellation on a $mu$-null set.

== Radon--Nikodym and Lebesgue decomposition <ra-u07-sec-rn>

We now prove the characterization of absolute continuity by producing an $L^1(mu)$ density
directly from Hilbert-space Riesz representation in Chapter 8.

#recall("Hilbert-Space Riesz Representation")[
  By @co4-u4-thm-riesz and @ra-u07-cor-l2-hilbert, every bounded linear functional
  $Lambda$ on the real Hilbert space $L^2(lambda)$ is represented by a unique
  $g in L^2(lambda)$ via $Lambda(h) = integral_Omega h g dif lambda$ for all
  $h in L^2(lambda)$.
]

*Proof strategy.* Assume first that $mu$ and $nu$ are finite positive measures with
$nu << mu$, and form the finite measure $lambda = mu + nu$. The linear functional
$Lambda(h) = integral_Omega h dif nu$ is bounded on $L^2(lambda)$ by Cauchy--Schwarz,
so Riesz representation yields $g in L^2(lambda)$ with $integral h dif nu = integral h g
dif (mu + nu)$. Testing indicators shows $0 <= g <= 1$ a.e. and $mu({g = 1}) = 0$
(hence $nu({g = 1}) = 0$ by $nu << mu$). Rearranging $integral h(1 - g) dif nu =
integral h g dif mu$ and summing geometric powers $h_N = (1 + g + dots + g^(N-1))
bold(1)_E$ via monotone convergence gives $nu(E) = integral_E (g / (1 - g)) dif mu$.
Exhausting sigma-finite $mu$ and splitting signed $nu$ via Hahn--Jordan completes the proof.

#theorem("Radon\u{2013}Nikodym theorem")[
  Let $mu$ be a sigma-finite positive measure on $(Omega, Sigma)$ and let $nu$ be a finite
  signed measure with $nu << mu$. Then there is a unique real-valued $f in L^1(mu)$
  (up to equality $mu$-almost everywhere) such that
  $
    nu(E) = integral_E f dif mu quad text("for every") E in Sigma.
  $
  The function $f$ is called the _Radon--Nikodym derivative_ of $nu$ with respect to $mu$,
  written $f = (dif nu)/(dif mu)$.
] <ra-u07-thm-rn>

#proof[
  *Step 1 (Uniqueness).* If $f_1, f_2 in L^1(mu)$ both satisfy $nu(E) = integral_E f_i dif mu$
  for all $E in Sigma$, testing $E_+ = {f_1 - f_2 > 0}$ and $E_- = {f_1 - f_2 < 0}$ gives
  $integral_(E_+) (f_1 - f_2) dif mu = 0$ and $integral_(E_-) (f_2 - f_1) dif mu = 0$,
  forcing $f_1 = f_2$ $mu$-a.e. by @ra-u06-ex-zero.

  *Step 2 (Finite positive $mu$ and $nu$).* Assume $mu(Omega) < infinity$ and $nu >= 0$ is
  finite. Put $lambda = mu + nu$ (a finite positive measure). For any $h in L^2(lambda)$
  over $RR$, Cauchy--Schwarz (@ra-u07-thm-holder) gives
  $
    abs(integral_Omega h dif nu) <= integral_Omega abs(h) dif nu <= integral_Omega abs(h) dif lambda <= lambda(Omega)^(1/2) norm(h)_(L^2(lambda)).
  $
  Thus $Lambda(h) = integral_Omega h dif nu$ belongs to $(L^2(lambda))^*$. By
  @co4-u4-thm-riesz and @ra-u07-cor-l2-hilbert, there exists $g in L^2(lambda)$ such that
  $
    integral_Omega h dif nu = integral_Omega h g dif lambda = integral_Omega h g dif mu + integral_Omega h g dif nu
    quad (forall h in L^2(lambda)).
  $
  Testing $h = bold(1)_E$ for $E = {g < 0}$ yields $0 <= nu(E) = integral_E g dif lambda <= 0$,
  forcing $g >= 0$ $lambda$-a.e. (@ra-u06-ex-zero). Testing $h = bold(1)_E$ for
  $E = {g > 1}$ gives $integral_E (1 - g) dif nu = integral_E g dif mu >= 0$ while
  $1 - g < 0$ on $E$, forcing $nu(E) = 0$ and $integral_E g dif mu = 0$, so $mu(E) = 0$
  and $lambda(E) = 0$. Redefining $g$ on a $lambda$-null set ensures $0 <= g(x) <= 1$
  everywhere.

  Because $lambda(Omega) < infinity$, every bounded measurable $h >= 0$ belongs to
  $L^2(lambda)$, so rearranging gives $integral_Omega h(1 - g) dif nu = integral_Omega h g dif mu$
  for every bounded measurable $h >= 0$, and hence by simple approximation and monotone
  convergence (@ra-u06-thm-mct) for every measurable $h : Omega -> [0, infinity]$. Let
  $B = {x in Omega : g(x) = 1}$ and $A = {x in Omega : 0 <= g(x) < 1}$. Plugging
  $h = bold(1)_B$ gives $0 = integral_B (1 - g) dif nu = integral_B g dif mu = mu(B)$. Since
  $nu << mu$, $mu(B) = 0$ forces $nu(B) = 0$.

  Define $f(x) = g(x) / (1 - g(x)) = sum_(k=1)^infinity g(x)^k$ for $x in A$ and $f(x) = 0$
  for $x in B$. For any $E in Sigma$, set $h_N = (1 + g + dots + g^(N-1)) bold(1)_(E inter A)$.
  Because $(1 - g) h_N = (1 - g^N) bold(1)_(E inter A) arrow.t bold(1)_(E inter A)$ pointwise
  and $h_N g = (sum_(k=1)^N g^k) bold(1)_(E inter A) arrow.t f bold(1)_(E inter A)$,
  monotone convergence (@ra-u06-thm-mct) together with $nu(B) = 0$ yields
  $
    nu(E) = nu(E inter A) = lim_(N -> infinity) integral_Omega h_N (1 - g) dif nu = lim_(N -> infinity) integral_Omega h_N g dif mu = integral_E f dif mu.
  $
  Taking $E = Omega$ gives $integral_Omega f dif mu = nu(Omega) < infinity$, so $f in L^1(mu)$.

  *Step 3 (Sigma-finite $mu$ and signed $nu$).* For sigma-finite $mu$ and finite positive
  $nu << mu$, decompose $Omega = union.big_(k=1)^infinity Omega_k$ into pairwise disjoint
  measurable sets with $mu(Omega_k) < infinity$. Applying Step 2 to the finite measures
  $E |-> mu(E inter Omega_k)$ and $E |-> nu(E inter Omega_k)$ gives nonnegative measurable
  $f_k$ supported on $Omega_k$ with $nu(E inter Omega_k) = integral_(E inter Omega_k) f_k dif mu$.
  Setting $f = sum_(k=1)^infinity f_k$, Beppo Levi (@ra-u06-cor-beppo-levi) gives
  $nu(E) = sum_(k=1)^infinity nu(E inter Omega_k) = integral_E f dif mu$ for every
  $E in Sigma$, and $E = Omega$ shows $f in L^1(mu)$. Finally, for a finite signed measure
  $nu << mu$, @ra-u07-thm-jordan gives finite positive measures $nu^+ << mu$ and
  $nu^- << mu$; applying the positive case yields $f^+, f^- in L^1(mu)$, and
  $f = f^+ - f^- in L^1(mu)$ represents $nu = nu^+ - nu^-$.
]

What if $nu$ fails to be absolutely continuous with respect to $mu$? Comparing both $mu$
and $nu$ against $lambda = mu + nu$ via @ra-u07-thm-rn cleanly splits off the singular
piece.

#theorem("Lebesgue decomposition")[
  If $mu$ and $nu$ are finite positive measures on $(Omega, Sigma)$, then there are unique
  finite positive measures $nu_1$ and $nu_2$ such that
  $
    nu = nu_1 + nu_2, quad nu_1 << mu, quad text("and") quad nu_2 perp mu.
  $
  By @ra-u07-thm-rn, $nu_1(E) = integral_E f dif mu$ for a unique $f >= 0$ in $L^1(mu)$.
] <ra-u07-thm-lebesgue-decomp>

#proof[
  Put $lambda = mu + nu$. Since $lambda(E) = 0$ implies both $mu(E) = 0$ and $nu(E) = 0$, we
  have $mu << lambda$ and $nu << lambda$. By @ra-u07-thm-rn, there exist nonnegative
  functions $h, k in L^1(lambda)$ such that $mu(E) = integral_E h dif lambda$ and
  $nu(E) = integral_E k dif lambda$ for every $E in Sigma$. Set $A = {x in Omega : h(x) > 0}$
  and $B = {x in Omega : h(x) = 0}$, and define
  $
    nu_1(E) = nu(E inter A) quad text("and") quad nu_2(E) = nu(E inter B).
  $
  Then $nu = nu_1 + nu_2$. Because $mu(B) = integral_B h dif lambda = 0$ and
  $nu_2(A) = nu(A inter B) = 0$, we have $nu_2 perp mu$. Moreover, if $mu(E) = 0$, then
  $integral_E h dif lambda = 0$ forces $h = 0$ $lambda$-a.e. on $E$ (@ra-u06-ex-zero), so
  $lambda(E inter A) = 0$, hence $nu(E inter A) = 0$, giving $nu_1 << mu$.

  For uniqueness, if $nu = nu'_1 + nu'_2$ is another decomposition with $nu'_1 << mu$ and
  $nu'_2 perp mu$, then $nu_1 - nu'_1 = nu'_2 - nu_2$. Choose $S in Sigma$ with $mu(S) = 0$
  and $nu_2(Omega without S) = nu'_2(Omega without S) = 0$. For any $E in Sigma$,
  $mu(E inter S) = 0$ forces $(nu_1 - nu'_1)(E inter S) = 0$, while
  $(nu'_2 - nu_2)(E without S) = 0$, whence
  $
    (nu_1 - nu'_1)(E) = (nu_1 - nu'_1)(E inter S) + (nu'_2 - nu_2)(E without S) = 0.
  $
  Thus $nu_1 = nu'_1$ and $nu_2 = nu'_2$.
]

#example("Probability densities and change of measure")[
  If $mu$ is a probability measure and $f >= 0$ satisfies $integral_Omega f dif mu = 1$, then
  $
    nu(E) = integral_E f dif mu
  $
  defines another probability measure with $(dif nu)/(dif mu) = f$. Expectations under $nu$
  can be computed as
  $
    integral_Omega X dif nu = integral_Omega X f dif mu
  $
  whenever $X in L^1(nu)$ (proved by indicators, simple functions, and monotone convergence
  just as in @ra-u06-prop-pushforward). Absolute continuity $nu << mu$ is precisely what
  allows every $nu$-expectation to be rewritten as a weighted $mu$-integral without a
  singular remainder.
] <ra-u07-ex-density>

== Connections to function-space analysis <ra-u07-sec-connections>

By Minkowski's inequality (@ra-u07-thm-minkowski) and @ra-u07-thm-riesz-fischer, every
$L^p (mu)$ ($1 <= p <= infinity$) is a Banach space in the sense of Chapter 8. For $p = 2$,
@ra-u07-cor-l2-hilbert makes $L^2(mu)$ a Hilbert space. The duality
$(L^p)^* tilde.equiv L^q$ for $1 < p < infinity$ (and for $p = 1$ when $mu$ is
sigma-finite), as well as weak topologies, is treated in #note-ref(<p5-note-lp>, [Extended Note 4]).

These spaces provide the analytic setting for three subsequent areas. Probability
identifies random variables with measurable functions, expectation with integration, finite
moments with $L^p$ membership, conditional expectations with Radon--Nikodym derivatives,
and convergence of expectations with uniform integrability
(#note-ref(<ra-extA-convergence>, [Extended Note 1])). Partial differential equations
formulate weak derivatives and energy estimates in $L^p$ and Sobolev spaces for solutions
that need not be classically differentiable. Harmonic analysis defines Fourier coefficients
and transforms on $L^1$ and extends them to $L^2$ through the $L^2$ inner product and
density (Plancherel theory).

#reference-note[
  All proofs in this chapter are complete in Core. Parallel developments of $L^p$ spaces,
  Riesz--Fischer, Hahn--Jordan decomposition, Radon--Nikodym, and Lebesgue decomposition appear
  in Axler, *Measure, Integration & Real Analysis*, Ch. 7 and Ch. 9, recorded in
  `textbook/part06/SOURCES.md`.
]

#key-idea[
  $L^p (mu)$ quotients measurable functions with finite $p$th integral by almost-everywhere
  equality so $norm(dot)_p$ becomes a norm, producing complete Banach spaces (and a Hilbert
  space at $p = 2$). For finite signed $nu$ and sigma-finite $mu$, absolute continuity
  $nu << mu$ is exactly the condition for an $L^1(mu)$ Radon--Nikodym density.
  Lebesgue decomposition isolates the singular remainder.
]

== Exercises <ra-u07-sec-exercises>

#exercise("H\u{00F6}lder for a probability space")[
  Let $mu(Omega)=1$ and $f in L^p (mu)$ for $1<=p<infinity$. Prove
  $ integral |f| dif mu<=norm(f)_p. $
] <ra-u07-ex-holder-prob>

#exercise("Density of a signed measure")[
  If
  $
    nu(E) = integral_E f dif mu
  $
  with real-valued $f in L^1(mu)$, prove $nu<<mu$ and
  $ |nu|(E)=integral_E |f| dif mu. $
] <ra-u07-ex-var>

#exercise("Uniqueness of a Radon\u{2013}Nikodym derivative")[
  Suppose $f,g in L^1(mu)$ are real-valued and
  $ integral_E f dif mu=integral_E g dif mu $
  for all measurable $E$. Prove $f=g$ almost everywhere by considering the sets
  where $f-g$ is positive or negative.
] <ra-u07-ex-rn-unique>
