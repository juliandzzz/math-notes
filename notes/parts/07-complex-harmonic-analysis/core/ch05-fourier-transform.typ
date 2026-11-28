#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Fourier Transform on Euclidean Space <cha-c05>

On the circle $RR / ZZ$, discrete periodicity produced a countable orthonormal family
$e^(2 pi i k x)$ ($k in ZZ$). On all of Euclidean space $RR^n$, functions no longer repeat
with period $1$, so discrete sums give way to continuous integrals over frequency
$xi in RR^n$. Immediately, two analytic obstructions appear: first, for an integrable
function $f in L^1 (RR^n)$ the transform $hat(f)$ is bounded and continuous, yet $hat(f)$
need not belong to $L^1 (RR^n)$---so the naive inverse integral can fail to converge
absolutely. Second, a function in $L^2 (RR^n)$ need not belong to $L^1 (RR^n)$ at all, so
the defining integral may not converge pointwise.

How do we make Fourier inversion work cleanly, and how do we extend the transform from
$L^1 (RR^n)$ to a unitary operator on $L^2 (RR^n)$? The strategy is to isolate the
Schwartz space $S(RR^n)$ of smooth, rapidly decaying functions---which is invariant under
both differentiation and the Fourier transform---prove inversion there by Gaussian
regularization, and bridge to $L^2 (RR^n)$ by mollification density and completeness.

#prerequisites[
  - *Formal Part VI Core:* Lebesgue integration, dominated convergence, Tonelli's
    theorem, and Fubini's theorem from #part-ref(<ra-u06-def-integral>, [Part VI,
    Chapter 7]) (#part-ref(<ra-u06-thm-dct>, [DCT]), #part-ref(<ra-u06-thm-tonelli>,
    [Tonelli]), #part-ref(<ra-u06-thm-fubini>, [Fubini])); product outer measure from
    #part-ref(<ra-extB-def-outer>, [Part VI, Chapter 6]) and
    #part-ref(<ra-extB-thm-product>, [product measures]), integration by parts from
    #part-ref(<ra-u04-thm-integration-by-parts>, [Part VI, Chapter 4]), and $L^p$
    spaces, simple-function density, and Riesz--Fischer completeness from
    #part-ref(<ra-u07-def-lp>, [Part VI, Chapter 9]),
    #part-ref(<ra-u07-thm-simple-density>, [simple-function density]), and
    #part-ref(<ra-u07-thm-riesz-fischer>, [Riesz--Fischer]).
  - *Independent chain:* As noted in #link(<cha-sec-reading-map>, [the Reading Map]),
    no proof in this chapter depends on Chapters 1--3.
  - *Informal intuition (for motivation only):* Rescaling periodic Fourier series as the
    period $L -> infinity$ motivates replacing discrete modes by continuous integrals
    over $xi in RR^n$; all Core proofs start directly from the Euclidean integral.
]

#reading-guide((
  ([$L^1$ Fourier transform, algebra, and Riemann--Lebesgue], [Stroock, MIT RES.18-015, lecture 6], [@cha-c05-sec-l1]),
  ([Approximate identities, mollifiers, and $L^2$ density], [Stroock, lecture 8; Melrose, MIT 18.155, #("\u{00A7}")8], [@cha-c05-sec-approx]),
  ([Schwartz space, Fourier inversion, and Plancherel], [Stroock, lectures 8, 16; Melrose, #("\u{00A7}")9], [@cha-c05-sec-schwartz]),
))

== Definition and Elementary Identities <cha-c05-sec-l1>

Throughout Chapters 5--6, we use the $2 pi$-normalized Euclidean Fourier transform fixed
in #link(<cha-sec-notation>, [the standing notation]), writing $x dot xi = sum_(j = 1)^n x_j xi_j$ for the Euclidean inner
product on $RR^n$ and $dif x$ for Lebesgue measure on $RR^n$.

#definition([Fourier transform on $L^1 (RR^n)$])[
  For $f in L^1 (RR^n)$, its *Fourier transform* $hat(f) : RR^n -> CC$ (also written $cal(F) f$) is defined for every
  frequency $xi in RR^n$ by
  $ hat(f)(xi) = integral_(RR^n) f(x) e^(-2 pi i x dot xi) dif x. $
  The *inverse Fourier transform* kernel carries the opposite phase sign:
  $ caron(g)(x) = integral_(RR^n) g(xi) e^(2 pi i x dot xi) dif xi. $
] <cha-c05-def-ft>

Because $|e^(-2 pi i x dot xi)| = 1$, the hypothesis $f in L^1 (RR^n)$ makes the integral
converge absolutely at every $xi in RR^n$ and eliminates normalization prefactors from
inversion and Plancherel. Before proving general theorems, compute the transform of the
simplest compactly supported step function.

#example("A box indicator has a non-integrable transform")[
  Let $f = bold(1)_([-1, 1])$ on $RR$. For $xi = 0$, $hat(f)(0) = integral_(-1)^1 dif x = 2$.
  For $xi != 0$,
  $ hat(f)(xi) = integral_(-1)^1 e^(-2 pi i x xi) dif x = (e^(2 pi i xi) - e^(-2 pi i xi)) / (2 pi i xi) = sin(2 pi xi) / (pi xi). $
  More generally, for a coordinate box $Q = product_(j = 1)^n [a_j, b_j] subset RR^n$,
  #part-ref(<ra-extB-thm-product>, [product integration]) factors
  $ cal(F)(bold(1)_Q)(xi) = product_(j = 1)^n (e^(-2 pi i a_j xi_j) - e^(-2 pi i b_j xi_j)) / (2 pi i xi_j), $
  where the $j$th factor equals $b_j - a_j$ when $xi_j = 0$. Notice already in $1$D that
  $cal(F)(bold(1)_([-1, 1]))(xi) -> 0$ as $|xi| -> infinity$, yet on each interval
  $[k + 1/8, k + 3/8]$ ($k >= 1$) we have $|sin(2 pi xi)| >= 1 / sqrt(2)$, so
  $ integral_RR |hat(f)(xi)| dif xi >= sum_(k = 1)^infinity 1 / (4 pi sqrt(2) (k + 1)) = infinity. $
  Hence $f in L^1 (RR)$ does *not* imply $hat(f) in L^1 (RR)$: the naive inverse integral
  for $hat(f)$ fails to converge absolutely.
] <cha-c05-ex-box>

Despite failing integrability in general, $hat(f)$ is always bounded, uniformly
continuous, and decaying at infinity whenever $f in L^1 (RR^n)$.

#lemma([The transform of an $L^1$ function is bounded and uniformly continuous])[
  For every $f in L^1 (RR^n)$, $|hat(f)(xi)| <= norm(f)_1$ for all $xi in RR^n$, and
  $hat(f)$ is uniformly continuous on $RR^n$.
] <cha-c05-lem-bounded-cont>

#proof[
  Taking absolute values inside @cha-c05-def-ft gives
  $ |hat(f)(xi)| <= integral_(RR^n) |f(x)| |e^(-2 pi i x dot xi)| dif x = norm(f)_1. $
  For any
  $xi, h in RR^n$,
  $ |hat(f)(xi + h) - hat(f)(xi)| <= integral_(RR^n) |f(x)| |e^(-2 pi i x dot h) - 1| dif x. $
  The right-hand side is independent of $xi$, its integrand tends pointwise to $0$ as
  $h -> 0$, and it is dominated by $2 |f(x)| in L^1 (RR^n)$. By
  #part-ref(<ra-u06-thm-dct>, [the dominated convergence theorem]), the integral tends to
  $0$ as $h -> 0$, proving uniform continuity.
]

Extending the decay seen in @cha-c05-ex-box from box indicators to arbitrary $L^1$
functions yields the Euclidean Riemann--Lebesgue lemma.

#theorem("Riemann\u{2013}Lebesgue lemma")[
  For every $f in L^1 (RR^n)$, $hat(f) in C_0 (RR^n)$, meaning $hat(f)$ is continuous and
  $ lim_(|xi| -> infinity) hat(f)(xi) = 0. $
] <cha-c05-thm-riemann-lebesgue>

*Proof strategy.* Explicit integration gives $|cal(F)(bold(1)_Q)(xi)| -> 0$ as $|xi| -> infinity$
for every coordinate box $Q$. Approximating an arbitrary $f in L^1 (RR^n)$ by a finite
linear combination $g$ of box indicators via simple-function density and product outer
measure transfers uniform decay from $hat(g)$ to $hat(f)$ via
$norm(hat(f) - hat(g))_infinity <= norm(f - g)_1$.

#proof[
  Continuity of $hat(f)$ holds by @cha-c05-lem-bounded-cont. First let
  $Q = product_(j = 1)^n [a_j, b_j]$ be a bounded box. By @cha-c05-ex-box, the $j$th factor
  of $cal(F)(bold(1)_Q)(xi)$ is bounded by $b_j - a_j$ everywhere and by $1 / (pi |xi_j|)$
  when $xi_j != 0$. For any $xi != 0$, some coordinate satisfies $|xi_j| >= abs(xi) / sqrt(n)$,
  giving
  $ |cal(F)(bold(1)_Q)(xi)| <= (sqrt(n) / (pi |xi|)) product_(k != j) (b_k - a_k) -> 0 quad (|xi| -> infinity). $
  By linearity, $lim_(|xi| -> infinity) hat(g)(xi) = 0$ for every finite linear combination
  $g$ of indicators of bounded coordinate boxes.

  Now let $f in L^1 (RR^n)$ and fix $epsilon > 0$. By #part-ref(<ra-u07-thm-simple-density>,
  [simple-function density]) and dominated convergence on $B_R = {|x| < R}$, there is a
  simple function $s = sum_(m = 1)^M c_m bold(1)_(E_m)$ supported inside a bounded ball
  with $norm(f - s)_1 < epsilon / 4$. Covering each bounded measurable set $E_m$ by
  countably many open coordinate boxes whose total volume is within $delta$ of $|E_m|$
  (#part-ref(<ra-extB-def-outer>, [outer measure]) and #part-ref(<ra-extB-thm-product>,
  [product measure])), keeping a finite subcollection approximates $bold(1)_(E_m)$ in
  $L^1 (RR^n)$ by a finite union of open boxes. Subdividing along the box faces writes
  its indicator, up to a null set, as a finite sum of indicators of disjoint half-open boxes.
  there is a finite linear combination $g$ of box indicators with
  $norm(s - g)_1 < epsilon / 4$, hence $norm(f - g)_1 < epsilon / 2$. By
  @cha-c05-lem-bounded-cont, $norm(hat(f) - hat(g))_infinity <= norm(f - g)_1 < epsilon / 2$.
  Choosing $R_0$ so that $|hat(g)(xi)| < epsilon / 2$ for all $|xi| > R_0$ gives
  $|hat(f)(xi)| < epsilon$ for $|xi| > R_0$.
]

Next, we record how the Euclidean symmetries---translation, modulation, dilation, and
convolution---interact with @cha-c05-def-ft.

#lemma("Translation, modulation, dilation, and convolution")[
  Let $f, g in L^1 (RR^n)$, $a, eta in RR^n$, and $r in RR without {0}$. Then:
  + *(Translation and modulation)* Writing $tau_a f(x) = f(x - a)$ and
    $M_eta f(x) = e^(2 pi i x dot eta) f(x)$,
    $ hat(tau_a f)(xi) = e^(-2 pi i a dot xi) hat(f)(xi) quad "and" quad hat(M_eta f)(xi) = hat(f)(xi - eta). $
  + *(Dilation)* Writing $D_r f(x) = f(r x)$,
    $ hat(D_r f)(xi) = |r|^(-n) hat(f)(xi / r). $
  + *(Convolution)* The convolution $(f * g)(x) = integral_(RR^n) f(x - y) g(y) dif y$ is
    well-defined for almost every $x in RR^n$, lies in $L^1 (RR^n)$ with
    $norm(f * g)_1 <= norm(f)_1 norm(g)_1$, and satisfies
    $ hat(f * g)(xi) = hat(f)(xi) hat(g)(xi). $
] <cha-c05-lem-algebra>

#proof[
  For translation, substituting $u = x - a$ ($dif u = dif x$) gives
  $ hat(tau_a f)(xi) = integral f(u) e^(-2 pi i (u + a) dot xi) dif u = e^(-2 pi i a dot xi) hat(f)(xi). $
  Modulation is immediate from $e^(2 pi i x dot eta) e^(-2 pi i x dot xi) = e^(-2 pi i x dot (xi - eta))$.
  For dilation, substituting $u = r x$ gives $dif u = |r|^n dif x$, so
  $ hat(D_r f)(xi) = |r|^(-n) integral f(u) e^(-2 pi i u dot (xi / r)) dif u = |r|^(-n) hat(f)(xi / r). $

  For convolution, #part-ref(<ra-u06-thm-tonelli>, [Tonelli's theorem]) and translation
  invariance of Lebesgue measure give
  $ integral_(RR^n) (integral_(RR^n) |f(x - y)| |g(y)| dif y) dif x = integral_(RR^n) |g(y)| norm(f)_1 dif y = norm(f)_1 norm(g)_1 < infinity. $
  Thus $x |-> (f * g)(x)$ is finite almost everywhere and lies in $L^1 (RR^n)$ with
  $norm(f * g)_1 <= norm(f)_1 norm(g)_1$. Applying #part-ref(<ra-u06-thm-fubini>, [Fubini's
  theorem]) to $f(x - y) g(y) e^(-2 pi i x dot xi)$ and substituting $u = x - y$ in the
  inner integral yields
  $
    hat(f * g)(xi)
    &= integral_(RR^n) g(y) e^(-2 pi i y dot xi) (integral_(RR^n) f(x - y) e^(-2 pi i (x - y) dot xi) dif x) dif y \
    &= hat(f)(xi) hat(g)(xi).
  $
]

The Gaussian $e^(-pi |x|^2)$ is an exact eigenfunction of the Fourier transform and will
serve as our smoothing regularizer for Fourier inversion.

#example("The Gaussian is a fixed point")[
  In dimension $1$, set $g(x) = e^(-pi x^2)$. Squaring the integral and switching to polar
  coordinates via Tonelli gives
  $ (integral_(-infinity)^infinity e^(-pi x^2) dif x)^2 = integral_0^(2 pi) integral_0^infinity e^(-pi r^2) r dif r dif theta = 2 pi dot 1 / (2 pi) = 1, $
  so $hat(g)(0) = integral_RR e^(-pi x^2) dif x = 1$. Since $|2 pi x e^(-pi x^2)| in L^1 (RR)$
  dominates the difference quotients in $xi$, differentiating under the integral and
  integrating by parts (using $g'(x) = -2 pi x g(x)$) yield
  $
    hat(g)'(xi)
    &= integral_(-infinity)^infinity (-2 pi i x) e^(-pi x^2) e^(-2 pi i x xi) dif x \
    &= i integral_(-infinity)^infinity (dif / (dif x) e^(-pi x^2)) e^(-2 pi i x xi) dif x \
    &= -i integral_(-infinity)^infinity e^(-pi x^2) (-2 pi i xi) e^(-2 pi i x xi) dif x = -2 pi xi hat(g)(xi).
  $
  Hence $(d / (dif xi))(e^(pi xi^2) hat(g)(xi)) = 0$, and $hat(g)(0) = 1$ gives
  $hat(g)(xi) = e^(-pi xi^2)$. In $RR^n$, $e^(-pi |x|^2) = product_(j = 1)^n e^(-pi x_j^2)$,
  so Fubini gives $cal(F)(e^(-pi |dot|^2))(xi) = e^(-pi |xi|^2)$.
] <cha-c05-ex-gaussian>

== Approximate Identities, Mollifiers, and Density in $L^2$ <cha-c05-sec-approx>

Because convolution turns rough functions into smoother ones while preserving mass, a
rescaled family of unit-mass kernels recovers $f$ as the scale $epsilon -> 0$, just as
Fej#("\u{00E9}")r's kernel recovered periodic continuous functions in @cha-c04.

#definition("Approximate identity")[
  Let $phi in L^1 (RR^n)$ satisfy $integral_(RR^n) phi(x) dif x = 1$. For $epsilon > 0$,
  define the $L^1$-rescaled family
  $ phi_epsilon (x) = epsilon^(-n) phi(x / epsilon). $
  Because changing variables $x = epsilon z$ preserves $integral_(RR^n) phi_epsilon (x) dif x = 1$
  and concentrates mass near $0$ (in the sense that
  $ integral_(|x| > delta) |phi_epsilon (x)| dif x = integral_(|z| > delta / epsilon) |phi(z)| dif z -> 0 quad (epsilon -> 0) $
  for every fixed $delta > 0$), $(phi_epsilon)_(epsilon > 0)$ is called an
  *approximate identity*. Positivity ($phi >= 0$) ensures $norm(phi_epsilon)_1 = 1$.
] <cha-c05-def-approx-id>

#example("Gaussian and smooth bump kernels")[
  + *Gaussian heat kernel:* By @cha-c05-ex-gaussian, $phi(x) = e^(-pi |x|^2)$ satisfies
    $phi >= 0$ and $integral_(RR^n) phi = 1$, giving $phi_epsilon (x) = epsilon^(-n) e^(-pi abs(x)^2 / epsilon^2)$
    with Fourier transform $hat(phi_epsilon)(xi) = e^(-pi epsilon^2 |xi|^2)$ (@cha-c05-lem-algebra).
  + *Compactly supported smooth mollifier:* Setting $eta_0 (x) = exp(-1 / (1 - |x|^2))$ for
    $|x| < 1$ and $0$ for $|x| >= 1$ produces a nonnegative $C_c^infinity (RR^n)$ function;
    normalizing $rho(x) = (eta_0 (x)) / (integral_(RR^n) eta_0 (y) dif y)$ yields a unit-mass
    smooth mollifier supported in the closed unit ball $overline(B_1)$.
] <cha-c05-ex-mollifiers>

#theorem("Approximation at a uniformly continuous function")[
  If $f : RR^n -> CC$ is bounded and uniformly continuous and $phi >= 0$ generates an
  approximate identity (@cha-c05-def-approx-id), then $phi_epsilon * f -> f$ uniformly on
  $RR^n$ as $epsilon -> 0^+$.
] <cha-c05-thm-approx-uc>

#proof[
  Fix $eta > 0$ and pick $delta > 0$ so that $|y| < delta$ implies
  $|f(x - y) - f(x)| < eta / 2$ for all $x in RR^n$. Using $integral phi_epsilon (y) dif y = 1$
  and $phi_epsilon >= 0$,
  $
    |(phi_epsilon * f)(x) - f(x)|
    &<= integral_(|y| < delta) phi_epsilon (y) |f(x - y) - f(x)| dif y \
    &quad + integral_(|y| >= delta) phi_epsilon (y) |f(x - y) - f(x)| dif y \
    &<= eta / 2 + 2 norm(f)_infinity integral_(|z| >= delta / epsilon) phi(z) dif z.
  $
  Because $phi in L^1 (RR^n)$, dominated convergence sends
  $integral_(|z| >= delta / epsilon) phi(z) dif z -> 0$ as $epsilon -> 0^+$, making the second
  term $< eta / 2$ uniformly in $x$ for all sufficiently small $epsilon > 0$.
]

#recall("Lebesgue spaces and Riesz\u{2013}Fischer completeness")[
  By #part-ref(<ra-u07-def-lp>, [Part VI, Chapter 9]), $L^2 (RR^n)$ is the Hilbert space
  of complex-valued square-integrable functions modulo almost-everywhere equality, and by
  #part-ref(<ra-u07-thm-riesz-fischer>, [the Riesz--Fischer theorem]) $L^2 (RR^n)$ is
  complete.
]

#reference-note[
  For any $1 <= p < infinity$, translations are continuous in $L^p (RR^n)$ and
  $phi_epsilon * f -> f$ in $L^p (RR^n)$ for $f in L^p (RR^n)$ and a nonnegative
  approximate identity. The $p = 2$ translation estimate and smooth density consequence
  needed for Plancherel are proved below; the general $L^p$ results appear in Melrose,
  MIT 18.155, #("\u{00A7}")8.
]

#lemma([Translation continuity in $L^2$], numbering: none)[
  For every $f in L^2 (RR^n)$, $lim_(h -> 0) norm(f(dot - h) - f)_2 = 0$.
] <cha-c05-l2-translation>

#proof[
  First we show $C_c (RR^n)$ is dense in $L^2 (RR^n)$. Given $f in L^2 (RR^n)$ and
  $eta > 0$, truncating to a large ball and approximating by a simple function
  (#part-ref(<ra-u07-thm-simple-density>, [Part VI, Chapter 9])) reduces to approximating
  the indicator $bold(1)_E$ of a bounded measurable set $E subset B_R$ in $L^2$.
  If $|E| = 0$, its indicator already equals $0$ in $L^2$, so assume $|E| > 0$. By
  #part-ref(<ra-extB-def-outer>, [outer measure]) and #part-ref(<ra-extB-thm-product>,
  [product measure]), choose a countable open-box cover of $E$ with union $V$ of measure
  less than $|E| + delta / 2$. Intersect every box with the open box $(-R-1,R+1)^n$.
  The resulting boxes still cover $E$, and their finite unions increase to a union of
  measure at most $|V|$. A sufficiently large finite union $U = union.big_(k=1)^M Q_k$ then
  satisfies $|E triangle U| < delta$. Now shrink each $Q_k$ slightly to a
  closed box $K_k subset Q_k$ so that $K = union.big_(k=1)^M K_k subset U$ is compact and
  $|U without K| < delta$. Define the continuous cutoff
  $ q(x) = (op("dist")(x, U^c)) / (op("dist")(x, K) + op("dist")(x, U^c)), $
  which satisfies $0 <= q <= 1$, $q = 1$ on $K$, and $q = 0$ outside $U$, so $q in C_c (RR^n)$
  and $norm(bold(1)_E - q)_2^2 <= |E triangle U| + |U without K| < 2 delta$. Choosing
  $delta$ small yields $g in C_c (RR^n)$ with $norm(f - g)_2 < eta / 3$.

  For $g in C_c (RR^n)$ supported in $overline(B_R)$, all translates $g(dot - h)$ with
  $|h| <= 1$ are supported in $overline(B_(R + 1))$. By uniform continuity of $g$ on
  $overline(B_(R + 1))$, $norm(g(dot - h) - g)_2^2 <= |B_(R + 1)| sup_x |g(x - h) - g(x)|^2 -> 0$
  as $h -> 0$. Since translation preserves the $L^2$ norm,
  $
    norm(f(dot - h) - f)_2
    &<= norm(f(dot - h) - g(dot - h))_2 + norm(g(dot - h) - g)_2 + norm(g - f)_2 \
    &= 2 norm(f - g)_2 + norm(g(dot - h) - g)_2 < eta
  $
  for all sufficiently small $h$.
]

#theorem([Density of smooth functions in $L^2$], numbering: none)[
  For every $n >= 1$, $C_c^infinity (RR^n)$ is dense in $L^2 (RR^n)$. Consequently, the
  Schwartz space $S(RR^n)$ (defined in @cha-c05-def-schwartz) is dense in $L^2 (RR^n)$.
] <cha-c05-l2-density>

*Proof strategy.* Truncate $f in L^2 (RR^n)$ to a large ball $B_R$ so the tail is small,
then smooth $f_R = f bold(1)_(B_R)$ by convolving with a compactly supported $C_c^infinity$
mollifier $rho_epsilon$. Bound the smoothing error in $L^2$ using Jensen's inequality
and Tonelli's theorem to reduce directly to #link(<cha-c05-l2-translation>, [the $L^2$ translation-continuity lemma]).

#proof[
  Fix $f in L^2 (RR^n)$ and $eta > 0$. Setting $f_R = f bold(1)_(B_R)$, dominated
  convergence gives $norm(f - f_R)_2 -> 0$ as $R -> infinity$, so pick $R > 0$ with
  $norm(f - f_R)_2 < eta / 2$. Let $rho in C_c^infinity (RR^n)$ be the nonnegative unit-mass
  mollifier from @cha-c05-ex-mollifiers, and put $rho_epsilon (x) = epsilon^(-n) rho(x / epsilon)$,
  supported in $overline(B_epsilon)$. Because $f_R in L^1 (RR^n)$ by Cauchy--Schwarz on $B_R$, the
  convolution $g_(R, epsilon) = rho_epsilon * f_R$ is well-defined everywhere and supported
  in the compact ball $overline(B_(R + epsilon))$. Because $rho_epsilon$ and all its
  derivatives are bounded and compactly supported, dominated convergence allows
  differentiating under the integral sign:
  $ partial^alpha g_(R, epsilon) (x) = integral_(RR^n) partial^alpha rho_epsilon (x - y) f_R (y) dif y = ((partial^alpha rho_epsilon) * f_R)(x), $
  so $g_(R, epsilon) in C_c^infinity (RR^n)$.

  Since $rho_epsilon (y) dif y$ is a probability measure ($rho_epsilon >= 0$,
  $integral rho_epsilon = 1$), applying Cauchy--Schwarz to
  $ g_(R, epsilon)(x) - f_R (x) = integral_(RR^n) sqrt(rho_epsilon (y)) dot sqrt(rho_epsilon (y)) (f_R (x - y) - f_R (x)) dif y $
  gives
  $ |g_(R, epsilon)(x) - f_R (x)|^2 <= integral_(RR^n) rho_epsilon (y) |f_R (x - y) - f_R (x)|^2 dif y. $
  Integrating over $x in RR^n$ and exchanging integrals via Tonelli's theorem yields
  $
    norm(g_(R, epsilon) - f_R)_2^2
    &<= integral_(|y| <= epsilon) rho_epsilon (y) norm(f_R (dot - y) - f_R)_2^2 dif y \
    &<= sup_(|y| <= epsilon) norm(f_R (dot - y) - f_R)_2^2 -> 0 quad (epsilon -> 0^+),
  $
  by #link(<cha-c05-l2-translation>, [the $L^2$ translation-continuity lemma]). Choosing $epsilon > 0$ so that
  $norm(g_(R, epsilon) - f_R)_2 < eta / 2$, the triangle inequality gives
  $norm(f - g_(R, epsilon))_2 < eta$. Since $C_c^infinity (RR^n) subset S(RR^n)$, $S(RR^n)$
  is dense in $L^2 (RR^n)$ as well.
]

#reference-note[
  Truncation and mollification supply the $L^2 (RR^n)$ density needed for Plancherel below.
  For smooth approximation in higher-order and bounded-domain Sobolev spaces, see Evans,
  *Partial Differential Equations*, 2nd ed., Chapter 5, #("\u{00A7}")#("\u{00A7}")5.3.1--5.3.2.
]

== Schwartz Functions, Fourier Inversion, and Plancherel <cha-c05-sec-schwartz>

As @cha-c05-ex-box showed, $L^1 (RR^n)$ is not preserved by the Fourier transform. We
therefore introduce a smaller class of smooth functions that decay faster than every
polynomial---even after applying derivatives of arbitrary order.

#definition("Schwartz space")[
  The *Schwartz space* $S(RR^n)$ consists of all $C^infinity$ functions $f : RR^n -> CC$
  for which every *Schwartz seminorm*
  $ p_(alpha, beta) (f) = sup_(x in RR^n) |x^alpha partial^beta f(x)| $
  is finite:
  $ S(RR^n) = { f in C^infinity (RR^n) : forall alpha, beta in NN^n, p_(alpha, beta) (f) < infinity }, $
  where $alpha, beta in NN^n$, $x^alpha = x_1^(alpha_1) dots.c x_n^(alpha_n)$, and
  $partial^beta = partial_1^(beta_1) dots.c partial_n^(beta_n)$.
] <cha-c05-def-schwartz>

#example("Schwartz versus non-Schwartz functions")[
  + Every $f in C_c^infinity (RR^n)$ (such as the bump $rho$ in @cha-c05-ex-mollifiers) lies
    in $S(RR^n)$, as does the Gaussian $e^(-pi |x|^2)$ (since any polynomial times
    $e^(-pi |x|^2)$ is bounded on $RR^n$).
  + The smooth rational function $f(x) = (1 + |x|^2)^(-1)$ is $C^infinity$ and vanishes at
    infinity, yet fails $sup_x |x_1^3 f(x)| < infinity$, so $f in.not S(RR^n)$.
  + The rapidly decaying continuous function $g(x) = e^(-|x|)$ on $RR$ fails smoothness at
    $x = 0$, while $max(1 - |x|, 0)$ has compact support yet lacks a derivative at $0, plus.minus 1$;
    neither belongs to $S(RR)$.
] <cha-c05-ex-schwartz>

The next proposition explains why $S(RR^n)$ is the ideal domain for Fourier analysis:
Schwartz functions lie in every $L^p (RR^n)$, and the Fourier transform maps $S(RR^n)$
continuously into itself while exchanging derivatives for monomial factors.

#proposition("Algebraic and analytic invariance of Schwartz space")[
  Let $f in S(RR^n)$. Then:
  + For every $1 <= p <= infinity$, $f in L^p (RR^n)$ and in particular $S(RR^n) subset L^1 (RR^n) inter L^2 (RR^n)$.
  + For every multi-index $alpha, beta in NN^n$,
    $ hat(partial^beta f)(xi) = (2 pi i xi)^beta hat(f)(xi) quad "and" quad partial_xi^alpha hat(f)(xi) = cal(F)((-2 pi i x)^alpha f)(xi). $
  + $hat(f) in S(RR^n)$, and for every $alpha, beta in NN^n$ there exist $N in NN$ and
    $C >= 0$ depending only on $alpha, beta, n$ (independent of $f$) such that
    $ p_(alpha, beta) (hat(f)) <= C sum_(|gamma| + |delta| <= N) p_(gamma, delta) (f). $
] <cha-c05-prop-schwartz-invariance>

#proof[
  For (1), taking $alpha = 0$ gives $|f(x)| <= p_(0,0) (f)$, and expanding $(1 + |x|^2)^n$
  bounds $(1 + |x|^2)^n |f(x)|$ by a finite sum of monomial seminorms $p_(alpha, 0) (f)$, so
  $|f(x)| <= C_f (1 + |x|^2)^(-n)$. Since $1 + |x|^2 >= 1 + x_j^2$ for every $1 <= j <= n$,
  multiplying across $j$ yields $(1 + |x|^2)^n >= product_(j = 1)^n (1 + x_j^2)$. Taking
  reciprocals gives $(1 + |x|^2)^(-n) <= product_(j = 1)^n (1 + x_j^2)^(-1) in L^1 (RR^n)$ by
  Tonelli, so $f in L^1 (RR^n) inter L^infinity (RR^n)$ and hence $f in L^p (RR^n)$ for
  all $1 <= p <= infinity$ since $|f|^p <= norm(f)_infinity^(p - 1) |f|$.

  For (2), applying integration by parts in $x_j$ on $[-R, R]$ drops boundary terms as
  $R -> infinity$ because $f$ and its derivatives decay faster than $(1 + |x|^2)^(-n)$,
  yielding $hat(partial_j f)(xi) = 2 pi i xi_j hat(f)(xi)$; iterating gives
  $hat(partial^beta f)(xi) = (2 pi i xi)^beta hat(f)(xi)$. Likewise, since
  $|x^alpha f(x)| in L^1 (RR^n)$, differentiating under the integral sign is justified by
  dominated convergence, giving $partial_xi^alpha hat(f)(xi) = cal(F)((-2 pi i x)^alpha f)(xi)$.

  For (3), combining the two rules in (2) shows that
  $ (2 pi i xi)^beta partial_xi^alpha hat(f)(xi) = cal(F)(partial_x^beta ((-2 pi i x)^alpha f))(xi). $
  By Leibniz's rule, $partial_x^beta ((-2 pi i x)^alpha f)$ is a finite linear combination
  of terms $x^gamma partial_x^delta f$, whose $L^1$ norms are bounded by
  $norm((1 + |x|^2)^(-n))_1$ times finitely many seminorms of $f$. Taking the $L^infinity$
  bound (@cha-c05-lem-bounded-cont) establishes that $p_(beta, alpha) (hat(f))$ is finite
  and controlled by finitely many seminorms of $f$.
]

A symmetric pairing identity for $L^1$ functions lets us swap the hat from one factor to
the other and lies behind both Schwartz inversion and distributional duality in @cha-c06.

#lemma("Fubini multiplication identity")[
  For all $f, g in L^1 (RR^n)$,
  $ integral_(RR^n) hat(f)(xi) g(xi) dif xi = integral_(RR^n) f(x) hat(g)(x) dif x. $
] <cha-c05-lem-fubini-pairing>

#proof[
  Since $(x, xi) |-> f(x) g(xi) e^(-2 pi i x dot xi)$ has modulus $|f(x)| |g(xi)|$, whose
  double integral is $norm(f)_1 norm(g)_1 < infinity$, #part-ref(<ra-u06-thm-fubini>,
  [Fubini's theorem]) exchanges the $x$ and $xi$ integrals directly.
]

#theorem("Fourier inversion for Schwartz functions")[
  For every $f in S(RR^n)$ and every $x in RR^n$,
  $ f(x) = integral_(RR^n) hat(f)(xi) e^(2 pi i x dot xi) dif xi. $
  Moreover, the inverse integral operator $caron(g)(x) = integral_(RR^n) g(xi) e^(2 pi i x dot xi) dif xi$
  is the two-sided inverse of the Fourier transform on $S(RR^n)$.
] <cha-c05-thm-inversion>

*Proof strategy.* Multiply $hat(f)(xi)$ by a Gaussian cutoff $e^(-pi epsilon^2 |xi|^2)$ and
shift by $x$ so that @cha-c05-lem-fubini-pairing swaps the Fourier transform onto the
Gaussian. Using @cha-c05-ex-gaussian and @cha-c05-lem-algebra turns this regularized
integral into convolution with the Gaussian approximate identity, which converges to
$f(x)$ by @cha-c05-thm-approx-uc while dominated convergence removes the cutoff on the
frequency side.

#proof[
  Fix $f in S(RR^n)$, $x in RR^n$, and $epsilon > 0$. Set
  $g_epsilon (xi) = e^(2 pi i x dot xi) e^(-pi epsilon^2 |xi|^2) in S(RR^n)$ and define
  $ I_epsilon (x) = integral_(RR^n) hat(f)(xi) e^(2 pi i x dot xi) e^(-pi epsilon^2 |xi|^2) dif xi = integral_(RR^n) hat(f)(xi) g_epsilon (xi) dif xi. $
  By @cha-c05-ex-gaussian and @cha-c05-lem-algebra (modulation and dilation),
  $hat(g_epsilon)(y) = epsilon^(-n) e^(-pi abs(y - x)^2 / epsilon^2) = phi_epsilon (x - y)$,
  where $phi_epsilon$ is the Gaussian approximate identity of @cha-c05-ex-mollifiers.
  Applying @cha-c05-lem-fubini-pairing therefore gives
  $ I_epsilon (x) = integral_(RR^n) f(y) phi_epsilon (x - y) dif y = (phi_epsilon * f)(x). $
  Because $f in S(RR^n)$ is bounded and uniformly continuous, @cha-c05-thm-approx-uc
  gives $I_epsilon (x) -> f(x)$ as $epsilon -> 0^+$. On the other hand,
  $|hat(f)(xi) e^(2 pi i x dot xi) e^(-pi epsilon^2 |xi|^2)| <= |hat(f)(xi)| in L^1 (RR^n)$
  (@cha-c05-prop-schwartz-invariance), so dominated convergence gives
  $I_epsilon (x) -> integral_(RR^n) hat(f)(xi) e^(2 pi i x dot xi) dif xi$. Equating the
  two limits proves $caron(g) = f$ for $g = hat(f)$.

  For the reverse composition, note that $caron(g)(x) = hat(g)(-x)$. Using the reflection
  identity $cal(F)(h(-dot))(xi) = hat(h)(-xi)$ (from $u = -x$ in @cha-c05-def-ft) and the
  inversion formula just proved for $h(x) = g(-x)$ gives
  $ cal(F)(caron(g))(xi) = cal(F)(hat(g)(-dot))(xi) = cal(F)(hat(g))(-xi) = g(xi). $
]

#theorem("Plancherel identity for Schwartz functions")[
  For all $f, g in S(RR^n)$,
  $ integral_(RR^n) f(x) overline(g(x)) dif x = integral_(RR^n) hat(f)(xi) overline(hat(g)(xi)) dif xi. $
  In particular, $norm(f)_2 = norm(hat(f))_2$.
] <cha-c05-thm-plancherel-schwartz>

#proof[
  Set $h(xi) = overline(hat(g)(xi)) in S(RR^n)$. Taking the complex conjugate of the
  inversion formula $g(x) = integral_(RR^n) hat(g)(xi) e^(2 pi i x dot xi) dif xi$
  (@cha-c05-thm-inversion) gives
  $ overline(g(x)) = integral_(RR^n) overline(hat(g)(xi)) e^(-2 pi i x dot xi) dif xi = hat(h)(x). $
  Applying @cha-c05-lem-fubini-pairing to $f$ and $h$ therefore yields
  $ integral_(RR^n) f(x) overline(g(x)) dif x = integral_(RR^n) f(x) hat(h)(x) dif x = integral_(RR^n) hat(f)(xi) overline(hat(g)(xi)) dif xi. $
  Setting $g = f$ gives $norm(f)_2^2 = norm(hat(f))_2^2$.
]

Density of $S(RR^n)$ in $L^2 (RR^n)$ and completeness of $L^2 (RR^n)$ extend the
Fourier transform uniquely from $S(RR^n)$ to a unitary operator on $L^2 (RR^n)$.

#theorem([Plancherel theorem on $L^2$])[
  The Fourier transform on $S(RR^n)$ extends uniquely to a bounded linear operator
  $cal(F) : L^2 (RR^n) -> L^2 (RR^n)$ that is unitary:
  $ lr(chevron.l cal(F) f, cal(F) g chevron.r)_(L^2) = lr(chevron.l f, g chevron.r)_(L^2) quad "and" quad norm(cal(F) f)_2 = norm(f)_2. $
  Likewise, the inverse transform $g |-> caron(g)$ on $S(RR^n)$ extends uniquely to
$cal(F)^(-1)$ on $L^2 (RR^n)$, and $cal(F)$ agrees with the integral @cha-c05-def-ft
  whenever $f in L^1 (RR^n) inter L^2 (RR^n)$.
] <cha-c05-thm-plancherel-l2>

*Proof strategy.* Because $S(RR^n)$ is dense in $L^2 (RR^n)$ (#link(<cha-c05-l2-density>, [the $L^2$ smooth-density theorem])) and
the Fourier transform preserves the $L^2$ norm on $S(RR^n)$ (@cha-c05-thm-plancherel-schwartz),
any $L^2$-approximating sequence $(f_k) subset S(RR^n)$ maps to a Cauchy sequence
$(hat(f)_k)$ in $L^2 (RR^n)$. Completeness of $L^2 (RR^n)$ defines the extension uniquely
and passes both the inner-product identity and the two-sided inverse relations to the
limit.

#proof[
  Let $f in L^2 (RR^n)$. By #link(<cha-c05-l2-density>, [the $L^2$ smooth-density theorem]), choose a sequence $(f_k) subset S(RR^n)$
  with $norm(f_k - f)_2 -> 0$. Since $(f_k)$ is Cauchy in $L^2 (RR^n)$ and
  $norm(hat(f)_k - hat(f)_m)_2 = norm(f_k - f_m)_2$ by @cha-c05-thm-plancherel-schwartz,
  $(hat(f)_k)$ is Cauchy in $L^2 (RR^n)$. By completeness of $L^2 (RR^n)$
  (#part-ref(<ra-u07-thm-riesz-fischer>, [Riesz--Fischer])), $hat(f)_k$ converges in $L^2$
  to a limit $cal(F) f in L^2 (RR^n)$. If $(tilde(f)_k) subset S(RR^n)$ also converges to
  $f$, then $norm(hat(f)_k - cal(F) tilde(f)_k)_2 = norm(f_k - tilde(f)_k)_2 -> 0$, so
  $cal(F) f$ is independent of the approximating sequence.

  Passing to the limit along $f_k -> f$ and $g_k -> g$ in $S(RR^n)$ preserves linearity,
  $norm(cal(F) f)_2 = norm(f)_2$, and the Parseval identity
  $lr(chevron.l cal(F) f, cal(F) g chevron.r) = lr(chevron.l f, g chevron.r)$, and makes
  $cal(F)$ the unique continuous extension from $S(RR^n)$. Since $g |-> caron(g)$ is also
  an $L^2$-isometry on $S(RR^n)$ (being $cal(F) g(-dot)$), it extends uniquely to a
  bounded linear map $cal(F)_*$ on $L^2 (RR^n)$ satisfying
  $cal(F)_* (cal(F) f) = f$ and $cal(F) (cal(F)_* g) = g$ on the dense subspace $S(RR^n)$
  (@cha-c05-thm-inversion), hence on all of $L^2 (RR^n)$ by continuity. Thus $cal(F)$ is
  unitary with inverse $cal(F)_*$.

  Finally, if $f in L^1 (RR^n) inter L^2 (RR^n)$, let $f_k = rho_(1/k) * (f bold(1)_(B_k)) in C_c^infinity (RR^n) subset S(RR^n)$
  (as in #link(<cha-c05-l2-density>, [the $L^2$ smooth-density theorem])), which also converges to $f$ in $L^1 (RR^n)$ (by the
  same Tonelli/translation bound with $p = 1$). Then $hat(f)_k -> hat(f)$ uniformly on
  $RR^n$ by @cha-c05-lem-bounded-cont and $hat(f)_k -> cal(F) f$ in $L^2 (RR^n)$. On any
  ball $B_R$ ($R in NN$), the triangle inequality gives
  $
    norm((cal(F) f - hat(f)) bold(1)_(B_R))_2
    &<= norm(cal(F) f - hat(f)_k)_2 + |B_R|^(1 / 2) norm(hat(f)_k - hat(f))_infinity -> 0 quad (k -> infinity),
  $
  so $cal(F) f = hat(f)$ almost everywhere on each $B_R$; taking the countable union
  $RR^n = union.big_(R = 1)^infinity B_R$ yields $cal(F) f = hat(f)$ almost everywhere.
]

#reference-note[
  A separate classical criterion asserts: if $f in L^1 (RR^n)$ *and* $hat(f) in L^1 (RR^n)$,
  then the inverse integral $integral_(RR^n) hat(f)(xi) e^(2 pi i x dot xi) dif xi$
  converges absolutely and equals $f(x)$ almost everywhere (and everywhere $f$ is
  continuous). Unlike @cha-c05-thm-inversion, this $L^1$ criterion requires no derivatives
  of $f$, relying instead on both $f$ and $hat(f)$ being integrable; see Stroock,
  MIT RES.18-015, lecture 8, and Melrose, MIT 18.155, #("\u{00A7}")9.
]

#example([Revisiting the box indicator under $L^2$ Plancherel])[
  For $f = bold(1)_([-1, 1]) in L^1 (RR) inter L^2 (RR)$, @cha-c05-ex-box gave
  $hat(f)(xi) = sin(2 pi xi) / (pi xi) in.not L^1 (RR)$, so $L^1$ inversion does not apply
  as an absolutely convergent integral. Yet $hat(f) in L^2 (RR)$, and
  @cha-c05-thm-plancherel-l2 guarantees $norm(hat(f))_2^2 = norm(f)_2^2 = 2$, yielding
  $ integral_(-infinity)^infinity (sin^2 (2 pi xi)) / (pi^2 xi^2) dif xi = 2, $
  and recovery of $f$ as the $L^2$-limit $lim_(R -> infinity) integral_(-R)^R hat(f)(xi) e^(2 pi i x xi) dif xi$.
] <cha-c05-ex-plancherel-box>

#key-idea[
  Because $L^1$ fails to stay closed under the Fourier transform and $L^2$ fails to admit
  pointwise Fourier integrals, Fourier inversion is proved first on the invariant Schwartz
  space $S(RR^n)$ by regularizing with a Gaussian approximate identity $e^(-pi epsilon^2 |xi|^2)$.
  Inversion gives the Plancherel inner-product identity on $S(RR^n)$, and density of
  $S(RR^n)$ via truncation and mollification extends the transform uniquely to a unitary
  operator on $L^2 (RR^n)$.
]

#remark("Abstract harmonic analysis perspective")[
  Self-duality $hat(RR^n) tilde.equiv RR^n$ and the Plancherel theorem are the Euclidean case of Pontryagin duality on locally compact abelian groups, while compact non-abelian groups obey the Peter--Weyl theorem; see #note-ref(<p7-note-abstract-harmonic>, [Part VII Extended Note 4]).
]

== Exercises <cha-c05-sec-exercises>

#exercise("Fourier transform of a derivative")[For $f in S(RR^n)$, prove $hat(partial_j f)(xi)=2 pi i xi_j hat(f)(xi)$ by integration by parts.] <cha-ex-deriv>

#exercise("Gaussian scaling")[Use the dilation formula to compute the transform of $e^(-pi a|x|^2)$ for $a>0$.] <cha-ex-gaussian-scale>

#exercise("Convolution of Gaussians")[Let $g(x)=e^(-pi x^2)$. Use the transform of $g$ and the convolution theorem to show $g*g=2^(-1/2)e^(-pi x^2/2)$.] <cha-ex-convolution-gaussian>

#exercise("Plancherel evaluation of a sinc-squared integral")[Apply @cha-c05-thm-plancherel-l2 to the box indicator $bold(1)_([-1/2, 1/2])$ on $RR$ to evaluate $integral_(-infinity)^infinity (sin(pi xi) / (pi xi))^2 dif xi$.] <cha-ex-sinc-square>
