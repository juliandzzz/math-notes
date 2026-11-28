#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/lean.typ": lean-snippet

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Fourier Series on the Circle <cha-c04>

Periodic signals---vibrations on a loop, steady-state temperature rings, or boundary data
on the unit circle---rarely come from holomorphic functions or power series. Often a
$1$-periodic function $f$ is merely continuous, piecewise smooth with jump discontinuities,
or square-integrable on $[0, 1)$. Can we expand any such $f$ into pure oscillating harmonics
$e^(2 pi i k x)$ ($k in ZZ$), just as polynomials expand in monomials $z^k$?

Even after computing the natural coefficients $c_k (f) = integral_0^1 f(x) e^(-2 pi i k x) dif x$,
convergence turns out to be surprisingly delicate: the raw partial sums $S_N f$ oscillate
through a sign-changing convolution kernel whose $L^1$ norm grows logarithmically to
infinity, so $S_N f$ need not converge uniformly---or even pointwise---for an arbitrary
continuous function. Averaging those partial sums replaces the unstable Dirichlet kernel
by the positive Fej#("\u{00E9}")r kernel, proving uniform approximation on $C(RR / ZZ)$ and unlocking
complete orthonormal convergence and Parseval's identity in $L^2 (RR / ZZ)$.

#prerequisites[
  - *Formal Part VI Core:* Lebesgue integration and dominated convergence from
    #part-ref(<ra-u06-def-integral>, [Part VI, Chapter 7]), inner-product spaces, Bessel's
    inequality, and orthonormal bases (#part-ref(<co4-u4-def-inner>, [Part VI, Chapter 8])
    and #part-ref(<co4-u4-thm-bessel>, [the Bessel--Parseval theorem])), $L^p$ spaces,
    simple-function density, and Riesz--Fischer completeness
    (#part-ref(<ra-u07-def-lp>, [Part VI, Chapter 9]),
    #part-ref(<ra-u07-thm-simple-density>, [simple-function density]), and
    #part-ref(<ra-u07-thm-riesz-fischer>, [the Riesz--Fischer theorem])), Lebesgue outer
    measure on intervals (#part-ref(<ra-extB-def-outer>, [Part VI, Chapter 6])), and
    uniform continuity and uniform convergence from #part-ref(<ra-u02-thm-heine-cantor>,
    [Part VI, Chapter 2]).
  - *Independent chain:* As noted in #link(<cha-sec-reading-map>, [the Reading Map]), nothing in Chapters 4--6 depends on
    any complex-variable theorem from Chapters 1--3.
  - *Informal intuition (for motivation only):* Musical overtones and vibrating strings
    motivate frequency decomposition without entering Core proofs.
]

#reading-guide((
  ([Orthogonality, Fourier coefficients, and Bessel], [Stroock, MIT RES.18-015, lectures 1--5], [@cha-c04-sec-orthogonal]),
  ([Dirichlet vs. Fej#("\u{00E9}")r kernels and Fej#("\u{00E9}")r's theorem], [Stroock, lectures 1--5], [@cha-c04-sec-fejer]),
  ([$L^2$ completeness, Parseval, and jump/smoothness examples], [Stroock, lectures 1--5], [@cha-c04-sec-l2]),
))

== Orthogonal Modes and Fourier Coefficients <cha-c04-sec-orthogonal>

Identify the circle $RR / ZZ$ with $1$-periodic functions $f : RR -> CC$ satisfying
$f(x + 1) = f(x)$ for all $x in RR$, integrated over $[0, 1)$ with normalized Lebesgue
measure. By $1$-periodicity, shifting the integration interval preserves the integral:
$ integral_a^(a + 1) f(x) dif x = integral_0^1 f(x) dif x quad (a in RR), $
because splitting $[a, a + 1]$ at integers reduces both sides to the same pieces shifted
by integers. On $L^2 (RR / ZZ)$, the inner product is
$ lr(chevron.l f, g chevron.r) = integral_0^1 f(x) overline(g(x)) dif x. $

The complex exponentials $e_k (x) = e^(2 pi i k x)$ ($k in ZZ$) are $1$-periodic and
diagonalize translation: $e_k (x - t) = e^(-2 pi i k t) e_k (x)$. Crucially, distinct
modes are mutually orthogonal.

#lemma("Orthogonality of the trigonometric system")[
  For integers $j, k in ZZ$, with $e_k (x) = e^(2 pi i k x)$,
  $ lr(chevron.l e_j, e_k chevron.r) = integral_0^1 e_j (x) overline(e_k (x)) dif x = delta_(j, k), $
  where $delta_(j, k)$ equals $1$ when $j = k$ and $0$ otherwise.
] <cha-c04-lem-orthogonality>

#proof[
  Since $overline(e_k (x)) = e^(-2 pi i k x)$, the integrand is $e^(2 pi i (j - k) x)$. If
  $j = k$, the integrand is identically $1$, giving $1$. If $j != k$, an explicit
  antiderivative is $e^(2 pi i (j - k) x) / (2 pi i (j - k))$, which takes the same value
  $1 / (2 pi i (j - k))$ at $x = 0$ and $x = 1$, so the integral vanishes.
]

#definition("Fourier coefficient, trigonometric polynomial, and partial sum")[
  For $f in L^1 (RR / ZZ)$ and $k in ZZ$, the *$k$th Fourier coefficient* of $f$ is
  $ c_k (f) = integral_0^1 f(x) e^(-2 pi i k x) dif x. $
  A *trigonometric polynomial* of degree at most $N$ is a finite linear combination
  $p(x) = sum_(|k| <= N) a_k e^(2 pi i k x)$ ($a_k in CC$). For general $f in L^1 (RR / ZZ)$,
  the *$N$th symmetric Fourier partial sum* is
  $ S_N f(x) = sum_(|k| <= N) c_k (f) e^(2 pi i k x). $
] <cha-c04-def-coeff-sum>

Testing @cha-c04-def-coeff-sum on two contrasting examples reveals the central trade-off
between smooth and discontinuous periodic signals.

#example("A finite trigonometric polynomial versus a square wave")[
  + *Exact mode extraction:* For $p(x) = cos(2 pi x) + 3 e^(4 pi i x) = 1/2 e_1 + 1/2 e_(-1) + 3 e_2$,
    linearity and @cha-c04-lem-orthogonality give $c_1 (p) = c_(-1) (p) = 1/2$,
    $c_2 (p) = 3$, and $c_k (p) = 0$ for all other $k$, so $S_N p = p$ for all $N >= 2$.
  + *Square wave:* Let $f$ be the $1$-periodic extension of $1$ on $(0, 1/2)$ and $-1$ on
    $(1/2, 1)$ (with $f(0) = f(1/2) = 0$). Then $c_0 (f) = 0$, and for $k != 0$,
    $
      c_k (f)
      &= integral_0^(1/2) e^(-2 pi i k x) dif x - integral_(1/2)^1 e^(-2 pi i k x) dif x \
      &= (1 - (-1)^k) / (pi i k) = cases(2 / (pi i k) &"if" k "is odd,", 0 &"if" k "is even.")
    $
    Notice that $|c_k (f)|$ decays only like $1 / abs(k)$, so $sum_(k != 0) |c_k (f)| = infinity$:
    absolute convergence fails even though $f$ is bounded and piecewise constant.
] <cha-c04-ex-modes>

#recall("Bessel's inequality in a Hilbert space")[
  By #part-ref(<co4-u4-thm-bessel>, [Part VI, Chapter 8]), for any orthonormal family
  $(e_k)$ in a Hilbert space $H$, the finite linear combination minimizing
  $norm(f - sum_(|k| <= N) a_k e_k)$ is the orthogonal projection with
  $a_k = lr(chevron.l f, e_k chevron.r)$, and $sum_(k in ZZ) |lr(chevron.l f, e_k chevron.r)|^2 <= norm(f)^2$.
]

Specializing this Hilbert-space projection calculation to $L^2 (RR / ZZ)$ gives the exact
Pythagorean error formula and shows that Fourier coefficients always vanish at infinity
for $L^2$ functions.

#proposition([Best $L^2$ approximation and Bessel's inequality])[
  Let $f in L^2 (RR / ZZ)$ and let $p(x) = sum_(|k| <= N) a_k e_k (x)$ be any
  trigonometric polynomial of degree at most $N$. Then
  $ norm(f - p)_2^2 = norm(f)_2^2 - sum_(|k| <= N) |c_k (f)|^2 + sum_(|k| <= N) |a_k - c_k (f)|^2. $
  In particular, $S_N f$ uniquely minimizes $norm(f - p)_2$ among trigonometric polynomials
  of degree at most $N$, Bessel's inequality $sum_(k in ZZ) |c_k (f)|^2 <= norm(f)_2^2$
  holds, and $lim_(|k| -> infinity) c_k (f) = 0$.
] <cha-c04-prop-bessel>

#proof[
  Expanding $norm(f - p)_2^2 = lr(chevron.l f - p, f - p chevron.r)$ and applying
  @cha-c04-lem-orthogonality along with $lr(chevron.l f, e_k chevron.r) = c_k (f)$ yields
  $
    norm(f - p)_2^2
    &= norm(f)_2^2 - sum_(|k| <= N) (c_k (f) overline(a_k) + overline(c_k (f)) a_k) + sum_(|k| <= N) |a_k|^2 \
    &= norm(f)_2^2 - sum_(|k| <= N) |c_k (f)|^2 + sum_(|k| <= N) |a_k - c_k (f)|^2.
  $
  Choosing $a_k = c_k (f)$ minimizes the right-hand side and leaves
  $ 0 <= norm(f - S_N f)_2^2 = norm(f)_2^2 - sum_(|k| <= N) |c_k (f)|^2. $
  Letting
  $N -> infinity$ gives $sum_(k in ZZ) |c_k (f)|^2 <= norm(f)_2^2 < infinity$, forcing
  $|c_k (f)|^2 -> 0$ and hence $c_k (f) -> 0$ as $|k| -> infinity$.
]

== Dirichlet vs. Fej#("\u{00E9}")r Kernels and Uniform Approximation <cha-c04-sec-fejer>

Bessel's inequality does not yet establish equality in Parseval's identity, because we do
not yet know whether trigonometric polynomials can approximate every $f in L^2 (RR / ZZ)$
arbitrarily closely---a question of *completeness* of $(e_k)_(k in ZZ)$. Likewise, for a
continuous $1$-periodic function $f in C(RR / ZZ)$, we ask whether $S_N f$ converges
uniformly to $f$. Rewriting $S_N f$ as a convolution exposes both why raw partial sums
struggle and how Ces#("\u{00E0}")ro averaging cures the instability.

#definition("Periodic convolution")[
  For $f, g in L^1 (RR / ZZ)$, their *periodic convolution* is the $L^1 (RR / ZZ)$ function
  defined for almost every $x$ by
  $ (f * g)(x) = integral_0^1 f(x - t) g(t) dif t = integral_0^1 f(t) g(x - t) dif t. $
  Indeed, Tonelli's theorem and periodicity give
  $ integral_0^1 integral_0^1 |f(x - t)| |g(t)| dif t dif x = norm(f)_1 norm(g)_1. $
] <cha-c04-def-convolution>

Changing variables $u = x - t$ and using $1$-periodicity justifies the symmetry
$f * g = g * f$, and when either $f$ or $g$ is bounded (for instance, a trigonometric
polynomial), $(f * g)(x)$ is well-defined and continuous at every $x in RR$. Crucially,
periodic convolution turns into coefficientwise multiplication on Fourier modes.

#example("Convolution acts diagonally on Fourier modes")[
  For any $f in L^1 (RR / ZZ)$ and integer $k in ZZ$,
  $ (f * e_k)(x) = integral_0^1 f(t) e^(2 pi i k (x - t)) dif t = c_k (f) e_k (x). $
  Consequently, convolving $f$ with a finite linear combination $sum a_k e_k$ multiplies
  each mode $c_k (f) e_k$ by the weight $a_k$.
] <cha-c04-ex-conv-diagonal>

By @cha-c04-ex-conv-diagonal, forming the $N$th partial sum $S_N f$ or its Ces#("\u{00E0}")ro average
simply means convolving $f$ with the appropriate trigonometric polynomial kernel.

#definition("Dirichlet and Fej\u{00E9}r kernels")[
  For each integer $N >= 0$, the *$N$th Dirichlet kernel* is
  $ D_N (t) = sum_(k = -N)^N e^(2 pi i k t), $
  and the *$N$th Fej#("\u{00E9}")r kernel* is
  $ K_N (t) = 1 / (N + 1) sum_(j = 0)^N D_j (t) = sum_(|k| <= N) (1 - abs(k) / (N + 1)) e^(2 pi i k t). $
] <cha-c04-def-kernels>

#definition("Fej\u{00E9}r mean")[
  For $f in L^1 (RR / ZZ)$, the *$N$th Fej#("\u{00E9}")r mean* (or Ces#("\u{00E0}")ro average of the partial sums)
  is
  $ sigma_N f(x) = (K_N * f)(x) = integral_0^1 K_N (t) f(x - t) dif t = sum_(|k| <= N) (1 - abs(k) / (N + 1)) c_k (f) e^(2 pi i k x). $
] <cha-c04-def-fejer-mean>

#example("The N = 1 kernels already show sign change versus positivity")[
  For $N = 1$, $D_1 (t) = e^(-2 pi i t) + 1 + e^(2 pi i t) = 1 + 2 cos(2 pi t)$, which
  becomes negative at $t = 1/2$ ($D_1 (1/2) = -1$). By contrast, averaging $D_0 (t) = 1$
  and $D_1 (t)$ gives $K_1 (t) = 1 + cos(2 pi t) = 2 cos^2 (pi t) >= 0$ everywhere.
] <cha-c04-ex-n1-kernels>

Before proving convergence, we derive closed trigonometric formulas for general $N$ and
verify the kernel representations of $S_N f$ and $sigma_N f$.

#lemma("Kernel representations of partial sums and Fej\u{00E9}r means")[
  For $f in L^1 (RR / ZZ)$ and every $N >= 0$,
  $ S_N f = D_N * f quad "and" quad sigma_N f = 1 / (N + 1) sum_(j = 0)^N S_j f. $
  Moreover, away from $t in ZZ$,
  $
    D_N (t) &= sin((2 N + 1) pi t) / sin(pi t), \
    K_N (t) &= 1 / (N + 1) |sum_(j = 0)^N e^(2 pi i j t)|^2 = (sin^2 ((N + 1) pi t)) / ((N + 1) sin^2 (pi t)),
  $
  extending continuously to $D_N (0) = 2 N + 1$ and $K_N (0) = N + 1$ at integers.
] <cha-c04-lemma-kernel-representations>

#proof[
  Expanding $D_N$ inside $(D_N * f)(x)$ and interchanging the finite sum with the integral
  gives
  $
    (D_N * f)(x)
    &= sum_(|k| <= N) integral_0^1 e^(2 pi i k (x - t)) f(t) dif t \
    &= sum_(|k| <= N) c_k (f) e^(2 pi i k x) = S_N f(x).
  $
  Averaging $S_j f = D_j * f$ over $0 <= j <= N$ yields
  $ 1 / (N + 1) sum_(j = 0)^N S_j f = (1 / (N + 1) sum_(j = 0)^N D_j) * f = K_N * f = sigma_N f. $
  Inside $K_N$, the mode $e^(2 pi i k t)$ appears in $D_j$ precisely for $|k| <= j <= N$,
  which is $N + 1 - |k|$ terms, matching @cha-c04-def-kernels.

  For $t in.not ZZ$, $e^(2 pi i t) != 1$. Multiplying $D_N (t) = e^(-2 pi i N t) sum_(m = 0)^(2 N) e^(2 pi i m t)$
  by $e^(pi i t) - e^(-pi i t) = 2 i sin(pi t)$ telescopes the finite geometric sum to
  $e^((2 N + 1) pi i t) - e^(-(2 N + 1) pi i t) = 2 i sin((2 N + 1) pi t)$, proving the
  formula for $D_N (t)$. For $K_N (t)$, summing the geometric series
  $sum_(j = 0)^N e^(2 pi i j t) = (e^(2 pi i (N + 1) t) - 1) / (e^(2 pi i t) - 1)$ gives
  $
    1 / (N + 1) |sum_(j = 0)^N e^(2 pi i j t)|^2
    &= 1 / (N + 1) abs(e^(i (N + 1) pi t) 2 i sin((N + 1) pi t))^2 / abs(e^(i pi t) 2 i sin(pi t))^2 \
    &= (sin^2 ((N + 1) pi t)) / ((N + 1) sin^2 (pi t)).
  $
  To verify that this squared modulus equals $K_N (t)$, expand
  $ |sum_(j = 0)^N e^(2 pi i j t)|^2 = sum_(j = 0)^N sum_(l = 0)^N e^(2 pi i (j - l) t). $
  Setting $k = j - l$, each integer $k$ with $|k| <= N$ occurs $N + 1 - |k|$ times, so
  dividing by $N + 1$ reproduces $sum_(|k| <= N) (1 - abs(k) / (N + 1)) e^(2 pi i k t) = K_N (t)$.
]

Why can $S_N f = D_N * f$ fail to converge uniformly even for continuous $f$? Although
$integral_0^1 D_N (t) dif t = 1$, $D_N (t)$ changes sign rapidly and its $L^1$ norm
diverges logarithmically, preventing us from moving absolute values inside $D_N * f$ with
a bounded constant.

#example("Why the Dirichlet kernel fails uniform bounds")[
  Using $|sin(pi t)| <= pi t$ on $[0, 1 / 2]$ and symmetry $D_N (-t) = D_N (t)$, estimate
  $
    integral_0^1 |D_N (t)| dif t
    &= 2 integral_0^(1/2) abs(sin((2 N + 1) pi t)) / sin(pi t) dif t \
    &>= 2 / pi sum_(m = 1)^N integral_((m - 1) / (2 N + 1))^(m / (2 N + 1)) abs(sin((2 N + 1) pi t)) / t dif t.
  $
  On the $m$th subinterval, $t <= m / (2 N + 1)$, and changing variables to
$u = (2 N + 1) pi t$ gives $integral_((m - 1) pi)^(m pi) |sin u| dif u = 2$, hence
  $ norm(D_N)_1 >= 4 / pi^2 sum_(m = 1)^N 1 / m -> infinity quad (N -> infinity). $
  Conversely, $sin(pi t) >= 2 t$ on $[0, 1/2]$, so integrating
  $|D_N (t)| <= min(2 N + 1, 1 / (2 t))$ on $(0, 1/2]$ gives $norm(D_N)_1 = O(log(N + 2))$.
  The functional $L_N f = S_N f(0)$ on $C(RR / ZZ)$ has norm $norm(D_N)_1$: the upper
  bound is the integral estimate, and the reverse bound follows by testing on
  $f_eta(x) = D_N (-x) / (|D_N (-x)| + eta)$ and letting $eta -> 0^+$. By
  #part-ref(<co4-u4-thm-ubp>, [uniform boundedness]), some continuous $f$ has
  $sup_N |S_N f(0)| = infinity$.

  Unlike $D_N$, the Fej#("\u{00E9}")r kernel $K_N$ is *nonnegative*, so $norm(K_N)_1 = integral_0^1 K_N (t) dif t = 1$
  for every $N >= 0$.
] <cha-c04-ex-dirichlet-norm>

#lemma("Fej\u{00E9}r kernel facts")[
  For every integer $N >= 0$:
  + $K_N (t) >= 0$ for all $t in RR$, and $integral_0^1 K_N (t) dif t = 1$.
  + For every fixed $0 < delta < 1 / 2$,
    $ sup_(delta <= t <= 1 - delta) K_N (t) <= 1 / ((N + 1) sin^2 (pi delta)) -> 0 quad (N -> infinity). $
] <cha-c04-lem-fejer-facts>

#proof[
  Positivity follows from $K_N (t) = (N + 1)^(-1) |sum_(j = 0)^N e^(2 pi i j t)|^2 >= 0$
  (@cha-c04-lemma-kernel-representations). Integrating the trigonometric sum
$sum_(|k| <= N) (1 - abs(k) / (N + 1)) e^(2 pi i k t)$ over $[0, 1]$ kills every $k != 0$
term by @cha-c04-lem-orthogonality and leaves the $k = 0$ coefficient $1$. Finally, for
$delta <= t <= 1 - delta$, $sin(pi t) >= sin(pi delta) > 0$ and $sin^2 ((N + 1) pi t) <= 1$,
yielding the uniform bound on $[delta, 1 - delta]$.
]

These three properties---positivity, total mass $1$, and concentration near $t equiv 0 mod 1$---are
all that is needed to prove Fej#("\u{00E9}")r's uniform approximation theorem.

#theorem("Fej\u{00E9}r's theorem")[
  If $f : RR -> CC$ is continuous and $1$-periodic, then the Fej#("\u{00E9}")r means $sigma_N f$
  converge uniformly on $RR$ to $f$ as $N -> infinity$. Consequently, trigonometric
  polynomials are uniformly dense in $C(RR / ZZ)$.
] <cha-c04-thm-fejer>

*Proof strategy.* Use $integral_0^1 K_N (t) dif t = 1$ to write
$sigma_N f(x) - f(x) = integral_0^1 K_N (t) (f(x - t) - f(x)) dif t$, then use
*positivity* $K_N >= 0$ to bring the absolute value inside without incurring any growing
factor. Split the integral into a tiny neighborhood $|t| < delta$ (modulo $1$), where
uniform continuity bounds $|f(x - t) - f(x)|$, and the remainder $[delta, 1 - delta]$,
where $K_N$ decays uniformly to $0$.

#proof[
  Fix $epsilon > 0$. Since $f$ is continuous on the compact interval $[0, 1]$ and
  $1$-periodic, $f$ is bounded ($M = sup_RR |f| < infinity$) and uniformly continuous on
  $RR$ (#part-ref(<ra-u02-thm-heine-cantor>, [Part VI, Chapter 2])). Choose $0 < delta < 1/2$
  such that $|f(x - t) - f(x)| < epsilon / 2$ whenever $|t| < delta$ or $|1 - t| < delta$.
  Using $integral_0^1 K_N (t) dif t = 1$ and $K_N >= 0$ (@cha-c04-lem-fejer-facts),
  $
    |sigma_N f(x) - f(x)|
    &= |integral_0^1 K_N (t) (f(x - t) - f(x)) dif t| \
    &<= integral_0^1 K_N (t) |f(x - t) - f(x)| dif t.
  $
  Split $[0, 1]$ into $I_"near" := [0, delta) union (1 - delta, 1]$ and
  $I_"far" := [delta, 1 - delta]$. On $I_"near"$, $1$-periodicity gives $f(x - t) = f(x + (1 - t))$
  when $t > 1 - delta$, so $|f(x - t) - f(x)| < epsilon / 2$, and
  $ integral_(I_"near") K_N (t) |f(x - t) - f(x)| dif t <= epsilon / 2 integral_0^1 K_N (t) dif t = epsilon / 2. $
  On $I_"far"$, $|f(x - t) - f(x)| <= 2 M$, while @cha-c04-lem-fejer-facts bounds $K_N$:
  $ integral_delta^(1 - delta) K_N (t) |f(x - t) - f(x)| dif t <= (2 M) / ((N + 1) sin^2 (pi delta)). $
  Choosing $N_0$ so that $2 M / ((N_0 + 1) sin^2 (pi delta)) < epsilon / 2$ makes
  $sup_(x in RR) |sigma_N f(x) - f(x)| < epsilon$ for all $N >= N_0$. Since each
  $sigma_N f$ is a trigonometric polynomial, trigonometric polynomials are uniformly dense
  in $C(RR / ZZ)$.
]

An immediate payoff of @cha-c04-thm-fejer is *uniqueness of Fourier coefficients* for
continuous periodic functions: if $f in C(RR / ZZ)$ satisfies $c_k (f) = 0$ for every
$k in ZZ$, then $sigma_N f equiv 0$ for all $N$, so uniform convergence forces $f equiv 0$.

== Completeness in $L^2$ and Parseval's Identity <cha-c04-sec-l2>

To transfer uniform density of trigonometric polynomials in $C(RR / ZZ)$ into $L^2$
convergence for every $f in L^2 (RR / ZZ)$, we verify that continuous $1$-periodic
functions are themselves dense in $L^2 ([0, 1))$.

#lemma([Density of continuous periodic functions in $L^2 (RR / ZZ)$])[
  For every $f in L^2 (RR / ZZ)$ and every $epsilon > 0$, there exists a continuous
  $1$-periodic function $g in C(RR / ZZ)$ with $norm(f - g)_2 < epsilon$. Consequently,
  trigonometric polynomials are dense in $L^2 (RR / ZZ)$.
] <cha-c04-lem-density>

#proof[
  By #part-ref(<ra-u07-thm-simple-density>, [simple-function density in $L^2$]), $f$ can
  be approximated in $L^2 ([0, 1))$ within $epsilon / 3$ by a measurable simple function
  $s = sum_(j = 1)^m a_j bold(1)_(E_j)$ on $[0, 1)$. By the definition of
  #part-ref(<ra-extB-def-outer>, [Lebesgue outer measure]), each measurable set
  $E_j subset [0, 1)$ can be covered by countably many open subintervals whose total length
  is arbitrarily close to $|E_j|$; keeping a finite prefix and refining overlaps expresses
  $E_j$ up to small symmetric difference measure as a finite union of open intervals inside
  $(0, 1)$. Hence there exists a step function $h = sum_(l = 1)^r b_l bold(1)_((alpha_l, beta_l))$
  on $(0, 1)$ (a finite linear combination of indicators of disjoint open intervals
  $(alpha_l, beta_l) subset (0, 1)$) with $norm(s - h)_2 < epsilon / 3$.

  Finally, replace each indicator $bold(1)_((alpha, beta))$ ($0 < alpha < beta < 1$) by a
  continuous trapezoidal function $phi_eta$ that equals $1$ on $[alpha + eta, beta - eta]$,
  $0$ outside $(alpha, beta)$, and interpolates linearly on $[alpha, alpha + eta]$ and
  $[beta - eta, beta]$ for small $eta > 0$. Because $phi_eta$ vanishes near $0$ and $1$,
  it extends periodically to $C(RR / ZZ)$ with $norm(bold(1)_((alpha, beta)) - phi_eta)_2^2 <= 2 eta -> 0$.
  Choosing $eta$ small enough gives $g in C(RR / ZZ)$ with $norm(h - g)_2 < epsilon / 3$.
  By the triangle inequality, $norm(f - g)_2 < epsilon$. Pairing this with
  @cha-c04-thm-fejer (since $norm(g - sigma_N g)_2 <= norm(g - sigma_N g)_infinity$) shows
  trigonometric polynomials are dense in $L^2 (RR / ZZ)$.
]

#theorem([Fourier expansion and Parseval in $L^2$])[
  For every $f in L^2 (RR / ZZ)$, the partial sums $S_N f$ converge to $f$ in
  $L^2 (RR / ZZ)$, i.e., $lim_(N -> infinity) norm(f - S_N f)_2 = 0$, and Parseval's
  identity holds:
  $ integral_0^1 |f(x)|^2 dif x = sum_(k in ZZ) |c_k (f)|^2. $
] <cha-c04-thm-parseval>

*Proof strategy.* Approximate $f$ in $L^2$ by a trigonometric polynomial $p$ of some
degree $N_0$ via @cha-c04-lem-density. For all $N >= N_0$, the optimality property
(@cha-c04-prop-bessel) guarantees $norm(f - S_N f)_2 <= norm(f - p)_2$, sending the
projection error to $0$; Pythagorean orthogonality then converts $norm(f - S_N f)_2 -> 0$
into Parseval's norm identity.

#proof[
  Fix $epsilon > 0$. By @cha-c04-lem-density, choose a trigonometric polynomial
  $p(x) = sum_(|k| <= N_0) a_k e_k (x)$ with $norm(f - p)_2 < epsilon$. For every
  $N >= N_0$, $p$ has degree at most $N$, so @cha-c04-prop-bessel gives
  $ norm(f - S_N f)_2 <= norm(f - p)_2 < epsilon. $
  Hence $norm(f - S_N f)_2 -> 0$ as $N -> infinity$. From @cha-c04-prop-bessel with
  $a_k = c_k (f)$,
  $ norm(f)_2^2 = sum_(|k| <= N) |c_k (f)|^2 + norm(f - S_N f)_2^2. $
  Letting $N -> infinity$ yields $norm(f)_2^2 = sum_(k in ZZ) |c_k (f)|^2$.
]

Observe how sharply $L^2$ convergence differs from pointwise convergence. Two functions
agreeing almost everywhere share the same Fourier series and the same $L^2$ limit, so
$L^2$ convergence cannot dictate the value of $S_N f(x)$ at any individual point $x$.
Pointwise behavior requires a stronger local regularity hypothesis.

#heading(level: 2, numbering: none, outlined: false)[Pointwise convergence is a separate theorem]

#reference-note[
  If $f$ is $1$-periodic and piecewise continuously differentiable, the *Dirichlet
  convergence theorem* guarantees that at every $x in RR$,
  $ lim_(N -> infinity) S_N f(x) = (f(x^+) + f(x^-)) / 2. $
  This result is cited rather than proved here (see Stroock, MIT RES.18-015,
  lectures 1--5): @cha-c04-thm-fejer controls the Ces#("\u{00E0}")ro means $sigma_N f$ for continuous
  data rather than the raw partial sums $S_N f$. Piecewise $C^1$ regularity is strictly
  stronger than $f in L^2$, and $L^2$ convergence alone never determines pointwise values.
]

#example("A jump remembers its side limits, not the assigned point value")[
  Let $f(x) = 1$ for $0 < x < 1/2$, $f(x) = 0$ for $1/2 < x < 1$, extended $1$-periodically,
  and assign $f(0) = 0$. The periodic one-sided limits at $0$ are $f(0^-) = 0$ and
  $f(0^+) = 1$, so the symmetric partial sums $S_N f(0)$ converge to $1/2$---the average of
  the side limits---not to the chosen point value $f(0) = 0$.
] <cha-c04-ex-jump>

#example("The Fourier series of x squared and the Basel sum")[
  Regard $f(x) = x^2$ on $[-1/2, 1/2]$ as a continuous $1$-periodic function on $RR$ (note
  $f(-1/2) = 1/4 = f(1/2)$, so there is no jump). Its mean coefficient is
  $c_0 = integral_(-1/2)^(1/2) x^2 dif x = 1/12$. For $k != 0$, integrating by parts twice
  (using $e^(-2 pi i k (plus.minus 1/2)) = (-1)^k$) yields
  $
    c_k
    &= integral_(-1/2)^(1/2) x^2 e^(-2 pi i k x) dif x \
    &= [ -x^2 / (2 pi i k) e^(-2 pi i k x) ]_(-1/2)^(1/2) + 1 / (pi i k) integral_(-1/2)^(1/2) x e^(-2 pi i k x) dif x \
    &= 1 / (pi i k) [ -x / (2 pi i k) e^(-2 pi i k x) ]_(-1/2)^(1/2) + 1 / (2 pi^2 k^2) integral_(-1/2)^(1/2) e^(-2 pi i k x) dif x \
    &= (-1)^k / (2 pi^2 k^2).
  $
  Because $sum_(k != 0) |c_k| = pi^(-2) sum_(k >= 1) k^(-2) < infinity$, the Weierstrass
  $M$-test ensures $S_N f$ converges uniformly on $RR$ to a continuous limit $g$. Since
  $sigma_N f$ is the Ces#("\u{00E0}")ro average of $S_j f$, $sigma_N f -> g$ uniformly as well, while
  @cha-c04-thm-fejer gives $sigma_N f -> f$ uniformly; hence $S_N f(x) -> x^2$ uniformly on
  $[-1/2, 1/2]$. Evaluating at $x = 1/2$ (where $e^(2 pi i k (1/2)) = (-1)^k$) gives
  $ 1 / 4 = 1 / 12 + 2 sum_(k = 1)^infinity (-1)^k (-1)^k / (2 pi^2 k^2) = 1 / 12 + 1 / pi^2 sum_(k = 1)^infinity 1 / k^2, $
  yielding Euler's Basel identity $sum_(k >= 1) 1 / k^2 = pi^2 / 6$.
] <cha-c04-ex-basel>

#key-idea[
  Orthonormality of $e_k (x) = e^(2 pi i k x)$ makes Fourier coefficients $c_k (f)$ the
  unique $L^2$-optimal projections, yet the Dirichlet kernel $D_N$ oscillates with
  unbounded $L^1$ norm. Averaging $S_j f$ replaces $D_N$ by the positive, unit-mass
  Fej#("\u{00E9}")r kernel $K_N$, proving uniform approximation on $C(RR / ZZ)$ and completeness of
  $(e_k)$ in $L^2 (RR / ZZ)$---which yields $L^2$ convergence and Parseval's identity.
]

#heading(level: 2, numbering: none, outlined: false)[A finite orthogonality identity in Lean]

For a nontrivial $n$th root of unity $z != 1$ with $z^n = 1$, the finite geometric sum
$1 + z + dots + z^(n - 1)$ vanishes. That cancellation is the discrete-group analogue of
@cha-c04-lem-orthogonality for characters on the cyclic group $ZZ / n ZZ$. The Lean proof
below verifies this finite identity via `Finset.sum_range_succ`; it does not formalize the
analytic Lebesgue-integral density or Fej#("\u{00E9}")r convergence arguments above.

#lean-source("/lean/ComplexHarmonicAnalysis/HolomorphicFunctions.lean", "cha-geometric-sum")
#lean-snippet("/lean/ComplexHarmonicAnalysis/HolomorphicFunctions.lean", "cha-geometric-sum")

#remark("Fourier series as Pontryagin duality for the circle")[
  Viewing $e^(2 pi i k x)$ as the continuous characters of the compact abelian group $TT = RR slash ZZ$ unifies finite-group character orthogonality, Fourier series ($hat(TT) tilde.equiv ZZ$), and the Euclidean Fourier transform ($hat(RR^n) tilde.equiv RR^n$) into Pontryagin duality; see #note-ref(<p7-note-abstract-harmonic>, [Part VII Extended Note 4]).
]

== Exercises <cha-c04-sec-exercises>

#exercise("Compute coefficients")[Compute all Fourier coefficients of $f(x)=cos(4 pi x)+2 sin(2 pi x)$.] <cha-ex-coeff>

#exercise("Use Fej\u{00E9}r's theorem")[Explain why every continuous 1-periodic function can be uniformly approximated by trigonometric polynomials. State exactly where positivity of $K_N$ is used.] <cha-ex-fejer>

#exercise("A second Basel-type sum")[Apply the $L^2$ Parseval theorem to the Fourier series of $x^2$ to deduce
$
  sum_(k=1)^infinity 1/k^4 &= pi^4/90.
$
] <cha-ex-zeta4>

#exercise("Riemann\u{2013}Lebesgue on the circle")[Extend the Riemann--Lebesgue property $lim_(|k| -> infinity) c_k (f) = 0$ from $L^2 (RR / ZZ)$ (@cha-c04-prop-bessel) to every $f in L^1 (RR / ZZ)$. *Hint:* First truncate $f_M = f bold(1)_(|f| <= M) in L^2 (RR / ZZ)$ so that $norm(f - f_M)_1 -> 0$ as $M -> infinity$; then approximate $f_M$ in $L^2$ by a trigonometric polynomial $p$ via @cha-c04-lem-density and use $norm(f_M - p)_1 <= norm(f_M - p)_2$ (or alternatively use the half-period shift $x |-> x + 1 / (2 k)$).] <cha-ex-rl-circle>
