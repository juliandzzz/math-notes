#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, lemma, prerequisites, proof,
  proof-sketch, recall, reference-note, remark, theorem,
)
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table

#let make-guide = guide-table
#let reading-guide(rows) = make-guide(
  rows,
  columns: (1.1fr, 1.95fr, 1.25fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Asymptotic Integrals <am15-u2-chapter>

Exact closed-form antiderivatives rarely exist for integrals depending on a large parameter $lambda -> +infinity$, such as the Gamma integral $Gamma(lambda + 1) = integral_0^infinity t^lambda e^(-t) dif t$ or the oscillatory Fourier integral $integral_(-1)^1 e^(i lambda x^2) a(x) dif x$. Direct numerical quadrature also struggles at large $lambda$: an exponential integrand can concentrate in a narrow peak that a uniform mesh misses, whereas the phase of a complex oscillatory integrand can wind through thousands of cycles over a unit interval even though the phase factor has unit modulus.

Paradoxically, large-$lambda$ integrals become *simpler* asymptotically because only tiny neighborhoods around special points contribute at leading order---provided we can bound the neglected tails globally. When the phase is real, exponential decay isolates the global maxima; when the phase is purely imaginary, rapid oscillation cancels everywhere except near stationary points; and when the integrand is holomorphic, deforming the contour in the complex plane converts oscillation back into exponential decay. Each local formula fixes a candidate leading term, while global hypotheses---unique dominance, compact support, or valid contour deformation---turn that local calculation into a remainder theorem.

#prerequisites[
  - *Formal Part XV Core:* Big-$O$, little-$o$, asymptotic equivalence, and Poincar#("\u{00E9}") expansions (@am15-u1-def-order, @am15-u1-def-poincare).
  - *Formal Part VI Core:* Compactness and the extreme-value theorem (#part-ref(<ra-u02-thm-extreme>, [Part VI, Chapter 2])); Taylor's theorem with Lagrange remainder (#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])); integration by parts and change of variables (#part-ref(<ra-u04-thm-integration-by-parts>, [Part VI, Chapter 4]), #part-ref(<ra-u04-thm-substitution>, [substitution])); and dominated convergence (#part-ref(<ra-u06-thm-dct>, [Part VI, Chapter 7])).
  - *Formal Part VII Core:* Holomorphic functions, Cauchy's theorem, and residues (#part-ref(<cha-c01>, [Part VII, Chapter 1]), #part-ref(<cha-c02>, [Part VII, Chapter 2])), and Fourier oscillatory decay via the Riemann--Lebesgue lemma (#part-ref(<cha-c05-thm-riemann-lebesgue>, [Part VII, Chapter 5])).
  - *Informal intuition (for motivation only):* Informal pictures of narrow bell curves and canceling waves motivate the localization widths and never replace explicit tail bounds.
]

#reading-guide((
  ([Laplace's method at an interior maximum], [Bender--Orszag [1, Ch. 6]; Olver [4]; Wong [5]], [@am15-u2-sec-laplace]),
  ([Endpoint maxima and Watson's lemma], [Olver [4]; Wong [5]; DLMF [6, Ch. 2]], [@am15-u2-sec-endpoint]),
  ([Stationary phase for oscillatory integrals], [Bender--Orszag [1, Ch. 6]; Wong [5]], [@am15-u2-sec-stationary]),
  ([Steepest descent and complex saddles], [Bender--Orszag [1, Ch. 6]; Wong [5]], [@am15-u2-sec-steepest]),
))

== Laplace's method: a nondegenerate interior maximum <am15-u2-sec-laplace>

Let $lambda -> +infinity$ and consider a real exponential integral on a compact interval $[a, b]$:
$ I(lambda) = integral_a^b e^(lambda f(x)) g(x) dif x, $
where $f$ is real-valued. If $f$ attains its strict global maximum $f(x_0)$ at $x_0$, then at any point where $f(x) <= f(x_0) - eta$ ($eta > 0$), the factor $e^(lambda (f(x) - f(x_0))) <= e^(-lambda eta)$ decays faster than every negative power of $lambda$. Consequently, the integral concentrates inside the thin region where $f(x_0) - f(x) = O(lambda^(-1))$.

#definition("Laplace-type integral and nondegenerate interior maximum")[
  A *Laplace-type integral* on $[a, b]$ has the form
  $ I(lambda) = integral_a^b e^(lambda f(x)) g(x) dif x quad (lambda -> +infinity) $
  with real-valued $f : [a, b] -> RR$. For $f in C^2([a, b])$, a point $x_0$ is a *nondegenerate interior maximum* of $f$ if it lies in $(a, b)$, is the strict global maximizer of $f$ on $[a, b]$, and has strictly negative curvature:
  $
    &x_0 "is a nondegenerate interior maximum of" f \
    &quad <=> x_0 in (a, b) and (forall x in [a, b] without {x_0}, thin f(x) < f(x_0)) \
    &quad quad and f'(x_0) = 0 and f''(x_0) < 0,
  $
  setting $alpha := -f''(x_0) > 0$ so that $f''(x_0) = -alpha$.
] <am15-u2-def-laplace>

Near a nondegenerate interior maximum, $f(x) - f(x_0) approx -alpha (x - x_0)^2 / 2$, so the balance $alpha (x - x_0)^2 = O(lambda^(-1))$ selects a Gaussian window of half-width $lambda^(-1/2)$. Before proving the general theorem, test this rescaling on the pure Gaussian prototype.

#example("A direct local scaling")[
  Consider the symmetric Gaussian integral on $[-1, 1]$:
  $ I(lambda) = integral_(-1)^1 e^(-lambda x^2) dif x. $
  Here $f(x) = -x^2$ has its unique global maximum at $x_0 = 0$, with $f(0) = 0$, $f'(0) = 0$, and $f''(0) = -2$ (so $alpha = 2$). Substituting $y = sqrt(lambda) x$ maps $[-1, 1]$ to $[-sqrt(lambda), sqrt(lambda)]$ and gives the exact representation
  $
    I(lambda) = lambda^(-1/2) integral_(-sqrt(lambda))^(sqrt(lambda)) e^(-y^2) dif y \
    = sqrt(pi / lambda) - 2 lambda^(-1/2) integral_(sqrt(lambda))^infinity e^(-y^2) dif y.
  $
  Using $y >= sqrt(lambda)$ on the tail, the discarded integral is bounded by $lambda^(-1) e^(-lambda)$, which is exponentially smaller than $lambda^(-1/2)$ and even smaller than every algebraic power $lambda^(-N)$. Hence $I(lambda) tilde.op sqrt(pi/lambda)$ as $lambda -> +infinity$.
] <am15-u2-ex-gaussian-laplace>

#recall("Taylor remainder and extreme values")[
  By #part-ref(<ra-u02-thm-extreme>, [Part VI, Chapter 2]), a continuous function on a compact set attains its maximum; by #part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3]), a $C^4$ function admits a degree-three Taylor expansion with an $O(h^4)$ Lagrange remainder bounded by $sup |f^((4))|$.
]

Notice why @am15-u2-def-laplace insists on both *global uniqueness* and *nondegeneracy* $f''(x_0) < 0$. If another point $x_1 != x_0$ ties the maximum value $f(x_1) = f(x_0)$, its neighborhood has the same exponential scale and must be assessed separately. If $f''(x_0) = 0$ (for instance $f(x) = -x^4$), the window can widen from $lambda^(-1/2)$ to $lambda^(-1/4)$ and the leading integral is no longer Gaussian.

*Proof strategy.* Decompose $[a, b]$ into three nested zones around $x_0$: the exterior $[a, b] without (x_0 - delta, x_0 + delta)$ bounded by an exponential gap $eta > 0$; an intermediate annulus $lambda^(rho - 1/2) <= |x - x_0| < delta$ controlled by a quadratic upper bound $f(x) - f_0 <= -c (x - x_0)^2$; and a shrinking inner Gaussian window $|x - x_0| <= lambda^(rho - 1/2)$ with $0 < rho < 1/6$, where Taylor's theorem expands the cubic phase and amplitude cleanly and odd powers integrate to zero by symmetry.

#theorem("Laplace method at an interior maximum")[
  Suppose $a < b$, $f in C^4([a, b])$, and $g in C^2([a, b])$. Assume $f$ has a unique global maximum on $[a, b]$ at $x_0 in (a, b)$, with $f'(x_0) = 0$ and $f''(x_0) = -alpha < 0$. Then
  $
    I(lambda) = e^(lambda f(x_0)) sqrt(2 pi / (lambda alpha)) (g(x_0) + O(lambda^(-1))) quad (lambda -> +infinity).
  $
  The implied constant in $O(lambda^(-1))$ may depend on $f, g, a, b$. When $g(x_0) != 0$, this gives the leading term with relative error $O(lambda^(-1))$; when $g(x_0) = 0$, the absolute formula $O(e^(lambda f(x_0)) lambda^(-3/2))$ remains true, though the leading nonzero term requires expanding $g$ further.
] <am15-u2-thm-laplace>

#proof[
  Write $f_0 = f(x_0)$, $beta = f'''(x_0)$, $g_0 = g(x_0)$, and $g_1 = g'(x_0)$. Because $f(x) - f_0 = -(alpha/2)(x - x_0)^2 + O(|x - x_0|^3)$ near $x_0$ and $alpha > 0$, we can fix $delta > 0$ small enough that $[x_0 - delta, x_0 + delta] subset (a, b)$ and
  $ f(x) - f_0 <= -c (x - x_0)^2 quad (|x - x_0| <= delta) $
  for $c = alpha/4 > 0$. On the compact exterior $E = [a, b] without (x_0 - delta, x_0 + delta)$, continuity of $f$ and uniqueness of the maximum at $x_0$ imply $eta = f_0 - sup_(x in E) f(x) > 0$. Thus
  $
    lr(| integral_E e^(lambda f(x)) g(x) dif x |) <= e^(lambda (f_0 - eta)) integral_a^b |g(x)| dif x = O(e^(lambda f_0) e^(-lambda eta)).
  $
  Next fix $rho in (0, 1/6)$ and define the inner radius $delta_lambda = lambda^(rho - 1/2)$ (so $delta_lambda < delta$ for all sufficiently large $lambda$). On the intermediate region $delta_lambda <= |x - x_0| <= delta$, the quadratic bound gives $f(x) - f_0 <= -c lambda^(2 rho - 1)$, so
  $
    |integral_(delta_lambda <= |x - x_0| <= delta) e^(lambda f(x)) g(x) dif x| <= 2 delta norm(g)_infinity e^(lambda f_0) exp(-c lambda^(2 rho)),
  $
  which also decays faster than every power of $lambda$ relative to $e^(lambda f_0) lambda^(-1/2)$.

  On the inner interval $|x - x_0| <= delta_lambda$, substitute $y = sqrt(lambda)(x - x_0)$ so $|y| <= lambda^rho$. Because $rho < 1/6$, both $lambda |x - x_0|^3 = |y|^3 / sqrt(lambda) <= lambda^(3 rho - 1/2) -> 0$ and $lambda |x - x_0|^4 = y^4 / lambda <= lambda^(4 rho - 1) -> 0$ uniformly on $|y| <= lambda^rho$. Using $f in C^4$ and $g in C^2$, Taylor's theorem yields
  $
    exp(lambda (f(x_0 + y/sqrt(lambda)) - f_0)) &= e^(-alpha y^2/2) exp(beta y^3/(6 sqrt(lambda)) + O(y^4/lambda)) \
    &= e^(-alpha y^2/2) (1 + beta y^3/(6 sqrt(lambda)) + O((y^4 + y^6)/lambda)),
  $
  and $g(x_0 + y/sqrt(lambda)) = g_0 + g_1 y/sqrt(lambda) + O(y^2/lambda)$, where the $O$-constants are independent of $y$ and $lambda$ because $e^(u) = 1 + u + O(u^2)$ on bounded $u$. Multiplying the two expansions produces
  $
    e^(lambda f_0) / sqrt(lambda) integral_(-lambda^rho)^(lambda^rho) e^(-alpha y^2/2) [g_0 + (g_1 y + (g_0 beta y^3)/6)/sqrt(lambda) + O((1 + y^2 + y^4 + y^6)/lambda)] dif y.
  $
  By symmetry of $[-lambda^rho, lambda^rho]$, the odd terms $y e^(-alpha y^2/2)$ and $y^3 e^(-alpha y^2/2)$ integrate to zero. Extending the leading Gaussian integral to $(-infinity, infinity)$ using
  $
    integral_(-infinity)^infinity e^(-alpha y^2/2) dif y = sqrt(2 pi / alpha)
  $
  introduces only an exponentially small tail $O(e^(-alpha lambda^(2 rho)/2))$, while integrating $(1 + y^2 + y^4 + y^6) e^(-alpha y^2/2)$ over $RR$ yields a finite constant multiplying $lambda^(-1)$. Combining the three regions establishes the theorem.
] <am15-u2-proof-laplace>

Even when the original domain of integration is unbounded---such as $[0, infinity)$---@am15-u2-thm-laplace still applies once we bound the infinite tail separately. Stirling's approximation for $n!$ (and $Gamma(lambda + 1)$) illustrates both how rescaling shifts a moving maximum to a fixed interior point and how to tame an unbounded tail.

#example("Stirling's approximation for the factorial")[
  For $lambda > 0$, start from Euler's integral $Gamma(lambda + 1) = integral_0^infinity t^lambda e^(-t) dif t$. Its integrand peaks at $t = lambda$, which moves with $lambda$. Setting $t = lambda u$ freezes the peak at $u = 1$:
  $
    Gamma(lambda + 1) = lambda^(lambda + 1) integral_0^infinity e^(lambda (log u - u)) dif u.
  $
  Here $f(u) = log u - u$ has $f'(u) = 1/u - 1 = 0$ only at $u_0 = 1$, with $f(1) = -1$ and $f''(1) = -1 < 0$. To apply @am15-u2-thm-laplace on a compact interval containing $u_0 = 1$, fix $[a, b] = [1/2, 2]$. On $(0, 1/2]$, $f'(u) = 1/u - 1 >= 1 > 0$, so $f$ attains its maximum on $(0, 1/2]$ at $u = 1/2$, giving $f(u) <= f(1/2) = -log 2 - 1/2 approx -1.193 < -1$; hence the left piece is $O(e^(-lambda (log 2 + 1/2)))$. On $[2, infinity)$, $f'(u) = 1/u - 1 <= -1/2$, so $f(u) <= f(2) - (u - 2)/2$, giving
  $
    integral_2^infinity e^(lambda (log u - u)) dif u <= e^(lambda (log 2 - 2)) integral_2^infinity e^(-lambda (u - 2)/2) dif u = (2/lambda) e^(lambda (log 2 - 2)).
  $
  Since $log 2 - 2 approx -1.3069 < -1 = f(1)$, the right tail is exponentially smaller than $e^(-lambda)$. Applying @am15-u2-thm-laplace on $[1/2, 2]$ with $alpha = 1$ and $g(u) = 1$ yields Stirling's formula:
  $
    Gamma(lambda + 1) = sqrt(2 pi lambda) (lambda/e)^lambda (1 + O(lambda^(-1))) quad (lambda -> +infinity).
  $
  For instance, at $lambda = 10$, the exact value is $10! =$ 3,628,800, while the leading term $sqrt(20 pi)(10/e)^10 approx$ 3,598,695.6 already agrees within $0.83%$ (the $O(10^(-1))$ relative correction $1/(12 lambda) approx 0.00833$ reduces the discrepancy to $0.0032%$).
] <am15-u2-ex-stirling>

What fails when a hypothesis of @am15-u2-thm-laplace is dropped? For $J(lambda) = integral_(-1)^1 e^(-lambda x^4) dif x$, the unique maximum still sits at $x_0 = 0$, yet $f''(0) = 0$. Scaling $y = lambda^(1/4) x$ yields $J(lambda) tilde.op 2 Gamma(5/4) lambda^(-1/4)$, which is parametrically larger than $lambda^(-1/2)$. Conversely, for $K(lambda) = integral_0^1 e^(lambda (x^2 - 1)) dif x$, the global maximum on $[0, 1]$ occurs at the right endpoint $x_0 = 1$ rather than in the interior, shifting the scaling again.

== Endpoint maxima and Watson's lemma <am15-u2-sec-endpoint>

When the maximum of $f$ occurs at an endpoint---say $x_0 = 0$ on $[0, b]$---the decay rate depends on whether the slope $f'(0)$ is strictly negative or zero. If $f'(0) < 0$, linear decay $f(x) - f(0) approx f'(0) x$ narrows the effective layer to width $lambda^(-1)$ instead of $lambda^(-1/2)$. We isolate the pure exponential prototype first.

#lemma("A simple endpoint estimate")[
  Let $b > 0$ and $g in C^1([0, b])$. As $lambda -> +infinity$,
  $
    integral_0^b e^(-lambda x) g(x) dif x = g(0)/lambda + O(lambda^(-2)).
  $
] <am15-u2-lem-endpoint>

#proof[
  Substitute $s = lambda x$, giving
  $
    integral_0^b e^(-lambda x) g(x) dif x = lambda^(-1) integral_0^(lambda b) e^(-s) g(s/lambda) dif s.
  $
  By the mean-value theorem (#part-ref(<ra-u03-thm-mvt>, [Part VI, Chapter 3])), $|g(s/lambda) - g(0)| <= norm(g')_infinity s/lambda$ for all $s in [0, lambda b]$. Splitting $g(s/lambda) = g(0) + (g(s/lambda) - g(0))$ and using $integral_0^infinity s e^(-s) dif s = 1$ yields
  $
    |integral_0^b e^(-lambda x) g(x) dif x - g(0)/lambda| <= |g(0)| e^(-lambda b)/lambda + norm(g')_infinity / lambda^2 integral_0^infinity s e^(-s) dif s = O(lambda^(-2)),
  $
  since $e^(-lambda b)/lambda = o(lambda^(-2))$ as $lambda -> +infinity$.
]

Notice the structural shift: @am15-u2-lem-endpoint decays as $lambda^(-1)$ if $g(0) != 0$, whereas @am15-u2-ex-gaussian-laplace decayed as $lambda^(-1/2)$. When an endpoint maximum happens to be stationary ($f'(0) = 0$, $f''(0) < 0$), integrating only the right half $[0, b]$ of the quadratic peak preserves the $lambda^(-1/2)$ scale and introduces a factor of $1/2$.

#theorem("Endpoint Laplace formulas")[
  Let $b > 0$, $f in C^4([0, b])$, and $g in C^2([0, b])$, with $g(0) != 0$ and a unique global maximum of $f$ on $[0, b]$ at $x_0 = 0$:
  $ forall x in (0, b], quad f(x) < f(0). $
  Set $ I(lambda) = integral_0^b exp(lambda f(x)) g(x) dif x. $
  + If $f'(0) < 0$, then as $lambda -> +infinity$,
    $ I(lambda) tilde.op exp(lambda f(0)) g(0)/(lambda |f'(0)|). $
  + If $f'(0) = 0$ and $f''(0) = -alpha < 0$, then as $lambda -> +infinity$,
    $ I(lambda) tilde.op exp(lambda f(0)) g(0) sqrt(pi/(2 lambda alpha)). $
] <am15-u2-thm-endpoint-laplace>

#proof[
  For the nonstationary case $f'(0) < 0$, choose $delta in (0, b]$ small enough that $f'(x) <= f'(0)/2 < 0$ on $[0, delta]$. By uniqueness of the maximum on $[0, b]$ and compactness, the exterior $[delta, b]$ contributes $O(e^(lambda (f(0) - eta)))$ for some $eta > 0$. On $[0, delta]$, $f$ is strictly decreasing and $C^4$, so the change of variable $u = f(0) - f(x)$ has inverse $x(u) in C^4([0, u_delta])$ with $x'(0) = -1/f'(0) = 1 / (|f'(0)|) > 0$. This transforms the inner integral into
  $
    e^(lambda f(0)) integral_0^(u_delta) e^(-lambda u) g(x(u)) x'(u) dif u.
  $
  Applying @am15-u2-lem-endpoint to $tilde(g)(u) = g(x(u)) x'(u) in C^1([0, u_delta])$ yields $e^(lambda f(0)) g(0)/(lambda |f'(0)|) + O(e^(lambda f(0)) lambda^(-2))$, proving (1).

  For the stationary endpoint case $f'(0) = 0$, $f''(0) = -alpha < 0$, repeat the exact three-region proof of @am15-u2-thm-laplace on the half-neighborhood $[0, lambda^(rho - 1/2)] subset [0, b]$ ($0 < rho < 1/6$). The leading Gaussian integral runs over $[0, infinity)$ instead of $(-infinity, infinity)$, giving
  $
    integral_0^infinity e^(-alpha y^2/2) dif y = sqrt(pi / (2 alpha))
  $
  and half the interior leading coefficient. On the half-interval $[0, lambda^rho]$, however, the odd $y$ and $y^3$ terms no longer cancel by symmetry: integrating $(g_1 y + g_0 beta y^3/6) e^(-alpha y^2/2)$ can produce a nonzero $O(e^(lambda f(0)) lambda^(-1))$ absolute correction---which relative to the $O(e^(lambda f(0)) lambda^(-1/2))$ leading term is an $O(lambda^(-1/2))$ relative correction (for instance, $f(x) = -x^2/2$ and $g(x) = 1 + x$ on $[0, 1]$ gives linear-amplitude contribution $(1 - e^(-lambda/2))/lambda$ against the leading term $sqrt(pi/(2 lambda))$, whereas for $f(x) = -x^2/2$ and $g(x) = 1$ both $g_1$ and $beta$ vanish). Because $O(lambda^(-1/2)) = o(1)$, the leading equivalence in (2) still holds.
]

#recall("The Gamma function integral")[
  For any real $alpha > 0$, Euler's Gamma integral is $Gamma(alpha) = integral_0^infinity s^(alpha - 1) e^(-s) dif s$, converging absolutely at $s = 0$ because $alpha > 0$ and at $s -> +infinity$ by exponential decay.
]

In @am15-u2-lem-endpoint, $g$ was assumed $C^1$ at $0$; what if the amplitude has an algebraic singularity $x^(alpha - 1)$ at the endpoint? A single clean generalization---*Watson's lemma*---handles arbitrary positive powers $x^(alpha - 1)$ ($alpha > 0$) and generates full asymptotic series term by term.

*Proof strategy.* Fix a small cutoff $delta in (0, b)$ where $|g(x) - c x^(alpha - 1)| <= C x^alpha$. Integrate $c x^(alpha - 1) e^(-lambda x)$ over $[0, infinity)$ to produce $c Gamma(alpha) lambda^(-alpha)$ (absorbing the $[delta, infinity)$ tail into an exponential error), bound the discrepancy $C x^alpha$ on $[0, infinity)$ by $C Gamma(alpha + 1) lambda^(-alpha - 1)$, and bound $[delta, b]$ directly by $e^(-lambda delta) integral_delta^b |g|$.

#theorem("Watson's lemma")[
  Let $b > 0$, $alpha > 0$, and $c != 0$. Suppose $g(x) = c x^(alpha - 1) + O(x^alpha)$ as $x -> 0^+$ and $g$ is integrable away from $0$, meaning
  $
    &exists delta_0 in (0, b), exists M > 0, forall x in (0, delta_0], \
    &quad |g(x) - c x^(alpha - 1)| <= M x^alpha, \
    &"and" quad forall delta in (0, b), quad g "is integrable on" [delta, b].
  $
  Then, as $lambda -> +infinity$,
  $
    integral_0^b exp(-lambda x) g(x) dif x = c Gamma(alpha) lambda^(-alpha) + O(lambda^(-alpha - 1)).
  $
] <am15-u2-thm-watson>

#proof[
  By the local assumption as $x -> 0^+$, there exist $delta in (0, b)$ and a constant $M > 0$ such that $|g(x) - c x^(alpha - 1)| <= M x^alpha$ for all $x in (0, delta]$. Note that $g$ is integrable on $[0, b]$ because $x^(alpha - 1)$ is integrable near $0$ and $g$ is integrable on $[delta, b]$. Split the integral at $delta$:
  $
    integral_0^b e^(-lambda x) g(x) dif x #pdf-math-align = integral_0^delta e^(-lambda x) c x^(alpha - 1) dif x #pdf-math-break
    #pdf-math-align + integral_0^delta e^(-lambda x) (g(x) - c x^(alpha - 1)) dif x + integral_delta^b e^(-lambda x) g(x) dif x.
  $
  For the main term, write $integral_0^delta = integral_0^infinity - integral_delta^infinity$ and substitute $s = lambda x$ in the infinite integral to obtain $c Gamma(alpha) lambda^(-alpha)$. On $[delta, infinity)$, for $lambda >= 1$ and $x >= delta$,
  $
    integral_delta^infinity e^(-lambda x) x^(alpha - 1) dif x <= e^(-(lambda - 1) delta) integral_delta^infinity e^(-x) x^(alpha - 1) dif x = O(e^(-lambda delta)).
  $
  For the local error term, extending the upper limit from $delta$ to $infinity$ gives
  $
    lr(| integral_0^delta e^(-lambda x) (g(x) - c x^(alpha - 1)) dif x |) <= M integral_0^infinity e^(-lambda x) x^alpha dif x = M Gamma(alpha + 1) lambda^(-alpha - 1).
  $
  Finally, the exterior piece satisfies
  $
    lr(| integral_delta^b e^(-lambda x) g(x) dif x |) <= e^(-lambda delta) integral_delta^b |g(x)| dif x = O(e^(-lambda delta)).
  $
  Because $e^(-lambda delta) = o(lambda^(-alpha - 1))$ as $lambda -> +infinity$, summing all bounds leaves $O(lambda^(-alpha - 1))$.
]

If $g$ admits a full expansion $g(x) = sum_(k=0)^N c_k x^(alpha_k - 1) + O(x^(alpha_(N+1) - 1))$ near $0^+$ with $0 < alpha_0 < alpha_1 < dots.c$, integrate the displayed monomials as above and bound the remainder integral by $O(lambda^(-alpha_(N+1)))$. This gives a Poincar#("\u{00E9}") series in powers $lambda^(-alpha_k)$.

#example("Recovering the Chapter 1 divergent series via Watson's lemma")[
  In @am15-u1-ex-factorial, set $epsilon = 1/lambda$ and substitute $t = lambda x$ so that
  $
    F(1/lambda) = lambda integral_0^infinity e^(-lambda x)/(1 + x) dif x.
  $
  Here $g(x) = (1 + x)^(-1) = sum_(k=0)^N (-1)^k x^k + O(x^(N+1))$ near $x = 0$, while the right tail satisfies
  $
    integral_1^infinity e^(-lambda x)/(1 + x) dif x <= e^(-lambda)/lambda.
  $
  Splitting at $b = 1$ and applying @am15-u2-thm-watson with $alpha_k = k + 1$ and $c_k = (-1)^k$ recovers
  $
    F(1/lambda) = sum_(k=0)^N (-1)^k k! lambda^(-k) + O(lambda^(-N - 1)),
  $
  matching Chapter 1's finite geometric expansion.
] <am15-u2-ex-watson-factorial>

== Stationary phase for oscillatory integrals <am15-u2-sec-stationary>

When the exponential factor is purely imaginary---$e^(i lambda phi(x))$ with $phi$ real---its modulus equals $1$ at every point. Localization cannot come from decay; instead, it comes from *destructive interference* wherever $phi'(x) != 0$.

#recall("Riemann\u{2013}Lebesgue cancellation")[
  By Part VII's #part-ref(<cha-c05-thm-riemann-lebesgue>, [Riemann--Lebesgue lemma]), the oscillatory integral $integral_RR e^(i lambda x) a(x) dif x$ tends to zero as $lambda -> +infinity$ for integrable $a$; repeated integration by parts turns $C_c^infinity$ smoothness into decay faster than every power of $lambda$ whenever the phase derivative never vanishes.
]

Let us prove that non-stationary rapid-decay mechanism explicitly first so we see exactly where $1/phi'(x)$ fails.

#lemma("Non-stationary oscillatory integration by parts")[
  Let $phi in C^(infinity)(RR; RR)$ and $a in C_c^(infinity)(RR; CC)$. If $phi'(x) != 0$ for all $x in op("supp")(a)$, then for every integer $M >= 1$,
  $
    integral_RR e^(i lambda phi(x)) a(x) dif x = O(lambda^(-M)) quad (lambda -> +infinity).
  $
] <am15-u2-lem-nonstationary>

#proof[
  Because $op("supp")(a)$ is compact and $phi'$ is continuous and nowhere zero on $op("supp")(a)$, $|phi'|$ attains a strictly positive minimum there. Define the differential operator $L u = (u / (i phi'))'$ acting on $C_c^(infinity)(RR; CC)$ functions supported inside $op("supp")(a)$. Since $(i lambda phi')^(-1) d/(d x) e^(i lambda phi) = e^(i lambda phi)$, integrating by parts (#part-ref(<ra-u04-thm-integration-by-parts>, [Part VI, Chapter 4])) with no boundary terms gives
  $
    integral_RR e^(i lambda phi(x)) a(x) dif x = (-lambda)^(-1) integral_RR e^(i lambda phi(x)) (L a)(x) dif x.
  $
  Since $L a in C_c^infinity$ also has support inside $op("supp")(a)$, iterating $M$ times gives $(-lambda)^(-M) integral_RR e^(i lambda phi) (L^M a) dif x$, whose modulus is bounded by
  $
    lambda^(-M) integral_RR |L^M a| dif x = O(lambda^(-M)).
  $
]

Where $phi'(x_0) = 0$, the denominator in $(i lambda phi')^(-1)$ blows up and @am15-u2-lem-nonstationary breaks down. At a nondegenerate critical point, $phi(x) approx phi(x_0) + phi''(x_0)(x - x_0)^2 / 2$, so a net phase variation of $O(1)$ occurs over $|x - x_0| = O(lambda^(-1/2))$.

#definition("Nondegenerate stationary point and Fresnel integral")[
  For $phi in C^2(RR; RR)$, a point $x_0 in RR$ is a *nondegenerate stationary point* of $phi$ if its first derivative vanishes while its second derivative does not:
  $
    &x_0 "is a nondegenerate stationary point of" phi \
    &quad <=> phi'(x_0) = 0 and phi''(x_0) != 0.
  $
  For $sigma in {-1, 1}$, the oscillatory *Fresnel integral* is defined via Gaussian damping:
  $
    integral_RR e^(i lambda sigma t^2/2) dif t := lim_(eta -> 0^+) integral_RR e^((i lambda sigma/2 - eta) t^2) dif t = sqrt(2 pi / lambda) e^(i pi sigma / 4).
  $
] <am15-u2-def-stationary>

#example("A quadratic stationary point")[
  Let $chi in C_c^(infinity)(RR)$ satisfy $chi(x) = 1$ for $|x| <= 1/2$ and $chi(x) = 0$ for $|x| >= 1$. For
  $ I(lambda) = integral_RR e^(i lambda x^2/2) chi(x) dif x, $
  The phase $x^2/2$ has its unique stationary point at $0$, with curvature $1$. To replace $chi$ by $1$, use the difference $b(x) = chi(x) - 1$ on the *whole real line*. It vanishes near $0$ and is constant on the tails. Its oscillatory improper integral converges, and integration by parts using $(i lambda x)^(-1) d/(d x)$ has no boundary term at infinity because $b(x)/x -> 0$. The first new amplitude $(b/x)'$ is integrable; after $j >= 1$ integrations the amplitude is smooth, vanishes near $0$, and is $O(|x|^(-2 j))$ on the tails. Thus the difference is $O(lambda^(-M))$ for every integer $M >= 1$.

  The whole-line improper Fresnel integral agrees with @am15-u2-def-stationary: integrating each damped tail once by parts using $((i lambda - 2 eta) x)^(-1) d/(d x)$ bounds the part beyond $|x| = R$ by $O(1/(lambda R))$ uniformly in $eta >= 0$. Passing to the damping limit on finite intervals, then letting $R -> infinity$, gives
  $
    integral_RR e^(i lambda x^2/2) chi(x) dif x = e^(i pi/4) sqrt(2 pi / lambda) + O(lambda^(-M)) quad (M >= 1).
  $
  Reversing the sign of the phase leaves the error estimate unchanged and replaces $e^(i pi/4)$ by $e^(-i pi/4)$.
] <am15-u2-ex-quadratic-stationary>

*Proof strategy.* Split off a compactly supported neighborhood of $x_0$, leaving a nonstationary piece that decays rapidly. Straighten the phase to a signed quadratic by the one-dimensional Morse substitution, then compare the even part of the transformed amplitude with a cutoff times its value at the saddle. The difference vanishes to second order and admits one extra integration by parts.

#theorem("One-dimensional stationary phase")[
  Let $phi in C^(infinity)(RR; RR)$ and $a in C_c^(infinity)(RR; CC)$. Suppose $phi'$ vanishes inside $op("supp")(a)$ only at an interior point $x_0$ of $op("supp")(a)$ and that $x_0$ is nondegenerate:
  $
    &(exists delta > 0, thin (x_0 - delta, x_0 + delta) subset.eq op("supp")(a)) \
    &quad and {x in op("supp")(a) | phi'(x) = 0} = {x_0} and phi''(x_0) != 0.
  $
  Put $sigma = 1$ if $phi''(x_0) > 0$ and $sigma = -1$ if $phi''(x_0) < 0$. Then
  $
    integral_RR e^(i lambda phi(x)) a(x) dif x = e^(i lambda phi(x_0) + i pi sigma/4) sqrt(2 pi / (lambda |phi''(x_0)|)) a(x_0) + O(lambda^(-3/2)).
  $
  If $a(x_0) = 0$, the leading coefficient vanishes and the entire integral is $O(lambda^(-3/2))$. The implied constant is for fixed $a$ and $phi$; uniform families also require quantitative control of the nonstationary and Morse-region bounds.
] <am15-u2-thm-stationary>

#proof[
  Choose $chi in C_c^(infinity)(RR)$ equal to $1$ on a small neighborhood of $x_0$ and supported inside the interval where the Morse map exists. By @am15-u2-lem-nonstationary, the piece with $(1 - chi) a$ is $O(lambda^(-2))$ (in fact $O(lambda^(-M))$ for all $M$). Near $x_0$, writing $phi(x) - phi(x_0) = sigma (x - x_0)^2 h(x)$ with $h(x_0) = frac(|phi''(x_0)|, 2) > 0$ produces a smooth diffeomorphism $t(x) = (x - x_0) sqrt(2 h(x))$ satisfying $phi(x) = phi(x_0) + sigma t^2/2$ and $x'(0) = 1/sqrt(|phi''(x_0)|)$.

  Setting $b(t) = (chi a)(x(t)) x'(t) in C_c^(infinity)(RR)$ gives $b(0) = a(x_0)/sqrt(|phi''(x_0)|)$ and reduces the integral to
  $
    e^(i lambda phi(x_0)) integral_RR e^(i lambda sigma t^2/2) b(t) dif t.
  $
  Only the even part of $b$ contributes. With an even cutoff $chi_0$ as in @am15-u2-ex-quadratic-stationary, write $(b(t) + b(-t))/2 = b(0) chi_0(t) + t^2 r(t)$, where $r$ is smooth and compactly supported. The cutoff contribution is the stated Fresnel term plus $O(lambda^(-2))$ by that example, for either sign of $sigma$. For the other contribution, integration by parts gives
  $
    integral_RR e^(i lambda sigma t^2/2) t^2 r(t) dif t = -(i lambda sigma)^(-1) integral_RR e^(i lambda sigma t^2/2) (t r(t))' dif t.
  $
  For any smooth compactly supported amplitude $c$, the integral with phase $sigma t^2/2$ is $O(lambda^(-1/2))$: the interval $|t| <= lambda^(-1/2)$ has this length order, and on its complement one integration by parts bounds both the endpoint terms and the integral by $O(lambda^(-1/2))$. Indeed, for $d = lambda^(-1/2)$ the boundary factors are bounded by $norm(c)_infinity/(lambda d)$, and the derivative of $c/t$ has integral at most $(integral_RR |c'| + 2 norm(c)_infinity)/d$ on $|t| >= d$. Apply this bound to $c = (t r(t))'$ to obtain the asserted $O(lambda^(-3/2))$ remainder.
] <am15-u2-proof-stationary>

Why are compact support ($a in C_c^infinity$) and nondegeneracy ($phi''(x_0) != 0$) non-negotiable in @am15-u2-thm-stationary? If we replace $a$ by the indicator function of $[0, 1]$ (sharp cutoff, not vanishing at endpoints), no stationary point exists at all, yet
$
  integral_0^1 e^(i lambda x) dif x = (e^(i lambda) - 1)/(i lambda)
$
contributes $O(lambda^(-1))$ from the endpoints---larger than the $O(lambda^(-3/2))$ remainder! Likewise, if $phi(x) = x^3/3$ has a degenerate stationary point $phi'(0) = phi''(0) = 0$, rescaling $y = lambda^(1/3) x$ produces $O(lambda^(-1/3))$ rather than $O(lambda^(-1/2))$.

== Steepest descent and complex saddles <am15-u2-sec-steepest>

In stationary phase, oscillation prevented us from applying Laplace's method directly. When $Phi(z)$ and $A(z)$ are *holomorphic*, complex contour deformation bridges both regimes: we move the path of integration away from the real axis onto a curve where $Im Phi(z)$ stays constant (removing rapid oscillations) and $Re Phi(z)$ drops as steeply as possible away from a critical point.

#recall("Cauchy's theorem and contour invariance")[
  By Part VII's #part-ref(<cha-c02>, [Cauchy's theorem and residue calculus]), if an integrand is holomorphic on an open set containing a deformed contour and the homotopy between two paths, their integrals are equal; crossing a pole adds a $2 pi i$ residue, and shifting an infinite contour requires the connecting segments at infinity to vanish.
]

#definition("Steepest-descent path")[
  Let $Phi$ be holomorphic near a critical point $z_0$ where $Phi'(z_0) = 0$. A smooth curve $z : (-s_0, s_0) -> CC$ ($s_0 > 0$) is a local *steepest-descent path* through $z_0$ if it passes regularly through $z_0$, keeps $Im(Phi)$ constant, and gives $Re(Phi)$ a strict local maximum at $s = 0$ with quadratic decay:
  $
    &z(0) = z_0 and z'(0) != 0 \
    &quad and (forall s in (-s_0, s_0), quad Im(Phi(z(s))) = Im(Phi(z_0))) \
    &quad and (forall s in (-s_0, s_0) without {0}, quad Re(Phi(z(s))) < Re(Phi(z_0))) \
    &quad and (exists q > 0, quad Phi(z(s)) = Phi(z_0) - q/2 s^2 + O(s^3) quad (s -> 0)).
  $
] <am15-u2-def-steepest>

Because $Re(Phi)$ is harmonic when $Phi$ is holomorphic (#part-ref(<cha-c03-thm-harmonic-mean-value>, [Part VII, Chapter 3])), it has no interior local maxima unless it is constant on the connected domain. Every critical point with $Phi'(z_0) = 0$ and $Phi''(z_0) != 0$ is a geometric *saddle*. Writing $Phi''(z_0) = r e^(i theta_0)$ ($r > 0$) and $z - z_0 = s e^(i alpha)$ gives
$ Phi(z) - Phi(z_0) = (r/2) s^2 e^(i(theta_0 + 2 alpha)) + O(s^3). $
For the quadratic term to be negative real, choose $alpha = (pi - theta_0)/2$ modulo $pi$. This is the tangent direction of the descent path, not necessarily the path itself, since higher Taylor terms can have an imaginary part. The perpendicular direction $alpha = -theta_0/2$ modulo $pi$ has positive quadratic term and is tangent to the ascent path.

#example("A Gaussian integral with a complex saddle")[
  For fixed real $a$ and $lambda > 0$, evaluate the oscillatory integral
  $ I(lambda, a) = integral_RR exp(-lambda x^2/2 + i lambda a x) dif x. $
  Here $Phi(z) = -z^2/2 + i a z$ is entire. Its derivative $Phi'(z) = -z + i a$ vanishes at the unique saddle $z_0 = i a$, where $Phi(z_0) = -a^2/2$ and $Phi''(z_0) = -1$ ($theta_0 = pi$, so descent directions have $alpha = 0, pi$, i.e., horizontal!). Shifting the contour from $RR$ to $z(s) = s + i a$ ($s in RR$) via rectangles $[-R, R] -> [R, R + i a] -> [R + i a, -R + i a] -> [-R + i a, -R]$ crosses no singularities because the integrand is entire. Along the vertical ends $z = plus.minus R + i y$ ($0 <= |y| <= |a|$), the integrand modulus is bounded by $exp(-lambda (R^2 - a^2)/2) -> 0$ as $R -> infinity$. On the shifted horizontal contour, $Phi(s + i a) = -a^2/2 - s^2/2$, turning the integral into a pure real Gaussian:
  $
    I(lambda, a) = e^(-lambda a^2/2) integral_RR e^(-lambda s^2/2) dif s = sqrt(2 pi / lambda) e^(-lambda a^2/2).
  $
] <am15-u2-ex-complex-gaussian>

*Proof strategy.* Once Cauchy's theorem has legally deformed the contour onto a descent path through a unique dominant simple saddle $z_0$, parameterize a small segment $[-delta, delta]$ around $z_0$ so that $Phi(z(s)) = Phi(z_0) - q s^2/2 + O(s^3)$. The exact same rescaling $u = sqrt(lambda) s$ and odd-term cancellation as in Laplace's method (@am15-u2-thm-laplace) yield the local Gaussian coefficient, while global descent along the rest of the contour bounds the exterior exponentially.

#theorem("Local saddle contribution on a descent contour")[
  Suppose $Phi$ and $A$ are holomorphic near a simple saddle $z_0$, with $Phi'(z_0) = 0$ and $Phi''(z_0) != 0$. Assume a valid contour deformation, including vanishing connecting pieces at infinity if needed, preserves the integral and brings the contour through $z_0$ in oriented smooth coordinates $z(s)$ with $z(0) = z_0$ and $z'(0) != 0$. Suppose on a fixed symmetric local segment $|s| <= d$ that
  $ Phi(z(s)) = Phi(z_0) - q s^2/2 + O(s^3), quad q > 0, $
  with $d > 0$ small enough that $Re(Phi(z(s)) - Phi(z_0)) <= -q s^2/4$ there. Assume the rest of the contour contributes $O(e^(lambda Re(Phi(z_0))) lambda^(-3/2))$.
  $
    integral_Gamma e^(lambda Phi(z)) A(z) dif z = e^(lambda Phi(z_0)) A(z_0) z'(0) sqrt(2 pi / (lambda q)) + O(e^(lambda Re(Phi(z_0))) lambda^(-3/2)).
  $
  The orientation of the deformed contour enters through the sign of $z'(0)$. If multiple saddles tie the maximum of $Re(Phi)$, their contributions must be summed and may interfere.
] <am15-u2-thm-steepest>

#proof-sketch[
  The complement of the fixed local segment already satisfies the required bound. Within the segment, split off $|s| <= lambda^(rho - 1/2)$ with $0 < rho < 1/6$; the remaining annulus is exponentially small relative to $e^(lambda Re(Phi(z_0)))$ by the quadratic upper bound. In the shrinking interval substitute $u = sqrt(lambda) s$ and expand
  $
    A(z(s)) z'(s) &= A(z_0) z'(0) + c_1 s + O(s^2), \
    exp(lambda (Phi(z(s)) - Phi(z_0))) &= e^(-lambda q s^2/2) (1 + c_2 lambda s^3 + O(lambda s^4 + lambda^2 s^6)),
  $
  matching the proof of @am15-u2-thm-laplace. By parity, the linear and cubic odd corrections integrate to zero over $[-lambda^rho, lambda^rho]$, giving $e^(lambda Phi(z_0)) A(z_0) z'(0) sqrt(2 pi/(lambda q))$ up to $O(e^(lambda Re(Phi(z_0))) lambda^(-3/2))$. Constructing the global steepest-descent contour and proving exponential smallness along the remaining path depend on global topology and growth estimates for $Phi$ and $A$; see Wong [5, Ch. 2] and Olver [4].
] <am15-u2-proof-steepest>

A local saddle formula never verifies its own contour deformation. With $A(z) = 1/(z^2 + 1)$ in @am15-u2-ex-complex-gaussian and both horizontal lines oriented left to right, shifting up for $a > 1$ adds $2 pi i op("Res")(e^(lambda Phi) A, i)$ to the shifted integral to recover the original one. Shifting down for $a < -1$ instead adds $-2 pi i op("Res")(e^(lambda Phi) A, -i)$. In either case the crossed pole has real phase $1/2 - |a|$, which exceeds the saddle value $-a^2/2$ by $(|a| - 1)^2/2$.

Taken together, Laplace's method, Watson's lemma, stationary phase, and steepest descent solve the opening challenge: large-$lambda$ integrals collapse onto isolated critical or boundary points whose local normal forms (linear, quadratic, or complex saddle) dictate exact powers of $lambda$, provided global uniqueness, compact-support cutoffs, or valid contour homotopies control everything outside.

#key-idea[
  First locate every dominant maximum, endpoint, stationary point, or accessible saddle, then choose a local rescaling ($lambda^(-1)$ at linear endpoints, $lambda^(-1/2)$ at quadratic peaks or nondegenerate saddles) that makes the exponent order one. The leading coefficient is local, whereas the validity of the asymptotic approximation is global.
]

== Exercises <am15-u2-sec-exercises>

#exercise("Boundary versus interior scaling")[
  Apply the endpoint lemma to the integral
  $
    integral_0^1 e^(-lambda x) (1 + x) dif x
  $
  and find the first two terms by expanding the amplitude near zero. Compare its leading order with the interior Gaussian example.
] <am15-u2-exer-endpoint>

#exercise("Two stationary points")[
  For a smooth compactly supported amplitude $a$ whose support contains both critical points of $phi(x) = x^3/3 - x$ in its interior, locate those points, compute the two leading stationary-phase contributions, and explain why their sum can depend on $lambda$ through interference. Specialize to an admissible amplitude satisfying $a(-1) = a(1) = 1$, find the values of $lambda$ where the leading term vanishes, and state what governs the size of the integral there.
] <am15-u2-exer-two-stationary>

#exercise("Check contour hypotheses")[
  The function $e^(-z^2)$ is entire, while $1/(1 + z^2)$ has poles at $z = plus.minus i$. Explain why contour deformation for the first integrand is not obstructed by finite singularities and why a proposed path crossing either pole for the second integral is invalid. State separately what must be checked at infinity.
] <am15-u2-exer-contour>

#reference-note[
  Laplace's method, Watson's lemma, stationary phase, and steepest descent are developed in Bender and Orszag [1, Chapter 6, "Asymptotic Expansion of Integrals"], Olver [4], Wong [5], and NIST DLMF [6, Chapter 2]. The local stationary-phase estimate is proved here; steepest descent is given as a proof sketch that takes the contour deformation and the exterior bound as hypotheses.
]
