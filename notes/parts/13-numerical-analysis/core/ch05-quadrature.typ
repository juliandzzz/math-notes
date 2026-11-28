#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem, lean-source,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table, data-table
#import "/notes/common/lean.typ": lean-snippet

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Numerical Quadrature and Differentiation <na-unit-quadrature>

Definite integrals such as $integral_0^1 e^(-x^2) dif x$ rarely admit elementary
antiderivatives, and experimentally sampled functions are available only at discrete
nodes. At first glance, numerical integration (quadrature) and numerical differentiation
seem like reverse facets of the same finite-difference calculus. In finite precision, they
behave oppositely: integrating a function on $[a, b]$ averages values over the mesh so a
positive-weight rule amplifies evaluation noise by at most $(b - a) delta$, whereas
approximating $f'(x)$ via $(f(x + h) - f(x))/h$ divides sample errors by $h$, producing a
worst-case $O(u / h)$ noise bound when evaluation errors are $O(u)$.

How do we construct quadrature rules whose weights never destabilize rounding errors, how
does orthogonal polynomial geometry double the polynomial exactness of $n$-point rules,
and what optimal step size $h$ balances truncation error against rounding cancellation in
numerical differentiation?

#prerequisites[
  - *Formal Part XIII Core:* Standard floating-point model and cancellation
    (@na-def-standard-model, @na-def-cancellation), and polynomial interpolation and
    remainder formulas from Chapter 4 (@na-thm-interpolation).
  - *Formal Part IV and Part VI Core:* Results from Part VI, Chapter 2
    (#part-ref(<ra-u02-thm-ivt>, [Intermediate Value Theorem]), #part-ref(<ra-u02-thm-extreme>,
    [Extreme Value Theorem])), Part VI, Chapter 3 (#part-ref(<ra-u03-thm-rolle>,
    [Rolle's theorem]), #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem])), and Part VI,
    Chapter 4 (#part-ref(<ra-u04-thm-cont-integrable>, [Riemann integrability]),
    #part-ref(<ra-u04-thm-integration-by-parts>, [integration by parts])); and
    inner-product orthogonality (#part-ref(<co3-def-inner-product>, [Part IV, Chapter 5])).
  - *Informal intuition (for motivation only):* Area under curves, Riemann sums, and
    secant slopes.
]

#reading-guide((
  (
    [Interpolatory quadrature and weight conditioning],
    [Higham [H], conditioning of quadrature weights],
    [@na-def-quadrature, @na-ex-nc-negative],
  ),
  (
    [Composite trapezoidal and Simpson error bounds],
    [Self-contained Peano and Cauchy-MVT derivations],
    [@na-thm-trapezoid, @na-prop-simpson],
  ),
  (
    [Legendre polynomials and Gauss--Legendre quadrature],
    [Higham [H], Gaussian quadrature stability; Part VI integration],
    [@na-lem-op-roots, @na-thm-gauss-legendre],
  ),
  (
    [Finite-difference truncation--rounding trade-off],
    [Higham [H], step selection; Lean exact identity],
    [@na-prop-diff-tradeoff],
  ),
))

== Interpolatory quadrature and conditioning

#recall("Lagrange interpolation and integration by parts")[
  Every $n$ distinct nodes determine a unique interpolant $p_(n-1) = sum_(i=1)^n f(x_i) ell_i$
  (@na-thm-interpolation). Integration by parts (#part-ref(<ra-u04-thm-integration-by-parts>,
  [Part VI, Chapter 4])) and Taylor remainders (#part-ref(<ra-u03-thm-taylor>, [Part VI,
  Chapter 3])) convert exactness on polynomials into sharp integral error bounds.
]

Given nodes $a <= x_1 < dots.c < x_n <= b$, replacing $f$ by its degree-$<= (n-1)$
interpolant $p_(n-1)$ (@na-def-lagrange) and integrating produces a linear combination of
sample values.

#definition("Quadrature rule, exactness, and weight conditioning")[
  An *$n$-point quadrature rule* on $[a, b]$ specifies nodes $x_1, dots.c, x_n in [a, b]$
  and weights $w_1, dots.c, w_n in RR$, approximating $I(f) = integral_a^b f(x) dif x$ by
  $
    Q_n (f) = sum_(i=1)^n w_i f(x_i).
  $
  The rule is *interpolatory* if every weight integrates its Lagrange basis polynomial, and
  has *degree of exactness $d$* if it integrates every polynomial of degree at most $d$
  exactly while failing on some polynomial of degree at most $d + 1$:
  $
    "interpolatory" &<==> forall i in {1, dots.c, n}, quad w_i = integral_a^b ell_i (x) dif x, \
    "degree of exactness" d &<==> (forall p in cal(P)_d, Q_n (p) = I(p)) \
                            &quad and (exists q in cal(P)_(d+1), Q_n (q) != I(q)).
  $
  Under sample perturbations
  $abs(tilde(f)(x_i) - f(x_i)) <= delta$, the absolute quadrature perturbation obeys
  $
    abs(Q_n (tilde(f)) - Q_n (f)) <= (sum_(i=1)^n abs(w_i)) delta.
  $
] <na-def-quadrature>

Look closely at the sensitivity factor $sum_(i=1)^n abs(w_i)$ in @na-def-quadrature.
Whenever a rule is exact for constant functions ($Q_n (1) = b - a$), we have
$sum_(i=1)^n w_i = b - a$. If every weight is *nonnegative* ($w_i >= 0$), then
$sum_(i=1)^n abs(w_i) = b - a$, achieving the smallest possible conditioning factor. By
contrast, interpolating at many equally spaced points (*high-order Newton--Cotes rules*)
produces oscillating Lagrange basis polynomials whose integrals turn negative.

#example("High-order Newton\u{2013}Cotes weights turn negative")[
  On $[0, 8]$ with equally spaced nodes $x_i = i$ ($i = 0, dots.c, 8$), integrating the
  degree-$8$ Lagrange basis yields the exact weights
  $
    w = 1/14175 (3956, 23552, -3712, 41984, -18160, 41984, -3712, 23552, 3956).
  $
  Although $sum_(i=0)^8 w_i = 8$, the alternating negative weights inflate
  $
    sum_(i=0)^8 abs(w_i) = 54856 / 4725 approx 11.61 > 8,
  $
  and as $n -> infinity$ the ratio $(sum abs(w_i))/(b - a)$ diverges exponentially just like
  the Lebesgue constant (@na-ex-runge). Subdividing $[a, b]$ into small panels or choosing
  orthogonal-polynomial nodes avoids negative weights completely.
] <na-ex-nc-negative>

== Composite Newton--Cotes rules

Rather than raising the polynomial degree globally on $[a, b]$, composite rules apply a
low-degree rule with positive weights on each panel of width $h = (b - a)/N$.

#definition("Composite trapezoidal and Simpson rules")[
  Partition $[a, b]$ into $N >= 1$ subintervals by $x_j = a + j h$ with $h = (b - a)/N$.
  The *composite trapezoidal rule* is
  $
    T_h = h (1/2 f(a) + sum_(j=1)^(N-1) f(x_j) + 1/2 f(b)).
  $
  When $N$ is even, pairing adjacent cells $[x_(2j-2), x_(2j)]$ with quadratic
  interpolation produces the *composite Simpson rule*
  $
    S_h = (h / 3) (f(x_0) + f(x_N) + 4 sum_(j=1)^(N/2) f(x_(2j-1)) + 2 sum_(j=1)^(N/2 - 1) f(x_(2j))).
  $
] <na-def-composite-rules>

Notice that every weight in both $T_h$ and $S_h$ is strictly positive and sums to $b - a$.
We prove sharp global error bounds for both rules.

#theorem("Trapezoid error")[
  If $f in C^2[a, b]$, then
  $
    abs(integral_a^b f(x) dif x - T_h) <= ((b - a) / 12) h^2 max_(x in [a, b]) abs(f''(x)).
  $
] <na-thm-trapezoid>

*Proof strategy.* Represent the linear interpolation remainder $q(s) = f(x_j + s) - L_j (x_j + s)$
on a single cell $[x_j, x_(j+1)]$ via the boundary-value Green's function for $q'' = f''$,
integrate $q(s)$ in $s$, and sum over all $N = (b - a)/h$ cells.

#proof[
  On a cell $[x_j, x_(j+1)]$, let $L_j$ be the linear interpolant of $f$ at its endpoints
  and put $q(s) = f(x_j + s) - L_j (x_j + s)$ for $0 <= s <= h$. Then $q(0) = q(h) = 0$
  and $q''(s) = f''(x_j + s)$. Integrating $q''$ twice with boundary conditions $q(0) = q(h) = 0$
  gives
  $
    q(s) = - ((h - s) / h) integral_0^s r f''(x_j + r) dif r - (s / h) integral_s^h (h - r) f''(x_j + r) dif r.
  $
  Integrating over $s in [0, h]$ and reversing the order of integration in $r$ and $s$
  yields the exact local error formula
  $
    I_j - T_j = integral_(x_j)^(x_(j+1)) f dif x - T_j = -1/2 integral_0^h s(h - s) f''(x_j + s) dif s.
  $
  Since $s(h - s) >= 0$ on $[0, h]$ and $integral_0^h s(h - s) dif s = h^3 / 6$, we obtain
  $
    abs(I_j - T_j) <= h^3 / 12 max_(x in [x_j, x_(j+1)]) abs(f''(x)).
  $
  Summing over the $N = (b - a)/h$ cells proves
  $
    abs(integral_a^b f(x) dif x - T_h) <= N h^3 / 12 norm(f'')_infinity = ((b - a)/12) h^2 norm(f'')_infinity.
  $
]

#remark("Composite Simpson rule")[
  For even $N$ and $x_j = a + j h$,
  $
    S_h = (h / 3) (f(x_0) + f(x_N) + 4 sum_(j=1)^(N/2) f(x_(2j-1)) + 2 sum_(j=1)^(N/2 - 1) f(x_(2j))).
  $
] <na-form-simpson>

Even though Simpson's rule is derived from quadratic ($n = 3$) interpolation, symmetry
around each midpoint cancels the cubic error term automatically, raising exactness to
degree $3$ and convergence to fourth order at the exact same $N + 1$ evaluations as $T_h$.

#proposition("Simpson error bound")[
  If $N$ is even and $f in C^4[a, b]$, then
  $
    abs(integral_a^b f(x) dif x - S_h) <= ((b - a) / 180) h^4 max_(x in [a, b]) abs(f^((4))(x)).
  $
] <na-prop-simpson>

*Proof strategy.* On a symmetric panel $[-h, h]$ around the midpoint $m$, differentiate
the error function $E(t)$ three times with respect to the half-width $t$, apply Cauchy's
mean-value theorem three times against $t^5$, and sum over all $N/2$ paired panels.

#proof[
  Shift a single double panel $[x_(2j-2), x_(2j)]$ to $[-h, h]$ by $x = x_(2j-1) + s$, and
  define for $t in [0, h]$
  $
    E(t) = integral_(-t)^t g(s) dif s - t/3 (g(-t) + 4 g(0) + g(t)),
  $
  where $g(s) = f(x_(2j-1) + s)$. Direct differentiation gives $E(0) = 0$,
  $
    E'(t) &= 2/3 (g(t) + g(-t)) - 4/3 g(0) - t/3 (g'(t) - g'(-t)), \
    E''(t) &= 1/3 (g'(t) - g'(-t)) - t/3 (g''(t) + g''(-t)), \
    E'''(t) &= -t/3 (g'''(t) - g'''(-t)),
  $
  with $E'(0) = E''(0) = 0$. Applying Cauchy's mean-value theorem three times to $E(t)$
  and $t^5$ on $[0, h]$ yields intermediate points $0 < t_3 < t_2 < t_1 < h$ with
  $
    E(h) / h^5 = E'(t_1) / (5 t_1^4) = E''(t_2) / (20 t_2^3) = E'''(t_3) / (60 t_3^2) = -(g'''(t_3) - g'''(-t_3)) / (180 t_3).
  $
  By the ordinary mean-value theorem (#part-ref(<ra-u03-thm-mvt>, [Part VI, Chapter 3])) on
  $[-t_3, t_3]$, $g'''(t_3) - g'''(-t_3) = 2 t_3 g^((4))(s_*)$ for some
  $s_* in (-t_3, t_3)$, giving $E(h) = -(h^5 / 90) g^((4))(s_*)$. Summing over all $N/2$
  double panels and substituting $N/2 = (b - a)/(2 h)$ produces the bound
$((b - a)/180) h^4 norm(f^((4)))_infinity$.
]

#example("Trapezoid error versus its bound")[
  For $f(x) = x^4$ on $[0, 1]$ with $N = 4$ and $h = 1/4$,
  $
    T_h = 1/4 (1/2 dot 0^4 + (1/4)^4 + (1/2)^4 + (3/4)^4 + 1/2 dot 1^4) = 113/512,
  $
  while $I = 1/5$. Thus the actual error is $abs(I - T_h) = 53/2560 approx 0.0207$. Since
  $max_(x in [0, 1]) abs(f''(x)) = 12$, @na-thm-trapezoid gives
  $h^2 dot 12/12 = 1/16 = 0.0625$, about three times the actual error, because
  $f''(x) = 12 x^2$ averages $4$ over $[0, 1]$ while the uniform bound replaces it by
  its endpoint maximum $12$.
] <na-ex-trapezoid-bound>

#example("A checkable quadrature result")[
  Simpson's rule applied once to $f(x) = x^3$ on $[0, 1]$ gives
  $(1/6)(f(0) + 4 f(1/2) + f(1)) = 1/4$, matching the exact integral because
  $f^((4)) equiv 0$ makes the error bound in @na-prop-simpson vanish despite the rule
  being derived from quadratic interpolation (reproduced in exact rational arithmetic by
  the companion script; @na-ex-5-3 contrasts this with $x^4$, where $f^((4)) != 0$).
] <na-ex-simpson>

== Orthogonal polynomials and Gaussian quadrature

An arbitrary $n$-point interpolatory rule has $n$ fixed nodes and achieves degree of
exactness at least $n - 1$. Allowing the *nodes themselves* to vary adds $n$ more degrees
of freedom, suggesting exactness up to degree $2 n - 1$---and orthogonality realizes that
optimum with strictly positive weights.

#definition("Legendre polynomials and Gauss\u{2013}Legendre quadrature")[
  On $[-1, 1]$, the *degree-$n$ Legendre polynomial* $P_n$ is given by Rodrigues's
  formula
  $
    P_n (s) = 1 / (2^n n!) dif^n / (dif s^n) ((s^2 - 1)^n), quad n >= 0.
  $
  In particular $P_0(s) = 1$, $P_1(s) = s$, and $P_2(s) = 1/2 (3 s^2 - 1)$. By $n$-fold
  integration by parts (#part-ref(<ra-u04-thm-integration-by-parts>, [Part VI,
  Chapter 4])), $P_n$ is orthogonal in $L^2[-1, 1]$ to every polynomial of degree
  $<= n - 1$:
  $
    forall p in cal(P)_(n-1), quad integral_(-1)^1 P_n (s) p(s) dif s = 0.
  $
  Shifting $P_n$ to $[a, b]$ ($a < b$) via $s = (2 x - (a + b))/(b - a)$ yields a
  polynomial whose roots $x_1, dots.c, x_n$ define the *$n$-point Gauss--Legendre
  quadrature rule* $Q_n (f) = sum_(i=1)^n w_i f(x_i)$ with interpolatory weights
  $w_i = integral_a^b ell_i (x) dif x$.
] <na-def-gauss-legendre>

For the Gauss--Legendre nodes to lie strictly inside $(a, b)$ and be distinct, we verify a
general root-location property of orthogonal polynomials.

#lemma("Roots of orthogonal polynomials lie in (a, b)")[
  Let $a < b$, and let $q_n$ be a real polynomial of exact degree $n >= 1$ satisfying
  $integral_a^b q_n (x) p(x) dif x = 0$ for every polynomial $p$ of degree $<= n - 1$. Then
  $q_n$ has $n$ distinct real roots, all lying strictly inside $(a, b)$.
] <na-lem-op-roots>

#proof[
  Let $r_1, dots.c, r_m in (a, b)$ be the distinct points in $(a, b)$ where $q_n$ changes
  sign. Because $q_n$ is orthogonal to $1$, $integral_a^b q_n (x) dif x = 0$, so $m >= 1$.
  Set $p(x) = product_(j=1)^m (x - r_j)$. If $m < n$, then $deg(p) <= n - 1$, forcing
  $integral_a^b q_n (x) p(x) dif x = 0$; yet $q_n (x) p(x)$ never changes sign on $(a, b)$
  and is continuous and not identically zero, so its integral is strictly nonzero. Hence
  $m = n$, giving $n$ distinct roots in $(a, b)$.
]

#example("Two-point Gauss\u{2013}Legendre by hand")[
  On $[-1, 1]$ with $n = 2$, $P_2(s) = 1/2 (3 s^2 - 1)$ has roots $x_1 = -1/sqrt(3)$ and
  $x_2 = 1/sqrt(3)$ inside $(-1, 1)$. The Lagrange weights satisfy $w_1 = w_2 = 1$,
  giving $Q_2(f) = f(-1/sqrt(3)) + f(1/sqrt(3))$. For $f(x) = x^3$,
  $
    Q_2(x^3) = (-1 / sqrt(3))^3 + (1 / sqrt(3))^3 = 0 = integral_(-1)^1 x^3 dif x,
  $
  illustrating cubic exactness; constants and quadratics can likewise be checked directly. For $f(x) = x^4$ ($I = 2/5$),
  $Q_2(x^4) = 1/9 + 1/9 = 2/9$, so $I - Q_2(x^4) = 2/5 - 2/9 = 8/45$.
] <na-ex-gauss2>

#theorem("Gauss-Legendre exactness and error")[
  On $[a, b]$, let $x_1, dots.c, x_n$ be the roots of the degree-$n$ Legendre polynomial
  shifted to $[a, b]$, and let $ell_i$ be the Lagrange basis at those nodes. The
  quadrature rule is
  $
    Q_n (f) = sum_(i=1)^n w_i f(x_i), quad w_i = integral_a^b ell_i (x) dif x > 0.
  $
  For every polynomial $p$ of degree at most $2 n - 1$, $Q_n (p) = integral_a^b p(x) dif x$.
  If $f in C^(2n)[a, b]$, then for some $xi in [a, b]$,
  $
    integral_a^b f(x) dif x - Q_n (f) = f^((2n))(xi) (b - a)^(2n+1) (n!)^4 / ((2n + 1)((2n)!)^3).
  $
] <na-thm-gauss-legendre>

*Proof strategy.* Divide any $p in cal(P)_(2n-1)$ by the monic shifted Legendre polynomial
$pi_n$ so $p = q pi_n + r$ with $deg(q), deg(r) < n$: orthogonality kills
$integral q pi_n$ and $pi_n (x_i) = 0$ kills $Q_n (q pi_n)$, proving exactness; applying
exactness to $ell_i^2$ shows $w_i > 0$. For the error, sandwich $f - H_(2n-1)$ using the
Hermite interpolant matching $f$ and $f'$ at $x_i$, apply the Intermediate Value Theorem
to $f^((2n))$, and compute $integral_a^b pi_n^2$ from Rodrigues's formula.

#proof[
  Let $pi_n$ be the monic shifted Legendre polynomial with roots $x_1, dots.c, x_n$ in
  $(a, b)$ (@na-lem-op-roots). Given $deg(p) <= 2 n - 1$, polynomial division writes
  $p = q pi_n + r$ with $deg(q), deg(r) <= n - 1$. Since $pi_n (x_i) = 0$, $Q_n (q pi_n) = 0$,
  and orthogonality gives $integral_a^b q(x) pi_n (x) dif x = 0$. Since $Q_n$ is
  interpolatory on $n$ nodes, $Q_n (r) = integral_a^b r(x) dif x$, so
  $Q_n (p) = integral_a^b p(x) dif x$. Applying this exactness to $ell_i^2$ (degree
  $2 n - 2 <= 2 n - 1$) gives
  $
    w_i = sum_(k=1)^n w_k ell_i (x_k)^2 = Q_n (ell_i^2) = integral_a^b ell_i (x)^2 dif x > 0.
  $

  For $f in C^(2n)[a, b]$, let $H_(2n-1)$ be the unique Hermite polynomial of degree at
  most $2 n - 1$ satisfying $H_(2n-1)(x_i) = f(x_i)$ and $H'_(2n-1)(x_i) = f'(x_i)$ for
  all $i$ (existence and uniqueness follow because the linear map
  $H |-> (H(x_i), H'(x_i))_(i=1)^n$ between $2 n$-dimensional spaces has trivial kernel:
  a polynomial in the kernel is divisible by $pi_n^2$, forcing $H equiv 0$). Fixing
  $x in [a, b] without {x_1, dots.c, x_n}$ and choosing $c$ so
  $phi(t) = f(t) - H_(2n-1)(t) - c pi_n (t)^2$ vanishes at $t = x$, note that $phi$ has
  $n + 1$ distinct zeros ($x_1, dots.c, x_n, x$), so Rolle's theorem produces $n$ zeros of
  $phi'$ strictly between them, plus the $n$ zeros $x_1, dots.c, x_n$ where
  $phi'(x_i) = 0$---giving $2 n$ distinct zeros of $phi'$. Applying Rolle's theorem
  $2 n - 1$ more times gives $xi_x in (a, b)$ with $0 = phi^((2n))(xi_x) = f^((2n))(xi_x) - c (2n)!$,
  hence
  $
    f(x) - H_(2n-1)(x) = f^((2n))(xi_x) / (2n)! pi_n (x)^2.
  $
  Let $m = min_[a, b] f^((2n))$ and $M = max_[a, b] f^((2n))$ (by the Extreme Value Theorem,
  #part-ref(<ra-u02-thm-extreme>, [Part VI, Chapter 2])). Since $pi_n (x)^2 >= 0$ and
  $Q_n (f) = Q_n (H_(2n-1)) = integral_a^b H_(2n-1)(x) dif x$, integrating the pointwise
  bounds $(m / (2n)!) pi_n^2 <= f - H_(2n-1) <= (M / (2n)!) pi_n^2$ yields
  $
    m / (2n)! integral_a^b pi_n (x)^2 dif x <= integral_a^b f(x) dif x - Q_n (f) <= M / (2n)! integral_a^b pi_n (x)^2 dif x.
  $
  By the Intermediate Value Theorem applied to continuous $f^((2n))$, there exists
  $xi in [a, b]$ with
  $
    integral_a^b f(x) dif x - Q_n (f) = f^((2n))(xi) / (2n)! integral_a^b pi_n (x)^2 dif x.
  $
  Finally, from @na-def-gauss-legendre, the leading coefficient of $P_n$ is
  $(2n)! / (2^n (n!)^2)$, so on $[-1, 1]$ the monic polynomial is
  $
    pi_n^([-1,1])(s) = n! / (2n)! dif^n / (dif s^n) (s^2 - 1)^n.
  $
  Integrating by parts $n$ times and substituting $s = 2 t - 1$ gives
  $
    integral_(-1)^1 (pi_n^([-1,1])(s))^2 dif s &= ((n!)^2 / (2n)!) integral_(-1)^1 (1 - s)^n (1 + s)^n dif s \
                                              &= 2^(2n+1) ((n!)^2 / (2n)!) integral_0^1 t^n (1 - t)^n dif t = 2^(2n+1) (n!)^4 / ((2n + 1)((2n)!)^2),
  $
  and rescaling $s |-> (a + b)/2 + ((b - a)/2) s$ multiplies the integral by
  $((b - a)/2)^(2n+1)$, yielding the stated error formula.
]

Notice in @na-ex-gauss2 that for $n = 2$, $[a, b] = [-1, 1]$, and $f(x) = x^4$ ($f^((4)) = 24$),
@na-thm-gauss-legendre predicts $(24 dot 2^5 (2!)^4) / (5 (4!)^3) = 8/45$, matching our
hand calculation exactly! Because all weights are positive, rounding amplification is
bounded by $b - a$, though nonsmooth integrands lose high-order accuracy despite
polynomial exactness.

== Differentiation: truncation and rounding compete

Numerical differentiation reverses the stability picture: even for $C^infinity$ functions,
taking the grid spacing $h$ too small amplifies $O(u)$ function rounding by $O(u / h)$.

#definition("Forward and centered finite-difference quotients")[
  For a step size $h > 0$, the *forward difference* and *centered difference* quotients
  approximating $f'(x)$ are
  $
    D_h f(x) = (f(x + h) - f(x)) / h, quad C_h f(x) = (f(x + h) - f(x - h)) / (2 h),
  $
  requiring one and two new evaluations of $f$ respectively.
] <na-def-finite-diff>

#proposition("Optimal step balance between truncation and rounding")[
  Suppose each sampled value is evaluated with absolute error at most $epsilon_f > 0$.
  Use exact subtraction and division after sampling to form the perturbed quotients
  $hat(D)_h f(x) = (hat(f)(x + h) - hat(f)(x)) / h$ and
  $hat(C)_h f(x) = (hat(f)(x + h) - hat(f)(x - h)) / (2 h)$.
  For the forward and centered cases let $M_2$ and $M_3$ bound the corresponding
  derivatives over a fixed neighborhood containing the evaluation intervals. Then
  $
    abs(hat(D)_h f(x) - f'(x)) <= (M_2 / 2) h + (2 epsilon_f) / h, quad abs(hat(C)_h f(x) - f'(x)) <= (M_3 / 6) h^2 + epsilon_f / h.
  $
  When $M_2 > 0$ is fixed, the worst-case upper bound for $hat(D)_h$ is minimized at
  $h_* = 2 sqrt(epsilon_f / M_2) = Theta(sqrt(epsilon_f))$, giving guaranteed accuracy
  bound $2 sqrt(M_2 epsilon_f) = Theta(sqrt(epsilon_f))$; when $M_3 > 0$ is fixed, the
  worst-case upper bound for $hat(C)_h$ is minimized at
  $h_* = (3 epsilon_f / M_3)^(1/3) = Theta(epsilon_f^(1/3))$, giving guaranteed accuracy
  bound $(3^(2/3)/2) M_3^(1/3) epsilon_f^(2/3) = Theta(epsilon_f^(2/3))$. Shrinking $h$
  below $h_*$ increases the rounding term in the bound, although the actual error on a
  particular input can still be smaller.
] <na-prop-diff-tradeoff>

#proof[
  For the forward quotient, first-order Taylor expansion with second-order remainder
  gives $abs(D_h f(x) - f'(x)) <= (M_2/2) h$. For the centered quotient, Taylor's
  theorem (#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])) gives
  $
    f(x plus.minus h) = f(x) plus.minus h f'(x) + h^2 / 2 f''(x) plus.minus h^3 / 6 f'''(xi_plus.minus),
  $
  so symmetry cancels $f''(x)$ in $C_h$, leaving $abs(C_h f(x) - f'(x)) <= (M_3/6) h^2$.
  Perturbing each evaluation by at most
  $epsilon_f$ adds at most $2 epsilon_f / h$ to $D_h$ and $2 epsilon_f / (2 h) = epsilon_f / h$
  to $C_h$. For fixed $M_2 > 0$, differentiating $(M_2/2) h + 2 epsilon_f / h$ with
  respect to $h > 0$ locates its unique minimum at $h_* = 2 sqrt(epsilon_f / M_2)$, giving
  total bound $2 sqrt(M_2 epsilon_f)$; for fixed $M_3 > 0$, differentiating
  $(M_3/6) h^2 + epsilon_f / h$ locates its unique minimum at
  $h_* = (3 epsilon_f / M_3)^(1/3)$, giving total bound
  $(3^(2/3)/2) M_3^(1/3) epsilon_f^(2/3)$. Shrinking $h$ below $h_*$ increases the
  rounding terms $2 epsilon_f / h$ and $epsilon_f / h$ in these upper bounds. (If
  $M_2 = 0$ or $M_3 = 0$, the truncation term vanishes and the upper bound decreases
  monotonically as $h$ increases in the admissible interval.) In floating point, rounded
  subtraction and division introduce separate errors; under the standard model their
  additional absolute contribution is at most $gamma_2$ times the magnitude of the
  perturbed quotient, assuming the step and sample locations are represented as specified.
]

#example("Exact finite-difference identity")[
  For $f(x) = x^2$, exact rational arithmetic gives $D_h f(x) = 2 x + h$ and
  $C_h f(x) = 2 x$: the forward truncation error is exactly $h$, while the centered
  truncation error vanishes identically because $f''' equiv 0$. In particular, at $x = 1$
  with $h = 1/2$, every intermediate value ($1.5$, $2.25$, $0.5$, $0.25$, and $2$) is
  exactly representable in binary floating point, so $hat(C)_(1/2) f(1) = 2$ achieves
  zero error while $M_3 = 0$ renders the positive-$M_3$ optimal-step formula
  $(3 epsilon_f / M_3)^(1/3)$ inapplicable. The Lean declarations below prove both
  identities over $QQ$; they match our Taylor truncation analysis by isolating the purely
  algebraic truncation term in exact rational arithmetic, whereas in floating point
  evaluating $C_h$ still incurs $O(u x^2 / h)$ worst-case cancellation error as $h -> 0$.
] <na-ex-diff-identity>

#lean-source("/lean/NumericalAnalysis/Quadrature.lean", "exact-difference")
#lean-snippet("/lean/NumericalAnalysis/Quadrature.lean", "exact-difference")

#remark("Automatic differentiation is a different operation")[
  Automatic differentiation propagates derivatives of the implemented computation graph by
  chain rules; it is not the same as finite differences and need not subtract nearly equal
  function values. It differentiates the implemented model, which can differ from the
  intended mathematical model because of discretization, branches, or approximation inside
  the code.
]

Returning to the opening contrast, positive-weight quadrature rules keep rounding
amplification bounded by $b - a$ while orthogonal Gauss--Legendre nodes double polynomial
exactness to $2 n - 1$ (@na-thm-gauss-legendre), whereas finite differences inevitably
confront an $O(u / h)$ worst-case rounding growth (@na-prop-diff-tradeoff).

#key-idea[
  Quadrature accuracy combines smoothness-driven truncation decay ($O(h^2)$ for composite
  trapezoid, $O(h^4)$ for composite Simpson, exactness $2 n - 1$ for $n$-point
  Gauss--Legendre) with positive weights keeping sample-noise amplification bounded by
  $b - a$; numerical differentiation trades truncation against $O(u / h)$ cancellation,
  capping the optimal worst-case guaranteed bound at $O(u^(1/2))$ for forward
  differences and $O(u^(2/3))$ for centered differences.
]

#reference-note[
  Weight conditioning, quadrature stability, and finite-difference rounding balance follow
  Higham [H]; see `textbook/part13/SOURCES.md` for verified bibliographic
  metadata. Every proof in this chapter---trapezoid Peano identity, Simpson Cauchy-MVT
  derivation, orthogonal-polynomial root localization, Gauss--Legendre exactness and
  Hermite error formula, and optimal difference step sizes---is complete and self-contained.
]

== Exercises

#exercise("5.1 * \u{2014} Trapezoid bound")[
  Use the trapezoid error theorem to bound the error for $f(x)=e^x$ on $[0,1]$ with $N=10$. Using $max e^x=e$, report the symbolic bound or a decimal upper bound.
] <na-ex-5-1>

#exercise("5.2 \u{2014} Finite differences")[
  Derive the forward and centered difference formulas for $f(x)=x^3$. Find their leading truncation errors at $x$, and compare the orders in $h$.
] <na-ex-5-2>

#exercise("5.3 R \u{2014} Simpson exactness")[
  Run the script and verify the Simpson value exactly using fractions. Change $x^3$ to $x^4$ and compute the error by hand; explain why the exactness guarantee no longer applies.
] <na-ex-5-3>
