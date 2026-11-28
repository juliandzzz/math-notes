#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table, data-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Root Finding and Nonlinear Systems <na-unit-roots>

Polynomials of degree five and higher, transcendental equations such as $cos(x) = x$, and
coupled nonlinear equilibrium systems $F(x) = 0$ rarely admit closed-form algebraic
formulas. We must locate roots iteratively using only evaluations of $f$ and possibly its
derivatives. Yet checking whether an iterate is close to a root $alpha$ is already subtle:
for $f(x) = (x - 1)^3$, evaluating at $x = 1.01$ produces residual $abs(f(x)) = 10^(-6)$
while the actual root error is $10^(-2)$. Worse, replacing $f$ by its tangent
line---Newton's method---can converge spectacularly fast near a simple root, yet diverge or
jump to an unintended root when started slightly outside a local basin.

To design reliable nonlinear solvers, we measure convergence rates asymptotically, prove
global enclosure guarantees via bracketing, establish contraction theorems for fixed-point
maps, and derive exact local radii where Newton and secant steps accelerate from linear
to quadratic or superlinear speed.

#prerequisites[
  - *Formal Part XIII Core:* Floating-point standard model (@na-def-standard-model),
    cancellation (@na-def-cancellation), condition numbers (@na-def-condition), and the
    Neumann perturbation lemma (@na-lem-neumann).
  - *Formal Part VI Core:* Completeness and Cauchy sequences (#part-ref(<ra-u01-def-complete>,
    [Part VI, Chapter 1])), the Intermediate Value Theorem (#part-ref(<ra-u02-thm-ivt>,
    [Part VI, Chapter 2])), Taylor's theorem (#part-ref(<ra-u03-thm-taylor>, [Part VI,
    Chapter 3])), and *multivariable differentiation, Jacobians, and the Inverse Function
    Theorem (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3 (multivariable
    differentiation)]), #part-ref(<ra-u03-thm-ift>, [Inverse Function Theorem]))*.
  - *Informal intuition (for motivation only):* Tangent lines, secant lines, and level
    curves in calculus.
]

#reading-guide((
  (
    [Convergence order, multiplicity conditioning, and bisection],
    [Higham [H], root conditioning and floating-point midpoint guards],
    [@na-def-order, @na-def-multiplicity, @na-thm-bisection],
  ),
  (
    [Fixed-point contractions and Banach theorem],
    [Self-contained completeness argument via Part VI],
    [@na-def-fixed-point, @na-thm-banach-fp],
  ),
  (
    [Scalar Newton, secant order, and hybrid safeguards],
    [Higham [H], root residual analysis; Part XIV contrast],
    [@na-thm-newton, @na-prop-secant],
  ),
  (
    [Nonlinear systems in $RR^m$ and stopping criteria],
    [Self-contained multivariable Taylor and Neumann analysis],
    [@na-def-system-newton, @na-thm-system-newton],
  ),
))

== Conditioning, convergence rates, and bracketing

Before analyzing algorithms, we standardize how rapidly a convergent sequence approaches
its limit and how sensitive a root is to tiny perturbations in $f$.

#definition("Order and rate of convergence")[
  Let $(x_k)_(k >= 0)$ converge to $alpha$ in $RR^m$ with errors $e_k = norm(x_k - alpha)$
  (nonzero for finite $k$). The sequence converges with *order at least $p >= 1$* if there exist a
  constant $C > 0$ and an index $K in NN$ such that $e_(k+1) <= C e_k^p$ for all $k >= K$:
  $
    "order at least" p quad <=> quad exists C > 0, exists K in NN, forall k >= K, quad e_(k+1) <= C e_k^p.
  $
  When $p = 1$ with $C < 1$, convergence is *linear* with factor $C$; when
  $lim_(k -> infinity) e_(k+1) / e_k = 0$, convergence is *superlinear*; and when $p = 2$,
  convergence is *quadratic* (roughly doubling the number of accurate digits per step once
  $C e_k < 1$).
] <na-def-order>

Asymptotic order governs how rapidly error shrinks once iterates are near $alpha$, whereas
the conditioning of the root determines how accurately $alpha$ is fixed by a small
residual $abs(f(hat(x)))$.

#definition("Root multiplicity and conditioning")[
  A root $alpha$ of $f in C^m$ has *multiplicity $m >= 1$* if $f$ and its first $m - 1$
  derivatives vanish at $alpha$ while $f^((m))(alpha) != 0$ (with $f^((0)) = f$):
  $
    (forall j in {0, dots.c, m - 1}, f^((j))(alpha) = 0) and f^((m))(alpha) != 0.
  $
  A root of multiplicity $m = 1$ is *simple*. For $hat(x)$ tending to $alpha$, Taylor
  expansion relates $hat(x) - alpha$ to the residual $delta = f(hat(x))$:
  $
    abs(hat(x) - alpha) tilde.op (m! abs(delta) / abs(f^((m))(alpha)))^(1/m).
  $
  Thus simple roots have first-order absolute condition number $1 / abs(f'(alpha))$ with
  respect to additive scalar shifts of $f$. A multiplicity-$m$ root can move by order
  $u^(1/m)$ under an $O(u)$ perturbation if nearby real roots persist. For instance,
  adding a positive constant to $(x - 1)^2$ removes its real root altogether.
] <na-def-multiplicity>

#example("Root sensitivity for a simple versus a double zero")[
  Compare $f_1(x) = x - 1$ (simple root $alpha = 1$, $f'_1(1) = 1$) with
  $f_2(x) = (x - 1)^2$ (double root $alpha = 1$, $f'_2(1) = 0$, $f''_2(1) = 2$).
  Perturbing both functions by $10^(-12)$ shifts the root of $f_1(x) - 10^(-12) = 0$ by
  $10^(-12)$, whereas solving $(x - 1)^2 - 10^(-12) = 0$ shifts the roots to
  $1 plus.minus 10^(-6)$---an error a million times larger than the residual.
] <na-ex-double-root>

When only continuity and opposite endpoint signs are known, bisection traps a root
globally without evaluating any derivatives.

#definition("Bisection method")[
  Given continuous $f : [a_0, b_0] -> RR$ with $f(a_0) f(b_0) < 0$, the *bisection
  method* sets $m_k = (a_k + b_k)/2$ at step $k >= 0$. If $f(m_k) = 0$, terminate with
  $alpha = m_k$; otherwise set $(a_(k+1), b_(k+1)) = (a_k, m_k)$ when $f(a_k)$ and
  $f(m_k)$ have opposite signs, and $(m_k, b_k)$ otherwise.
] <na-def-bisection>

#theorem("Bisection")[
  Let $f$ be continuous on $[a_0, b_0]$ and $f(a_0) f(b_0) < 0$. After at most $n$ steps
  of @na-def-bisection, either the method has terminated at an exact root, or the current
  bracket $[a_n, b_n]$ contains a root and has width $(b_0 - a_0)/2^n$. In the latter case,
  its midpoint $m_n$ lies within $(b_0 - a_0)/2^(n+1)$ of every root in $[a_n, b_n]$.
] <na-thm-bisection>

#proof[
  Continuity and opposite signs give a root in $(a_0, b_0)$ by Part VI's Intermediate
  Value Theorem (#part-ref(<ra-u02-thm-ivt>, [Chapter 2])). At each step, if the midpoint
  is an exact root, the method terminates there. Otherwise exactly one half-interval retains
  opposite endpoint signs, so the Intermediate Value Theorem gives a root in that half and
  its width is half the preceding width. Thus, if the method does not terminate during its
  first $n$ steps, induction gives $b_n - a_n = (b_0 - a_0)/2^n$ and a root in $[a_n, b_n]$.
  Since $m_n$ is the center of that bracket, its distance to every point in $[a_n, b_n]$
  is at most half the interval width, namely $(b_0 - a_0)/2^(n+1)$.
]

#example("Four steps of bisection on x^2 - 2")[
  Take $f(x) = x^2 - 2$ on $[a_0, b_0] = [1, 2]$ ($f(1) = -1 < 0$, $f(2) = 2 > 0$). Step
  $0$: $m_0 = 3/2$, $f(3/2) = 1/4 > 0$, new bracket $[1, 3/2]$. Step $1$: $m_1 = 5/4$,
  $f(5/4) = -7/16 < 0$, new bracket $[5/4, 3/2]$. Step $2$: $m_2 = 11/8$,
  $f(11/8) = -7/64 < 0$, new bracket $[11/8, 3/2]$. Step $3$: $m_3 = 23/16 = 1.4375$,
  $f(23/16) = 17/256 > 0$, new bracket $[11/8, 23/16]$ of width $1/16$ containing
  $sqrt(2) approx 1.4142$. In floating-point arithmetic, computing the midpoint via
  $a + (b - a)/2$ (when $b - a$ does not overflow) and comparing signs directly rather than
  testing $f(a) f(b) < 0$ prevents spurious overflow or underflow; the bracket stops
  shrinking once $a_n$ and $b_n$ are adjacent floating-point numbers.
] <na-ex-bisection-trace>

== Fixed-point iteration and contractions

Bisection gains only one binary bit per function evaluation. Faster iterative methods
rewrite $f(x) = 0$ as a fixed-point problem $x = g(x)$ and iterate $x_(k+1) = g(x_k)$.

#definition("Fixed-point iteration and contraction mapping")[
  Let $D subset.eq RR^m$ be a closed nonempty set with respect to a norm $norm(dot)$. A map
  $g : D -> D$ is a *contraction* if there exists a constant $L in [0, 1)$ shrinking all
  pairwise distances on $D$:
  $
    g "is a contraction on" D quad <=> quad &exists L in [0, 1), forall x, y in D, \
                                            &norm(g(x) - g(y)) <= L norm(x - y).
  $
  Given $x_0 in D$, the *fixed-point (Picard) iteration* is $x_(k+1) = g(x_k)$ for
  $k >= 0$.
] <na-def-fixed-point>

Notice both geometric requirements in @na-def-fixed-point: $g$ must map the closed set
$D$ *into itself* ($g(D) subset.eq D$) so iterates never escape, and $L$ must be strictly
below $1$ (merely $norm(g(x) - g(y)) < norm(x - y)$ does not suffice on unbounded sets,
such as $x + e^(-x)$ on $[0, infinity)$).

#theorem("Banach fixed-point theorem on closed subsets of R^m")[
  Let $D subset.eq RR^m$ be nonempty and closed, and let $g : D -> D$ be a contraction
  with constant $L < 1$. Then $g$ has a unique fixed point $alpha in D$, and for every
  $x_0 in D$ the iteration $x_(k+1) = g(x_k)$ converges to $alpha$ with
  $
    norm(x_k - alpha) <= L^k / (1 - L) norm(x_1 - x_0), quad norm(x_k - alpha) <= L / (1 - L) norm(x_k - x_(k-1)) quad (k >= 1).
  $
] <na-thm-banach-fp>

*Proof strategy.* Use $norm(x_(j+1) - x_j) <= L^j norm(x_1 - x_0)$ and the geometric series
to show $(x_k)$ is Cauchy in $RR^m$, pass to the limit in $x_(k+1) = g(x_k)$ using
closedness of $D$ and continuity of $g$, and establish uniqueness directly from the
contraction inequality.

#proof[
  By induction, $norm(x_(j+1) - x_j) <= L norm(x_j - x_(j-1)) <= L^j norm(x_1 - x_0)$.
  Hence for any integers $m > k >= 0$, the triangle inequality gives
  $
    norm(x_m - x_k) <= sum_(j=k)^(m-1) norm(x_(j+1) - x_j) <= norm(x_1 - x_0) sum_(j=k)^(m-1) L^j <= L^k / (1 - L) norm(x_1 - x_0).
  $
  Since $L < 1$, $L^k -> 0$, so $(x_k)$ is Cauchy in $RR^m$ and converges to some
  $alpha in RR^m$ by completeness (#part-ref(<ra-u01-def-complete>, [Part VI, Chapter 1])).
  Because $D$ is closed, $alpha in D$. Since $g$ is $L$-Lipschitz, it is continuous, so
  letting $k -> infinity$ in $x_(k+1) = g(x_k)$ yields $alpha = g(alpha)$.

  If $alpha' in D$ also satisfies $g(alpha') = alpha'$, then
  $norm(alpha - alpha') = norm(g(alpha) - g(alpha')) <= L norm(alpha - alpha')$, forcing
  $(1 - L) norm(alpha - alpha') <= 0$ and thus $alpha = alpha'$. Taking $m -> infinity$ in
  the Cauchy tail bound yields $norm(x_k - alpha) <= (L^k/(1 - L)) norm(x_1 - x_0)$;
  shifting the start index to $x_(k-1)$ yields
  $norm(x_k - alpha) <= (L/(1 - L)) norm(x_k - x_(k-1))$.
]

For scalar $C^1$ maps, if $g(alpha) = alpha$ and $abs(g'(alpha)) < 1$, continuity of $g'$
selects a closed interval $[alpha - r, alpha + r]$ on which $max abs(g') <= L < 1$, so
$g$ maps $[alpha - r, alpha + r]$ into itself and @na-thm-banach-fp guarantees local
linear convergence. Conversely, if $abs(g'(alpha)) > 1$, points near $alpha$ are
repelled.

#example("Contractive versus repelling fixed-point maps for sqrt(2)")[
  To find $sqrt(2)$, compare $g_1(x) = x - 1/4 (x^2 - 2)$ with $g_2(x) = x + (x^2 - 2)$.
  Both have $sqrt(2)$ as a fixed point. Since $g'_1(x) = 1 - x/2$, near $sqrt(2)$ we have
  $abs(g'_1(sqrt(2))) = 1 - sqrt(2)/2 approx 0.293 < 1$; indeed on $[1, 2]$,
  $g_1([1, 2]) subset.eq [1, 2]$ and $max_(x in [1,2]) abs(g'_1(x)) = 1/2$, so $g_1$
  converges linearly from any $x_0 in [1, 2]$. By contrast, $g'_2(sqrt(2)) = 1 + 2 sqrt(2) > 1$:
  starting at $x_0 = 1.4$ gives $x_1 = 1.36$, $x_2 = 1.2096$, diverging away from
  $sqrt(2)$. Finally, Hero's map $g_3(x) = 1/2 (x + 2/x)$ satisfies $g'_3(sqrt(2)) = 0$,
  previewing quadratic convergence.
] <na-ex-repelling>

== Newton's method, secant method, and hybrid safeguards

For a $C^2$ function, choosing $g(x) = x - f(x)/(f'(x))$ gives $g'(alpha) = 0$ at a simple
zero. The Taylor bound below then gives local quadratic convergence.

#definition("Newton and secant methods")[
  Given differentiable $f$, *Newton's method* starts from $x_0$ and updates
  $
    x_(k+1) = x_k - f(x_k) / (f'(x_k)),
  $
  requiring one evaluation of $f$ and one of $f'$ per step (assuming $f'(x_k) != 0$). To
  avoid evaluating derivatives, the *secant method* starts from two distinct points
  $x_0 != x_1$ (stopping immediately if $f(x_0) = 0$ or $f(x_1) = 0$) and, whenever
  $x_k != x_(k-1)$ and $f(x_k) != f(x_(k-1))$, replaces $f'(x_k)$ with the secant slope
  $(f(x_k) - f(x_(k-1)))/(x_k - x_(k-1))$:
  $
    x_(k+1) = x_k - f(x_k) (x_k - x_(k-1)) / (f(x_k) - f(x_(k-1))),
  $
  terminating at $x_(k+1)$ if $f(x_(k+1)) = 0$.
  A *safeguarded hybrid method* maintains a sign-change bracket $[a_k, b_k]$ and accepts a
  Newton or secant step only when it lands strictly inside $(a_k, b_k)$ and shrinks the
  bracket sufficiently, falling back to a bisection step (@na-def-bisection) otherwise.
] <na-def-newton-secant>

#theorem("Local quadratic convergence of Newton's method")[
  Let $f in C^2$ on an open interval containing a simple zero $alpha$ ($f(alpha) = 0$ and
  $f'(alpha) != 0$). Then there exist $r > 0$ and $C > 0$ such that for every start $x_0$
  with $abs(x_0 - alpha) <= r$, all Newton iterates remain in $[alpha - r, alpha + r]$
  and converge quadratically:
  $
    exists r > 0, exists C > 0, &forall x_0 in [alpha - r, alpha + r], forall k >= 0, \
    &(x_k in [alpha - r, alpha + r] and abs(x_(k+1) - alpha) <= C abs(x_k - alpha)^2),
  $
  with $x_k -> alpha$ as $k -> infinity$.
] <na-thm-newton>

*Proof strategy.* Choose a closed ball $[alpha - r, alpha + r]$ where $f'$ stays bounded
away from zero, expand $f(alpha) = 0$ around $x_k$ using Taylor's theorem
(#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])), rearrange $x_(k+1) - alpha$, and
shrink $r$ so $C r < 1$ preserves the ball inductively.

#proof[
  Since $f'(alpha) != 0$ and $f in C^2$, there exists $r_0 > 0$ such that
  $m := inf_(abs(x - alpha) <= r_0) abs(f'(x)) > 0$ and
  $M := sup_(abs(x - alpha) <= r_0) abs(f''(x)) < infinity$. Since $M >= 0$, define
  $C := (M + 1) / (2 m) > 0$ and pick $r in (0, r_0]$ with $C r < 1$.

  Suppose $abs(x_k - alpha) <= r$. Applying Taylor's theorem
  (#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])) to $f$ centered at $x_k$ and
  evaluating at $alpha$ gives some $xi_k$ between $x_k$ and $alpha$ such that
  $
    0 = f(alpha) = f(x_k) + f'(x_k)(alpha - x_k) + 1/2 f''(xi_k)(alpha - x_k)^2.
  $
  Dividing by $f'(x_k) != 0$ gives
  $
    x_k - alpha - f(x_k)/(f'(x_k)) = (f''(xi_k) / (2 f'(x_k)))(x_k - alpha)^2,
  $
  and hence
  $
    abs(x_(k+1) - alpha) <= M / (2 m) abs(x_k - alpha)^2 <= C abs(x_k - alpha)^2 <= (C r) abs(x_k - alpha) <= r.
  $
  By induction, every iterate stays in $[alpha - r, alpha + r]$ and obeys the quadratic
  bound; iterating $C abs(x_k - alpha) <= (C r)^(2^k)$ proves $x_k -> alpha$.
]

#remark("Newton: root finding and optimization")[
  The optimization analogue in Part XIV is a distinct result with Hessian hypotheses; see
  #part-ref(<oc-u4-thm-newton-local>, [the optimization treatment in Part XIV, Chapter 4]).
  This later theorem is not a prerequisite for scalar root-finding.
]

#example("Correct Newton step, wrong starting point")[
  These two cases separate existence of a root from choice of starting point. For
  $f(x) = x^2 + 1$, no real root exists; at $x = 0$, $f'(0) != 0$ fails so the step is
  undefined, and no nonzero real start can converge. For $f(x) = x^2 - 2$, Newton's map
  $N(x) = (x + 2/x)/2$ on $x != 0$ has two simple roots: starting at $x_0 = 1.5$ gives
  $x_1 = 17/12 approx 1.41667$ (error $approx 2.45 times 10^(-3)$) and
  $x_2 = 577/408 approx 1.4142157$ (error $approx 2.12 times 10^(-6)$), whereas negative
  starts converge to $-sqrt(2)$ and starting near $0$ at $x_0 = 10^(-4)$ shoots out to
  $x_1 approx 10^4$, outside the local basin of @na-thm-newton.
] <na-ex-newton-start>

At a root of multiplicity $m > 1$, $f'(alpha) = 0$ violates @na-thm-newton and slows
Newton to linear convergence with factor $(m-1)/m$ (@na-ex-3-2). The secant method uses
one new evaluation of $f$ per step and achieves superlinear convergence with the
golden-ratio error envelope proved below.

#proposition("Local superlinear convergence of the secant method")[
  Under the hypotheses of @na-thm-newton, there exist $r > 0$ and $C_s > 0$ (with
  $C_s r < 1$) such that for any distinct initial guesses
  $x_0, x_1 in [alpha - r, alpha + r]$ ($x_0 != x_1$), the secant iteration either
  terminates finitely at $alpha$ or remains well-defined with distinct consecutive
  iterates in $[alpha - r, alpha + r]$ satisfying
  $
    abs(x_(k+1) - alpha) <= C_s abs(x_k - alpha) abs(x_(k-1) - alpha)
  $
  for all $k >= 1$. Consequently, $abs(x_k - alpha) <= A rho^(phi^k)$ for constants
  $A > 0$ and $rho in (0, 1)$, where $phi = (1 + sqrt(5))/2 approx 1.618$ (setting
  $x_j = alpha$ after any exact hit).
] <na-prop-secant>

*Proof strategy.* On a ball $[alpha - r, alpha + r]$ where $f'$ stays bounded away from
zero and hence keeps constant sign, $alpha$ is the unique zero and any two distinct points
have nonzero secant slope. Represent the secant line through $(x_(k-1), f(x_(k-1)))$ and
$(x_k, f(x_k))$ as a linear function $L(t)$ vanishing at $x_(k+1)$, apply Rolle's theorem
twice to $f(t) - L(t) - c(t - x_k)(t - x_(k-1))$ to find $L(alpha)$, and substitute
$L' = f'(eta_k)$ from the mean-value theorem.

#proof[
  Choose $r_0, m, M$ as in the proof of @na-thm-newton. If $M = 0$, $f$ is affine on
  $[alpha - r_0, alpha + r_0]$ and any two distinct points in $[alpha - r_0, alpha + r_0]$
  give $x_2 = alpha$ in one step, so any $C_s > 0$ and $r in (0, r_0]$ with $C_s r < 1$
  suffice. Assume $M > 0$, set $C_s := M / (2 m)$, and pick $r in (0, r_0]$ with
  $delta := C_s r < 1$. Because $f'$ is continuous and satisfies $abs(f'(x)) >= m > 0$ on
  $[alpha - r, alpha + r]$, $f'$ maintains constant nonzero sign there; hence $f$ is
  strictly monotone on $[alpha - r, alpha + r]$ and $alpha$ is its unique zero in this
  interval. Write $e_k = x_k - alpha$.

  If $x_0 = alpha$ or $x_1 = alpha$, the method terminates immediately at $alpha$.
  Otherwise, assume inductively that $x_(k-1), x_k in [alpha - r, alpha + r]$ are
  distinct and neither equals $alpha$, so $f(x_k) != 0$. By the mean-value theorem
  (#part-ref(<ra-u03-thm-mvt>, [Part VI, Chapter 3])), the secant slope equals
  $(f(x_k) - f(x_(k-1)))/(x_k - x_(k-1)) = f'(eta_k)$ for some $eta_k$ strictly between
  $x_(k-1)$ and $x_k$. Because $abs(f'(eta_k)) >= m > 0$, the denominator is nonzero and
  $x_(k+1)$ is well-defined; moreover $x_(k+1) - x_k = -f(x_k) / (f'(eta_k)) != 0$, so
  $x_(k+1) != x_k$.

  Let $L(t)$ be the linear secant through $(x_(k-1), f(x_(k-1)))$ and $(x_k, f(x_k))$, so
  $L(x_(k+1)) = 0$ and $L'(t) equiv f'(eta_k)$. Pick $c$ so that
  $psi(t) = f(t) - L(t) - c(t - x_k)(t - x_(k-1))$ vanishes at $t = alpha$ (possible
  since $x_(k-1), x_k, alpha$ are pairwise distinct). Since $psi$ vanishes at the three
  distinct points $x_(k-1), x_k, alpha$, applying Rolle's theorem
  (#part-ref(<ra-u03-thm-rolle>, [Part VI, Chapter 3])) twice gives $c = f''(xi_k)/2$
  for some $xi_k$ in the span of $x_(k-1), x_k, alpha$ inside $[alpha - r, alpha + r]$.
  Since $f(alpha) = 0$, evaluating $psi(alpha) = 0$ gives
  $L(alpha) = -1/2 f''(xi_k) e_k e_(k-1)$. On the other hand,
  $L(alpha) = L(alpha) - L(x_(k+1)) = f'(eta_k)(alpha - x_(k+1))$, so
  $
    abs(e_(k+1)) = abs(f''(xi_k) / (2 f'(eta_k))) abs(e_k) abs(e_(k-1)) <= C_s abs(e_k) abs(e_(k-1)) <= (C_s r) abs(e_k) <= r,
  $
  keeping $x_(k+1) in [alpha - r, alpha + r]$. If $x_(k+1) = alpha$, the method terminates
  at $alpha$ (and the bound holds trivially thereafter); otherwise the induction advances
  with distinct $x_k, x_(k+1) in [alpha - r, alpha + r] without {alpha}$.

  Setting $d_k = C_s abs(e_k)$, we have $d_0, d_1 <= delta < 1$, and induction yields
  $d_(k+1) <= d_k d_(k-1)$ and hence $d_k <= delta^(F_k)$ where $F_0 = F_1 = 1$,
  $F_(k+1) = F_k + F_(k-1)$ are the Fibonacci numbers. Since $F_k >= phi^k / 2$ with
  $phi = (1 + sqrt(5))/2$, we obtain $abs(e_k) <= A rho^(phi^k)$ with $A = 1/C_s$ and
  $rho = delta^(1/2) in (0, 1)$.
]

#data-table(
  (
    ([Bisection], [$1$ of $f$], [Global on sign-change bracket], [Linear, factor $1/2$], [No]),
    ([Secant], [$1$ of $f$], [Local near simple root], [Superlinear, golden-ratio error envelope], [No]),
    ([Newton (scalar)], [$1$ of $f$, $1$ of $f'$], [Local near simple root], [Quadratic], [Yes]),
    ([Safeguarded hybrid], [Depends on acceptance test], [Global on sign-change bracket], [Depends on when faster steps are accepted], [Optional]),
  ),
  columns: (1.25fr, 1.0fr, 1.35fr, 1.45fr, 0.7fr),
  header: ([Method], [Evaluations / step], [Convergence region], [Asymptotic order], [Needs $f'$?]),
  size: 8.5pt,
  inset: 4pt,
)

== Nonlinear systems in R^m

For a system $F : RR^m -> RR^m$, bisection no longer applies because $RR^m$ lacks a sign
ordering. Instead, replacing $F$ by its first-order affine approximation gives the
multivariable Newton iteration.

#recall("Multivariable Jacobian and Inverse Function Theorem")[
  By Part VI, #part-ref(<ra-u03-sec-multivariable>, [Chapter 3 (multivariable
  differentiation)]), the Fr#("\u{00E9}")chet derivative of $F in C^1(U, RR^m)$ is represented in
  standard coordinates by the $m times m$ Jacobian matrix $J_F (x)$, and by
  #part-ref(<ra-u03-thm-ift>, [the Inverse Function Theorem]) a zero $alpha$ with
  nonsingular $J_F (alpha)$ is locally unique.
]

#definition("Multidimensional Newton iteration")[
  Given differentiable $F : U subset.eq RR^m -> RR^m$ and initial vector $x_0 in U$,
  *Newton's method for systems* defines $x_(k+1) = x_k + s_k$, where $s_k$ solves the
  linear system
  $
    J_F (x_k) s_k = -F(x_k)
  $
  (costing $O(m^3)$ flops per step via dense LU factorization, Chapter 6). An *inexact
  Newton method* replaces the exact linear solve by an approximate step satisfying
  $norm(J_F (x_k) s_k + F(x_k)) <= eta_k norm(F(x_k))$.
] <na-def-system-newton>

#theorem("Local quadratic convergence of Newton's method for systems")[
  Let $F in C^2$ on an open set containing a zero $alpha$, with $J_F (alpha)$ nonsingular.
  Then in any norm $norm(dot)$ on $RR^m$, there exist $r > 0$ and $C > 0$ such that for
  every initial vector $x_0$ with $norm(x_0 - alpha) <= r$, the iterates of
  @na-def-system-newton are well-defined (with $J_F (x_k)$ invertible), remain within
  distance $r$ of $alpha$, and satisfy
  $
    exists r > 0, exists C > 0, &forall x_0 in RR^m, (norm(x_0 - alpha) <= r ==> \
    &forall k >= 0, (norm(x_k - alpha) <= r and norm(x_(k+1) - alpha) <= C norm(x_k - alpha)^2)).
  $
] <na-thm-system-newton>

*Proof strategy.* Use the integral identity
$
  F(x) - F(alpha) = integral_0^1 J_F (alpha + t(x - alpha))(x - alpha) dif t
$
together with a local Lipschitz constant $L$ for $J_F$ to bound
$norm(F(x_k) - J_F (x_k)(x_k - alpha))$, and apply @na-lem-neumann to keep
$norm(J_F (x_k)^(-1))$ uniformly bounded near $alpha$.

#proof[
  Fix a closed ball $overline(B)(alpha, r_0)$ inside the $C^2$ domain of $F$. Since
  $F in C^2$, $J_F$ is Lipschitz on $overline(B)(alpha, r_0)$ with some constant $L > 0$:
  $norm(J_F (x) - J_F (y)) <= L norm(x - y)$. Write $beta := norm(J_F (alpha)^(-1))$ and
  choose $r in (0, r_0]$ small enough that $beta L r <= 1/2$. For any
  $x in overline(B)(alpha, r)$,
  $norm(J_F (alpha)^(-1)(J_F (x) - J_F (alpha))) <= beta L r <= 1/2$, so @na-lem-neumann
  guarantees $J_F (x)$ is invertible with $norm(J_F (x)^(-1)) <= 2 beta$.

  Now suppose $x_k in overline(B)(alpha, r)$ and write $e_k = x_k - alpha$. Using
  $F(alpha) = 0$ and the multivariable fundamental theorem of calculus along the segment
  $alpha + t e_k$ (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])),
  $
    x_(k+1) - alpha &= e_k - J_F (x_k)^(-1) (F(x_k) - F(alpha)) \
                    &= J_F (x_k)^(-1) integral_0^1 (J_F (x_k) - J_F (alpha + t e_k)) e_k dif t.
  $
  Taking norms and using $norm(J_F (x_k) - J_F (alpha + t e_k)) <= L (1 - t) norm(e_k)$ gives
  $
    norm(x_(k+1) - alpha) <= 2 beta L norm(e_k)^2 integral_0^1 (1 - t) dif t = beta L norm(e_k)^2.
  $
  Since $beta L r <= 1/2$, we have $norm(x_(k+1) - alpha) <= (1/2) norm(e_k) <= r$, so
  induction preserves the ball and establishes quadratic convergence with $C = beta L$.
]

#example("Two Newton steps on a 2x2 nonlinear system")[
  Solve
  $
    F(x_1, x_2) = vec(x_1^2 + x_2^2 - 4, x_1^2 - x_2 - 1) = bold(0)
  $
  starting from $x^((0)) = (1, 1)^T$. The Jacobian is $J_F (x_1, x_2) = mat(2 x_1, 2 x_2; 2 x_1, -1)$.
  At $x^((0)) = (1, 1)^T$, we have $F(x^((0))) = (-2, -1)^T$ and
  $J_F (1, 1) = mat(2, 2; 2, -1)$. Solving $J_F (1, 1) s^((0)) = (2, 1)^T$ yields
  $s^((0)) = (2/3, 1/3)^T$, giving $x^((1)) = (5/3, 4/3)^T$ and reducing the residual to
  $F(x^((1))) = (5/9, 4/9)^T$.

  At $x^((1))$, $J_F (5/3, 4/3) = mat(10/3, 8/3; 10/3, -1)$, and solving
  $J_F (x^((1))) s^((1)) = (-5/9, -4/9)^T$ yields $s^((1)) = (-47/330, -1/33)^T$, giving
  $
    x^((2)) = (503/330, 43/33)^T approx (1.52424, 1.30303)^T
  $
  with residual $approx (0.021, 0.020)^T$ near the exact root
  $
    (sqrt((1 + sqrt(13)) / 2), (-1 + sqrt(13)) / 2) approx (1.51749, 1.30278)^T.
  $
] <na-ex-system-newton>

In an inexact Newton step with forcing parameter $eta_k$, the residual perturbation
contributes an extra term of size $O(eta_k norm(e_k))$. Choosing $eta_k = O(norm(F(x_k)))$
is sufficient for quadratic convergence locally; a constant forcing bound strictly below
one guarantees a local linear rate in the residual, but not quadratic convergence in general.
Moreover, components of $F$ with incompatible physical units
distort both $kappa(J_F (x_k))$ and norm-based stopping tests unless variables and
equations are scaled first.

#remark("A stopping test needs a scale")[
  Neither a raw residual $abs(f(x_k))$ nor a step-size test alone certifies accuracy:
  $f(x) = 10^(-12)(x - 1)$ has residual $10^(-12)$ at $x = 0$ despite being at distance
  $1$ from the root, while a slow linear iteration can produce a small step
  $abs(x_(k+1) - x_k)$ far from $alpha$. Reliable termination combines a data-scaled
  residual criterion with a step criterion or enclosure bracket and reports any iteration
  cap separately.
]

Answering our opening dilemma, @na-def-multiplicity and @na-ex-newton-start separate
residual size from root error and explain why global reliability demands either a
sign-change bracket (@na-thm-bisection) or starting inside the contraction/Newton basin
(@na-thm-banach-fp, @na-thm-newton, @na-thm-system-newton).

#key-idea[
  Bisection trades derivative evaluations for guaranteed global linear contraction by $1/2$
  per evaluation; fixed-point contractions converge globally on closed invariant sets when
  $L < 1$ (@na-thm-banach-fp); Newton's method achieves local quadratic convergence near
  simple zeros (@na-thm-newton, @na-thm-system-newton); and secant is superlinear with a
  golden-ratio error envelope (@na-prop-secant). Safeguarded hybrids retain a global bracket;
  recovering the fast local rate requires an acceptance rule that does not keep rejecting
  fast steps near the root.
]

#reference-note[
  All theorems and proofs in this chapter are self-contained using Part VI's real
  completeness, IVT, Taylor theorem, and multivariable differentiation
  (#part-ref(<ra-u03-sec-multivariable>, [Chapter 3])). For floating-point residual
  interpretation and safeguarded root conditioning see Higham [H]; for the optimization
  analogue see Part XIV (#part-ref(<oc-u4-thm-newton-local>, [Chapter 4])).
]

== Exercises

#exercise("3.1 * \u{2014} Bisection count")[
  How many bisections suffice to place a root in an interval of initial width 4 inside a final interval of width at most $10^(-6)$? Give the exact integer and the resulting bound.
] <na-ex-3-1>

#exercise("3.2 \u{2014} Newton for a multiple root")[
  Derive the Newton map for $f(x)=(x-alpha)^m$, $m>=2$, and prove the error is multiplied by $(m-1)/m$ in one step.
] <na-ex-3-2>

#exercise("3.3 \u{2014} Residual versus error")[
  For $f(x)=x^2-2$ and $x>0$, factor $f(x)=(x-sqrt(2))(x+sqrt(2))$ to derive a root error estimate from the residual. Why does the same estimate become weak if $x$ is close to $-sqrt(2)$ while estimating the positive root?
] <na-ex-3-3>
