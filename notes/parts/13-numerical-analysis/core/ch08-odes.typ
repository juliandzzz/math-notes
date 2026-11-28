#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table, data-table
#import "@preview/lilaq:0.6.0" as lq

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

#let na-euler-window = (-2.5, 2.5)
#let na-euler-stable-fill = rgb("#a8d2b4")
#let na-euler-unstable-fill = rgb("#e4b1ad")
#let na-euler-boundary-color = rgb("#334e68")
#let na-euler-axis-color = rgb("#202b33")

= Numerical Integration of ODEs <na-unit-odes>

Consider the elementary decay equation $y' = -1000 y$, $y(0) = 1$, whose exact solution
$e^(-1000 t)$ decays smoothly to zero. Forward Euler $y_(n+1) = y_n + h f(t_n, y_n)$
converges to the exact solution as the step size $h -> 0$. Yet if we take a modest
step $h = 0.003$, forward Euler generates $1, -2, 4, -8, dots.c$---oscillating and doubling
in magnitude every step while the true solution shrinks by $e^(-3) approx 0.05$.
Worse, a multistep formula can match Taylor series to second order locally yet explode on
$y' = 0$ for *every* $h -> 0$.

These two failures expose completely different mechanisms: *zero-stability* governs
whether perturbations grow across $O(1/h)$ steps in the limit $h -> 0$, whereas *absolute
stability* governs whether a fixed finite step $h > 0$ damps decaying modes without
oscillatory blow-up. Separating local truncation error, zero-stability, and finite-$h$
stiffness explains when explicit solvers fail and why implicit methods justify their
higher per-step solve cost.

#prerequisites[
  - *Formal Part XIII Core:* Conditioning and linear systems (@na-def-condition),
    Newton's method for nonlinear systems (@na-def-system-newton), and spectral radius
    criteria (@na-thm-stationary-conv).
  - *Formal Part VI and Part VIII Core:* Taylor's theorem (#part-ref(<ra-u03-thm-taylor>,
    [Part VI, Chapter 3])); and results from Part VIII, Chapter 1
    (#part-ref(<de-ode>, [ODE well-posedness]), #part-ref(<de-ode-picard-lindelof>,
    [Picard--Lindel#("\u{00F6}")f theorem]), #part-ref(<de-ode-gronwall>, [Gr#("\u{00F6}")nwall's inequality])).
  - *Informal intuition (for motivation only):* Direction fields and tangent-line
    stepping.
]

#reading-guide((
  (
    [One-step methods, truncation defect, and Euler convergence],
    [LeVeque [L], time stepping and one-step error bounds],
    [@na-def-one-step, @na-thm-euler],
  ),
  (
    [Linear multistep methods, root condition, and Dahlquist equivalence],
    [LeVeque [L], linear multistep zero-stability and Dahlquist theorem],
    [@na-def-lmm, @na-ex-parasitic, @na-thm-dahlquist],
  ),
  (
    [Runge--Kutta, absolute stability regions, and stiffness],
    [LeVeque [L], stiffness, RK4, and A-stability; Higham [H], finite precision],
    [@na-def-rk, @na-def-abs-stability, @na-prop-erk-bounded],
  ),
))

== Consistency, zero-stability, and convergence

We approximate an initial-value problem $y'(t) = f(t, y(t))$, $y(t_0) = y_0$ on a fixed
interval $[t_0, T]$ at grid times $t_n = t_0 + n h$.

#recall("Picard\u{2013}Lindel\u{00F6}f and Lipschitz hypotheses")[
  By Part VIII (#part-ref(<de-ode-picard-lindelof>, [Chapter 1])), if $f$ is continuous
  and uniformly Lipschitz in $y$ with constant $L$---meaning
  $norm(f(t, y) - f(t, z)) <= L norm(y - z)$---the initial-value problem possesses a unique
  solution on the interval of existence.
]

#definition("One-step method and local truncation defect")[
  A *one-step method* computes $y_(n+1) = Phi_h (t_n, y_n)$ via an increment function
  $Phi_h$. Along an exact smooth solution $y(t)$ on $[t_0, T]$, the *one-step defect* is
  $d_n = y(t_(n+1)) - Phi_h (t_n, y(t_n))$, and the *local truncation error (LTE)* is
  $tau_n = d_n / h$. The method is *consistent of order $p >= 1$* if $norm(tau_n) = O(h^p)$
  (equivalently $norm(d_n) = O(h^(p+1))$) uniformly across grid times as $h -> 0$ for
  smooth solutions:
  $
    exists C > 0, exists h_0 > 0, forall h in (0, h_0], forall t_n in [t_0, T - h], quad norm(tau_n) <= C h^p.
  $
  The *global error* is $e_n = y(t_n) - y_n$.
] <na-def-one-step>

#example("Local truncation error of forward and backward Euler")[
  Test $y' = y$, $y(0) = 1$, exact solution $y(t) = e^t$, over a single step $h$ from
  $t_0 = 0$. Forward Euler ($Phi_h (t, y) = y + h f(t, y)$) gives $y_1 = 1 + h$, so
  $d_0 = e^h - (1 + h) = h^2/2 + O(h^3)$ and $tau_0 = d_0/h = h/2 + O(h^2)$ (order $1$).
  Backward (implicit) Euler ($y_(n+1) = y_n + h f(t_(n+1), y_(n+1))$) gives
  $y_1 = 1/(1 - h) = 1 + h + h^2 + O(h^3)$, so $d_0 = e^h - 1/(1 - h) = -h^2/2 + O(h^3)$
  and $tau_0 = -h/2 + O(h^2)$---also order $1$, with opposite sign.
] <na-ex-euler-lte>

Across $N = (T - t_0)/h$ steps on a fixed interval, $O(1/h)$ local defects of size
$O(h^(p+1))$ accumulate into an $O(h^p)$ global error whenever the step map satisfies a
Lipschitz bound.

#theorem("Euler convergence on a finite interval")[
  Suppose $f$ is Lipschitz in $y$ with constant $L > 0$ and the exact solution satisfies
  $max_(t in [t_0, T]) norm(y''(t)) <= M_2 < infinity$. Forward Euler,
  $y_(n+1) = y_n + h f(t_n, y_n)$ with $y_0 = y(t_0)$, has local truncation defect $O(h^2)$
  and global error
  $
    max_(t_n <= T) norm(y(t_n) - y_n) <= (M_2 / (2 L)) (e^(L (T - t_0)) - 1) h = O(h)
  $
  as $h -> 0$.
] <na-thm-euler>

*Proof strategy.* Bound the one-step defect $d_n$ by $(M_2 / 2) h^2$ via Taylor's
theorem, derive the recursive error inequality $norm(e_(n+1)) <= (1 + L h) norm(e_n) + (M_2/2) h^2$
from the Lipschitz condition, and unroll the discrete Gr#("\u{00F6}")nwall geometric series using
$(1 + L h)^n <= e^(L n h) <= e^(L(T - t_0))$.

#proof[
  The vector integral remainder for the first-order Taylor expansion gives
  $
    y(t_n + h) - y(t_n) - h f(t_n, y(t_n)) = integral_0^h (h - s) y''(t_n + s) dif s,
  $
  so its norm is at most $(M_2/2) h^2$.
  Subtracting $y_(n+1) = y_n + h f(t_n, y_n)$ from
  $y(t_(n+1)) = y(t_n) + h f(t_n, y(t_n)) + d_n$ and applying the triangle inequality and
  Lipschitz condition gives
  $
    norm(e_(n+1)) <= norm(e_n) + h norm(f(t_n, y(t_n)) - f(t_n, y_n)) + norm(d_n) <= (1 + L h) norm(e_n) + (M_2 / 2) h^2.
  $
  With $e_0 = 0$, induction unrolls this inequality to
  $
    norm(e_n) <= (M_2 / 2) h^2 sum_(j=0)^(n-1) (1 + L h)^j = (M_2 / 2) h^2 ((1 + L h)^n - 1) / (L h).
  $
  Using $1 + x <= e^x$ for $x = L h >= 0$ gives $(1 + L h)^n <= e^(L n h) <= e^(L(T - t_0))$
  for all $t_n <= T$, yielding the stated $O(h)$ global bound. Notice that bounded $y''$,
  Lipschitz continuity in $y$, and fixed finite $T$ each enter the constant explicitly.
]

To achieve higher order without multiple evaluations of $f$ per step, *linear multistep
methods* reuse past values $y_(n+j)$ and slopes $f(t_(n+j), y_(n+j))$. Yet reusing past
states introduces extra characteristic modes that can explode as $h -> 0$ even when
local accuracy is high.

#definition("Linear multistep method and characteristic polynomials")[
  A *$k$-step linear multistep method* with fixed step $h$ and constants
  $alpha_j, beta_j in RR$ ($alpha_k != 0$) computes $y_(n+k)$ from $k$ prior steps via
  $
    sum_(j=0)^k alpha_j y_(n+j) = h sum_(j=0)^k beta_j f(t_(n+j), y_(n+j)),
  $
  with *first and second characteristic polynomials*
  $
    rho(z) = sum_(j=0)^k alpha_j z^j, quad sigma(z) = sum_(j=0)^k beta_j z^j.
  $
  The method is *consistent* (order $>= 1$) if $rho(1) = 0$ and $rho'(1) = sigma(1)$, and
  *zero-stable* if $rho$ satisfies the *root condition*: every root $z in CC$ of
  $rho(z) = 0$ lies in the closed unit disk, and every root on the unit circle is simple:
  $
    "consistent" &<==> (rho(1) = 0 and rho'(1) = sigma(1)), \
    "zero-stable" &<==> forall z in CC, \
                  &quad (rho(z) = 0 ==> (abs(z) <= 1 and (abs(z) = 1 ==> rho'(z) != 0))).
  $
] <na-def-lmm>

#example("A consistent second-order multistep method that diverges")[
  Consider the 2-step explicit formula
  $
    y_(n+2) + 4 y_(n+1) - 5 y_n = h (4 f(t_(n+1), y_(n+1)) + 2 f(t_n, y_n)).
  $
  Here $rho(z) = z^2 + 4 z - 5 = (z - 1)(z + 5)$ and $sigma(z) = 4 z + 2$. Check
  consistency: $rho(1) = 0$, $rho'(1) = 6 = sigma(1)$, and Taylor expansion shows the
  unscaled local defect is $O(h^4)$ (third-order consistent, hence at least second-order
  consistent!). Yet $rho$ has a parasitic root $z = -5$ outside the unit disk. Applied to
  the trivial equation $y' = 0$, $y(0) = 0$ on $[0, T]$ ($T > 0$) with step sizes
  $h = T / n$ ($n in NN$) and a second-order accurate starting perturbation
  $y_0 = 0, y_1 = epsilon(h) = h^2$, the recurrence $y_(n+2) + 4 y_(n+1) - 5 y_n = 0$
  produces $y_n = (epsilon(h) / 6)(1 - (-5)^n)$. At $t_n = T$,
  $
    abs(y_n) = (h^2 / 6) abs(1 - (-5)^n) >= (T^2 / (6 n^2)) (5^n - 1) -> infinity
  $
  as $h = T/n -> 0$ ($n -> infinity$), showing that even $O(h^2)$ starting errors
  amplify without bound.
] <na-ex-parasitic>

The exact equivalence between zero-stability and convergence for consistent linear
multistep methods is Dahlquist's foundational theorem.

#theorem("Dahlquist equivalence for linear multistep methods")[
  With sufficiently accurate starting values $y_0, dots.c, y_(k-1)$ (meaning
  $max_(0 <= j < k) norm(y_j - y(t_j)) -> 0$ as $h -> 0$, and $O(h^p)$ for order-$p$
  convergence), a consistent linear multistep method (@na-def-lmm) converges for all
  smooth initial-value problems on fixed intervals $[t_0, T]$ as $h -> 0$ if and only if
  it is zero-stable (satisfies the root condition).
] <na-thm-dahlquist>

#proof-sketch[
  For a method of order $p$, the local defect in the error recurrence is $O(h^(p+1))$.
  Rewriting the homogeneous $k$-step recurrence in companion-matrix form $E_(n+1) = C E_n$
  shows that the root condition is equivalent to uniform boundedness $norm(C^n) <= M$
  for all $n >= 0$ (zeros inside the open disk decay, simple unit-modulus zeros stay
  bounded, whereas roots with $abs(z) > 1$ or repeated unit-modulus roots grow via Jordan
  blocks). On a fixed interval there are $O(1/h)$ steps, so the variation-of-constants sum
  $
    E_n = C^n E_0 + sum_(j=0)^(n-1) C^(n-1-j) tau_j
  $
  stays $O(h^p)$ when starting errors are $O(h^p)$. The full companion-matrix and
  nonlinear-Lipschitz extension is developed in LeVeque [L].
]

== Absolute stability and stiffness

Zero-stability governs the limit $h -> 0$ on fixed $[t_0, T]$, whereas *absolute
stability* examines behavior at a *fixed finite step $h > 0$* on decaying linear modes.

#definition("Absolute stability region, A-stability, and stiffness")[
  On the Dahlquist scalar test equation $y' = lambda y$ ($lambda in CC$), suppose one step
  of a one-step method produces $y_(n+1) = R(z) y_n$ where $z = h lambda$ and $R$ is the
  method's *stability function*. The *region of absolute stability* is
  $
    cal(S) = { z in CC : abs(R(z)) <= 1 }.
  $
  A method is *A-stable* if its stability region contains the entire closed left
  half-plane:
  $
    "A-stable" quad &<==> quad { z in CC : op("Re")(z) <= 0 } subset.eq cal(S) \
                    &<==> quad forall z in CC, (op("Re")(z) <= 0 ==> abs(R(z)) <= 1).
  $
  An initial-value problem is *stiff* on $[t_0, T]$ when rapidly decaying modes
  ($abs(op("Re")(lambda_"fast")) (T - t_0) >> 1$) force explicit methods to take
  $h = O(abs(lambda_"fast")^(-1))$ for stability even though accuracy of the slow solution
  would permit much larger steps.
] <na-def-abs-stability>

#example("Consistent can still be unstable at a chosen step")[
  For $y' = -1000 y$, $y(0) = 1$, forward Euler has stability function $R(z) = 1 + z$,
  so @na-thm-euler guarantees convergence as $h -> 0$ while @na-def-abs-stability restricts
  real steps to $-2 <= -1000 h <= 0$, i.e., $h <= 0.002$. At $h = 0.003$ ($z = -3$), the
  exact one-step factor is $e^(-3) approx 0.0498$, whereas forward Euler multiplies by
  $R(-3) = 1 - 3 = -2$, oscillating and doubling in magnitude each step (printed by the
  companion script). By contrast, backward Euler has $R(z) = 1/(1 - z)$, giving
  $y_1 = 1/(1 + 3) = 0.25$ at $h = 0.003$ and remaining stable for all $h > 0$.
] <na-ex-euler-stiff>

To achieve high accuracy within each step without past-step parasitic roots, *Runge--Kutta
methods* evaluate $f$ at several prescribed stage times, often inside $[t_n, t_n + h]$.

#definition("Runge\u{2013}Kutta methods")[
  An *$s$-stage Runge--Kutta (RK) method* with Butcher coefficients $A = (a_(i j)) in RR^(s times s)$,
  weights $b in RR^s$, and nodes $c in RR^s$ computes stage derivatives
  $
    k_i = f(t_n + c_i h, y_n + h sum_(j=1)^s a_(i j) k_j), quad i = 1, dots.c, s,
  $
  and updates
  $
    y_(n+1) = y_n + h sum_(i=1)^s b_i k_i.
  $
  If $a_(i j) = 0$ for all $j >= i$ (strictly lower triangular $A$), the method is
  *explicit*:
  $
    "explicit" quad <==> quad forall i, j in {1, dots.c, s}, (j >= i ==> a_(i j) = 0);
  $
  otherwise the method is *implicit*: some stages must be found by solving equations,
  which can be coupled.
] <na-def-rk>

#remark("Classical fourth-order Runge-Kutta method")[
  With step $h$, the four stages and update of classical explicit RK4 are
  $
    k_1 &= f(t_n, y_n), \
    k_2 &= f(t_n + h/2, y_n + h k_1/2), \
    k_3 &= f(t_n + h/2, y_n + h k_2/2), \
    k_4 &= f(t_n + h, y_n + h k_3), \
    y_(n+1) &= y_n + h(k_1 + 2 k_2 + 2 k_3 + k_4)/6.
  $
  It uses four evaluations of $f$ per step for local defect $O(h^5)$ and global error
  $O(h^4)$ as $h -> 0$ on a fixed time interval when $f$ has sufficiently smooth, bounded
  derivatives through order four on a neighborhood of the solution trajectory.
  Smoothness of the exact trajectory alone does not control the off-trajectory stage values.
] <na-alg-rk4>

Consistent explicit Runge--Kutta methods can raise convergence order without implicit
stage solves, but their absolute stability regions are bounded, so they are not A-stable.

#proposition("No consistent explicit Runge--Kutta method is A-stable")[
  For any $s$-stage explicit Runge--Kutta method (@na-def-rk), the stability function
  $R(z)$ on $y' = lambda y$ is a polynomial of degree at most $s$ in $z = h lambda$.
  Consequently, if the method is consistent ($R'(0) = 1$), its absolute stability region
  $cal(S)$ is bounded in $CC$, so the method cannot be A-stable.
] <na-prop-erk-bounded>

#proof[
  For $f(t, y) = lambda y$ and $z = h lambda$, write the stage vector $k = (k_1, dots.c, k_s)^T$.
  The stage equations read $(I - z A) k = lambda y_n bold(1)$, where $bold(1) = (1, dots.c, 1)^T$.
  Because $A$ is strictly lower triangular for an explicit method, $A^s = 0$, so the finite
  Neumann series
  $
    (I - z A)^(-1) = sum_(m=0)^(s-1) z^m A^m
  $
  is exact. Substituting into $y_(n+1) = y_n + z b^T (I - z A)^(-1) bold(1) y_n$ shows
  $
    R(z) = 1 + sum_(m=0)^(s-1) (b^T A^m bold(1)) z^(m+1),
  $
  a polynomial of degree at most $s$. Consistency requires $R'(0) = b^T bold(1) = 1$, so
  $R(z)$ is nonconstant and $abs(R(z)) -> infinity$ as $abs(z) -> infinity$, proving
  $cal(S) = {z : abs(R(z)) <= 1}$ is bounded.
]

#figure(
  grid(
    columns: 2,
    gutter: 0.3cm,
    lq.diagram(
      width: 4.6cm,
      height: 4.6cm,
      aspect-ratio: 1,
      title: [Explicit Euler: $|1+z| <= 1$],
      xlim: na-euler-window,
      ylim: na-euler-window,
      xscale: "linear",
      yscale: "linear",
      xlabel: [Real part $Re(z)$],
      ylabel: [Imaginary part $Im(z)$],
      legend: (position: top + right),
      lq.ellipse(
        -2,
        1,
        width: 2,
        height: 2,
        align: left + top,
        fill: na-euler-stable-fill,
        stroke: (paint: na-euler-boundary-color, thickness: 1pt),
        label: [Stable disk: $|1+z| <= 1$],
      ),
      lq.line(
        (-2.5, 0),
        (0, 0),
        stroke: (paint: na-euler-axis-color, thickness: 1.3pt),
        label: [Negative real axis],
      ),
    ),
    lq.diagram(
      width: 4.6cm,
      height: 4.6cm,
      aspect-ratio: 1,
      title: [Implicit Euler: $|1-z| >= 1$],
      xlim: na-euler-window,
      ylim: na-euler-window,
      xscale: "linear",
      yscale: "linear",
      xlabel: [Real part $Re(z)$],
      ylabel: [Imaginary part $Im(z)$],
      legend: (position: top + left),
      lq.rect(
        -2.5,
        2.5,
        width: 5,
        height: 5,
        align: left + top,
        fill: na-euler-stable-fill,
        stroke: none,
        label: [Stable exterior],
        z-index: 0,
      ),
      lq.ellipse(
        0,
        1,
        width: 2,
        height: 2,
        align: left + top,
        fill: na-euler-unstable-fill,
        stroke: none,
        label: [Unstable interior],
      ),
      lq.ellipse(
        0,
        1,
        width: 2,
        height: 2,
        align: left + top,
        fill: none,
        stroke: (paint: na-euler-boundary-color, thickness: 1pt),
        label: [Boundary (included)],
      ),
      lq.line(
        (-2.5, 0),
        (0, 0),
        stroke: (paint: na-euler-axis-color, thickness: 1.3pt),
        label: [Negative real axis],
      ),
    ),
  ),
  caption: [Stability regions in the complex $z=h lambda$ plane, on linear axes and the common square $-2.5 <= Re(z), Im(z) <= 2.5$. The explicit-Euler region is the closed disk centered at $-1$ with radius $1$. For implicit Euler, the pink open disk $|1-z|<1$ is unstable and the green exterior is stable; the circle $|1-z|=1$ is included in the stable region. The dark segment marks the negative real axis.],
  kind: "plot",
  supplement: [Plot],
  placement: none,
) <na-euler-stability-regions>

Implicit methods such as backward Euler ($R(z) = 1/(1 - z)$) and the trapezoidal rule
($R(z) = (1 + z/2)/(1 - z/2)$, second-order A-stable) remove the explicit absolute-stability
cap on left-half-plane modes. The backward Euler equation is
$y_(n+1) - h f(t_(n+1), y_(n+1)) = y_n$; trapezoidal uses the average of the slopes at both
endpoints. Newton's method (@na-def-system-newton) for these respective equations involves
linear solves with $I - h J_f$ or $I - (h/2) J_f$, so solver tolerances enter global accuracy. Adaptive
step-size controllers compare embedded RK pairs of orders $p$ and $p + 1$ to adjust $h$
from local error estimates; because they control *local* rather than *global* error,
monitoring tolerances and rejected steps does not by itself bound global error over long
intervals.

#data-table(
  (
    ([Forward Euler], [$1$], [Zero-stable], [Disk $abs(1 + z) <= 1$], [$1$ explicit eval]),
    ([Backward Euler], [$1$], [Zero-stable], [A-stable ($abs(1 - z) >= 1$)], [Implicit Newton solve]),
    ([Explicit RK4], [$4$], [Zero-stable], [Bounded region], [$4$ explicit evals]),
    ([Trapezoidal ODE], [$2$], [Zero-stable], [A-stable ($op("Re")(z) <= 0$)], [Implicit Newton solve]),
  ),
  columns: (1.2fr, 0.55fr, 0.85fr, 1.35fr, 1.2fr),
  header: ([Method], [Order], [$h -> 0$], [Absolute stability], [Cost per step]),
  size: 8.5pt,
  inset: 4pt,
)

Returning to our opening paradoxes, @na-thm-dahlquist shows why a locally second-order
multistep rule with a root outside the unit disk explodes as $h -> 0$, while
@na-ex-euler-stiff and @na-prop-erk-bounded explain why explicit schemes fail at fixed
finite steps on stiff problems unless $h$ resolves the fastest decay scale.

#key-idea[
  In the asymptotic regime $h -> 0$ on fixed $[t_0, T]$, consistency measures the one-step
  defect (@na-def-one-step), zero-stability controls accumulation across $O(1/h)$ steps
  (@na-thm-dahlquist), and their combination yields global convergence (@na-thm-euler); at
  fixed $h > 0$, absolute stability (@na-def-abs-stability) is a separate mode-dependent
  constraint that motivates implicit or otherwise stiffness-aware methods.
]

#reference-note[
  One-step convergence, linear multistep root conditions, Dahlquist equivalence, stiffness,
  and Runge--Kutta stability follow LeVeque [L], supplemented by Higham [H] for solver
  rounding; see `textbook/part13/SOURCES.md`. Proofs of @na-thm-euler and
@na-prop-erk-bounded are complete here; @na-thm-dahlquist is given as an explicitly
  scoped proof sketch deferring the full companion-matrix and nonlinear-Lipschitz details
  to LeVeque [L].
]

== Exercises

#exercise("8.1 * \u{2014} Euler step and error")[
  Apply forward Euler once to $y'=y$, $y(0)=1$, with step $h$. Compare $1+h$ with the Taylor series of $e^h$. Identify the leading local error term and verify the method is first order.
] <na-ex-8-1>

#exercise("8.2 \u{2014} Stability interval")[
  Derive the real-axis stability interval for forward Euler on $y'=lambda y$ with $lambda<0$. What step sizes are stable when $lambda=-1000$?
] <na-ex-8-2>

#exercise("8.3 \u{2014} Linear multistep conditions")[
  In words, distinguish consistency from the root condition. Give an example of why consistency alone cannot establish convergence of a multistep method.
] <na-ex-8-3>
