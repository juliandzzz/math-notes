#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, lemma, prerequisites, proof,
  proof-sketch, recall, reference-note, remark, theorem,
)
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

= Multiple Scales and Averaging <am15-u5-chapter>

Release a weakly nonlinear Duffing oscillator from rest according to $x'' + x + epsilon x^3 = 0$ ($x(0) = a$,
$x'(0) = 0$) or watch a lightly damped spring satisfy $x'' + 2 epsilon x' + x = 0$ ($x(0) = 1$,
$x'(0) = 0$). In both cases the exact motion stays bounded for all $t >= 0$: the nonlinear spring
simply ticks slightly faster with an $O(epsilon)$ shift in frequency, while the damped spring slowly
loses amplitude over times of order $epsilon^(-1)$. Yet in Chapter 3 (@am15-u3-ex-resonance), an
ordinary power-series expansion $x_0(t) + epsilon x_1(t)$ generated a correction proportional to
$epsilon t sin t$, falsely predicting unbounded growth as soon as $t$ reaches $O(epsilon^(-1))$.

Why does a fixed-time Taylor expansion confuse slow amplitude decay or a gentle frequency drift
with explosive growth? Because over $O(epsilon^(-1))$ cycles, a tiny $O(epsilon)$ drift accumulates
into an $O(1)$ change in phase or amplitude that cannot be represented by a polynomial in $epsilon$
holding $t$ fixed. Untangling fast oscillations from slow evolution requires tracking a slow time
$T = epsilon t$ explicitly---first formally via *multiple scales*, and then rigorously via
*first-order averaging* on fixed slow-time intervals.

#prerequisites[
  - *Formal Part XV Core:* Uniform $O_K$ remainders on parameter-dependent domains
    (@am15-u1-def-uniform-order); periodic solvability obstruction and secular terms
    (@am15-u3-lem-periodic-solvability, @am15-u3-ex-resonance); and the ODE residual-to-error
    theorem (@am15-u3-thm-residual).
  - *Formal Part VIII Core:* ODE existence/uniqueness, Gr#("\u{00F6}")nwall's inequality, linear systems,
    and conserved Hamiltonian energy (#part-ref(<de-ode-wellposed>, [Part VIII, Chapter 1]),
    #part-ref(<de-ode-gronwall>, [Gr#("\u{00F6}")nwall's inequality]),
    #part-ref(<de-ode-linear>, [linear ODEs]),
    #part-ref(<de-dynamics-hamiltonian>, [Part VIII, Chapter 2])).
  - *Informal intuition (for motivation only):* Informal intuition of a slowly drifting clock or
    gradually fading swing motivates separating fast and slow time variables and never substitutes
    for compactness and Gr#("\u{00F6}")nwall proofs.
]

#reading-guide((
  ([Secular terms and slow-time failure], [Bender--Orszag [1]; Hinch [7, Ch. 7]], [@am15-u5-sec-secular]),
  ([Two-scale variables and solvability], [Holmes [2]; Kevorkian--Cole [3]; Hinch [7, Ch. 7]], [@am15-u5-sec-multiple-scales]),
  ([Standard averaging and fixed slow-time theorem], [Sanders--Verhulst--Murdock [8, Ch. 2]], [@am15-u5-sec-averaging]),
))

== Secular terms and the need for a slow time <am15-u5-sec-secular>

Not every growing term in a perturbation series comes from an error in the method: sometimes the
exact solution itself grows over long times, and other times a bounded function only *looks* like it
is growing because we expanded an $O(epsilon t)$ phase or exponential envelope in a Taylor series.
Both effects share the same algebraic signature---terms proportional to $t$ multiplying bounded
oscillations---and both break uniformity across a *slow-time interval*.

#definition("Secular term and slow-time regime")[
  Let $t >= 0$ be the fast time variable of an oscillatory system as $epsilon -> 0^+$.
  + For a fixed $T_0 > 0$, a *slow-time interval* is the expanding time horizon
    $
      I_(T_0) (epsilon) := [0, T_0 / epsilon] = {t >= 0 | epsilon t in [0, T_0]},
    $
    corresponding to bounded slow time $T = epsilon t in [0, T_0]$.
  + In a fixed-time asymptotic expansion $x(t, epsilon) = x_0 (t) + epsilon x_1 (t) + dots.c$ with bounded $O(1)$ leading term $x_0$, a *secular term* is a term $s_n (t)$ appearing in $x_n (t)$ ($n >= 1$) whose magnitude grows unboundedly as $t -> +infinity$:
    $
      limsup_(t -> +infinity) |s_n (t)| = +infinity \
      ==> lim_(epsilon -> 0^+) sup_(0 <= t <= T_0 / epsilon) |s_n (t)| = +infinity,
    $
    so $epsilon^n s_n (t)$ fails to remain $O(epsilon^n)$ uniformly on $[0, T_0 / epsilon]$ (and when $|s_n (t)|$ grows at least like $t^n$, $|epsilon^n s_n (t)|$ reaches $O(1)$---rivaling $x_0$---on or before the slow-time scale $t = O(epsilon^(-1))$).
] <am15-u5-def-secular>

Two elementary exact equations demonstrate the difference between genuine resonant amplification
and spurious secularity.

First, the linearly forced oscillator
$ z'' + z = epsilon cos t, quad z(0) = z'(0) = 0 $
has exact solution $z(t) = (epsilon/2) t sin t$. At each fixed $t$, $z(t) = O(epsilon)$; when $t$
reaches $O(epsilon^(-1))$, $z(t)$ genuinely grows to $O(1)$ because the forcing drives the
oscillator at its exact natural frequency.

#example("Spurious secularity from expanding a frequency drift or slow damping")[
  + *Shifted frequency:* Consider the bounded function $u(t, epsilon) = cos((1 + omega_1 epsilon) t)$.
    Fixing $t$ and Taylor-expanding in $epsilon$ gives
    $
      cos((1 + omega_1 epsilon) t) = cos t - omega_1 (epsilon t) sin t + O((epsilon t)^2).
    $
    The exact function never exceeds $1$ in magnitude. For $omega_1 != 0$, the secular term
    $-omega_1 epsilon t sin t$ has envelope $|omega_1| epsilon t$, which exceeds $1$ once
    $t > |omega_1|^(-1) epsilon^(-1)$. The term itself reaches that envelope at sine peaks and vanishes at $t = k pi$.
  + *Weak linear damping:* Solve $x'' + 2 epsilon x' + x = 0$ with $x(0) = 1$, $x'(0) = 0$ for
    $0 < epsilon < 1$. Its exact solution is
    $
      x(t, epsilon) = e^(-epsilon t) (cos(sqrt(1 - epsilon^2) t) + frac(epsilon, sqrt(1 - epsilon^2)) sin(sqrt(1 - epsilon^2) t)),
    $
    which decays toward zero. Yet a regular expansion $x_0 + epsilon x_1$ gives
    $x_0(t) = cos t$ and $x''_1 + x_1 = -2 x'_0 = 2 sin t$, yielding $x_1(t) = -t cos t + sin t$.
    The term $-epsilon t cos t$ comes from linearizing the exponential envelope. Its linear
    approximation $1 - epsilon t$ changes sign at $t = 1/epsilon$, unlike the true positive envelope.
] <am15-u5-ex-spurious-secular>

In both halves of @am15-u5-ex-spurious-secular, the true evolution takes place on the slow-time
scale $T = epsilon t$, which a regular series in fixed $t$ cannot hold constant. In the Duffing
initial-value problem---with fixed amplitude $a > 0$ independent of $epsilon$---
$ x'' + x + epsilon x^3 = 0, quad x(0) = a, quad x'(0) = 0, quad 0 < epsilon lt.double 1, $
the nonlinearity similarly creates an $O(epsilon)$ frequency shift whose secular artifact
$epsilon t sin t$ ruins fixed-time approximations on $[0, T_0/epsilon]$.

== Multiple-scale derivation <am15-u5-sec-multiple-scales>

To keep both the fast $O(1)$ oscillation and the slow $O(epsilon)$ drift visible simultaneously,
we lift the solution $x(t)$ to a function of two formally independent time variables $t_0 = t$
and $T = epsilon t$, using the extra freedom in $T$ to cancel secular forcing at every order.

#definition("Two-scale lift and derivative operators")[
  Introduce the *fast time* $t_0 = t$ and *slow time* $T = epsilon t$, and seek a formal two-scale
  expansion
  $
    x(t, epsilon) approx X_0(t_0, T) + epsilon X_1(t_0, T) + dots.c |_(t_0 = t, T = epsilon t).
  $
  Denoting $D_0 = partial/(partial t_0)$ and $D_1 = partial/(partial T)$, the chain rule transforms
  ordinary time differentiation along the diagonal $(t, epsilon t)$ into
  $
    D_t = D_0 + epsilon D_1, quad D_t^2 = D_0^2 + 2 epsilon D_0 D_1 + epsilon^2 D_1^2.
  $
] <am15-u5-def-two-scale>

Note carefully what @am15-u5-def-two-scale gives and what it omits: substituting $X_0 + epsilon X_1$
into an ODE yields a hierarchy of PDEs in $(t_0, T)$ where each $X_k$ is required to stay
bounded in $t_0$ as $t_0 -> +infinity$ (with $T$ held fixed). That boundedness condition is a
*formal ansatz* until paired with an independent stability theorem.

#recall("Periodic solvability condition")[
  By @am15-u3-lem-periodic-solvability, a $2 pi$-periodic solution of $(D_0^2 + 1) v = F(t_0)$
  exists only when $F$ is orthogonal to both $cos t_0$ and $sin t_0$ over $[0, 2 pi]$; any
  nonzero component in $op("span"){cos t_0, sin t_0}$ produces linear $t_0$-growth in $v$.
]

Test @am15-u5-def-two-scale first on the exact solvable damped linear oscillator from
@am15-u5-ex-spurious-secular so we can verify every step against a closed-form solution.

#example("Multiple scales recovers slow exponential damping")[
  For $x'' + 2 epsilon x' + x = 0$ with $x(0) = 1$, $x'(0) = 0$, expand
  $x = X_0(t_0, T) + epsilon X_1(t_0, T) + dots.c$ using $D_t$ and $D_t^2$ from
  @am15-u5-def-two-scale. Collecting powers of $epsilon$ gives
  $
    (D_0^2 + 1) X_0 &= 0, \
    (D_0^2 + 1) X_1 &= -2 D_0 D_1 X_0 - 2 D_0 X_0.
  $
  Write the $O(1)$ solution as $X_0(t_0, T) = r(T) cos theta$ where $theta = t_0 + phi(T)$, with
  $r(0) = 1$ and $phi(0) = 0$. Since $D_0 X_0 = -r sin theta$ and
  $D_0 D_1 X_0 = -r' sin theta - r phi' cos theta$, the $X_1$ equation becomes
  $
    (D_0^2 + 1) X_1 = 2 (r'(T) + r(T)) sin theta + 2 r(T) phi'(T) cos theta.
  $
  Eliminating both resonant harmonics via @am15-u3-lem-periodic-solvability requires
  $r' + r = 0$ and $phi' = 0$, so $r(T) = e^(-T)$ and $phi(T) equiv 0$. Thus
  $X_0(t, epsilon t) = e^(-epsilon t) cos t$, matching the exact solution uniformly to $O(epsilon)$
  even for all $t >= 0$. Indeed, the frequency discrepancy contributes at most
  $e^(-epsilon t) |sqrt(1 - epsilon^2) - 1| t = O(epsilon)$ since $sup_(t >= 0) t e^(-epsilon t) = 1/(e epsilon)$.
  The sine correction in the exact solution is also uniformly $O(epsilon)$ as $epsilon -> 0^+$.
] <am15-u5-ex-damped>

Now apply the same two-scale procedure to the nonlinear Duffing oscillator, where the slow
evolution drives the *phase* rather than the amplitude.

#example("Resonance produces a slow phase")[
  For $x'' + x + epsilon x^3 = 0$ with $x(0) = a > 0$ and $x'(0) = 0$, expand
  $x = x_0(t_0, T) + epsilon x_1(t_0, T) + dots.c$. Substituting $D_t$ and $D_t^2$ from
  @am15-u5-def-two-scale and matching powers of $epsilon$ yields
  $
    (D_0^2 + 1) x_0 = 0, quad (D_0^2 + 1) x_1 = -2 D_0 D_1 x_0 - x_0^3.
  $
  Write $x_0 = r(T) cos theta$ with $theta = t_0 + phi(T)$, $r(0) = a$, and $phi(0) = 0$. Using
  $cos^3 theta = (3 cos theta + cos(3 theta))/4$, the forcing of $x_1$ becomes
  $
    2 r'(T) sin theta + (2 r(T) phi'(T) - 3/4 r(T)^3) cos theta - 1/4 r(T)^3 cos(3 theta).
  $
  By @am15-u3-lem-periodic-solvability, keeping $x_1$ $2 pi$-periodic in $t_0$ forces the
  *solvability equations*
  $ r'(T) = 0, quad 2 r(T) phi'(T) - 3/4 r(T)^3 = 0, $
  so $r(T) equiv a$ and $phi'(T) = 3 a^2/8$, hence $theta = t + 3 epsilon a^2 t / 8$. The remaining
  correction equation is $(D_0^2 + 1) x_1 = -(a^3/4) cos(3 theta)$. At this order its homogeneous
  coefficients may still depend on $T$. Choosing the bounded correction $(a^3/32)(cos(3 theta) - cos theta)$
  satisfies $x_1(0, 0) = 0$ and $(D_0 x_1 + D_1 x_0)(0, 0) = 0$ and gives the formal approximation
  $
    x_("MS")(t) = a cos theta + frac(epsilon a^3, 32) (cos(3 theta) - cos theta), quad theta = t + frac(3 epsilon a^2 t, 8).
  $
  If one instead leaves the slow phase fixed, the uncanceled forcing produces the secular
  correction $-(3 a^3/8) t sin t$ as in @am15-u3-ex-resonance.
] <am15-u5-ex-resonance>

Watch out for a common misconception about $x_"MS"$ in @am15-u5-ex-resonance: adding the explicit
third-harmonic term $(epsilon a^3/32)(cos(3 theta) - cos theta)$ does *not* make $x_"MS"$ accurate
to $O(epsilon^2)$ on $t = O(epsilon^(-1))$! An uncomputed $O(epsilon^2)$ frequency correction in a
three-scale expansion shifts the phase by $O(epsilon^2 t) = O(epsilon)$ when $t = O(epsilon^(-1))$,
  which is as large as the explicit $O(epsilon)$ harmonic correction. Averaging below certifies
  $a cos theta$ to $O(epsilon)$ on $[0, T_0/epsilon]$; the same error order then holds for $x_"MS"$ by the triangle inequality.

== Averaging and a long-time theorem <am15-u5-sec-averaging>

To convert formal multiple-scale derivations into a rigorous approximation theorem on
$0 <= t <= T_0/epsilon$, we rotate out the fast unperturbed oscillation so that the state evolves
solely at speed $O(epsilon)$.

#definition("Standard averaging form and averaged vector field")[
  A first-order ODE system in $RR^d$ is in *standard averaging form* if it is written as
  $ dot(z) = epsilon F(z, t, epsilon), $
  where $F(z, t, epsilon)$ is $2 pi$-periodic in $t$ (or $P$-periodic for a fixed period $P > 0$).
  Its *averaged vector field* is the period average at $epsilon = 0$:
  $
    F_("avg")(z) := 1/(2 pi) integral_0^(2 pi) F(z, s, 0) dif s,
  $
  and the associated *averaged equation* is $dot(z)_"avg" = epsilon F_("avg")(z_"avg")$.
] <am15-u5-def-averaging>

How does a weakly nonlinear second-order oscillator $x'' + x + epsilon g(x, x') = 0$ enter the
standard form @am15-u5-def-averaging? Set $x(t) = r(t) cos(t + phi(t))$ and
$x'(t) = -r(t) sin(t + phi(t))$ (polar rotating coordinates, with $theta = t + phi$ and
primes denoting fast-time derivatives $d/(d t)$). Differentiating the first relation and
equating to the second imposes $r' cos theta - r phi' sin theta = 0$, while differentiating the
second and substituting $x'' = -x - epsilon g$ gives
$r' sin theta + r phi' cos theta = epsilon g(r cos theta, -r sin theta)$. Solving this $2 times 2$
orthogonal system yields, on $r > 0$,
$
  (d r)/(d t) = epsilon g(r cos theta, -r sin theta) sin theta, quad (d phi)/(d t) = epsilon frac(g(r cos theta, -r sin theta), r) cos theta.
$
For the Duffing equation $g(x, x') = x^3 = r^3 cos^3 theta$, holding $(r, phi)$ fixed and
averaging the unscaled vector-field components over one $2 pi$-period in $t$ (equivalently
over $theta in [0, 2 pi]$) gives
$
  1/(2 pi) integral_0^(2 pi) r^3 cos^3 theta sin theta dif theta = 0, quad 1/(2 pi) integral_0^(2 pi) r^2 cos^4 theta dif theta = (3 r^2)/8.
$
By @am15-u5-def-averaging ($dot(z)_"avg" = epsilon F_("avg")(z_"avg")$), the averaged equations
in the fast time $t$ are therefore
$
  (d r)/(d t) = 0, quad (d phi)/(d t) = (3 epsilon r^2)/8.
$
Passing to the slow time $T = epsilon t$ (via $d/(d t) = epsilon d/(d T)$) yields
$ (d r)/(d T) = 0, quad (d phi)/(d T) = (3 r^2)/8, $
recovering the *exact same* slow-time equations obtained by multiple-scale solvability in @am15-u5-ex-resonance!
(In Cartesian rotating coordinates $z(t) = R(-t) (x(t), x'(t))^top$---where $R(t)$ is the linear
oscillator rotation matrix---the same transformation stays smooth even across $r = 0$.)

#recall("Gr\u{00F6}nwall's inequality and conserved energy")[
  By #part-ref(<de-ode-gronwall>, [Gr#("\u{00F6}")nwall's inequality in Part VIII]), if a trajectory error
  satisfies $dot(e) = O(epsilon^2)$ plus an $epsilon L$-Lipschitz feedback, the amplification over
  $0 <= t <= T_0/epsilon$ is $e^(epsilon L t) <= e^(L T_0)$---bounded independently of $epsilon$!
  For Hamiltonian oscillators (#part-ref(<de-dynamics-hamiltonian>, [Part VIII, Chapter 2])),
  energy conservation gives confinement when the relevant energy level lies in a fixed compact
  set. Without this condition, conserved energy need not bound the trajectory: $q'' = q$ has
  $q(t) = p(t) = e^t$ with constant energy $(p^2 - q^2)/2 = 0$.
]

*Proof strategy.* To prove that $z_epsilon$ tracks $z_"avg"$ within $O(epsilon)$ up to $t = T_0/epsilon$,
separate $F(z, t, 0) = F_("avg")(z) + tilde(F)(z, t)$ where $tilde(F)$ has zero mean in $t$ and
therefore possesses a bounded $2 pi$-periodic primitive
$
  u(z, t) = integral_0^t tilde(F)(z, s) dif s.
$
The near-identity change of variables $w = z_epsilon - epsilon u(z_epsilon, t)$ cancels the
zero-mean oscillatory part to leave $dot(w) = epsilon F_("avg")(w) + O(epsilon^2)$; applying
Gr#("\u{00F6}")nwall's inequality with Lipschitz constant $epsilon L$ over $0 <= t <= T_0/epsilon$ then
produces an $O(epsilon^2 dot T_0/epsilon) e^(L T_0) = O(epsilon)$ error bound.

#theorem("First-order averaging on a fixed slow-time interval")[
  Let $U subset.eq RR^d$ be open. Suppose $F$ is jointly continuous on $U times RR times [0, epsilon_1]$,
  is $2 pi$-periodic in $t$, and has jointly continuous first derivatives in $(z, epsilon)$.
  Assume $F$ and those derivatives are bounded there. Let $z_epsilon$ and $z_"avg"$ solve
  $
    dot(z)_epsilon = epsilon F(z_epsilon, t, epsilon), quad dot(z)_"avg" = epsilon F_("avg")(z_"avg"), quad z_(epsilon)(0) = z_("avg")(0) = z_0.
  $
  Fix $T_0 > 0$, $epsilon_0 in (0, epsilon_1]$, and a compact set $K_0 subset U$ of initial states.
  Assume a compact $K subset U$ contains both trajectories for all $z_0 in K_0$, all
  $epsilon in (0, epsilon_0]$, and all $t in [0, T_0 / epsilon]$. Then there exists $C > 0$ such that
  $
    forall epsilon in (0, epsilon_0], forall z_0 in K_0, quad
    sup_(0 <= t <= T_0 / epsilon) norm(z_epsilon(t) - z_"avg"(t)) <= C epsilon.
  $
  The constant may depend on the compact sets, their neighborhood in $U$, $T_0$, and the field bounds, but not on $epsilon$ or the initial state.
] <am15-u5-thm-averaging>

#proof[
  Define the zero-mean part $tilde(F)(z, t) = F(z, t, 0) - F_("avg")(z)$ and its periodic primitive
  $u(z, t) = integral_0^t tilde(F)(z, s) dif s$ (periodic because $integral_0^(2 pi) tilde(F) dif s = 0$).
  Since $u$ and $D_z u$ are continuous and $2 pi$-periodic in $t$, they stay uniformly bounded on
  the compact set $K times [0, 2 pi]$. For sufficiently small $epsilon > 0$, define $w(t) = z_(epsilon)(t) - epsilon u(z_(epsilon)(t), t)$.
  Differentiating in $t$ gives
  $
    dot(w) &= epsilon F(z_epsilon, t, epsilon) - epsilon partial_t u(z_epsilon, t) - epsilon^2 (D_z u)(z_epsilon, t) F(z_epsilon, t, epsilon) \
    &= epsilon F_("avg")(z_epsilon) + epsilon (F(z_epsilon, t, epsilon) - F(z_epsilon, t, 0)) - epsilon^2 (D_z u) F.
  $
  For small $epsilon$, $w$ stays in a closed radius-$d$ neighborhood of $K$, where $d > 0$ is
  chosen so that the closed radius-$2 d$ neighborhood of $K$ lies in $U$. The averaged field
  is Lipschitz on the smaller neighborhood: points less than $d$ apart can be joined by a
  segment in the larger neighborhood and compared using the derivative bound; for points
  at least $d$ apart, use twice the uniform field bound divided by $d$. This argument does
  not require $K$ to be convex.

  Since $norm(z_epsilon - w) = O(epsilon)$ and $norm(F(z_epsilon,t,epsilon) - F(z_epsilon,t,0)) = O(epsilon)$,
  the displayed identity gives $dot(w) = epsilon F_("avg")(w) + r(t)$ with $norm(r(t)) <= C_1 epsilon^2$.
  Moreover $u(z_0, 0) = 0$, so $w(0) = z_"avg"(0)$. Apply Gr#("\u{00F6}")nwall's inequality to obtain
  $
    norm(w(t) - z_("avg")(t)) <= e^(epsilon L t) C_1 epsilon^2 t <= e^(L T_0) C_1 T_0 epsilon,
  $
  where $L$ is the Lipschitz constant on the smaller neighborhood. Adding $norm(z_epsilon - w)$
  proves the result for small $epsilon$. For the remaining $epsilon$ bounded away from zero,
  enlarge $C$ using the uniform bound on both original trajectories in $K$.
]

Let us verify the compactness hypothesis of @am15-u5-thm-averaging on the Duffing oscillator
$x'' + x + epsilon x^3 = 0$, $x(0) = a$, $x'(0) = 0$. The conserved energy
$ E(x, x') = (x')^2/2 + x^2/2 + epsilon x^4/4 = a^2/2 + epsilon a^4/4 $
bounds $(x(t))^2 + (x'(t))^2 <= a^2 + a^4/2$ for all $t >= 0$ and $0 <= epsilon <= 1$. Hence the
rotated Cartesian state $z_(epsilon)(t) = R(-t) (x(t), x'(t))^top$ stays inside a fixed compact disk
for every $T_0 > 0$, while $z_("avg")(t)$ rotates on the circle of radius $a$ at the fast-time
phase rate $(d phi)/(d t) = (3 epsilon a^2)/8$ (slow-time rate $(d phi)/(d T) = (3 a^2)/8$). @am15-u5-thm-averaging
therefore proves rigorously that
$ sup_(0 <= t <= T_0/epsilon) |x(t, epsilon) - a cos(t + 3 epsilon a^2 t/8)| <= C epsilon. $

What goes wrong if trajectories fail to remain in a common compact subset on $[0, T_0/epsilon]$?

#example("Finite-time escape breaks fixed-slow-time averaging")[
  Consider the scalar system $dot(z) = epsilon (z^2 + cos t)$ with $z(0) = 1$. Its averaged
  equation is $dot(z)_"avg" = epsilon (z_"avg")^2$ ($z_("avg")(0) = 1$), whose solution is
  $z_("avg")(t) = (1 - epsilon t)^(-1)$. It escapes at $T_0 = 1$, so no common compact set is
  possible for $T_0 >= 1$. For each fixed $T_0 < 1$, the exact trajectory also stays bounded
  for sufficiently small $epsilon$: set $w = z - epsilon sin t$, so $w' = epsilon z^2 >= 0$
  and $w >= 1$. With $epsilon < 1$, $0 < z <= v := w + epsilon$ and $v' <= epsilon v^2$.
  Thus $v(t) <= (1 + epsilon)/(1 - epsilon (1 + epsilon) t)$ up to $T_0/epsilon$ whenever
  $(1 + epsilon) T_0 < 1$. Choosing $epsilon$ small keeps the denominator uniformly positive,
  and boundedness guarantees continuation to the end of this interval.
] <am15-u5-ex-escape>

#remark("What the time regime means")[
  A statement uniform for $0 <= t <= T_0/epsilon$ allows the slow time $T = epsilon t$ to cover any
  fixed bounded interval $[0, T_0]$. It does *not* extend automatically to longer intervals such as
  $t = O(epsilon^(-2))$ or $t in [0, infinity)$, unless additional structure (such as damping in
  @am15-u5-ex-damped or global structural stability) prevents phase errors from accumulating.
] <am15-u5-rem-regime>

Returning to the opening paradox, fixed-time regular expansions broke down on damped and
nonlinear oscillators because $O(epsilon)$ amplitude decay and phase shifts produce $O(1)$ changes
over $t = O(epsilon^(-1))$. Two-scale solvability removes secular terms formally to track the
slow evolution, while @am15-u5-thm-averaging proves that the resulting leading modulated motion
tracks the exact trajectory to within $O(epsilon)$ uniformly on $[0, T_0/epsilon]$ whenever
smoothness, periodicity, and compactness hold.

#key-idea[
  Eliminating secular terms in the two-scale fast-time equation yields the same slow-time drift
  equations as averaging the rotating-coordinate vector field. Multiple scales supplies a flexible
  formal recipe; the first-order averaging theorem supplies the rigorous $O(epsilon)$ uniform error
  bound on fixed slow-time intervals $[0, T_0/epsilon]$ under smoothness, periodicity, and compact
  containment.
]

== Exercises <am15-u5-sec-exercises>

#exercise("Identify the secular term")[
  Solve $z''+z=epsilon sin t$ with zero initial data. Identify the secular term and the time scale
  on which the fixed-time first-order approximation ceases to be uniformly small.
] <am15-u5-exer-secular>

#exercise("A cubic resonance")[
  For $x''+x+epsilon x^3=0$, substitute $x_0=r(T)cos(t_0+phi(T))$ into the first correction
  equation. Separate the coefficients of $sin theta$ and $cos theta$, and recover the amplitude
  and phase equations.
] <am15-u5-exer-cubic>

#exercise("Averaging hypotheses")[
  For $dot(z)=epsilon(1+z cos t)$, compute the averaged equation and solve it with $z(0)=z_0$. State
  a compact region and a fixed $T_0$ on which the averaging theorem applies, or explain why a
  proposed choice does not keep both trajectories in a common compact set.
] <am15-u5-exer-hypotheses>

#exercise("Regime check")[
  Explain why the $O(epsilon)$ estimate on $t<=T_0/epsilon$ does not justify a first-order frequency
  approximation on $t=epsilon^(-3/2)$. What additional phase information would be needed?
] <am15-u5-exer-regime>

#reference-note[
  The multiple-scales derivation and secular-term examples follow Bender and Orszag [1], Holmes
  [2], Kevorkian and Cole [3], and Hinch [7, Ch. 7, "Method of Multiple Scales"]. The first-order
  averaging theorem uses the near-identity periodic primitive from Sanders, Verhulst, and
  Murdock [8, Ch. 2], restricted to fixed slow-time intervals $[0, T_0/epsilon]$ under
  compact trajectory containment.
]
