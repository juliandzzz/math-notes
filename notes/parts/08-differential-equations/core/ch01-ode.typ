#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lean-source, lemma,
  prerequisites, proof, proof-sketch, proposition, recall, reference-note,
  remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": data-table, guide-table
#import "@preview/lilaq:0.6.0" as lq

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

#let de-phase-saddle-color = rgb("#356aa0")
#let de-phase-spiral-color = rgb("#2a806d")
#let de-phase-center-color = rgb("#7953a9")
#let de-phase-vector-color = rgb("#7b8794")
#let de-phase-initial-color = rgb("#d95f45")

#let de-phase-saddle-time = range(41).map(i => -0.8 + 1.6 * i / 40)
#let de-phase-saddle-ics = (
  (-0.7, -0.7), (-0.7, 0), (-0.7, 0.7), (0, -0.7),
  (0, 0.7), (0.7, -0.7), (0.7, 0), (0.7, 0.7),
)
#let de-phase-saddle-path(x0, y0) = (
  de-phase-saddle-time.map(t => x0 * calc.exp(t)),
  de-phase-saddle-time.map(t => y0 * calc.exp(-t)),
)
#let de-phase-saddle-paths = de-phase-saddle-ics.map(ic => de-phase-saddle-path(ic.at(0), ic.at(1)))

#let de-phase-spiral-time = range(121).map(i => 12 * i / 120)
#let de-phase-spiral-ics = ((1.5, 0), (0, 1), (-0.8, -0.8))
#let de-phase-spiral-paths = de-phase-spiral-ics.map(ic => (
  de-phase-spiral-time.map(t => calc.exp(-0.2 * t) * (ic.at(0) * calc.cos(t) + ic.at(1) * calc.sin(t))),
  de-phase-spiral-time.map(t => calc.exp(-0.2 * t) * (-ic.at(0) * calc.sin(t) + ic.at(1) * calc.cos(t))),
))

#let de-phase-center-time = range(81).map(i => 2 * calc.pi * i / 80)
#let de-phase-center-ics = ((0.6, 0), (0, 1.1), (-1.6, 0))
#let de-phase-center-paths = de-phase-center-ics.map(ic => (
  de-phase-center-time.map(t => ic.at(0) * calc.cos(t) + ic.at(1) * calc.sin(t)),
  de-phase-center-time.map(t => -ic.at(0) * calc.sin(t) + ic.at(1) * calc.cos(t)),
))
#let de-phase-vector-grid = (-1.5, -0.75, 0, 0.75, 1.5)

= Initial-value problems and the ODE toolkit <de-ode>

In single-variable integration, solving $dot(x)(t) = g(t)$ with $x(t_0) = x_0$ requires only one
antiderivative $x(t) = x_0 + integral_(t_0)^t g(s) dif s$, which exists uniquely on the entire interval
where $g$ is continuous. As soon as the rate of change depends on the unknown state itself,
$dot(x)(t) = f(t, x(t))$, that elementary guarantee fails in two striking ways: the continuous equation
$dot(x) = sqrt(abs(x))$ with $x(0) = 0$ admits infinitely many distinct solutions that sit at zero for an
arbitrary waiting time $a >= 0$ before peeling off as $(t - a)^2 / 4$, whereas the smooth equation
$dot(x) = x^2$ with $x(0) = 1$ has the unique solution $x(t) = 1 / (1 - t)$, which explodes to infinity at
$t = 1$ even though the formula $x^2$ is completely smooth everywhere.

What regularity on $f$ restores existence, uniqueness, and continuous dependence on the initial state---at
least on a short time interval? How can we tell when a trajectory continues indefinitely rather than escaping
in finite time, how smoothly does it vary when initial states or parameters are perturbed, and how can we
certify long-time stability of an equilibrium without solving a nonlinear differential equation in closed
form?

#prerequisites[
  - *Formal Part VI Core:* Completeness of $RR^n$, compact sets and Heine--Borel, uniform convergence, and
    completeness of $C(K; RR^n)$ under the supremum norm (#part-ref(<ra-u02-sec-functions>, [Part VI, Chapter 2]));
    multivariable Fr#("\u{00E9}")chet derivatives, chain rule, and the Implicit Function Theorem
    (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3]),
    #part-ref(<ra-u03-def-frechet>, [Fr#("\u{00E9}")chet derivative]),
    #part-ref(<ra-u03-thm-ift>, [Implicit Function Theorem]));
    single-variable integration and the Fundamental Theorem of Calculus
    (#part-ref(<ra-u04-thm-ftc1>, [Part VI, Chapter 4])).
  - *Formal Part IV Core:* Eigenvalues, eigenvectors, and linear operators on $RR^n$ and $CC^n$
    (#part-ref(<co3-sec-eigen>, [Part IV, Chapter 5])).
  - *Informal intuition (for motivation only):* Velocity fields, particle trajectories, and elementary
    separation of variables motivate definitions and examples and are never invoked inside Core proofs.
]

#reading-guide((
  (
    [Local existence, uniqueness, and Peano vs. Picard--Lindel#("\u{00F6}")f],
    [Coddington--Levinson [1, Ch. 1]; Teschl [2, #("\u{00A7}")2.1]],
    [@de-ode-ivp],
  ),
  (
    [Gr#("\u{00F6}")nwall estimate, continuation, smooth dependence, and variational ODEs],
    [Coddington--Levinson [1, Ch. 1]; Teschl [2, #("\u{00A7}")#("\u{00A7}")2.1, 2.4]],
    [@de-ode-dependence],
  ),
  (
    [Linear systems, matrix exponentials, and planar portraits],
    [Coddington--Levinson [1, Ch. 1]; Teschl [2]],
    [@de-ode-linear],
  ),
  (
    [Equilibria, Lyapunov stability, and invariance],
    [Perko [3, Chs. 1--2]; Khalil [4]; Lyapunov [14]],
    [@de-ode-stability],
  ),
))

== What an ODE solution means <de-ode-ivp>

Before proving any existence theorem, we must fix the exact meaning of a solution and what counts as
well-posed behavior. Throughout this chapter, $RR^n$ carries the Euclidean norm $norm(x) = sqrt(sum_(i=1)^n x_i^2)$
and $D subset RR times RR^n$ is an open domain on which the vector field $f : D -> RR^n$ is defined.

#definition("Initial-value problem and classical solution")[
  Let $D subset RR times RR^n$ be open, let $f : D -> RR^n$, and let $(t_0, x_0) in D$. The *initial-value
  problem* (IVP) for a first-order ordinary differential equation (ODE) asks for a function $x : I -> RR^n$
  on a nondegenerate interval $I subset RR$ containing $t_0$ satisfying
  $
    dot(x)(t) = f(t, x(t)), quad x(t_0) = x_0.
  $
  A *classical solution* on $I$ is a continuously differentiable map $x in C^1(I; RR^n)$ whose graph
  ${(t, x(t)) : t in I}$ lies in $D$ and which satisfies both equations everywhere on $I$ (using one-sided
  derivatives at any endpoint of $I$):
  $
    x in C^1(I; RR^n), quad x(t_0) = x_0, \
    forall t in I, quad ((t, x(t)) in D and dot(x)(t) = f(t, x(t))).
  $
] <de-ode-def-classical>

Requiring $C^1$ regularity on $I$ separates classical solutions from weaker notions---such as an absolutely
continuous path satisfying the differential equation only almost everywhere---and ensures that when $f$ is
continuous, differentiation and integration invert each other cleanly at every point. Specifying the
domain $D$ is equally critical: an equation such as $dot(x) = 1 / x$ is smooth on $D = RR times (RR without {0})$
but ceases to make sense if $x(t)$ approaches $0$.

#definition("Local well-posedness")[
  An IVP is *locally well posed* in a specified solution class if, for some compact interval
  $I = [t_0 - h, t_0 + h]$ with $h > 0$, a solution exists on $I$, is unique there, and depends continuously
  in a specified norm on its initial data (and on the vector field when that is part of the data). For
  classical ODE solutions with fixed $f$, the standard norms are $norm(x)_infinity = sup_(t in I) norm(x(t))$
  on $C(I; RR^n)$ and the Euclidean norm on initial states: there exist $h, delta_0 > 0$ such that every
  $y_0$ with $norm(y_0 - x_0) < delta_0$ admits a unique classical solution $x(dot.c; y_0) in C^1(I; RR^n)$
  satisfying $x(t_0; y_0) = y_0$, and
  $
    &forall epsilon > 0, exists delta in (0, delta_0], forall y_0 in RR^n, \
    &quad (norm(y_0 - x_0) < delta ==> norm(x(dot.c; y_0) - x(dot.c; x_0))_infinity < epsilon).
  $
  Local well-posedness holds only on a data-dependent interval around $t_0$ and does not imply global
  existence on all of $RR$: finite-time blow-up or exit from $D$ can prevent continuation.
] <de-ode-wellposed>

The first step toward solving $dot(x) = f(t, x)$ is to trade the derivative for an integral operator so that
approximating a solution no longer requires differentiating approximate curves.

#lemma("Integral equivalence for continuous vector fields")[
  Let $f : D -> RR^n$ be continuous and let $I subset RR$ be an interval containing $t_0$. A function
  $x : I -> RR^n$ with graph in $D$ is a classical solution of the IVP $dot(x) = f(t, x)$, $x(t_0) = x_0$
  if and only if $x$ is continuous on $I$ and satisfies
  $
    x(t) = x_0 + integral_(t_0)^t f(s, x(s)) dif s quad "for all" t in I.
  $
] <de-ode-lem-integral>

#proof[
  If $x in C^1(I; RR^n)$ solves the IVP, then $s |-> f(s, x(s)) = dot(x)(s)$ is continuous on $I$, so
  integrating from $t_0$ to $t$ via the Fundamental Theorem of Calculus (#part-ref(<ra-u04-thm-ftc1>, [Part VI,
  Chapter 4])) yields $x(t) - x(t_0) = integral_(t_0)^t f(s, x(s)) dif s$. Conversely, if $x$ is continuous
  and satisfies the integral equation, then $s |-> f(s, x(s))$ is continuous on $I$ as a composition of
  continuous maps. Applying #part-ref(<ra-u04-thm-ftc1>, [the Fundamental Theorem of Calculus]) componentwise
  shows that the right-hand side is $C^1$ on $I$ with derivative $f(t, x(t))$, and setting $t = t_0$ gives
  $x(t_0) = x_0$.
]

@de-ode-lem-integral turns an ODE into a *fixed-point equation* $x = T x$ on a space of continuous
curves. To solve $x = T x$ by iteration, we need completeness of the path space and a metric contraction
principle.

#recall("Completeness of continuous path spaces")[
  By #part-ref(<ra-u02-sec-functions>, [Part VI, Chapter 2]), for any compact interval $I = [t_0 - h, t_0 + h]$,
  the space $C(I; RR^n)$ equipped with $d_(infinity)(phi, psi) = sup_(t in I) norm(phi(t) - psi(t))$ is a
  complete metric space. Moreover, any closed subset $cal(X) subset C(I; RR^n)$ is complete in the induced
  metric because limits of Cauchy sequences in $cal(X)$ stay in $cal(X)$.
]

The abstract engine driving Picard iteration is the Banach contraction mapping principle, which we prove
directly from completeness.

#lemma("Contraction mapping principle (Banach fixed-point theorem)")[
  Let $(cal(X), d)$ be a nonempty complete metric space and let $T : cal(X) -> cal(X)$ be a contraction:
  $
    exists q in [0, 1), forall u, v in cal(X), quad d(T u, T v) <= q d(u, v).
  $
  Then $T$ has a unique fixed point $u_* in cal(X)$, and for every $u_0 in cal(X)$ the iterates
  $u_(k+1) = T(u_k)$ converge to $u_*$ with the explicit error bound
  $
    d(u_k, u_*) <= frac(q^k, 1 - q) d(u_1, u_0).
  $
] <de-ode-lem-banach>

*Proof strategy.* Repeatedly apply the contraction factor $q < 1$ to show that consecutive step sizes
$d(u_(k+1), u_k)$ shrink geometrically. Summing the geometric tail makes $(u_k)$ Cauchy, completeness gives
a limit $u_*$, and continuity of $T$ passes the limit through $u_(k+1) = T(u_k)$.

#proof[
  Pick any $u_0 in cal(X)$ and set $u_(k+1) = T(u_k)$ for $k >= 0$. Induction gives
  $d(u_(k+1), u_k) <= q^k d(u_1, u_0)$ for every $k >= 0$. For $m > k >= 0$, the triangle inequality yields
  $
    d(u_m, u_k) <= sum_(j=k)^(m-1) d(u_(j+1), u_j) <= d(u_1, u_0) sum_(j=k)^(m-1) q^j <= frac(q^k, 1 - q) d(u_1, u_0).
  $
  Since $q^k -> 0$, the sequence $(u_k)$ is Cauchy in the complete space $(cal(X), d)$ and converges to some
  $u_* in cal(X)$. Because $d(T u_k, T u_*) <= q d(u_k, u_*) -> 0$, passing to the limit in
  $u_(k+1) = T(u_k)$ gives $u_* = T(u_*)$. Letting $m -> infinity$ in the tail bound yields the error
  estimate. Finally, if $v_* = T(v_*)$, then $d(u_*, v_*) = d(T u_*, T v_*) <= q d(u_*, v_*)$; since $q < 1$,
  this forces $d(u_*, v_*) = 0$ and $u_* = v_*$.
]

Continuity of $f$ alone suffices for local existence (by compactness of approximate solutions), yet as
$dot(x) = sqrt(abs(x))$ warns us, continuity cannot ensure uniqueness. What makes the integral operator $T$
a contraction is a local Lipschitz bound in the state variable $x$.

#definition("Locally Lipschitz vector field")[
  Let $D subset RR times RR^n$ be open. A map $f : D -> RR^n$ is *locally Lipschitz in $x$* (uniformly in $t$)
  if every point $(t_0, x_0) in D$ has a compact box neighborhood
  $Q = [t_0 - h_0, t_0 + h_0] times overline(B(x_0, rho)) subset D$ and a uniform constant $L >= 0$ on $Q$:
  $
    &forall (t_0, x_0) in D, exists h_0, rho > 0, exists L >= 0, \
    &quad Q = [t_0 - h_0, t_0 + h_0] times overline(B(x_0, rho)) subset D \
    &quad and (forall (t, x), (t, y) in Q, norm(f(t, x) - f(t, y)) <= L norm(x - y)).
  $
  When $D = RR times RR^n$ and a single constant $L$ works globally, $f$ is *globally Lipschitz* in $x$:
  $
    exists L >= 0, forall t in RR, forall x, y in RR^n, quad norm(f(t, x) - f(t, y)) <= L norm(x - y).
  $
] <de-ode-def-lipschitz>

Unpacking this definition clarifies the hierarchy of regularity hypotheses:
- *Every $C^1$ vector field is locally Lipschitz in $x$:* on a convex compact ball $overline(B(x_0, rho))$,
  the multivariable Mean-Value Estimate (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])) gives
  $norm(f(t, x) - f(t, y)) <= (sup_Q norm(D_x f(t, z))) norm(x - y)$, where $sup_Q norm(D_x f) < infinity$ by
  continuity of $D_x f$ on the compact box $Q$.
- *Differentiability is not required:* $f(x) = abs(x)$ is globally Lipschitz with $L = 1$ even though it is
  not differentiable at $x = 0$.
- *Uniformity on compact boxes is purely local:* $f(x) = x^2$ is smooth and locally Lipschitz on $RR$ (with
  $L = 2 R$ on $[-R, R]$), yet not globally Lipschitz because the slope $2x$ is unbounded.
- *Continuity alone is strictly weaker:* $f(x) = sqrt(abs(x))$ is continuous everywhere, yet its difference
  quotient $|sqrt(h) - 0| / |h - 0| = 1 / sqrt(h)$ blows up as $h arrow.b 0$, so it is not locally
  Lipschitz at $0$.

#theorem("Peano local existence")[
  If $f : D -> RR^n$ is continuous on an open neighborhood of $(t_0, x_0)$, then the IVP
  $dot(x) = f(t, x)$, $x(t_0) = x_0$ has at least one classical solution on some interval
  $[t_0 - h, t_0 + h]$ with $h > 0$. No uniqueness conclusion follows.
] <de-ode-peano>

#reference-note[
  Peano existence (@de-ode-peano) is cited without proof; the standard proof constructs piecewise-linear
  Euler polygonal approximations and extracts a uniformly convergent subsequence via Arzel#("\u{00E0}")--Ascoli
  compactness. See Coddington--Levinson [1, Chapter 1] and Teschl [2, #("\u{00A7}")2.1]; Peano [11] is historical
  provenance.
]

Adding the local state-Lipschitz hypothesis turns Peano existence into a constructive, unique, and
quantitatively stable local solution theorem.

#theorem("Picard\u{2013}Lindel\u{00F6}f (Cauchy\u{2013}Lipschitz)")[
  Suppose $f : D -> RR^n$ is continuous on a closed box
  $
    Q = [t_0 - h_0, t_0 + h_0] times overline(B(x_0, rho)) subset D
  $
  with $h_0, rho > 0$, and satisfies a uniform state-Lipschitz bound $norm(f(t, x) - f(t, y)) <= L norm(x - y)$
  for all $(t, x), (t, y) in Q$. Let $M = sup_Q norm(f) < infinity$ and choose any $h > 0$ satisfying
  $
    h <= h_0, quad h M <= rho, quad "and" quad h L < 1.
  $
  Then the IVP $dot(x) = f(t, x)$, $x(t_0) = x_0$ has a unique classical solution on $I = [t_0 - h, t_0 + h]$,
  given as the uniform limit of the Picard iterates
  $
    x_0(t) = x_0, quad x_(k+1)(t) = x_0 + integral_(t_0)^t f(s, x_(k)(s)) dif s.
  $
] <de-ode-picard-lindelof>

*Proof strategy.* Use @de-ode-lem-integral to trade the ODE for the fixed-point equation $T phi = phi$
on the closed radius-$rho$ ball $cal(X)_h$ around the constant path $x_0$ in $C(I; RR^n)$. The bound
$h M <= rho$ keeps iterates inside the box $Q$, while $h L < 1$ makes $T$ a contraction in the supremum norm
so @de-ode-lem-banach produces a unique fixed point; continuity of any competing classical solution
forces it into $cal(X)_h$ on a short subinterval.

#proof[
  Since $f$ is continuous on the compact box $Q$, $M = sup_Q norm(f)$ is finite (take $M = 0$ if $f eq.triple 0$,
  in which case $h M <= rho$ holds automatically). Let $I = [t_0 - h, t_0 + h]$ and consider the closed ball
  $
    cal(X)_h = {phi in C(I; RR^n) : sup_(t in I) norm(phi(t) - x_0) <= rho}.
  $
  Because $C(I; RR^n)$ is complete in the supremum norm, its closed nonempty subset $cal(X)_h$ is a complete
  metric space. For every $phi in cal(X)_h$ and $s in I$, we have $(s, phi(s)) in Q$, so the Picard operator
  $
    (T phi)(t) = x_0 + integral_(t_0)^t f(s, phi(s)) dif s
  $
  is well defined and continuous on $I$. Moreover, for any $t in I$,
  $
    norm((T phi)(t) - x_0) <= abs(integral_(t_0)^t norm(f(s, phi(s))) dif s) <= M abs(t - t_0) <= h M <= rho,
  $
  so $T$ maps $cal(X)_h$ into itself. Next, for $phi, psi in cal(X)_h$ and $t in I$,
  $
    norm((T phi)(t) - (T psi)(t))
    &<= abs(integral_(t_0)^t norm(f(s, phi(s)) - f(s, psi(s))) dif s) \
    &<= L abs(integral_(t_0)^t norm(phi(s) - psi(s)) dif s) <= h L norm(phi - psi)_infinity.
  $
  Taking the supremum over $t in I$ gives $norm(T phi - T psi)_infinity <= (h L) norm(phi - psi)_infinity$ with
  $q = h L < 1$. By @de-ode-lem-banach, $T$ has a unique fixed point $x_* in cal(X)_h$, and the
  Picard iterates $x_(k+1) = T(x_k)$ converge uniformly on $I$ to $x_*$. By @de-ode-lem-integral,
  $x_*$ is a classical solution on $I$.

  To verify uniqueness among *all* classical solutions on $I$ (even without assuming a priori that a
  competitor stays in $cal(X)_h$), let $y in C^1(I; RR^n)$ be any solution of the IVP on $I$. Suppose
  $y != x_*$ on $[t_0, t_0 + h]$ (the argument on $[t_0 - h, t_0]$ is identical). Set
  $tau = inf {t in [t_0, t_0 + h] : y(t) != x_*(t)}$. By continuity, $y(tau) = x_*(tau)$ and
  $(tau, x_*(tau)) in Q subset D$. Moreover $tau < t_0 + h$ by continuity, and $norm(x_*(tau)-x_0) <= M (tau-t_0) < rho$ (also true if $M=0$). Thus the point lies in the interior of $Q$. Applying local uniqueness there forces $y = x_*$ on $[tau, tau + delta]$ for some $delta > 0$, contradicting the
  definition of $tau$. Hence $y = x_*$ on all of $I$.
]

Notice how the two bounds $h M <= rho$ and $h L < 1$ play distinct roles: $h M <= rho$ prevents iterates
from leaving the domain where $f$ is bounded, while $h L < 1$ contracts the integral operator. Notice also
that Picard [10] is the historical source for successive approximations, while the modern formulation above
follows Coddington--Levinson [1, Chapter 1] and Teschl [2, #("\u{00A7}")2.1].

#example("Picard iteration for an exactly solvable IVP")[
  For $x' = x$, $x(0) = 1$, take $x_0(t) = 1$. Then $x_1(t) = 1 + t$, $x_2(t) = 1 + t + t^2 / 2!$, and by
  induction
  $
    x_(k)(t) = sum_(j=0)^k frac(t^j, j!).
  $
  The uniform limit on every bounded interval is $e^t$, and $(e^t)' = e^t$, $e^0 = 1$. Because $f(t, x) = x$
  is globally Lipschitz in $x$ with constant $L = 1$ (and no state ball $rho$ is needed when working on all
  of $C([-h, h])$), Picard's estimate proves uniform convergence on every interval $[-h, h]$ with $h < 1$
  (here the Taylor series actually converges uniformly on every bounded interval), and uniqueness identifies
  $e^t$ as the unique solution. Repeating steps of fixed width extends this solution to all $t in RR$.
]

The exponential solution of $x' = x$, $x(0) = 1$ is also checked in Lean. The declarations below verify that
$u(t) = e^t$ has derivative $u(t)$ and initial value $1$.

#lean-source("/lean/DifferentialEquations/OrdinaryDifferentialEquations.lean", "de-lean-ode")
#lean-snippet("/lean/DifferentialEquations/OrdinaryDifferentialEquations.lean", "de-lean-ode")

They do *not* encode Picard--Lindel#("\u{00F6}")f: the theorem says that this explicit candidate satisfies the equation,
not that every candidate is unique. Formal verification establishes the encoded statement under its
assumptions; it does not establish that those assumptions match a full differential-equation solution
concept unless that correspondence is modeled and separately justified.

#example("A continuous vector field with nonunique solutions")[
  Consider $x' = sqrt(abs(x))$, $x(0) = 0$, for $t >= 0$. For every waiting time $a >= 0$, the function
  $
    x_(a)(t) = cases(0 & "if" 0 <= t <= a, ((t - a)^2) / 4 & "if" t >= a)
  $
  is continuously differentiable (both one-sided derivatives at $t = a$ equal $0$) and solves the IVP:
  $x'_(a)(t) = (t - a) / 2 = sqrt(x_(a)(t))$ for $t >= a$. The vector field is continuous and locally H#("\u{00F6}")lder
  of exponent $1 / 2$, but not locally Lipschitz at $x = 0$, so Peano existence holds while Picard--Lindel#("\u{00F6}")f
  uniqueness fails completely.
]

== Continuous dependence, Gr#("\u{00F6}")nwall, and continuation <de-ode-dependence>

Picard--Lindel#("\u{00F6}")f guarantees uniqueness for one fixed initial condition, yet physical measurements always
carry small errors. How rapidly can two trajectories starting at nearby states $a$ and $b$ separate? For
solutions $x, y$ of $dot(x) = f(t, x)$ remaining inside a Lipschitz box with constant $L$, subtracting the
integral equations gives
$ norm(x(t) - y(t)) <= norm(a - b) + L abs(integral_(t_0)^t norm(x(s) - y(s)) dif s). $
Gr#("\u{00F6}")nwall's inequality converts this self-referential integral bound into an explicit exponential estimate.

#lemma("Gr\u{00F6}nwall inequality")[
  Let $u : [t_0, t_0 + T] -> [0, infinity)$ be continuous and satisfy
  $
    u(t) <= A + B integral_(t_0)^t u(s) dif s quad "for all" t in [t_0, t_0 + T],
  $
  with constants $A, B >= 0$. Then $u(t) <= A e^(B(t - t_0))$ for all $t in [t_0, t_0 + T]$.
] <de-ode-gronwall>

*Proof strategy.* Turn the integral upper bound $w(t) = A + B integral_(t_0)^t u(s) dif s$ into a linear
differential inequality $w'(t) <= B w(t)$, then multiply by the integrating factor $e^(-B(t - t_0))$ so the
derivative becomes nonpositive.

#proof[
  Set $w(t) = A + B integral_(t_0)^t u(s) dif s$ on $[t_0, t_0 + T]$. Since $u$ is continuous, $w$ is $C^1$
  with $w(t_0) = A$ and $w'(t) = B u(t) <= B w(t)$ (as $B >= 0$ and $u <= w$). Multiplying by $e^(-B(t - t_0))$
  gives
  $
    frac(dif, dif t) (w(t) e^(-B(t - t_0))) = (w'(t) - B w(t)) e^(-B(t - t_0)) <= 0.
  $
  Integrating from $t_0$ to $t$ yields $w(t) e^(-B(t - t_0)) <= w(t_0) = A$, whence
  $u(t) <= w(t) <= A e^(B(t - t_0))$.
]

Reversing time via $s |-> 2 t_0 - s$ yields the symmetric estimate on $[t_0 - T, t_0]$ with $(t - t_0)$
replaced by $abs(t - t_0)$. Applying @de-ode-gronwall directly to $u(t) = norm(x(t) - y(t))$ gives
the quantitative stability clause of local well-posedness.

#corollary("Quantitative continuous dependence on initial data")[
  Let $x, y$ be classical solutions of $dot(x) = f(t, x)$ on $I = [t_0 - T, t_0 + T]$ with
  $x(t_0) = a$ and $y(t_0) = b$. If both graphs lie in a subset where $f$ satisfies the state-Lipschitz
  bound $norm(f(t, u) - f(t, v)) <= L norm(u - v)$, then
  $
    norm(x(t) - y(t)) <= e^(L abs(t - t_0)) norm(a - b) quad "for all" t in I,
  $
  and hence $norm(x - y)_infinity <= e^(L T) norm(a - b)$. In particular, taking $a = b$ gives uniqueness on $I$.
] <de-ode-cor-dependence>

#proof[
  For $t in [t_0, t_0 + T]$, subtracting the integral equations from @de-ode-lem-integral and applying
  the Lipschitz bound gives
  $
    norm(x(t) - y(t)) <= norm(a - b) + L integral_(t_0)^t norm(x(s) - y(s)) dif s.
  $
  @de-ode-gronwall with $A = norm(a - b)$ and $B = L$ gives $norm(x(t) - y(t)) <= e^(L(t - t_0)) norm(a - b)$.
  Applying the same argument to $tilde(x)(tau) = x(2 t_0 - tau)$ and $tilde(y)(tau) = y(2 t_0 - tau)$ for
  $tau in [t_0, t_0 + T]$ gives the backward bound on $[t_0 - T, t_0]$.
]

The factor $e^(L T)$ is sharp in general (for $dot(x) = L x$, deviations truly grow as $e^(L t)$), and it
holds only while both trajectories stay inside the common Lipschitz region. Still, local uniqueness allows
us to glue overlapping local solutions into a unique maximal trajectory.

#definition("Maximal interval of existence")[
  Suppose $f : D -> RR^n$ is continuous and locally Lipschitz in $x$. Let $J_*$ be the union of all open
  intervals $I$ containing $t_0$ on which the IVP $dot(x) = f(t, x)$, $x(t_0) = x_0$ has a classical
  solution:
  $
    J_* = (alpha_-, alpha_+) = union.big cal(I), \
    cal(I) = {I subset RR : t_0 in I "is an open interval supporting a classical solution"}.
  $
  Because any two solutions agree on the intersection of their intervals (by local uniqueness applied at the
  endpoints of their common agreement set), these solutions assemble into a single classical solution on
  $J_* = (alpha_-, alpha_+)$, called the *maximal interval of existence*.
] <de-ode-def-maximal>

How can a maximal interval end at a finite time $alpha_+ < +infinity$? The answer is purely geometric: as
$t -> alpha_+^-$, the graph $(t, x(t))$ cannot stay inside any compact subset of $D$.

#theorem("Continuation and escape from compact sets")[
  Let $D subset RR times RR^n$ be open, let $f : D -> RR^n$ be continuous and locally Lipschitz in $x$,
  and let $x : (alpha_-, alpha_+) -> RR^n$ be the maximal solution of $dot(x) = f(t, x)$,
  $x(t_0) = x_0$. If $alpha_+ < +infinity$, then the trajectory eventually leaves every compact subset
  of $D$:
  $
    alpha_+ < +infinity quad ==> quad &forall K subset D "compact", exists t_K in [t_0, alpha_+), \
    &quad forall t in [t_K, alpha_+), quad (t, x(t)) in.not K.
  $
  Equivalently, as $t -> alpha_+^-$, $(t, x(t))$ has no limit point in $D$: for every $R > 0$ and every
  $epsilon > 0$, $(t, x(t))$ eventually satisfies either $norm(x(t)) > R$ or $op("dist")((t, x(t)), partial D) < epsilon$
  (in particular, when $D = RR times RR^n$, $norm(x(t)) -> infinity$; symmetrically at $alpha_-$).
] <de-ode-thm-continuation>

*Proof strategy.* Assume for contradiction that $(t, x(t))$ returns to a compact set $K subset D$ along a
sequence $t_k arrow.t alpha_+$ (which includes staying inside $K$ on $[t_0, alpha_+)$ as a special case),
and extract a limit point $(alpha_+, x_*) in K$. Enclose $(alpha_+, x_*)$ in a slightly larger compact
cylinder $Q subset D$, on which $norm(f) <= M$. Because boundedness of $f$ on $Q$ forces a positive
minimum time to exit $Q$ from a neighborhood of $x_*$, choosing $t_k$ sufficiently close to $alpha_+$
traps the entire tail $[t_k, alpha_+)$ inside $Q$; hence $norm(x(t) - x(s)) <= M abs(t - s)$ on
$[t_k, alpha_+)$, making $x$ converge as $t -> alpha_+^-$ so Picard--Lindel#("\u{00F6}")f extends $x$ past $alpha_+$.

#proof[
  Suppose $alpha_+ < +infinity$ and assume for contradiction that there exists a compact set $K subset D$
  and a sequence $t_k arrow.t alpha_+$ with $(t_k, x(t_k)) in K$. Pass to a subsequence so that
  $(t_k, x(t_k)) -> (alpha_+, x_*) in K subset D$. Since $D$ is open, choose $h_0, rho > 0$ so that
  $Q = [alpha_+ - h_0, alpha_+ + h_0] times overline(B(x_*, rho)) subset D$, and let $M = sup_Q norm(f)$.
  Choose $delta > 0$ with $delta <= h_0$ and $delta M <= rho / 2$. Pick $k$ large enough that
  $alpha_+ - t_k < delta$ and $norm(x(t_k) - x_*) < rho / 2$. For every $t in [t_k, alpha_+)$, as long as
  $(s, x(s)) in Q$ for $s in [t_k, t]$, we have
  $
    norm(x(t) - x_*) <= norm(x(t) - x(t_k)) + norm(x(t_k) - x_*) <= M (t - t_k) + rho / 2 < delta M + rho / 2 <= rho.
  $
  By continuity, $(t, x(t))$ remains inside $Q$ for all $t in [t_k, alpha_+)$, so
  $norm(dot(x)(t)) = norm(f(t, x(t))) <= M$ there. Hence $norm(x(t) - x(s)) <= M abs(t - s)$ for all
  $t, s in [t_k, alpha_+)$, which implies $x$ is uniformly Cauchy as $t -> alpha_+^-$ and converges to a
  limit $y_* in overline(B(x_*, rho))$ with $(alpha_+, y_*) in Q subset D$.
  Applying @de-ode-picard-lindelof at $(alpha_+, y_*)$ produces a classical solution on
  $[alpha_+, alpha_+ + epsilon]$; since $dot(x)(alpha_+^-) = f(alpha_+, y_*) = dot(x)(alpha_+^+)$, pasting
  extends $x$ as a $C^1$ solution past $alpha_+$, contradicting maximality.
]

#example("Finite-time blow-up versus global linear growth")[
  - *Escape to infinity:* For $dot(x) = x^2$, $x(0) = 1$ on $D = RR times RR$, $f(x) = x^2$ is smooth and
    locally Lipschitz, yet the unique solution $x(t) = 1 / (1 - t)$ blows up as $t -> 1^-$; its maximal
    interval is $(-infinity, 1)$.
  - *Global continuation via a linear bound:* If $f : RR times RR^n -> RR^n$ is continuous, locally
    Lipschitz in $x$, and satisfies $norm(f(t, x)) <= a(t) norm(x) + b(t)$ for continuous nonnegative
    $a, b$, then Gr#("\u{00F6}")nwall's lemma bounds $norm(x(t))$ on every finite interval $[t_0, T]$, forcing
    $J_* = RR$. In particular, every linear system $dot(x) = A(t) x + g(t)$ with continuous $A, g$ has
    global solutions on all of $RR$.
]

Now suppose the vector field $F(t, x, lambda)$ is $C^k$ ($k >= 1$) and depends on an auxiliary parameter
$lambda in Lambda subset RR^m$. How smoothly does the trajectory $x(t; t_0, a, lambda)$ depend on both the
initial state $a$ and the parameter $lambda$?

#recall("Multivariable differentiation and the Implicit Function Theorem")[
  By #part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3]), a map $Phi$ between normed spaces is Fr#("\u{00E9}")chet
  differentiable at $u_0$ if $Phi(u_0 + h) - Phi(u_0) = D Phi(u_0) h + o(norm(h))$ for a bounded linear
  operator $D Phi(u_0)$. By #part-ref(<ra-u03-thm-ift>, [the Implicit Function Theorem]), when a $C^k$ map
  $Psi(p, u) = 0$ has invertible partial derivative $D_u Psi(p_0, u_0)$, the solution $u(p)$ exists locally
  and is $C^k$ in $p$ with $D u = -(D_u Psi)^(-1) D_p Psi$.
]

#theorem("Smooth dependence on initial data and parameters")[
  Let $k >= 1$, let $Lambda subset RR^m$ be open, let $D subset RR times RR^n times Lambda$ be open, and let
  $F : D -> RR^n$ be $C^k$. Assume that $F$ is locally Lipschitz in $x$, uniformly on compact sets of time
  and parameter: whenever $K subset RR times Lambda$ is compact and $B subset RR^n$ is a compact ball with
  $(t, x, lambda) in D$ for every $(t, lambda) in K$ and $x in B$, there is $L_(K, B)$ such that
  $
    norm(F(t, x, lambda) - F(t, y, lambda)) <= L_(K, B) norm(x - y)
  $
  for all $(t, lambda) in K$ and $x, y in B$. (For $C^1$ vector fields this uniform local Lipschitz
  condition follows from boundedness of $D_x F$ on compact cylinders.)

  Fix $(t_0, x_0, lambda_0) in D$ and let $x_*(t) = x(t; t_0, x_0, lambda_0)$ be its solution on its maximal
  interval $J_*$. For every compact interval $I subset J_*$ containing $t_0$, there are an open interval
  $I'$ containing $I$ and neighborhoods $U$ of $x_0$ and $V$ of $lambda_0$ such that all solutions
  $x(t; t_0, a, lambda)$, with $(a, lambda) in U times V$, exist on $I'$, and
  $
    (t, a, lambda) |-> x(t; t_0, a, lambda)
  $
  is $C^k$ on $I' times U times V$. If $F$ is smooth, this solution map is smooth.
] <de-ode-thm-smooth-dependence>

#proof-sketch[
  On a short interval about each point of the reference trajectory, choose a closed ball in the space of
  continuous paths so that the Picard operator
  $
    (T_(b, lambda) phi)(t) = b + integral_tau^t F(s, phi(s), lambda) dif s
  $
  maps the ball into itself and is a contraction with one constant $q < 1$ for all nearby starting values
  $b$ and parameters $lambda$. The map $(b, lambda, phi) |-> T_(b, lambda) phi$ is $C^k$; since the operator
  norm of $D_phi T$ is at most $q$, $I - D_phi T$ is invertible by its Neumann series. The Banach-space
  implicit-function theorem on the path space therefore makes the fixed point $C^k$ in $(b, lambda)$. A
  finite subdivision of the compact time interval and composition of these local solution maps gives the
  stated neighborhoods and $C^k$ dependence on all of $I$. Differentiating the fixed-point integral
  equation once gives the variational equations below; repeated differentiation, or the same
  implicit-function argument, gives the higher derivatives.
]

#reference-note[
  This proof sketch invokes the Banach-space Implicit Function Theorem and Neumann-series invertibility of
  $I - D_phi T$ on $C(I; RR^n)$; for a complete proof of smooth dependence on initial data and parameters,
  see Teschl [2, #("\u{00A7}")2.4]. The hypotheses used here are $F in C^(k)(D)$ on an open domain, state-Lipschitz bounds
  uniform on compact time-parameter cylinders, and a reference solution whose graph over the compact time
  interval lies in $D$. The conclusion is local to that interval and makes no assertion across a finite
  maximal endpoint.
]

Once we know $x(t; t_0, a, lambda)$ is $C^1$ in $(a, lambda)$, we can compute its first-order sensitivities
without knowing $x$ explicitly: differentiating the ODE yields linear differential equations for the
Jacobian matrices $D_a x$ and $D_lambda x$.

#theorem("Variational equations for initial data and parameters")[
  Under the hypotheses of @de-ode-thm-smooth-dependence, fix $(a, lambda)$ in its neighborhoods and write
  $x(t) = x(t; t_0, a, lambda)$. The derivative $J(t) = D_a x(t; t_0, a, lambda)$ and the parameter
  derivative $P(t) = D_lambda x(t; t_0, a, lambda)$ satisfy
  $
    dot(J)(t) = D_x F(t, x(t), lambda) J(t), quad J(t_0) = I_n,
  $
  and
  $
    dot(P)(t) = D_x F(t, x(t), lambda) P(t) + D_lambda F(t, x(t), lambda), quad P(t_0) = 0_(n times m).
  $
  In particular, these are the linearized homogeneous equation and its inhomogeneous parameter-forcing
  equation. If the initial value is itself a differentiable function $a(lambda)$, replace the latter
  initial condition by $P(t_0) = D_lambda a(lambda)$.
] <de-ode-thm-variational-equation>

#proof[
  The smooth-dependence theorem permits differentiation of the integral equation
  $
    x(t; t_0, a, lambda) = a + integral_(t_0)^t F(s, x(s; t_0, a, lambda), lambda) dif s.
  $
  Differentiating under the integral sign with respect to $a$ and with respect to $lambda$ (valid because
  $F$, $D_a x$, and $D_lambda x$ are continuous on compact time intervals) gives, respectively,
  $
    J(t) = I_n + integral_(t_0)^t D_x F(s, x(s), lambda) J(s) dif s
  $
  and
  $
    P(t) = integral_(t_0)^t (D_x F(s, x(s), lambda) P(s) + D_lambda F(s, x(s), lambda)) dif s.
  $
  Applying the Fundamental Theorem of Calculus yields the stated IVPs and their initial conditions. If
  $a = a(lambda)$, differentiating the initial term contributes $D_lambda a(lambda)$ instead of zero.
] <de-ode-proof-variational-equation>

#example("Sensitivity of a logistic-type equation at an equilibrium")[
  Consider $dot(x) = -x + lambda x^2$ with $x(0) = a$. Along the equilibrium reference solution $x_*(t) = 0$
  at $a = 0, lambda = 0$, the partial derivatives are $F_(x)(0, 0) = -1$ and $F_(lambda)(0, 0) = 0$. Thus
  @de-ode-thm-variational-equation gives $dot(J) = -J$, $J(0) = 1$, so $J(t) = e^(-t)$, and
  $dot(P) = -P$, $P(0) = 0$, so $P(t) = 0$: at the zero trajectory, first-order sensitivity to $a$ decays
  exponentially while first-order sensitivity to $lambda$ vanishes identically because $lambda$ multiplies
  $x^2$.
]

#corollary("Smooth local flows")[
  Let $U subset RR^n$ be open and let $F : U -> RR^n$ be $C^k$, with $k >= 1$. For each $x in U$, let
  $I_x$ be the maximal interval containing $0$ on which $dot(x) = F(x)$ with initial value $x$ has a
  solution, and set
  $
    Omega_F = {(t, x) in RR times U : t in I_x}.
  $
  Then $Omega_F$ is open and the local flow map
  $
    Phi : Omega_F -> U, quad Phi(t, x) = Phi_(t)(x)
  $
  is $C^k$. If $F$ is smooth, the local flow is smooth. This conclusion holds only on the open maximal
  domain $Omega_F$; it does not extend the flow past any finite endpoint of a maximal interval.
] <de-ode-cor-smooth-flow>

#proof[
  Fix $(t_1, x_0) in Omega_F$. Then the compact interval $[0, t_1]$ (or $[t_1, 0]$ if $t_1 < 0$) lies inside
  $I_(x_0)$. Applying @de-ode-thm-smooth-dependence with no parameter gives an open interval $I'$ containing
  $[0, t_1]$ and an open neighborhood $V subset U$ of $x_0$ such that every solution starting in $V$ exists
  on $I'$ (hence $I' times V subset Omega_F$) and $(t, x) |-> Phi(t, x)$ is $C^k$ on $I' times V$. Thus
  $Omega_F$ is open and $Phi$ is $C^k$ near every point of $Omega_F$.
]

#remark("Lie-group exponential as an ODE flow")[
  In Part IX, the Lie-group exponential is obtained by solving a left-invariant ODE with the Lie-algebra
  element as a parameter. Its smoothness is therefore an instance of the parameter-dependent result above;
  see #part-ref(<co4-u6-thm-exp-core>, [Part IX's theorem on the Lie-group exponential]). No Lie-group definition
  is used in this chapter.
] <de-ode-rem-lie-exponential>

== Linear systems, matrix exponentials, and phase portraits <de-ode-linear>

Unlike general nonlinear ODEs, constant-coefficient linear systems $dot(x) = A x + g(t)$ can be solved
explicitly wherever the forcing is continuous. The homogeneous phase portrait is governed by the
eigenvalues and Jordan structure of $A$.

#recall("Matrix norms and eigenvalues")[
  Equip $RR^(n times n)$ with the operator norm $norm(A) = sup_(norm(v) <= 1) norm(A v)$, which is
  submultiplicative: $norm(A B) <= norm(A) norm(B)$. From #part-ref(<co3-sec-eigen>, [Part IV, Chapter 5]),
  the eigenvalues of $A$ are the roots of $det(lambda I - A) = 0$ in $CC$, and non-diagonalizable
  matrices admit an upper-triangular (or Jordan) form over $CC$.
]

#definition("Matrix exponential")[
  For $A in RR^(n times n)$ and $t in RR$, the *matrix exponential* is the power series
  $
    e^(t A) = sum_(k=0)^infinity frac(t^k A^k, k!),
  $
  with $A^0 = I_n$. Because $norm(t^k A^k / k!) <= abs(t)^k norm(A)^k / k!$ and $sum_(k=0)^infinity R^k norm(A)^k / k! = e^(R norm(A)) < infinity$,
  the Weierstrass $M$-test guarantees absolute convergence for every $(t, A)$ and uniform convergence on
  every compact time interval $[-R, R]$.
] <de-ode-def-mat-exp>

#proposition("Derivative and semigroup laws for the matrix exponential")[
  For every $A in RR^(n times n)$ and $t, s in RR$:
  + $e^(0 A) = I_n$, and $t |-> e^(t A)$ is $C^infinity$ with $frac(dif, dif t) e^(t A) = A e^(t A) = e^(t A) A$.
  + $e^((t + s) A) = e^(t A) e^(s A)$; in particular, $e^(t A)$ is invertible with $(e^(t A))^(-1) = e^(-t A)$.
] <de-ode-prop-mat-exp>

*Proof strategy.* Differentiate the series term by term on $[-R, R]$ using uniform convergence of the
derivative series, and prove the semigroup identity by differentiating $s |-> e^((t + s) A) e^(-s A)$.

#proof[
  Setting $t = 0$ gives $e^(0 A) = I_n$. Differentiating the $k$th term yields $k t^(k-1) A^k / k! = A (t^(k-1) A^(k-1) / (k - 1)!)$,
  and this termwise-differentiated series $A sum_(j=0)^infinity t^j A^j / j!$ converges uniformly on
  $[-R, R]$ for every $R > 0$. By uniform convergence of derivatives, $t |-> e^(t A)$ is differentiable with
  derivative $A e^(t A)$ (and equal to $e^(t A) A$ since $A$ commutes with every $A^j$). Repeating gives
  $C^infinity$ smoothness.

  For the second claim, fix $t in RR$ and set $M(s) = e^((t + s) A) e^(-s A)$. By the product rule,
  $
    M'(s) = e^((t + s) A) A e^(-s A) + e^((t + s) A) (-A e^(-s A)) = 0.
  $
  Hence $M(s) = M(0) = e^(t A)$ for all $s in RR$. At $t=0$ this gives $e^(s A)e^(-s A)=I_n$;
  similarly $e^(-s A)e^(s A)=I_n$. Multiplying the original identity on the right by $e^(s A)$ gives $e^((t+s) A) = e^(t A)e^(s A)$.
]

#theorem("Variation of constants for linear systems")[
  Let $A in RR^(n times n)$ and let $g : J -> RR^n$ be continuous on an open interval $J$ containing $t_0$.
  For every $x_0 in RR^n$, the linear IVP
  $
    dot(x)(t) = A x(t) + g(t), quad x(t_0) = x_0
  $
  has a unique classical solution on all of $J$, given by
  $
    x(t) = e^((t - t_0) A) x_0 + integral_(t_0)^t e^((t - s) A) g(s) dif s.
  $
] <de-ode-thm-voc>

*Proof strategy.* Factor $e^(t A)$ out of the integral so the Fundamental Theorem of Calculus applies cleanly
to $s |-> e^(-s A) g(s)$, verify the IVP directly, and obtain global uniqueness from the global Lipschitz
constant $L = norm(A)$ via @de-ode-cor-dependence.

#proof[
  Using @de-ode-prop-mat-exp, write $e^((t - s) A) = e^(t A) e^(-s A)$ to rewrite the candidate as
  $
    x(t) = e^(t A) (e^(-t_0 A) x_0 + integral_(t_0)^t e^(-s A) g(s) dif s).
  $
  Since $s |-> e^(-s A) g(s)$ is continuous on $J$, the integral is $C^1$ on $J$. Differentiating by the
  product rule and the Fundamental Theorem of Calculus gives
  $
    dot(x)(t) = A e^(t A) (e^(-t_0 A) x_0 + integral_(t_0)^t e^(-s A) g(s) dif s) + e^(t A) e^(-t A) g(t) = A x(t) + g(t),
  $
  and evaluating at $t = t_0$ gives $x(t_0) = e^(0 A) x_0 = x_0$. Because $f(t, x) = A x + g(t)$ satisfies
  $norm(f(t, x) - f(t, y)) = norm(A(x - y)) <= norm(A) norm(x - y)$ for all $(t, x), (t, y) in J times RR^n$,
  @de-ode-cor-dependence guarantees uniqueness on every compact subinterval of $J$, hence on $J$.
]

To visualize how $t |-> e^(t A) x_0$ behaves geometrically in $RR^n$, we suppress the time parameter and
draw the solution curves directly in state space.

#definition("Orbit and phase portrait")[
  For an autonomous system $dot(x) = F(x)$ with $F : U -> RR^n$ continuous and locally Lipschitz on an
  open set $U subset RR^n$, each initial state $x_0 in U$ has a unique maximal solution
  $x : I_(x_0) -> U$ with $x(0) = x_0$. The *orbit* (or *trajectory*) through $x_0$ is its oriented
  image ${x(t) : t in I_(x_0)} subset U$, directed by increasing $t$. A *phase portrait* is the
  partition of $U$ into its oriented orbits. Because uniqueness and time-translation invariance
  ($t |-> t + tau$) force any two maximal solutions sharing a point to coincide up to a time shift,
  distinct orbits never cross (without uniqueness, as in $dot(x) = sqrt(abs(x))$, solution curves can
  branch and fail to partition $U$).
] <de-ode-def-portrait>

#example("Computing planar matrix exponentials explicitly")[
  Three $2 times 2$ matrices illustrate the basic planar regimes:
  + *Saddle:* For $A = mat(1, 0; 0, -1)$, $A^k$ is diagonal, so $e^(t A) = mat(e^t, 0; 0, e^(-t))$ and
    $(x(t), y(t)) = (e^t x_0, e^(-t) y_0)$. If $x_0 = 0$, the trajectory lies on the $y$-axis (the stable
    eigenspace) and decays to $(0, 0)$ while staying inside every ball containing $(0, y_0)$. If $x_0 != 0$,
    the unstable $x$-coordinate grows exponentially and eventually exits every fixed ball around $(0, 0)$.
    Because such initial states exist arbitrarily close to $(0, 0)$, the origin is unstable without claiming
    that every nearby trajectory leaves.
  + *Stable spiral and damped vs. undamped center:* For $A = mat(-alpha, 1; -1, -alpha)$, writing
    $A = -alpha I + J$ where $J = mat(0, 1; -1, 0)$ commutes with $I$ and satisfies $J^2 = -I$ gives
    $e^(t A) = e^(-alpha t) mat(cos t, sin t; -sin t, cos t)$. When $alpha = 0$ ($dot(x) = y$, $dot(y) = -x$),
    orbits are circles $x^2 + y^2 = c$ (a center). Replacing $dot(y) = -x$ by $dot(y) = -x - 2 gamma y$ with
    $gamma > 0$ shifts the eigenvalues from $plus.minus i$ into the open left half-plane (complex conjugate
    with real part $-gamma$ for $0 < gamma < 1$, and negative real for $gamma >= 1$), turning the center into
    an attracting spiral or node. That sensitivity to arbitrarily small damping is why pure imaginary
    eigenvalues leave nonlinear stability undecided.
  + *Jordan shear (improper node):* For $A = mat(-1, 1; 0, -1) = -I + N$ with $N^2 = 0$, commuting gives
    $e^(t A) = e^(-t) (I + t N) = e^(-t) mat(1, t; 0, 1)$, so $x(t) = e^(-t)(x_0 + t y_0)$ and
    $y(t) = e^(-t) y_0$. Although $t e^(-t)$ grows briefly before $e^(-t)$ dominates, every trajectory still
    converges to $(0, 0)$ as $t -> +infinity$.
]

The eigenvalue table and @de-ode-linear-phase-portraits summarize the planar linear regimes.

#data-table(
  (
    ([$lambda_1 < 0 < lambda_2$ real], [Saddle], [One stable and one unstable eigendirection; the equilibrium is unstable, although states on the stable eigenspace approach it.]),
    ([two real negative eigenvalues], [Sink / node], [Asymptotic decay; a repeated eigenvalue may have a Jordan shear.]),
    ([complex $alpha plus.minus i beta$, $alpha < 0$], [Stable spiral], [Rotation with exponentially shrinking radius.]),
    ([two real positive eigenvalues], [Source / unstable node], [Both eigendirections grow in forward time.]),
    ([complex $alpha plus.minus i beta$, $alpha > 0$], [Unstable focus], [Rotation with exponentially growing radius.]),
    ([pure imaginary pair, or zero real part], [Center or degenerate], [Linear theory alone does not decide nonlinear stability.]),
  ),
  columns: (1.15fr, 1.1fr, 2fr),
  header: ([Eigenvalue pattern], [Generic portrait], [Forward-time behavior]),
)

#figure(
  grid(
    columns: 3,
    gutter: 0.15cm,
    lq.diagram(
      width: 3.8cm,
      height: 3.8cm,
      aspect-ratio: 1,
      title: [Saddle],
      xlim: (-1.7, 1.7),
      ylim: (-1.7, 1.7),
      xscale: "linear",
      yscale: "linear",
      xlabel: [$x$],
      ylabel: [$y$],
      legend: none,
      lq.quiver(
        de-phase-vector-grid,
        de-phase-vector-grid,
        (x, y) => (x, -y),
        color: de-phase-vector-color,
      ),
      ..de-phase-saddle-paths.map(path => lq.plot(
        path.at(0),
        path.at(1),
        mark: none,
        stroke: (paint: de-phase-saddle-color, thickness: 0.9pt),
      )),
      lq.scatter(
        de-phase-saddle-ics.map(ic => ic.at(0)),
        de-phase-saddle-ics.map(ic => ic.at(1)),
        color: de-phase-initial-color,
      ),
    ),
    lq.diagram(
      width: 3.8cm,
      height: 3.8cm,
      aspect-ratio: 1,
      title: [Stable spiral],
      xlim: (-1.7, 1.7),
      ylim: (-1.7, 1.7),
      xscale: "linear",
      yscale: "linear",
      xlabel: [$x$],
      ylabel: [$y$],
      legend: none,
      lq.quiver(
        de-phase-vector-grid,
        de-phase-vector-grid,
        (x, y) => (-0.2 * x + y, -x - 0.2 * y),
        color: de-phase-vector-color,
      ),
      ..de-phase-spiral-paths.map(path => lq.plot(
        path.at(0),
        path.at(1),
        mark: none,
        stroke: (paint: de-phase-spiral-color, thickness: 0.9pt),
      )),
      lq.scatter(
        de-phase-spiral-ics.map(ic => ic.at(0)),
        de-phase-spiral-ics.map(ic => ic.at(1)),
        color: de-phase-initial-color,
      ),
    ),
    lq.diagram(
      width: 3.8cm,
      height: 3.8cm,
      aspect-ratio: 1,
      title: [Center (nonhyperbolic)],
      xlim: (-1.7, 1.7),
      ylim: (-1.7, 1.7),
      xscale: "linear",
      yscale: "linear",
      xlabel: [$x$],
      ylabel: [$y$],
      legend: none,
      lq.quiver(
        de-phase-vector-grid,
        de-phase-vector-grid,
        (x, y) => (y, -x),
        color: de-phase-vector-color,
      ),
      ..de-phase-center-paths.map(path => lq.plot(
        path.at(0),
        path.at(1),
        mark: none,
        stroke: (paint: de-phase-center-color, thickness: 0.9pt),
      )),
      lq.scatter(
        de-phase-center-ics.map(ic => ic.at(0)),
        de-phase-center-ics.map(ic => ic.at(1)),
        color: de-phase-initial-color,
      ),
    ),
  ),
  caption: [Linear phase portraits use the common window $-1.7 <= x,y <= 1.7$. Curves are exact trajectories (not numerical integrations); arrows show the vector field and orange dots mark initial states. For the saddle $A=mat(1,0;0,-1)$, $t_i=-0.8+1.6 i/40$ for $i=0,...,40$ from $(x_0,y_0) in {plus.minus 0.7} times {plus.minus 0.7}$ together with $(plus.minus 0.7,0)$ and $(0,plus.minus 0.7)$. For the stable spiral $A=mat(-0.2,1;-1,-0.2)$, $t_i=12 i/120$ for $i=0,...,120$ from $(1.5,0)$, $(0,1)$, and $(-0.8,-0.8)$. For the center $x'=y$, $y'=-x$, $t_i=2 pi i/80$ for $i=0,...,80$ from $(0.6,0)$, $(0,1.1)$, and $(-1.6,0)$. All three panels have linear axes and the same scale.],
  kind: "plot",
  supplement: [Plot],
  placement: none,
) <de-ode-linear-phase-portraits>

== Equilibria, Lyapunov stability, and invariant sets <de-ode-stability>

For nonlinear autonomous equations $dot(x) = F(x)$, closed-form formulas are rare. Instead, we study constant
solutions (equilibria) and ask whether trajectories starting near an equilibrium stay near it or converge
to it as $t -> +infinity$.

#definition("Equilibria and stability notions")[
  Let $F : U -> RR^n$ be locally Lipschitz on an open set $U subset RR^n$. An *equilibrium* of
  $dot(x) = F(x)$ is a point $x_* in U$ with $F(x_*) = 0$ (so the constant curve $x(t) eq.triple x_*$ is a
  solution). For $x_0 in U$, write $x(dot.c; x_0)$ for the maximal solution with $x(0; x_0) = x_0$ on
  $I_(x_0)$. An equilibrium $x_*$ is:
  + *Lyapunov stable* if every sufficiently small ball around $x_*$ traps nearby forward trajectories for all
    $t >= 0$ (otherwise $x_*$ is *unstable*):
    $
      &forall epsilon > 0 "with" overline(B(x_*, epsilon)) subset U, exists delta > 0, forall x_0 in U, (norm(x_0 - x_*) < delta \
      &quad ==> ([0, infinity) subset I_(x_0) and forall t >= 0, norm(x(t; x_0) - x_*) < epsilon)).
    $
  + *Locally asymptotically stable* if it is Lyapunov stable and attracts all nearby states (and *globally
    asymptotically stable* if $U = RR^n$ and attraction holds for all $x_0 in RR^n$):
    $
      &exists delta_0 > 0, forall x_0 in U, \
      &quad (norm(x_0 - x_*) < delta_0 ==> lim_(t -> +infinity) x(t; x_0) = x_*).
    $
  + *Exponentially stable* if nearby solutions exist for all $t >= 0$ and converge at a uniform exponential
    rate:
    $
      &exists delta_0, C, alpha > 0, forall x_0 in U, (norm(x_0 - x_*) < delta_0 ==> \
      &quad [0, infinity) subset I_(x_0) and forall t >= 0, norm(x(t; x_0) - x_*) <= C e^(-alpha t) norm(x_0 - x_*)).
    $
] <de-ode-def-stability>

Each implication in exponential stability $==>$ asymptotic stability $==>$ Lyapunov stability is strict:
- The undamped center $dot(x) = y$, $dot(y) = -x$ has $x(t)^2 + y(t)^2 = x_0^2 + y_0^2$, so the origin is
  Lyapunov stable (take $delta = epsilon$) without being attractive.
- The scalar equation $dot(x) = -x^3$ has $x(t) = x_0 / sqrt(1 + 2 x_0^2 t)$ for $t >= 0$, which converges
  to $0$ for every $x_0 in RR$ (globally asymptotically stable) yet decays only algebraically as $t^(-1/2)$,
  not exponentially.

To certify global forward existence before proving stability, it is useful to trap trajectories inside a
set they cannot exit.

#definition("Positively invariant set")[
  A subset $S subset U$ is *positively invariant* for $dot(x) = F(x)$ if every solution starting at
  $x_0 in S$ remains in $S$ throughout its maximal forward interval $[0, alpha_+(x_0))$:
  $
    forall x_0 in S, forall t in [0, alpha_+(x_0)), quad x(t; x_0) in S.
  $
] <de-ode-def-pos-inv>

#proposition("Compact positive invariance implies global forward existence")[
  Let $F : U -> RR^n$ be locally Lipschitz and let $K subset U$ be a compact positively invariant set. Then
  every trajectory starting at $x_0 in K$ exists for all $t >= 0$ and stays in $K$.
] <de-ode-prop-pos-inv>

#proof[
  Because $K subset U$ is compact and the trajectory remains in $K$ throughout its maximal forward interval
  $[0, alpha_+)$, @de-ode-thm-continuation rules out $alpha_+ < +infinity$. Hence $alpha_+ = +infinity$.
]

On a region $S$ with a smooth boundary, a sufficient inward-pointing test is that $F$ have nonpositive
outward normal component along $partial S$. Lyapunov's direct method turns that geometric idea into an
energy-like function $V(x)$ whose sublevel sets ${V <= c}$ trap trajectories without solving the ODE.

#theorem("Lyapunov direct method")[
  Let $F : U -> RR^n$ be locally Lipschitz near an equilibrium $x_* in U$, and let $V : U -> RR$ be $C^1$
  near $x_*$ with $V(x_*) = 0$ and $V(x) > 0$ for $x != x_*$ near $x_*$ (*positive definite*). Write
  $
    dot(V)(x) = gradient V(x) dot F(x)
  $
  for the orbital derivative along trajectories, so $frac(dif, dif t) V(x(t)) = dot(V)(x(t))$.
  + If $dot(V)(x) <= 0$ on a neighborhood of $x_*$, then $x_*$ is Lyapunov stable.
  + If $dot(V)(x) < 0$ for all $x != x_*$ on a neighborhood of $x_*$, then $x_*$ is locally asymptotically
    stable.
  + If $dot(V)(x) <= 0$ on a compact positively invariant sublevel set $Omega_c = {x in U : V(x) <= c}$ around
    $x_*$ (with $F$ locally Lipschitz and $V$ of class $C^1$ on a neighborhood of that set), and the largest invariant subset of ${x in Omega_c : dot(V)(x) = 0}$ is ${x_*}$ (*LaSalle invariance
    principle*), then every trajectory starting in $Omega_c$ converges to $x_*$. If $U = RR^n$, $V(x) -> +infinity$
    as $norm(x) -> infinity$ (*radially unbounded*), and the hypotheses hold globally, then $x_*$ is globally
    asymptotically stable.
] <de-ode-lyapunov>

*Proof strategy.* For stability, use the positive minimum $m$ of $V$ on the compact sphere $partial B_(r)(x_*)$
to trap solutions starting in ${V < m} inter B_(r)(x_*)$ inside $B_(r)(x_*)$ for all $t >= 0$. For strict
asymptotic stability, if $V(x(t))$ approached a limit $c > 0$, the trajectory would stay inside a compact
annulus away from $x_*$ where $dot(V) <= -alpha < 0$, forcing $V$ to turn negative.

#proof[
  Choose $r_0 > 0$ so that $overline(B(x_*, r_0)) subset U$ and $V(x) > 0$, $dot(V)(x) <= 0$ hold on
  $overline(B(x_*, r_0)) without {x_*}$.

  *Lyapunov stability.* Given $epsilon in (0, r_0]$, the sphere $S_epsilon = {x : norm(x - x_*) = epsilon}$ is
  compact and avoids $x_*$, so $m = min_(x in S_epsilon) V(x) > 0$ by the extreme-value theorem. By
  continuity and $V(x_*) = 0$, choose $delta in (0, epsilon)$ such that $V(x) < m$ on $B(x_*, delta)$. For any
  solution starting at $x(0) in B(x_*, delta)$, as long as $x(t) in overline(B(x_*, epsilon))$ we have
  $frac(dif, dif t) V(x(t)) = dot(V)(x(t)) <= 0$, so $V(x(t)) <= V(x(0)) < m$. Hence $x(t)$ can never reach
  $S_epsilon$, so $x(t) in B(x_*, epsilon)$ throughout its forward maximal interval. By
  @de-ode-thm-continuation (since $overline(B(x_*, epsilon)) subset U$ is compact), the solution exists for
  all $t >= 0$ and remains in $B(x_*, epsilon)$.

  *Strict asymptotic stability.* Now assume $dot(V)(x) < 0$ on $overline(B(x_*, r_0)) without {x_*}$. Fix
  $epsilon = r_0$ and take $delta_0 = delta$ as above, so every trajectory with $x(0) in B(x_*, delta_0)$ stays
  in $B(x_*, r_0)$ for all $t >= 0$. Because $t |-> V(x(t))$ is nonincreasing and bounded below by $0$, the
  limit $c = lim_(t -> +infinity) V(x(t)) >= 0$ exists. Suppose for contradiction that $c > 0$. Since
  $V(x_*) = 0$ and $V$ is continuous, there exists $eta in (0, r_0)$ such that $V(x) < c$ for all
  $x in B(x_*, eta)$. Because $V(x(t)) >= c$ for all $t >= 0$, the trajectory never enters $B(x_*, eta)$ and
  remains inside the compact annulus $A = {x : eta <= norm(x - x_*) <= r_0}$. On $A$, the continuous function
  $dot(V)$ attains a strictly negative maximum $-alpha < 0$, whence
  $
    V(x(t)) = V(x(0)) + integral_0^t dot(V)(x(s)) dif s <= V(x(0)) - alpha t.
  $
  As $t -> +infinity$ the right-hand side tends to $-infinity$, contradicting $V >= 0$. Thus $c = 0$. If
  $x(t)$ failed to converge to $x_*$, some sequence $t_k -> +infinity$ would satisfy
  $norm(x(t_k) - x_*) >= epsilon_1 > 0$; staying in the compact annulus between $epsilon_1$ and $r_0$ would
  force $V(x(t_k)) >= min_(epsilon_1 <= norm(x - x_*) <= r_0) V(x) > 0$, contradicting $V(x(t_k)) -> 0$.
  Hence $x(t) -> x_*$.

  *LaSalle and global extension.* When $dot(V) <= 0$ is only negative semidefinite, trajectories in a compact
  positively invariant sublevel set $Omega_c$ still accumulate onto an invariant limit set inside
  ${dot(V) = 0}$ (proved in full under the dynamical-systems tools of Perko [3, Chapter 2] and Khalil [4],
  with limit-set invariance derived in Chapter 2); when ${x_*}$ is the only invariant subset there,
  $x(t) -> x_*$. Radial unboundedness ensures that every sublevel set ${V <= c}$ is compact in $RR^n$,
  yielding global forward existence and attraction.
]

#reference-note[
  The direct stability method originates in Lyapunov [14]. The local stability and strict asymptotic
  stability clauses above are proved in full; for the complete LaSalle invariance theorem in general settings
  and converse Lyapunov theorems, see Perko [3, Chapters 1--2] and Khalil [4].
]

#example("Energy and LaSalle for a damped oscillator")[
  Let $dot(x) = y$ and $dot(y) = -x - c y$ with $c > 0$. The mechanical energy $V(x, y) = (x^2 + y^2) / 2$ is
  positive definite and radially unbounded, and
  $
    dot(V)(x, y) = x y + y (-x - c y) = -c y^2 <= 0.
  $
  Strict negativity $dot(V) < 0$ fails along the entire line $y = 0$, so the strict clause of
  @de-ode-lyapunov does not apply directly. Yet the line $y = 0$ contains no complete trajectory except the
  origin: if $y = 0$ and $x != 0$, then $dot(y) = -x != 0$, so any trajectory immediately leaves the $x$-axis.
  Hence the largest invariant subset of ${dot(V) = 0}$ is ${(0, 0)}$, and since every sublevel disk
  ${x^2 + y^2 <= 2 c_0}$ is compact and positively invariant, LaSalle's principle gives global asymptotic
  stability.
]

#remark("Linearization has a boundary of validity")[
  For $dot(x) = F(x)$ with $F$ continuously differentiable and $F(x_*) = 0$, the Jacobian $D F(x_*)$ controls
  local behavior when it is *hyperbolic* (no eigenvalue has real part zero), as developed in Chapter 2.
  If there is an imaginary-axis eigenvalue and no eigenvalue with positive real part, linear analysis can be inconclusive: the scalar equations
  $x' = x^2$ and $x' = -x^3$ share the nonhyperbolic linearization $F'(0) = 0$, yet the first is unstable
  in forward time (every $x_0 > 0$ blows up at $t = 1 / x_0$) and the second is globally asymptotically
  stable. See Perko [3, Chapters 1--2] for the full theorem and its limits.
]

Returning to the questions that opened this chapter, local state-Lipschitz continuity separates well-posed
evolution from nonunique Peano solutions like $dot(x) = sqrt(abs(x))$; continuation from compact sets
explains finite-time blow-up in $dot(x) = x^2$; smooth dependence and the variational equations propagate
sensitivities linearly along trajectories; and Lyapunov functions certify stability geometrically when exact
integration is impossible.

#key-idea[
  Every classical ODE $dot(x) = f(t, x)$ converts into a fixed-point problem on $C(I; RR^n)$. A local
  state-Lipschitz bound makes Picard iteration a contraction and, combined with Gr#("\u{00F6}")nwall's inequality and
  compactness, delivers local well-posedness, continuation up to escape from compact sets, $C^k$ local
  flows, explicit matrix-exponential solutions for linear systems, and energy-based Lyapunov stability.
]

== Exercises <de-ode-exercises>

#exercise("A contraction interval")[
  For $x'=t+x$, $x(0)=0$, write the Picard operator on $C([-h,h])$. Find a
  simple condition on $h$ making it a contraction, and compute the first two
  iterates from $x_0=0$.
] <de-ode-ex1>

#exercise("A delay solution")[
  Verify directly that for every $a>=0$, the piecewise function in the
  nonuniqueness example solves $x'=sqrt(abs(x))$, $x(0)=0$. Identify precisely
  which Picard--Lindel#("\u{00F6}")f hypothesis fails.
] <de-ode-ex2>

#exercise("Linear forced response")[
  Solve $x'= -2x + e^t$, $x(0)=0$ using variation of constants. What are the
  equilibrium and the long-time behavior of the homogeneous equation?
] <de-ode-ex3>

#exercise("An invariant ellipse")[
  For $dot(x)=y$, $dot(y)=-4x$, find a positive definite quadratic first
  integral and describe the phase portrait. Explain why the origin is stable
  but not asymptotically stable.
] <de-ode-ex4>

#exercise("Find a Lyapunov function")[
  For $dot(x)=-x^3$, use $V(x)=x^2/2$ to prove global asymptotic stability.
  Explain why the linearization at zero gives no conclusion.
] <de-ode-ex5>

#reference-note[
  The standard sources for the ODE existence theory are Coddington and Levinson
  [1], and Teschl [2]. Linear systems and stability are also treated in Perko [3]
  and Khalil [4]. Full bibliographic provenance and theorem locations are listed
  in the course references.
]
