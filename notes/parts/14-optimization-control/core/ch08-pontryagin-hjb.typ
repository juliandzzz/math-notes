#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, prerequisites, recall
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table, data-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.25fr, 1.9fr, 1.05fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Pontryagin's Principle and Hamilton--Jacobi--Bellman Equations <oc-unit-pontryagin-hjb>

Dynamic programming in Chapter 7 decomposes decisions across discrete steps $k = 0, dots, N$. When a system
instead evolves continuously according to an ordinary differential equation $dot(x)(t) = f(t, x(t), u(t))$ with
control bounds such as $u(t) in [-1, 1]$, finite-dimensional gradient tests fail in two places: the decision
$u(dot)$ lives in an infinite-dimensional function space, and optimal controls frequently saturate on the boundary
of $[-1, 1]$ where $nabla_u H = 0$ fails.

Two classical continuous-time frameworks solve this problem from opposite directions. Pontryagin's minimum
principle introduces a backward costate multiplier $lambda(t)$ along a single candidate trajectory to give a
local necessary condition, whereas the Hamilton--Jacobi--Bellman (HJB) partial differential equation tracks the
global value function $V(t, x)$ across all states and times---providing a global sufficient verification test that
extends naturally to Brownian diffusion models.

#prerequisites[
  - *Part XIV Chs. 2, 3, 7:* Normal-cone optimality (@oc-u2-thm-normal-cone), Lagrangian duality
    (@oc-u3-def-dual), and finite-horizon Bellman recursion (@oc-u7-thm-bellman).
  - *Multivariable calculus (Part VI):* Chain rule and Fr#("\u{00E9}")chet derivatives (#part-ref(<ra-u03-sec-multivariable>,
    [Part VI, Chapter 3])).
  - *Differential equations (Part VIII):* Picard--Lindel#("\u{00F6}")f well-posedness (#part-ref(<de-ode-picard-lindelof>,
    [Part VIII, Chapter 1])), linear ODE systems (#part-ref(<de-ode-linear>, [Part VIII, Chapter 1])), and the
    general Pontryagin maximum principle (#part-ref(<de-var-pmp>, [Part VIII, Chapter 3])).
  - *Stochastic processes (Part XI):* Filtered spaces, Brownian motion, and It#("\u{00F4}")'s formula
    (#part-ref(<ps-u2-def-filtered-space>, [Part XI, Chapter 2 filtered spaces]), #part-ref(<ps-u2-def-brownian>, [Brownian
    motion]), and #part-ref(<ps-u2-thm-ito>, [It#("\u{00F4}")'s formula])).
  - *Informal intuition (for motivation only):* Steering a vehicle with bounded thrust or choosing feedback rules
    across a state grid motivates costates and value surfaces; formal proofs use adjoint ODEs, the chain rule,
    and It#("\u{00F4}")'s formula.
]

#reading-guide((
  ([Continuous-time control and Hamiltonian], [Liberzon #link(<oc-ref-8>)[[8, Ch. 4]]; MIT 16.323 #link(<oc-ref-7>)[[7, L5--L6]]], [@oc-u8-def-hamiltonian]),
  ([Pontryagin minimum principle and bang-bang], [Liberzon #link(<oc-ref-8>)[[8, Ch. 4]]; MIT 16.323 #link(<oc-ref-7>)[[7, L9]]], [@oc-u8-thm-pmp]),
  ([Deterministic HJB and verification], [Liberzon #link(<oc-ref-8>)[[8, #("\u{00A7}")5.1]]; MIT 16.323 #link(<oc-ref-7>)[[7, L4]]], [@oc-u8-thm-hjb-verification]),
  ([Stochastic diffusion HJB verification and LQ control], [Karatzas--Shreve #link(<oc-ref-11>)[[11, Thm. 3.3.6]]; MIT 16.323 #link(<oc-ref-7>)[[7, L12]] (LQ)], [@oc-u8-thm-stochastic-hjb-verification]),
))

== Continuous-Time Model and Admissibility <oc-u8-sec-model>

We start by specifying the deterministic continuous-time problem and the regularity assumptions under which
trajectories and first-order variations are well-defined.

#recall("ODE existence and uniqueness")[
  By #part-ref(<de-ode-picard-lindelof>, [Part VIII, Chapter 1's Picard--Lindel#("\u{00F6}")f theorem]), an initial-value
  problem $dot(x)(t) = g(t, x(t))$, $x(0) = x_0$ with continuous time dependence and locally Lipschitz state
  dependence admits a unique local trajectory; linear systems (#part-ref(<de-ode-linear>, [Part VIII,
  Chapter 1])) extend uniquely across any finite interval $[0, T]$.
]

#definition("Fixed-horizon continuous-time optimal control problem")[
  Fix a horizon $[0, T]$, initial state $x_0 in RR^n$, and nonempty compact control set $U subset.eq RR^m$. An
  _admissible control_ is a Lebesgue-measurable function $u : [0, T] -> U$ producing a unique absolutely
  continuous state trajectory solving
  $
    dot(x)(t) = f(t, x(t), u(t)) quad "a.e. on" [0, T], quad x(0) = x_0.
  $
  The objective is to minimize
  $
    J(u) = phi(x(T)) + integral_0^T L(t, x(t), u(t)) dif t
  $
  with finite integral, where $f : [0, T] times RR^n times RR^m -> RR^n$, $L : [0, T] times RR^n times RR^m -> RR$,
  and $phi : RR^n -> RR$ are continuously differentiable in $(x, u)$ and continuous in $t$.
] <oc-u8-def-control>

Notice what @oc-u8-def-control assumes and omits: admissibility is defined for open-loop controls $u : [0, T] -> U$
producing a unique absolutely continuous trajectory, it excludes state-path constraints $g(x(t)) <= 0$ (which
introduce boundary measures), and it does not assert that an optimal control exists---existence requires separate
coercivity and convexity hypotheses on the velocity set. Likewise, plugging a possibly discontinuous feedback map
$u^*(t, x)$ into $dot(x) = f(t, x, u^*(t, x))$ does not automatically guarantee existence of an absolutely
continuous closed-loop solution; closed-loop admissibility must be assumed or verified separately.

== Pontryagin's Minimum Principle <oc-u8-sec-pmp>

In finite dimensions, Chapter 3 introduced one Lagrange multiplier per equality constraint. In continuous time,
the ODE constraint $dot(x)(t) - f(t, x(t), u(t)) = 0$ holds at every instant $t in [0, T]$, so its multiplier is a
time-varying _costate trajectory_ $lambda(t) in RR^n$ packaged inside the Hamiltonian.

#definition("Hamiltonian")[
  For a minimization problem with running cost $L$ and dynamics $f$, define the _Hamiltonian_
  $
    H(t, x, u, lambda) = L(t, x, u) + lambda^T f(t, x, u).
  $
  The vector $lambda(t) in RR^n$ is the _costate_ (or _adjoint_) multiplier associated with the state equation.
] <oc-u8-def-hamiltonian>

#theorem("Pontryagin minimum principle: normal-case specialization")[
  This is the normal-case specialization of the general theorem
  #part-ref(<de-var-pmp>, [in Part VIII, Chapter 3 (Variational Calculus and Optimal Control)]).
  Under the regularity assumptions of @oc-u8-def-control, suppose $(x^*, u^*)$ is an optimal process admitting a
  normal extremal ($lambda_0 = 1$). Then there exists an absolutely continuous costate $lambda : [0, T] -> RR^n$
  such that, for almost every $t in [0, T]$,
  $
    dot(x)^*(t) &= nabla_lambda H(t, x^*(t), u^*(t), lambda(t)), \
    dot(lambda)(t) &= -nabla_x H(t, x^*(t), u^*(t), lambda(t)),
  $
  and the control minimizes the Hamiltonian pointwise:
  $
    u^*(t) in arg min_(u in U) H(t, x^*(t), u, lambda(t)), \
    "i.e.," quad forall u in U, quad H(t, x^*(t), u^*(t), lambda(t)) <= H(t, x^*(t), u, lambda(t)).
  $
  If the terminal state $x(T)$ is free and $phi$ is differentiable, then the _transversality condition_ holds:
  $
    lambda(T) = nabla phi(x^*(T)).
  $
  The statement is a necessary condition for normal extremals, not a sufficient condition for global optimality.
] <oc-u8-thm-pmp>

*Proof strategy.* When $u^*(t)$ lies in the interior of $U$, take smooth control perturbations $u^* + epsilon v$
and track the resulting linearized state perturbation $delta x(t)$. Defining $lambda(t)$ by the backward linear
adjoint ODE with terminal value $nabla phi(x^*(T))$ and integrating $(d / (d t))(lambda^T delta x)$ by parts cancels all
$delta x$ terms, forcing $nabla_u H = 0$. Extending pointwise minimization to non-interior compact control sets
$U$ and allowing abnormal multipliers $lambda_0 = 0$ uses needle (spike) variations.

#proof-sketch[
  First suppose $u^*$ is continuous and takes values in $op("int") U$. For any continuous variation $v$ and small
  $epsilon$, $u^epsilon = u^* + epsilon v$ stays in $U$, producing trajectories $x^(epsilon)(t) = x^*(t) +
  epsilon delta x(t) + o(epsilon)$ where $delta dot(x) = f_x delta x + f_u v$ and $delta x(0) = 0$ (evaluated along
  $(t, x^*(t), u^*(t))$). Let $lambda(t)$ solve the backward linear ODE
  $dot(lambda) = -nabla_x H = -L_x - f_x^T lambda$ with $lambda(T) = nabla phi(x^*(T))$
  (#part-ref(<de-ode-linear>, [Part VIII, Chapter 1])). Integrating
  $(d / (d t))(lambda^T delta x) = dot(lambda)^T delta x + lambda^T (f_x delta x + f_u v) = -L_x^T delta x +
  lambda^T f_u v$ from $0$ to $T$ gives
  $
    nabla phi(x^*(T))^T delta x(T) = integral_0^T (-L_x^T delta x + lambda^T f_u v) dif t.
  $
  Substituting into the first-order optimality condition
  $
    0 &= (d / (d epsilon))|_(epsilon=0) J(u^epsilon) \
      &= nabla phi(x^*(T))^T delta x(T) + integral_0^T (L_x^T delta x + L_u^T v) dif t
  $
  cancels the $delta x$ integral and yields
  $
    integral_0^T (L_u + f_u^T lambda)^T v dif t = integral_0^T nabla_u H^T v dif t = 0
  $
  for all $v$,
  hence $nabla_u H = 0$ on $[0, T]$.

  *Omitted step for general compact $U$ and abnormal extremals:* Establishing pointwise minimization
$u^*(t) in arg min_(u in U) H$ at boundary controls (and handling $lambda_0 = 0$) requires replacing smooth
perturbations with localized needle variations $u(t) = tilde(u)$ on $[tau - epsilon, tau]$ and applying convex
cone separation to the reachable terminal perturbation set; see Liberzon #link(<oc-ref-8>)[[8, Ch. 4]].
]

Notice the crucial warning against misusing $nabla_u H = 0$: differentiation with respect to $u$ is justified
only when $u^*(t)$ lies in the interior of $U$. On a bounded interval such as $U = [-1, 1]$, minimization over
$U$ either clips quadratic controls ($u^* = max(-1, min(-lambda, 1))$ for $H = u^2/2 + lambda u$) or switches
between endpoints for linear-in-$u$ Hamiltonians.

#example("A finite-horizon linear-quadratic control")[
  Let $dot(x) = u$, $x(0) = x_0$, with unconstrained control $u(t) in RR$ (satisfying standard unbounded-control
  regularity), and minimize
  $
    J(u) = (1 / 2) integral_0^T u(t)^2 dif t + (1 / 2)(x(T) - r)^2.
  $
  The Hamiltonian is $H = u^2 / 2 + lambda u$. PMP gives $dot(lambda) = -partial_x H = 0$ (so $lambda$ is
  constant), pointwise minimizer $u^* = -lambda$, and terminal condition $lambda(T) = x^*(T) - r$. Integrating
  $dot(x)^* = -lambda$ yields $x^*(T) = x_0 - T lambda$, so $lambda = x_0 - T lambda - r$, giving
  $
    lambda = (x_0 - r) / (1 + T), quad u^*(t) = (r - x_0) / (1 + T), quad x^*(t) = x_0 + t (r - x_0) / (1 + T).
  $
  Although PMP alone is only necessary, $u |-> x(T)$ is affine and $J(u)$ is strictly convex in $u$, so this
  stationary trajectory is in fact the unique global minimizer.
] <oc-u8-ex-lq>

#example("Bang-bang control and a non-optimal normal extremal")[
  - *Bang-bang switching:* Let $dot(x) = u$ with $x(0) = -1$, $T = 2$, $u(t) in U = [-1, 1]$, and minimize
    $J(u) = integral_0^2 x(t) dif t + (1/2) x(2)^2$. Here $H(x, u, lambda) = x + lambda u$ is linear in $u$,
    so $dot(lambda) = -1$ and $lambda(2) = x^*(2)$, giving $lambda(t) = x^*(2) + 2 - t$. Because
    $dot(lambda) = -1 < 0$ everywhere, $lambda$ is strictly decreasing and vanishes at most once, so pointwise
    minimization of $lambda(t) u$ over $[-1, 1]$ forces $u^*$ to take values in ${-1, +1}$ a.e. with at most one
    switch from $-1$ to $+1$. Constant $u eq.triple +1$ gives $x(2) = 1$ and $lambda(t) = 3 - t > 0$ (contradicting
    $u = +1$), while constant $u eq.triple -1$ gives $x(2) = -3$ and $lambda(t) = -1 - t < 0$ (contradicting
    $u = -1$). Hence an interior switch occurs at some $t_s in (0, 2)$ with $u^* = -1$ on $[0, t_s)$ and $u^* = +1$
    on $(t_s, 2]$. Integrating $dot(x)^* = u^*$ gives $x^*(2) = -1 - t_s + (2 - t_s) = 1 - 2 t_s$, and setting the
    switching condition $lambda(t_s) = 0$ yields
    $
      lambda(t_s) = x^*(2) + 2 - t_s = 3 - 3 t_s = 0 quad ==> quad t_s = 1.
    $
    Then $x^*(1) = -2$, $x^*(2) = -1$, and
    $lambda(t) = 1 - t$, which indeed satisfies $lambda(t) > 0$ on $[0, 1)$ and $lambda(t) < 0$ on $(1, 2]$.
    Because $u |-> x$ is affine and $J$ is convex in $x$, this bang-bang extremal is globally optimal---a final
    convexity check whose necessity the next example underscores.
  - *Necessity without sufficiency:* Let $dot(x) = u$, $x(0) = 0$, $T = 1$, $u(t) in [-1, 1]$, and minimize
    $J(u) = integral_0^1 (-10 x(t)^2 + u(t)^2) dif t$. The candidate $u^* eq.triple 0$, $x^* eq.triple 0$,
    $lambda eq.triple 0$ satisfies every normal PMP condition ($H = -10 x^2 + u^2 + lambda u$, $dot(lambda) = 20 x = 0$,
    $lambda(1) = 0$, and $u = 0$ minimizes $u^2$). Yet taking $u(t) eq.triple 1$ gives $x(t) = t$ and
    $
      J(1) = integral_0^1 (-10 t^2 + 1) dif t = -7/3 < 0 = J(0),
    $
    because $-10 x^2$ makes the cost nonconvex.
] <oc-u8-ex-bangbang-nonconvex>

== Hamilton--Jacobi--Bellman Equation <oc-u8-sec-hjb>

Whereas PMP tracks a single trajectory from $x_0$, dynamic programming embeds $(0, x_0)$ inside the family of
optimal remaining costs $V(t, x)$ starting from *any* $(t, x) in [0, T] times RR^n$. Applying Chapter 7's
principle of optimality over an infinitesimal step $[t, t + delta]$ turns Bellman's recursion into a PDE.

If $V$ is continuously differentiable on $[0, T] times RR^n$, expanding $V(t + delta, x(t + delta))$ to first
order along $x(t + delta) = x + delta f(t, x, u) + o(delta)$ inside
$
  V(t, x) = inf_u { integral_t^(t+delta) L(s, x(s), u(s)) dif s + V(t + delta, x(t + delta)) },
$
subtracting $V(t, x)$,
dividing by $delta > 0$, and letting $delta arrow.b 0$ formally yields the HJB PDE.

#definition("Hamilton\u{2013}Jacobi\u{2013}Bellman (HJB) PDE")[
  For the control problem of @oc-u8-def-control, the _Hamilton--Jacobi--Bellman (HJB) terminal-value problem_ for
  the value function $V : [0, T] times RR^n -> RR$ is
  $
    forall (t, x) in [0, T] times RR^n, \
    -V_(t)(t, x) = inf_(u in U) { L(t, x, u) + nabla_x V(t, x)^T f(t, x, u) }, \
    forall x in RR^n, quad V(T, x) = phi(x).
  $
] <oc-u8-def-hjb>

Because the heuristic $delta arrow.b 0$ derivation assumed $V$ was smooth and that the infimum and limit
commuted, we justify the HJB equation in the *reverse* logical direction: if a smooth solution $V$ exists, a
one-page chain-rule integration proves $V$ equals the true value function and certifies global optimality of the
minimizing feedback control.

#theorem("HJB verification principle")[
  Suppose a classical $C^(1, 2)$ (or $C^1$) solution $V : [0, T] times RR^n -> RR$ of the HJB terminal-value
  problem (@oc-u8-def-hjb, with $inf$ attained at $min$) exists, and a feedback map $u^* : [0, T] times RR^n -> U$
  attains the pointwise minimum everywhere:
  $
    forall (t, x) in [0, T] times RR^n, \
    quad u^*(t, x) in arg min_(u in U) { L(t, x, u) + nabla_x V(t, x)^T f(t, x, u) }.
  $
  If, in addition, for each initial pair $(t, x)$ the closed-loop ODE $dot(x)^* = f(s, x^*, u^*(s, x^*))$
  ($x^*(t) = x$) admits a solution on $[t, T]$ whose induced control $s |-> u^*(s, x^*(s))$ is admissible and
  has finite verification integral, then $V(t, x)$ equals the optimal remaining cost $inf_u J_(t)(u)$, where
  $
    J_(t)(u) = phi(x(T)) + integral_t^T L(s, x(s), u(s)) dif s,
  $
  and the closed-loop control $u^*(s, x^*(s))$ attains this global minimum:
  $
    forall (t, x) in [0, T] times RR^n, quad V(t, x) = inf_u J_(t)(u) = J_(t)(u^*).
  $
] <oc-u8-thm-hjb-verification>

*Proof strategy.* Along any admissible trajectory $x(s)$ on $[t, T]$, the HJB inequality guarantees that
$(d / (d s)) V(s, x(s)) + L(s, x(s), u(s)) >= 0$ almost everywhere. Integrating from $t$ to $T$ bounds every
admissible cost below by $V(t, x)$, while the attaining feedback turns the inequality into equality.

#proof[
  Fix $(t, x) in [0, T] times RR^n$ and let $u$ be any admissible control on $[t, T]$ with trajectory $x(s)$
  starting at $x(t) = x$. By @oc-u8-def-hjb, for every $s in [t, T]$ and $u(s) in U$,
  $
    V_(t)(s, x(s)) + L(s, x(s), u(s)) + nabla_x V(s, x(s))^T f(s, x(s), u(s)) >= 0.
  $
  Because $V$ is $C^1$ and $x(dot)$ is absolutely continuous with $dot(x)(s) = f(s, x(s), u(s))$ a.e., the chain
  rule gives $(d / (d s)) V(s, x(s)) = V_(t)(s, x(s)) + nabla_x V(s, x(s))^T f(s, x(s), u(s))$ a.e., so
  $(d / (d s)) V(s, x(s)) + L(s, x(s), u(s)) >= 0$ a.e. Integrating over $s in [t, T]$ and substituting
  $V(T, x(T)) = phi(x(T))$ gives
  $
    V(t, x) <= phi(x(T)) + integral_t^T L(s, x(s), u(s)) dif s = J_(t)(u).
  $
  Applying the same integration along the closed-loop trajectory $x^*$ generated by $u^*(s, x^*(s))$ turns the
  pointwise inequality into equality everywhere, yielding $V(t, x) = J_(t)(u^*)$. Thus $u^*$ is globally optimal
  and $V(t, x) = inf_u J_(t)(u)$.
]

#example("Explicit HJB solution and costate match for the scalar LQR")[
  Return to @oc-u8-ex-lq: $dot(x) = u$ ($u in RR$), $L = u^2 / 2$, $phi(x) = (x - r)^2 / 2$. Minimizing
$u^2 / 2 + V_x u$ over $u in RR$ gives feedback $u^*(t, x) = -V_(x)(t, x)$ and HJB PDE
  $-V_t = -V_x^2 / 2$, $V(T, x) = (x - r)^2 / 2$. Trying the quadratic ansatz $V(t, x) = p(t)(x - r)^2 / 2$ yields
  $-p'(t) = -p(t)^2$ with $p(T) = 1$, solved by $p(t) = 1 / (1 + T - t)$. Thus
  $
    V(t, x) = (x - r)^2 / (2(1 + T - t)), quad u^*(t, x) = (r - x) / (1 + T - t).
  $
  Along the optimal trajectory $x^*(t) = x_0 + t(r - x_0)/(1 + T)$ of @oc-u8-ex-lq, we have
  $V_(x)(t, x^*(t)) = (x^*(t) - r) / (1 + T - t) = (x_0 - r) / (1 + T) = lambda(t)$: the spatial gradient of the
  HJB value function matches the PMP costate identically.
] <oc-u8-ex-hjb-lq>

Verification is a *sufficiency* theorem given a classical solution, not an existence theorem: even with smooth
dynamics and costs, value functions commonly develop kinks where optimal trajectories split, requiring weak
viscosity solutions rather than classical $C^1$ derivatives.

== Stochastic Control <oc-u8-sec-stochastic>

When random disturbances driven by Brownian motion perturb the state trajectory, control policies become
adapted feedback rules and It#("\u{00F4}")'s second-order correction adds a diffusion Laplacian term to the HJB PDE.

#recall("Brownian motion and It\u{00F4}'s formula")[
  By #part-ref(<ps-u2-def-brownian>, [Part XI, Chapter 2's Brownian motion]) and #part-ref(<ps-u2-thm-ito>, [It#("\u{00F4}")'s
  formula]), for a scalar It#("\u{00F4}") diffusion $dif X_t = b_t dif t + sigma_t dif W_t$ and $V in C^(1, 2)$,
  $dif V(t, X_t) = (V_t + b_t V_x + (1/2) sigma_t^2 V_(x x)) dif t + V_x sigma_t dif W_t$ (and in $RR^n$, the
  second-order term generalizes to $(1/2) op("tr")(sigma sigma^T nabla_x^2 V)$).
]

#definition("Controlled diffusion and stochastic HJB equation")[
  On a filtered probability space satisfying the usual conditions (#part-ref(<ps-u2-def-filtered-space>, [Part XI,
  Chapter 2])), consider the controlled stochastic differential equation
  $
    dif X_s = b(s, X_s, u_s) dif s + sigma(s, X_s, u_s) dif W_s, quad X_t = x,
  $
  where $W_s$ is Brownian motion and $b, sigma$ are continuous, Lipschitz in $x$, and of linear growth so a unique
  strong solution exists (#part-ref(<ps-u2-thm-sde-existence>, [Part XI, Chapter 2])). Call a progressively
  measurable $U$-valued process $u_s$ _admissible_ on $[t, T]$ if the SDE starting from $X_t = x$ admits a strong
  solution $X_s$ with finite expected cost $E[abs(phi(X_T)) + integral_t^T abs(L(s, X_s, u_s)) dif s] < infinity$.
  We minimize $E[phi(X_T) + integral_t^T L(s, X_s, u_s) dif s]$ over admissible controls. The _stochastic HJB equation_ is
  $
    forall (t, x) in [0, T] times RR^n, \
    -V_t = min_(u in U) { L + b^T nabla_x V + (1 / 2) op("tr")(sigma sigma^T nabla_x^2 V) }, \
    forall x in RR^n, quad V(T, x) = phi(x).
  $
] <oc-u8-def-stochastic-hjb>

#theorem("Stochastic HJB verification principle")[
  Suppose a classical $C^(1, 2)$ function $V : [0, T] times RR^n -> RR$ solves the stochastic HJB equation
  (@oc-u8-def-stochastic-hjb) with terminal value $V(T, x) = phi(x)$. Assume that for every $(t, x) in
  [0, T] times RR^n$ and every admissible control $u$ starting from $X_t = x$, the stochastic integral
  $integral_t^(dot) nabla_x V(s, X_s)^T sigma(s, X_s, u_s) dif W_s$ is a true martingale on $[t, T]$. Then
  $
    V(t, x) <= E[phi(X_T) + integral_t^T L(s, X_s, u_s) dif s]
  $
  for every admissible control $u$. If, in addition, $u^* : [0, T] times RR^n -> U$ is a measurable feedback map
  attaining the pointwise minimum in @oc-u8-def-stochastic-hjb everywhere, and for each $(t, x)$ the closed-loop
  SDE $dif X_s^* = b(s, X_s^*, u^*(s, X_s^*)) dif s + sigma(s, X_s^*, u^*(s, X_s^*)) dif W_s$ ($X_t^* = x$) admits a
  solution whose induced control $u_s^* = u^*(s, X_s^*)$ is admissible and satisfies the same true-martingale
  integrability condition, then equality holds under $u_s^*$, so $V$ is the value function and $u^*$ is optimal.
] <oc-u8-thm-stochastic-hjb-verification>

#proof-sketch[
  For a $C^(1, 2)$ function $V : [0, T] times RR^n -> RR$ and an $n$-dimensional It#("\u{00F4}") diffusion
  $dif X_s = b(s, X_s, u_s) dif s + sigma(s, X_s, u_s) dif W_s$, the multidimensional It#("\u{00F4}") formula
  (extending #part-ref(<ps-u2-thm-ito>, [Part XI, Chapter 2])\; see Karatzas--Shreve #link(<oc-ref-11>)[[11, Theorem 3.3.6]]) states
  $
    dif V(s, X_s) #pdf-math-align = V_t (s, X_s) dif s + sum_(i=1)^n (partial V)/(partial x_i)(s, X_s) dif X_s^i #pdf-math-break
    #pdf-math-align + (1/2) sum_(i, j = 1)^n (partial^2 V)/(partial x_i partial x_j)(s, X_s) (sigma sigma^T)_(i j)(s, X_s, u_s) dif s.
  $
  Substituting $dif X_s^i$ and adding $L(s, X_s, u_s) dif s$ yields
  $
    dif V(s, X_s) + L(s, X_s, u_s) dif s
    &= (V_t + L + b^T nabla_x V + (1 / 2) op("tr")(sigma sigma^T nabla_x^2 V)) dif s \
    &+ nabla_x V^T sigma dif W_s.
  $
  By the stochastic HJB equation, the drift coefficient is nonnegative for every admissible control $u_s$.
  Integrating from $t$ to $T$, taking expectations, and using both the zero-mean true-martingale property of the
  stochastic integral and $V(T, X_T) = phi(X_T)$ yields
  $
    V(t, x) <= E[phi(X_T) + integral_t^T L dif s].
  $
  Under the closed-loop existence and integrability hypotheses for $u^*$, the drift vanishes identically along
  $(X_s^*, u_s^*)$, turning the inequality into equality. The omitted step is proving the multidimensional
  extension of Part XI's one-dimensional It#("\u{00F4}") formula; see Karatzas--Shreve #link(<oc-ref-11>)[[11, Theorem 3.3.6]].
]

#remark("Closed-loop existence is an independent hypothesis")[
  Pointwise measurable selection of a minimizing feedback $u^*$ does *not* imply existence of a closed-loop
  solution, even when the diffusion vanishes ($sigma eq.triple 0$). Take $dot(x) = u$ on $[0, T]$ with
  $U = {0, 1}$, $L eq.triple 0$, $phi eq.triple 0$, and $x(0) = 0$. Then $V eq.triple 0$ solves the HJB equation
  and $u^*(x) = 1_({0}) (x)$ (equal to $1$ at $0$ and $0$ elsewhere) minimizes $0 + V_x u = 0$ everywhere;
  yet $dot(x) = 1_({0}) (x)$ starting at $x(0) = 0$ has no absolutely continuous solution (leaving $0$ forces
  $dot(x) = 0$ a.e. so $x$ stays constant, while $x eq.triple 0$ forces $dot(x) = 0 != 1$).
] <oc-u8-rem-closed-loop>

#example("Certainty equivalence in linear-quadratic diffusion control")[
  Consider $dif X_s = u_s dif s + sigma_0 dif W_s$ on $RR$ with constant $sigma_0 > 0$, running cost $u^2 / 2$,
  and terminal cost $(X_T - r)^2 / 2$. Here Part XI's scalar It#("\u{00F4}") formula applies directly, and the stochastic HJB
  PDE is
  $
    -V_t = min_u {u^2 / 2 + V_x u} + (sigma_0^2 / 2) V_(x x) = -V_x^2 / 2 + (sigma_0^2 / 2) V_(x x).
  $
  Testing
  $
    V(t, x) = (x - r)^2 / (2(1 + T - t)) + (sigma_0^2 / 2) log(1 + T - t)
  $
  gives $V(T, x) = (x - r)^2 / 2$, $V_x = (x - r)/(1 + T - t)$, $V_(x x) = 1/(1 + T - t)$, and
  $-V_t = -(x - r)^2 / (2(1 + T - t)^2) + sigma_0^2 / (2(1 + T - t))$, solving the PDE identically. The optimal
  feedback $u^*(t, x) = (r - x)/(1 + T - t)$ is unchanged from the deterministic problem (@oc-u8-ex-hjb-lq),
  while the Brownian diffusion adds the state-independent cost $(sigma_0^2 / 2) log(1 + T - t)$ (compare the
  linear-quadratic stochastic control treatment in MIT 16.323 #link(<oc-ref-7>)[[7, Lecture 12]]).
] <oc-u8-ex-stochastic-lqr>

== Four Viewpoints on One Problem <oc-u8-sec-synthesis>

Looking across all eight chapters, every optimization and control theorem balances two complementary questions:
what a local candidate must satisfy (necessary conditions), and what certifies global optimality (sufficient
certificates).

#data-table(
  (
    ([Finite-dim KKT], [Necessary under LICQ/MFCQ], [Sufficient under convexity], [Active constraint multipliers $lambda^*, nu^*$]),
    ([Linear programming], [Vertex optimum, Farkas], [Zero gap without Slater], [Complementary slackness + dual $y^*$]),
    ([Discrete DP], [Bellman recursion], [Backward induction / contraction], [Cost-to-go value $V_(k)(x)$]),
    ([Pontryagin PMP], [Local along one trajectory], [Requires separate convexity], [Costate $lambda(t)$ and $min_(u in U) H$]),
    ([HJB PDE], [Assumes smooth $V$], [Global verification theorem], [Global value $V(t, x)$ and $nabla_x V = lambda$]),
  ),
  columns: (1.0fr, 1.25fr, 1.3fr, 1.45fr),
  header: ([Framework], [Necessary logic], [Sufficiency / regularity], [Dual / sensitivity object]),
  size: 8.5pt,
  inset: 4pt,
)

Where the HJB value function $V(t, x)$ is smooth along an optimal trajectory $x^*(t)$, the identity
$lambda(t) = nabla_x V(t, x^*(t))$ unifies continuous-time control with finite-dimensional duality: the Pontryagin
costate plays the exact same sensitivity role for state perturbations that optimal KKT and LP multipliers play for
constraint perturbations.

#key-idea[
  Pontryagin's minimum principle gives a local trajectory-wise necessary condition using the costate $lambda(t)$
  and pointwise minimization of the Hamiltonian over $U$, whereas the deterministic and stochastic HJB equations
  provide global value-function verification via the chain rule or It#("\u{00F4}")'s formula---unifying along smooth optimal
  trajectories through $lambda(t) = nabla_x V(t, x^*(t))$.
]

#reference-note[
  Pontryagin's minimum principle and deterministic HJB follow Liberzon, *Calculus of Variations and Optimal
  Control Theory* #link(<oc-ref-8>)[[8, Ch. 4, #("\u{00A7}")5.1]] and MIT 16.323 #link(<oc-ref-7>)[[7, Lectures 4--6, 9]];
  the multidimensional It#("\u{00F4}") formula in @oc-u8-thm-stochastic-hjb-verification cites Karatzas and Shreve
  #link(<oc-ref-11>)[[11, Theorem 3.3.6]], while MIT 16.323 #link(<oc-ref-7>)[[7, Lecture 12]] provides supplementary
  reading for linear-quadratic stochastic control (@oc-u8-ex-stochastic-lqr). Deterministic HJB verification
  (@oc-u8-thm-hjb-verification) is proved in full, while general compact-set needle variations in @oc-u8-thm-pmp
  and the multidimensional It#("\u{00F4}") step in @oc-u8-thm-stochastic-hjb-verification are marked as proof sketches with
  exact citations. For the symplectic-geometry interpretation of Pontryagin extremals as Hamiltonian flows on $T^* M$ and HJB solutions as Lagrangian submanifolds, see #note-ref(<p14-note-cat-geom-opt>, [Part XIV Extended Note 1]).
]

== Exercises

#exercise("Hamiltonian and terminal condition (foundational)")[
  For $dot(x) = u$ with $u in RR$ and a free terminal state, the cost is
  $
    integral_0^T ((x^2 + u^2) / 2) dif t + x(T)^2 / 2.
  $
  Write the Hamiltonian, costate equation, pointwise control minimizer, and terminal condition.
] <oc-u8-exer-pmp>

#exercise("Bounded control")[
  For $dot(x) = u$, $u in [-1, 1]$, and Hamiltonian $u^2 / 2 + lambda u$, derive the clipped minimizer and explain
  when the bound is active.
] <oc-u8-exer-bound>

#exercise("HJB for a scalar integrator")[
  Derive the HJB equation for $dot(x) = u$, $u in RR$, running cost $u^2 / 2$, and terminal cost $phi(x) = x^2 / 2$.
  What is the minimizing feedback in terms of $V_x$?
] <oc-u8-exer-hjb>

#exercise("Diffusion generator")[
  For $dif X_t = u_t dif t + sigma_0 dif W_t$ with constant $sigma_0$, write the stochastic HJB equation for
  running cost $u^2 / 2$ and terminal cost $phi$. Identify the diffusion contribution.
] <oc-u8-exer-stochastic-hjb>

#exercise("PMP versus HJB")[
  In the linear-quadratic example, compute $V_(x)(t, x^*(t))$ from the candidate value function or derive it from
  the optimal tail cost. Verify that it equals the PMP costate along the optimal trajectory.
] <oc-u8-exer-pmp-hjb>
