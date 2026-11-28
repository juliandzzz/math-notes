#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, prerequisites, recall
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.25fr, 1.9fr, 1.05fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Bellman's Principle and Dynamic Programming <oc-unit-dynamic-programming>

Suppose a decision problem unfolds across $N$ stages---choosing a turn at each intersection, ordering inventory
each month, or applying thrust at discrete time steps---where taking a cheap action today can steer the system into
an expensive state tomorrow. Listing every $N$-step action sequence scales exponentially with $N$, while greedy
one-step minimization chooses the wrong first move whenever early savings cause steep downstream costs.

Dynamic programming breaks this combinatorial explosion when stage costs add up and the state and current action
determine which continuations are feasible, what they cost, and how states evolve. Under this Markov state-sufficiency
property, every optimal policy must have an optimal tail from any visited intermediate state, turning an $N$-stage
global search into $N$ coupled one-step optimizations backward in time---and extending to infinite horizons via contractive
operators.

#prerequisites[
  - *Part XIV Chs. 1, 3, 5:* Convex functions and partial minimization (@oc-u1-def-convex-function), duality
    sensitivity (@oc-u3-sec-sensitivity), and shortest paths on networks (@oc-u6-ex-shortest-path).
  - *Real analysis (Part VI):* Completeness of $RR$ and Cauchy sequences (#part-ref(<ra-u01-thm-cauchy-criterion>,
    [Part VI, Chapter 1])), and uniform convergence (#part-ref(<ra-u02-thm-uniform-limit>, [Part VI, Chapter 2])).
  - *Probability (Part XI):* Expectation and discrete-time Markov transition structure
    (#part-ref(<ps-u1-def-expectation>, [Part XI, Chapter 1 expectation]) and #part-ref(<ps-u2-def-markov>, [Chapter 2 Markov chains])).
  - *Informal intuition (for motivation only):* Planning a route backward from the destination city motivates
    cost-to-go values; formal proofs use properties of infima, induction, and sup-norm completeness.
]

#reading-guide((
  ([Finite-horizon Bellman recursion], [MIT 16.323 #link(<oc-ref-7>)[[7, L3]]; Shwartz #link(<oc-ref-9>)[[9, #("\u{00A7}")4]]], [@oc-u7-thm-bellman]),
  ([Stochastic finite-horizon MDPs], [Shwartz #link(<oc-ref-9>)[[9, #("\u{00A7}")#("\u{00A7}")2--4]]], [@oc-u7-prop-stochastic-bellman]),
  ([Discounted infinite-horizon contraction], [Shwartz #link(<oc-ref-9>)[[9, #("\u{00A7}")7]]], [@oc-u7-thm-contraction]),
  ([Convexity and bridge to HJB], [MIT 16.323 #link(<oc-ref-7>)[[7, L3--L4]]], [@oc-u7-prop-dp-convexity]),
))

== Finite-Horizon Deterministic Control <oc-u7-sec-deterministic>

Before proving Bellman's recursion, we formalize what makes a sequential decision model decomposable by stage.

#definition("Finite-horizon discrete-time control problem")[
  Fix a finite horizon $N >= 1$. At each stage $k in {0, dots, N - 1}$, let $X_k$ be a nonempty state space, let
  $U_(k)(x) != emptyset$ be the admissible actions at state $x in X_k$, let $F_(k)(x, u) in X_(k+1)$ be the
  transition map, let $ell_(k)(x, u) in RR$ be the real-valued stage cost, and let $phi : X_N -> RR$ be the
  terminal cost. An _admissible policy_ from $(k, x)$ selects feasible controls $(u_k, dots, u_(N-1))$ generating
  a trajectory $x_k, dots, x_N$ via
  $
    x_k = x, quad forall j in {k, dots, N - 1}, quad (u_j in U_(j)(x_j) and x_(j+1) = F_(j)(x_j, u_j)),
  $
  yielding total remaining cost
  $
    J_(k)(x; u_k, dots, u_(N-1)) = sum_(j=k)^(N-1) ell_(j)(x_j, u_j) + phi(x_N).
  $
] <oc-u7-def-control-problem>

To solve the full horizon recursively from the tail backward, we parameterize the minimum remaining cost starting from every intermediate stage and state.

#definition("Cost-to-go value function")[
  For each $k in {0, dots, N - 1}$ and $x in X_k$, the _cost-to-go value function_ $V_(k)(x)$ is the infimum of
  $J_(k)(x; u_k, dots, u_(N-1))$ over all admissible policies starting from $(k, x)$, with terminal value $phi$:
  $
    forall x in X_N, quad &V_(N)(x) = phi(x), \
    forall k < N, forall x in X_k, quad &V_(k)(x) = inf { J_(k)(x; u_k, dots, u_(N-1)) : \
      &wide quad (u_k, dots, u_(N-1)) "admissible from" (k, x) }.
  $
] <oc-u7-def-value-function>

#example("A two-stage route choice")[
  From start $s$, choosing state $A$ costs $1$ and choosing state $B$ costs $3$; at the second stage, reaching the
  target costs $6$ from $A$ and $1$ from $B$ ($phi = 0$). Backward evaluation gives $V_1(A) = 6$, $V_1(B) = 1$, and
  $
    V_0(s) = min(1 + V_1(A), 3 + V_1(B)) = min(1 + 6, 3 + 1) = 4.
  $
  Myopic minimization of the first-stage cost selects $A$ (total cost $7$), whereas minimizing stage cost plus
  continuation value selects $B$ (total cost $4$). Shortest-path algorithms on directed acyclic graphs implement
  this exact backward recursion.
] <oc-u7-ex-two-stage>

#theorem("Bellman recursion")[
  Assume real-valued stage costs and recursive feasibility: every admissible policy from $(k, x)$ decomposes as a
  feasible first action $u in U_(k)(x)$ followed by an admissible continuation policy from $F_(k)(x, u)$, and
  concatenating any $u in U_(k)(x)$ with any admissible continuation from $F_(k)(x, u)$ yields an admissible policy
  from $(k, x)$. Suppose $V_(k)(x)$ and the action infimum below are finite real numbers. Then
  $
    forall k in {0, dots, N - 1}, forall x in X_k, \
    quad V_(k)(x) = inf_(u in U_(k)(x)) { ell_(k)(x, u) + V_(k+1)(F_(k)(x, u)) }.
  $
  If at every reachable $(k, x)$ a minimizer
  $
    u_k^*(x) in arg min_(u in U_(k)(x)) { ell_(k)(x, u) + V_(k+1)(F_(k)(x, u)) }
  $
  exists and concatenation produces an admissible policy $u^*$, that policy is optimal ($J_(0)(x_0; u^*) = V_(0)(x_0)$).
] <oc-u7-thm-bellman>

*Proof strategy.* Prove the two inequalities separately. Any policy from $(k, x)$ splits into a first move $u$
and a continuation from $F_(k)(x, u)$ whose cost is at least $V_(k+1)(F_(k)(x, u))$, giving $V_(k)(x) >= R$.
Conversely, choosing a first move $u_epsilon$ within $epsilon/2$ of $R$ and an $epsilon/2$-optimal tail policy
from $F_(k)(x, u_epsilon)$ stitches together an admissible policy of cost below $R + epsilon$.

#proof[
  Let $R = inf_(u in U_(k)(x)) { ell_(k)(x, u) + V_(k+1)(F_(k)(x, u)) }$. Any admissible policy from $(k, x)$ begins
  with some $u in U_(k)(x)$ followed by an admissible continuation from $F_(k)(x, u)$, whose tail cost is at least
  $V_(k+1)(F_(k)(x, u))$. Hence the policy's total cost is at least $ell_(k)(x, u) + V_(k+1)(F_(k)(x, u)) >= R$. Taking
  the infimum over all admissible policies from $(k, x)$ gives $V_(k)(x) >= R$.

  For the reverse inequality, since $R$ is finite and $U_(k)(x)$ is nonempty, fix any $epsilon > 0$ and pick
  $u_epsilon in U_(k)(x)$ such that
  $
    ell_(k)(x, u_epsilon) + V_(k+1)(F_(k)(x, u_epsilon)) < R + epsilon / 2.
  $
  Because $R$ and $ell_(k)(x, u_epsilon)$ are finite real numbers, $V_(k+1)(F_(k)(x, u_epsilon))$ is finite (and the
  set of admissible continuations from $F_(k)(x, u_epsilon)$ is nonempty, as $V_(k+1) < +infinity$ under
  $inf emptyset = +infinity$). Pick an admissible tail policy from $F_(k)(x, u_epsilon)$ with remaining cost strictly
  below $V_(k+1)(F_(k)(x, u_epsilon)) + epsilon / 2$. By recursive feasibility, prepending $u_epsilon$ produces an
  admissible policy from $(k, x)$ whose total cost is strictly less than $R + epsilon$. Thus $V_(k)(x) < R + epsilon$
  for every $epsilon > 0$; letting $epsilon arrow.b 0$ yields $V_(k)(x) <= R$.

  Finally, if $u_k^*(x)$ attains the minimum at every reachable $(k, x)$ and forms an admissible concatenated
  policy, backward induction on $k = N, N - 1, dots, 0$ shows its total cost equals $V_(k)(x)$.
]

Recursive feasibility is the exact structural hypothesis that allows full policies to factor into a first action
plus an independent tail policy. When costs or constraints remember history omitted from $x_k$, the raw
recursion breaks down until the state is augmented.

#example("Breakdown without Markov state sufficiency")[
  Consider a two-stage control problem ($N = 2$) starting at $x_0 = 0$ with actions $u_k in {0, 1}$ and terminal
  cost $phi = 0$. At stage $0$, *both* actions $u_0 = 0$ and $u_0 = 1$ transition to the same intermediate state
  $x_1 = F_(0)(0, u_0) = 1$, with costs $ell_(0)(0, 0) = 0$ and $ell_(0)(0, 1) = -1/2$. At stage $1$ from
  $x_1 = 1$, $F_(1)(1, u_1) = u_1$ with costs $ell_(1)(1, 0) = 0$ and $ell_(1)(1, 1) = -2$. Impose the coupled
  budget constraint $u_0 + u_1 <= 1$. Knowing only $x_1 = 1$ at stage $1$ cannot determine which actions are
  admissible: after $(x_0 = 0, u_0 = 0)$ the budget is intact and $u_1 = 1$ is admissible (continuation cost $-2$),
  whereas after $(x_0 = 0, u_0 = 1)$ the system reaches the exact same state $x_1 = 1$ with the budget spent, so
  only $u_1 = 0$ is admissible (continuation cost $0$). Augmenting the state to $(x_k, b_k)$, where $b_0 = 1$ and
  $b_(k+1) = b_k - u_k in {0, 1}$ tracks remaining budget, separates $(1, 1)$ from $(1, 0)$ and restores recursive
  feasibility ($V_(1)(1, 1) = -2$, $V_(1)(1, 0) = 0$, and $V_(0)(0, 1) = min(0 - 2, thin -1/2 + 0) = -2$).
] <oc-u7-ex-markov-failure>

== Finite State and Stochastic Recursions <oc-u7-sec-mdp>

When transitions are random rather than deterministic, policies become feedback rules $u_k = pi_(k)(x_k)$ that
react to realized intermediate states, and Bellman's recursion replaces the next-state value by its conditional
expectation.

#recall("Discrete-time Markov transitions and expectation")[
  By #part-ref(<ps-u2-def-markov>, [Part XI, Chapter 2]) and #part-ref(<ps-u1-def-expectation>, [Part XI,
  Chapter 1]), a controlled Markov transition kernel $P_(k)(y | x, u)$ on finite state sets gives probabilities
  $P_(k)(y | x, u) >= 0$ summing to $1$ over $y in X_(k+1)$, and the expectation of $W(X_(k+1))$ given $(x_k, u_k)$
  is $sum_(y in X_(k+1)) P_(k)(y | x_k, u_k) W(y)$.
]

#definition("Finite-horizon Markov decision process (MDP)")[
  A finite-state _Markov decision process_ consists of finite state spaces $X_k$, finite nonempty action sets
  $U_(k)(x)$, transition probabilities $P_(k)(y | x, u)$ ($y in X_(k+1)$), real-valued expected stage costs
  $ell_(k)(x, u)$, and terminal cost $phi(x)$. A _Markov policy_ $pi = (pi_0, dots, pi_(N-1))$ chooses
  $pi_(k)(x) in U_(k)(x)$, inducing expected remaining cost
  $
    J_k^(pi)(x) = E_x^pi [ sum_(j=k)^(N-1) ell_(j)(X_j, pi_(j)(X_j)) + phi(X_N) ],
  $
  and optimal value $V_(k)(x) = min_pi J_k^(pi)(x)$.
] <oc-u7-def-mdp>

#proposition("Stochastic Bellman recursion for finite-state MDPs")[
  For a finite-state, finite-action MDP (@oc-u7-def-mdp), the optimal values satisfy $V_(N)(x) = phi(x)$ for all
  $x in X_N$ and backward recursion
  $
    forall k in {0, dots, N - 1}, forall x in X_k, \
    quad V_(k)(x) = min_(u in U_(k)(x)) { ell_(k)(x, u) + sum_(y in X_(k+1)) P_(k)(y | x, u) V_(k+1)(y) }.
  $
  Any policy $pi^*$ choosing at each $(k, x)$ a minimizer
  $
    pi_k^*(x) in arg min_(u in U_(k)(x)) { ell_(k)(x, u) + sum_(y in X_(k+1)) P_(k)(y | x, u) V_(k+1)(y) }
  $
  attains $J_k^(pi^*)(x) = V_(k)(x)$ for all $k$ and $x$.
] <oc-u7-prop-stochastic-bellman>

#proof[
  Induct backward on $k$. At $k = N$, $J_N^(pi)(x) = phi(x) = V_(N)(x)$. Suppose the claim holds at stage $k + 1$.
  Fix any Markov policy $pi = (pi_0, dots, pi_(N-1))$ and state $x in X_k$, and let $u = pi_(k)(x) in U_(k)(x)$.
  Conditioning on $X_(k+1)$ by the tower property (#part-ref(<ps-u1-def-condexp>, [Part XI, Chapter 1])) gives
  $
    J_k^(pi)(x)
      &= ell_(k)(x, u) + sum_(y in X_(k+1)) P_(k)(y | x, u) J_(k+1)^(pi)(y) \
      &>= ell_(k)(x, u) + sum_(y in X_(k+1)) P_(k)(y | x, u) V_(k+1)(y).
  $
  Taking the minimum over $u in U_(k)(x)$ bounds $J_k^(pi)(x)$ below by the right-hand side of the Bellman recursion.
  Conversely, choosing $u = pi_k^*(x)$ to minimize $ell_(k)(x, u) + sum_y P_(k)(y | x, u) V_(k+1)(y)$ (which is a
  minimum over the finite set $U_(k)(x)$) and applying the induction hypothesis $J_(k+1)^(pi^*)(y) = V_(k+1)(y)$ turns
  the inequality into equality, proving both $J_k^(pi^*)(x) = V_(k)(x)$ and the recursion.
]

#example("Stochastic routing versus deterministic replacement")[
  Suppose from $s$ you choose action $A$ (cost $0$, leading to state $L$ or $H$ each with probability $1/2$) or
  action $B$ (cost $2$, leading surely to $M$). At stage $1$, state $L$ offers actions costing $0$ or $10$, state
  $H$ offers actions costing $10$ or $2$, and state $M$ costs $1$. Then $V_1(L) = 0$, $V_1(H) = 2$, and
  $V_1(M) = 1$, so $V_0(s) = min(0 + (0 + 2)/2, 2 + 1) = 1$ via action $A$. Notice that you cannot evaluate
  action $A$ by fixing a single stage-$1$ choice before observing the outcome $L$ or $H$: feedback adapts to the
  realized state.
] <oc-u7-ex-stochastic-mdp>

On continuous state or action spaces, the finite sum becomes an integral $integral V_(k+1)(y) P_(k)(dif y | x, u)$ and
the minimum becomes an infimum; compactness and continuity give pointwise attainment, while measurable-selection
hypotheses are needed to assemble a measurable optimal feedback policy.

== Infinite-Horizon Discounted Control <oc-u7-sec-discounted>

When a control process runs indefinitely without a terminal stage $N$, backward induction has no end time $N$
from which to start. Discounting future costs by a factor $0 <= beta < 1$ makes infinite-horizon sums converge
and turns the Bellman recursion into a contraction mapping with a unique stationary fixed point.

#definition("Infinite-horizon discounted problem and Bellman operator")[
  Let $X$ be a finite state space, let $U(x)$ be a finite nonempty action set at each $x in X$, let
  $F(x, u) in X$ be a deterministic transition, let $ell(x, u) in RR$ be a stage cost bounded by
  $abs(ell(x, u)) <= M$, and fix a _discount factor_ $0 <= beta < 1$. For an infinite-horizon sequence of
  admissible controls $pi = (u_0, u_1, dots)$ with $x_(k+1) = F(x_k, u_k)$, the _discounted total cost_ is
  $
    J_(infinity)(x_0; pi) = sum_(k=0)^infinity beta^k ell(x_k, u_k),
  $
  and $V^*(x_0) = inf_pi J_(infinity)(x_0; pi)$. The _Bellman operator_ $T : RR^X -> RR^X$ acts on bounded
  functions $V : X -> RR$ by
  $
    (T V)(x) = min_(u in U(x)) { ell(x, u) + beta V(F(x, u)) }.
  $
] <oc-u7-def-bellman-operator>

Before proving that $T$ contracts, we prove a self-contained contraction fixed-point lemma on the finite-state
sup-norm space $(RR^X, norm(dot)_infinity)$, where $norm(V)_infinity = max_(x in X) abs(V(x))$.

#lemma("Sup-norm completeness and contraction fixed point")[
  Let $X$ be a finite set and endow $RR^X$ with $norm(V)_infinity = max_(x in X) abs(V(x))$. If $T : RR^X -> RR^X$
  is a $beta$-contraction ($0 <= beta < 1$), then $T$ has a unique fixed point $V^*$ and value iteration
  $V_(k+1) = T V_k$ converges geometrically from every $V_0 in RR^X$:
  $
    (forall V, W in RR^X, quad norm(T V - T W)_infinity <= beta norm(V - W)_infinity) \
    ==> exists! V^* in RR^X, quad T V^* = V^* quad "and" \
    forall V_0 in RR^X, forall k >= 0, quad norm(V_k - V^*)_infinity <= (beta^k / (1 - beta)) norm(V_1 - V_0)_infinity.
  $
] <oc-u7-lem-contraction-fp>

#proof[
  For any $V_0 in RR^X$ and $k >= 0$, induction using the contraction bound gives
  $norm(V_(k+1) - V_k)_infinity <= beta^k norm(V_1 - V_0)_infinity$. Hence for any $m > k >= 0$, the triangle
  inequality yields
  $
    norm(V_m - V_k)_infinity <= sum_(j=k)^(m-1) norm(V_(j+1) - V_j)_infinity <= (beta^k / (1 - beta)) norm(V_1 - V_0)_infinity.
  $
  Thus for each fixed $x in X$, $(V_(k)(x))_(k>=0)$ is a Cauchy sequence in $RR$ and converges to some limit
  $V^*(x) in RR$ by #part-ref(<ra-u01-thm-cauchy-criterion>, [Part VI, Chapter 1's Cauchy criterion]). Letting
  $m -> infinity$ in the inequality above gives $norm(V^* - V_k)_infinity <= (beta^k / (1 - beta)) norm(V_1 - V_0)_infinity$.
  Since $norm(T V^* - V_(k+1))_infinity <= beta norm(V^* - V_k)_infinity -> 0$, we obtain $T V^* = lim V_(k+1) = V^*$.
  If $W = T W$ is another fixed point, $norm(V^* - W)_infinity = norm(T V^* - T W)_infinity <= beta norm(V^* - W)_infinity$
  with $beta < 1$ forces $norm(V^* - W)_infinity = 0$, hence $W = V^*$.
]

#theorem("Discounted Bellman operator is a contraction")[
  Let $X$ be a finite state set, let each $U(x)$ be finite and nonempty, let one-stage costs be bounded by $M$,
  and let $0 <= beta < 1$. On bounded functions $V : X -> RR$ with $(T V)(x) = inf_(u in U(x)) {ell(x, u) +
  beta V(F(x, u))}$,
  $
    forall V, W in RR^X, quad norm(T V - T W)_infinity <= beta norm(V - W)_infinity.
  $
  Hence $T$ has a unique bounded fixed point, which equals the infinite-horizon discounted value $V^*$ and is
  attained by any stationary greedy selector:
  $
    (forall x in X, quad mu^*(x) in arg min_(u in U(x)) {ell(x, u) + beta V^*(F(x, u))}) \
    quad ==> quad forall x in X, quad J_(infinity)(x; mu^*) = V^*(x).
  $
] <oc-u7-thm-contraction>

*Proof strategy.* Show $abs((T V)(x) - (T W)(x)) <= beta norm(V - W)_infinity$ pointwise using monotonicity of
$min_(u in U(x))$, apply @oc-u7-lem-contraction-fp to obtain the unique fixed point $V_("fix")$, and sandwich
the infinite-horizon cost $J_infinity$ against the $N$-stage truncation $T^N 0$ using the geometric tail bound
$M beta^N / (1 - beta)$.

#proof[
  Fix $V, W in RR^X$ and $x in X$. For every $u in U(x)$, $V(F(x, u)) <= W(F(x, u)) + norm(V - W)_infinity$, so
  $
    ell(x, u) + beta V(F(x, u)) <= ell(x, u) + beta W(F(x, u)) + beta norm(V - W)_infinity.
  $
  Taking the minimum over $u in U(x)$ on both sides gives $(T V)(x) <= (T W)(x) + beta norm(V - W)_infinity$.
  Reversing the roles of $V$ and $W$ yields $norm(T V - T W)_infinity <= beta norm(V - W)_infinity$. By
  @oc-u7-lem-contraction-fp, $T$ has a unique fixed point $V_("fix") = lim_(N -> infinity) T^N 0$.

  Now note that $(T^N 0)(x)$ is the optimal $N$-stage discounted cost (by @oc-u7-thm-bellman with stage cost
  $beta^k ell$ and terminal cost $0$). For any admissible infinite-horizon sequence $pi = (u_0, u_1, dots)$ from
  $x_0 = x$, the tail after stage $N - 1$ satisfies
  $
    abs(sum_(k=N)^infinity beta^k ell(x_k, u_k)) <= M beta^N / (1 - beta).
  $
  Hence the truncated $N$-stage cost of $pi$ differs from $J_(infinity)(x; pi)$ by at most $M beta^N / (1 - beta)$,
  implying $abs((T^N 0)(x) - V^*(x)) <= M beta^N / (1 - beta)$. Letting $N -> infinity$ gives
  $V^*(x) = lim_(N -> infinity) (T^N 0)(x) = V_("fix")(x)$.

  Finally, for a stationary selector $mu^*(x) in arg min_(u in U(x)) {ell(x, u) + beta V^*(F(x, u))}$, unrolling
  $V^*(x_0) = ell(x_0, mu^*(x_0)) + beta V^*(x_1)$ for $N$ steps gives
  $
    V^*(x_0) = sum_(k=0)^(N-1) beta^k ell(x_k, mu^*(x_k)) + beta^N V^*(x_N).
  $
  Since $V^*$ is bounded, letting
  $N -> infinity$ yields $V^*(x_0) = J_(infinity)(x_0; mu^*)$.
]

The stochastic infinite-horizon MDP analog replaces $V(F(x, u))$ by $sum_y P(y | x, u) V(y)$ and satisfies the
exact same $beta$-contraction estimate because expectations of functions bounded by $norm(V - W)_infinity$ remain
bounded by $norm(V - W)_infinity$.

#example("Value iteration and breakdown at unit discount factor")[
  Consider two states $X = {1, 2}$ with $beta = 1/2$: from state $1$, action $a$ stays at $1$ with cost $2$ and
  action $b$ moves to $2$ with cost $0$; from state $2$, the sole action moves to $1$ with cost $4$. Starting
  from $V_0 = (0, 0)$:
  - $V_1(1) = min(2 + 0, 0 + 0) = 0$, $V_1(2) = 4 + 0 = 4$.
  - $V_2(1) = min(2 + 0, 0 + (1/2) dot 4) = 2$, $V_2(2) = 4 + 0 = 4$.
  The exact fixed point solves $V^*(2) = 4 + (1/2) V^*(1)$ and $V^*(1) = min(2 + (1/2) V^*(1), (1/2) V^*(2)) =
  min(2 + (1/2) V^*(1), 2 + (1/4) V^*(1))$, yielding $V^*(1) = 8/3$ and $V^*(2) = 16/3$ via action $b$ at state $1$.
  By contrast, when $beta = 1$ and all stage costs are $0$, $(T V)(1) = min(V(1), V(2))$ and $(T V)(2) = V(1)$,
  so *every* constant vector $(c, c)$ is a fixed point of $T$ and contraction uniqueness fails.
] <oc-u7-ex-value-iteration>

== Connections to Convex Duality and HJB <oc-u7-sec-connections>

Dynamic programming value functions inherit convexity whenever dynamics are affine and costs and constraint
graphs are convex, mirroring the convex perturbation value function of Chapter 3.

#proposition("Convexity preservation under partial minimization and backward induction")[
  Let $G subset.eq RR^n times RR^m$ be a nonempty convex set and let $g : G -> RR$ be jointly convex in $(x, u)$.
  Suppose $h(x) = inf { g(x, u) : (x, u) in G } > -infinity$ on the projection
  $P_X = {x in RR^n : exists u in RR^m, (x, u) in G}$. Then $P_X$ is convex and $h : P_X -> RR$ is convex.
  Consequently, in @oc-u7-def-control-problem, if each graph ${(x, u) : x in X_k, u in U_(k)(x)}$ is convex, each
  $F_k$ is affine, each $ell_k$ is jointly convex, and $phi$ is convex (with finite values $V_k$), then every
  value function $V_k$ is convex.
] <oc-u7-prop-dp-convexity>

#proof[
  Fix $x_1, x_2 in P_X$ and $0 <= t <= 1$. Given any $epsilon > 0$, choose $u_1, u_2$ with $(x_i, u_i) in G$ and
  $g(x_i, u_i) < h(x_i) + epsilon$. Convexity of $G$ places $((1 - t) x_1 + t x_2, (1 - t) u_1 + t u_2) in G$, so
  $(1 - t) x_1 + t x_2 in P_X$ and
  $
    h((1 - t) x_1 + t x_2)
      &<= g((1 - t) x_1 + t x_2, (1 - t) u_1 + t u_2) \
      &<= (1 - t) g(x_1, u_1) + t g(x_2, u_2)
       < (1 - t) h(x_1) + t h(x_2) + epsilon.
  $
  Letting $epsilon arrow.b 0$ proves convexity of $h$. The dynamic-programming conclusion follows by backward
  induction on $k$: $V_N = phi$ is convex, and if $V_(k+1)$ is convex then $V_(k+1)(F_(k)(x, u))$ is convex by
  affine precomposition (@oc-u1-prop-func-operations), so $ell_(k)(x, u) + V_(k+1)(F_(k)(x, u))$ is jointly convex
  and partial minimization preserves convexity.
]

Notice that @oc-u7-prop-dp-convexity proves convexity of $V_k$ without requiring attainment of the infimum over
$u$. Just as optimal Lagrange multipliers give supporting slopes of the perturbed value function $v(u, w)$ in
Chapter 3, gradients of $V_(k)(x)$ measure the marginal cost of perturbing state $x$ at stage $k$. Passing from
discrete stages $k -> k + 1$ to an infinitesimal interval $[t, t + delta]$ turns Bellman's recursion into the
Hamilton--Jacobi--Bellman partial differential equation of Chapter 8.

#key-idea[
  When stage costs are additive and the state summarizes all past information affecting future feasibility,
  costs, and transitions, Bellman's recursion factors an $N$-stage control problem into coupled one-stage minimizations backward in time.
  Over an infinite horizon with discount factor $0 <= beta < 1$, the Bellman operator is a $beta$-contraction in
  the supremum norm whose unique fixed point equals the optimal discounted value function.
]

#reference-note[
  Deterministic finite-horizon dynamic programming and its control interpretation follow MIT 16.323 #link(<oc-ref-7>)[[7, Lecture 3]].
  Finite-state stochastic MDPs and discounted Bellman contraction follow Shwartz, *Control of Stochastic Processes*
  #link(<oc-ref-9>)[[9, #("\u{00A7}")#("\u{00A7}")3--4, #("\u{00A7}")7]]. All theorems and propositions in this chapter are proved in full above. For the algebraic reformulation of deterministic Bellman equations as linear algebra and Kleene stars over the tropical (min-plus) semiring, see #note-ref(<p14-note-cat-geom-opt>, [Part XIV Extended Note 1]).
]

== Exercises

#exercise("Backward induction (foundational)")[
  In the two-stage route example, change the cost from $B$ to target from $1$ to $8$. Find the optimal policy
  and value. State the threshold cost at which the first action changes.
] <oc-u7-exer-backward>

#exercise("Finite-state stochastic recursion")[
  From state $s$, action $A$ costs $1$ and reaches terminal states of costs $0$ or $4$ with equal probability;
  action $B$ costs $2$ and reaches a terminal state of cost $1$ surely. Compute the optimal expected cost and
  action.
] <oc-u7-exer-stochastic>

#exercise("Contraction bound")[
  Prove the discounted Bellman contraction inequality directly for two actions. Why does the argument fail at
  $beta = 1$?
] <oc-u7-exer-contraction>

#exercise("State sufficiency")[
  Give an example where position alone is not a Markov state for a control problem with velocity-dependent
  dynamics. Specify an augmented state that is sufficient.
] <oc-u7-exer-state>

#exercise("Bellman and shortest paths")[
  Write the Bellman recursion for shortest paths on a finite directed acyclic graph with terminal vertex $t$.
  Prove by induction on the number of edges remaining that it gives the least path cost.
] <oc-u7-exer-shortest-path>
