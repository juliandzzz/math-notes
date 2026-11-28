#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": data-table, guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.95fr, 1.25fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Algorithms Beyond Worst-Case P <tcs-u7-chapter>

Knowing that a problem is $"NP"$-hard---or that input data arrives one item at a time in a stream too large to fit in memory---does not end algorithmic inquiry; it sharpens it. Four major paradigms of modern theoretical computer science circumvent worst-case intractability or memory bottlenecks while preserving *provable* mathematical guarantees: *approximation algorithms* (relaxing optimality), *parameterized complexity* (isolating combinatorial hardness in a small parameter $k$), *online algorithms and regret minimization* (acting without seeing the future), and *streaming sketches* (computing global statistics in polylogarithmic space).

#prerequisites[
  - *Formal Core prerequisites:* $"NP"$-completeness (Chapter 3), LP duality and integer relaxations (#part-ref(<oc-unit-linear-programming>, [Part XIV, Chapters 5--6])), SDP relaxations (#part-ref(<p14-note-conic-sdp>, [Part XIV, Extended Note 3])), treewidth (#part-ref(<dm-tw-chapter>, [Part XII, Chapter 9])), and probability / Chebyshev bounds (#part-ref(<ps-u1-unit>, [Part XI, Chapter 1])).
]

#reading-guide((
  ([Approximation ratios, Set Cover, LP/SDP rounding, FPTAS], [Williamson--Shmoys [11, Chs. 1--6]], [Proved in full]),
  ([Parameterized complexity $"FPT"$, kernels, Courcelle, $W[1]$], [Cygan et al. [12, Chs. 1--3, 7, 13]], [Kernel & search tree proved; Courcelle stated]),
  ([Online competitive analysis and Multiplicative Weights], [Arora--Hazan--Kale [13]; Borodin--El-Yaniv], [Proved in full]),
  ([Streaming sketches: Count-Min and AMS $F_2$], [Alon--Matias--Szegedy; Nelson streaming notes], [Proved in full]),
))

== Approximation Algorithms: Greedy, LP/SDP Rounding, and FPTAS <tcs-u7-sec-approx>

#definition("Approximation ratio, PTAS, and FPTAS")[
  Let $Pi$ be an optimization problem with nonnegative objective value and optimum $"OPT"(I)$ on instance $I$. A polynomial-time algorithm $A$ is an *$alpha$-approximation* ($alpha >= 1$ for minimization, $0 < alpha <= 1$ for maximization) if for every instance $I$, $A(I) <= alpha dot.c "OPT"(I)$ (minimization) or $A(I) >= alpha dot.c "OPT"(I)$ (maximization).
  + A *PTAS* (polynomial-time approximation scheme) achieves ratio $1 + epsilon$ (or $1 - epsilon$) in time $O(|I|^(f(1 / epsilon)))$ for every fixed $epsilon > 0$.
  + An *FPTAS* (fully polynomial-time approximation scheme) runs in time $"poly"(|I|, 1 / epsilon)$.
] <tcs-u7-def-approx>

For Minimum Vertex Cover, taking both endpoints of any maximal matching already yields a $2$-approximation (since any vertex cover must contain at least one endpoint of every matched edge), matching LP half-integrality. For the more general *Set Cover* problem---given a ground set $U$ of size $n$ and sets $S_1, dots, S_m subset.eq U$ with costs $c_j > 0$, minimize $sum_(j in I) c_j$ subject to $union.big_(j in I) S_j = U$---a greedy algorithm achieves the optimal logarithmic factor $H_n := sum_(k=1)^n 1 / k <= ln n + 1$.

#theorem("Greedy Set Cover achieves H_n approximation")[
  Iteratively choosing the set $S_j$ minimizing the cost-per-newly-covered-element ratio $c_j / |S_j without C|$ (where $C$ is the set of already-covered elements) yields an $H_n$-approximation for weighted Set Cover.
] <tcs-u7-thm-set-cover>

#proof[
  Whenever the algorithm selects $S_j$ covering $r := |S_j without C| > 0$ new elements, assign each newly covered element $e in S_j without C$ a *price* $p(e) := c_j / r$. Clearly the total cost of the greedy solution equals $sum_(e in U) p(e)$. Number the elements of $U$ as $e_1, dots, e_n$ in the order they are covered (breaking ties arbitrarily). Just before $e_k$ is covered, at least $n - k + 1$ elements remain uncovered. Because the optimal cover of total cost $"OPT"$ covers all remaining elements, an averaging argument guarantees at least one set in the optimal cover has ratio at most $"OPT" / (n - k + 1)$. Since the greedy step chooses the minimum ratio, $p(e_k) <= "OPT" / (n - k + 1)$. Summing over $k = 1, dots, n$ gives
  $
    sum_(k=1)^n p(e_k) <= "OPT" sum_(k=1)^n frac(1, n - k + 1) = H_n dot.c "OPT".
  $
]

By Dinur--Steurer's PCP refinement, no $(1 - delta) ln n$-approximation for Set Cover exists unless $"P" = "NP"$, so @tcs-u7-thm-set-cover is essentially tight.

In #part-ref(<p14-note-conic-sdp>, [Part XIV, Extended Note 3]), we wrote down the Goemans--Williamson semidefinite relaxation of MAX-CUT: maximize $sum_((i, j) in E) w_(i j) (1 - chevron.l v_i, v_j chevron.r) / 2$ over unit vectors $v_1, dots, v_n in S^(n - 1) subset.eq RR^n$. We now prove its celebrated geometric rounding guarantee.

#theorem("Goemans\u{2013}Williamson 0.878-approximation for MAX-CUT")[
  Assume the edge weights are nonnegative. Let $v_1, dots, v_n in S^(n - 1)$ be an optimal solution to the MAX-CUT SDP relaxation (with value $"SDP" >= "OPT"$), draw a uniformly random unit vector $g in S^(n - 1)$ (equivalently, normalize a standard Gaussian vector), and set $S := { i | chevron.l g, v_i chevron.r >= 0 }$. Then the expected weight of the cut $delta(S)$ satisfies
  $
    EE[w(delta(S))] >= alpha_("GW") dot.c "SDP" >= alpha_("GW") dot.c "OPT",
  $
  where $alpha_("GW") := min_(theta in (0, pi]) frac(2 theta, pi (1 - cos theta)) > 0.87856$.
] <tcs-u7-thm-gw>

#proof[
  For any edge $(i, j) in E$, let $theta_(i j) := arccos chevron.l v_i, v_j chevron.r in [0, pi]$ be the angle between $v_i$ and $v_j$. If the vectors are equal or opposite, the separation probability is respectively $0$ or $1$. Otherwise, by rotational invariance, projecting $g$ onto the plane spanned by $v_i$ and $v_j$ yields a uniformly random angle in $[0, 2 pi)$. The hyperplane $g^perp$ separates $v_i$ from $v_j$ precisely when the projected normal falls in one of the two wedges of angle $theta_(i j)$, so in all cases
  $
    "Pr"[i "and" j "separated by" g^perp] = frac(theta_(i j), pi).
  $
  Meanwhile, the SDP contribution of edge $(i, j)$ is $w_(i j) (1 - cos theta_(i j)) / 2$. By definition of $alpha_("GW")$, for every $theta in [0, pi]$ we have $theta / pi >= alpha_("GW") (1 - cos theta) / 2$. Multiplying by the nonnegative edge weights and summing by linearity of expectation gives
  $
    EE[w(delta(S))] = sum_((i, j) in E) w_(i j) frac(theta_(i j), pi) >= alpha_("GW") sum_((i, j) in E) w_(i j) frac(1 - cos theta_(i j), 2) = alpha_("GW") dot.c "SDP".
  $
]

Remarkably, under Khot's *Unique Games Conjecture* (UGC), Extended Note 1's Majority Is Stablest theorem implies that $alpha_("GW")$ is the *exact* optimal polynomial-time approximation ratio for MAX-CUT.

Finally, some weakly $"NP"$-hard problems admit arbitrarily good approximations in fully polynomial time via *profit scaling* and dynamic programming.

#proposition("FPTAS for 0-1 Knapsack")[
  Given $n$ items with nonnegative weights $w_i <= W$, profits $p_i in NN$, and $epsilon in (0, 1)$, there is an algorithm running in time $O(n^3 / epsilon)$ returning a feasible subset of profit at least $(1 - epsilon) "OPT"$.
] <tcs-u7-prop-knapsack-fptas>

#proof[
  If there are no items, return the empty set. Otherwise let $P := max_i p_i$, so $P <= "OPT" <= n P$. If $P = 0$, return the empty set, which is optimal. Set the scaling factor $K := epsilon P / n$ and define rounded integer profits $tilde(p)_i := floor(p_i / K) <= floor(n / epsilon)$. By dynamic programming on the minimum weight needed to achieve each scaled profit $0 <= q <= n floor(n / epsilon)$, we compute an exact optimal solution $S^*$ for the scaled profits $tilde(p)_i$ in time $O(n dot.c n^2 / epsilon) = O(n^3 / epsilon)$. Let $O^*$ be an optimal original solution. Since $K tilde(p)_i <= p_i$ and $p_i - K < K tilde(p)_i$,
  $
    sum_(i in S^*) p_i >= K sum_(i in S^*) tilde(p)_i >= K sum_(i in O^*) tilde(p)_i >= sum_(i in O^*) (p_i - K) >= "OPT" - n K = "OPT" - epsilon P >= (1 - epsilon) "OPT".
  $
]

== Parameterized Complexity: FPT, Kernels, and Treewidth <tcs-u7-sec-fpt>

Even when a problem has no polynomial-time algorithm in $n$, instances arising in practice often have a small structural parameter $k$ (solution size, treewidth, maximum degree).

#definition("Fixed-parameter tractability (FPT) and kernelization")[
  A *parameterized problem* is a language $L subset.eq {0, 1}^* times NN$. It is *fixed-parameter tractable* ($L in "FPT"$) if there exist a computable function $f : NN -> NN$, a constant $c >= 1$, and an algorithm deciding $(x, k) in L$ in time $f(k) dot.c |x|^c$.
  A *kernelization* (or *kernel* of size $g(k)$) is a polynomial-time preprocessing map $(x, k) |-> (x', k')$ such that $(x, k) in L <=> (x', k') in L$ and $|x'| + k' <= g(k)$.
] <tcs-u7-def-fpt>

A decidable parameterized problem belongs to $"FPT"$ *if and only if* it admits a kernel (of some computable size $g(k)$); the central question is whether it admits a *polynomial kernel* ($g(k) = k^(O(1))$).

#proposition("Vertex Cover is in FPT with a quadratic Buss kernel")[
  Parameterized by solution size $k$, $k$-Vertex Cover can be decided in time $O(2^k (n + m))$ via bounded search trees and admits a kernel that either rejects or returns a residual graph with at most $k^2 + k$ vertices and $k^2$ edges.
] <tcs-u7-prop-vc-fpt>

#proof[
  *(Bounded search tree).* Pick any uncovered edge $(u, v)$; every valid vertex cover must contain $u$ or $v$. Branch on deleting $u$ (and its incident edges) with budget $k - 1$, or deleting $v$ with budget $k - 1$. The recursion tree has depth $<= k$ and at most $2^k$ leaves, giving $O(2^k (n + m))$ time.

  *(Buss kernel).* Every vertex of degree greater than the current budget must belong to any cover within that budget (otherwise all its neighbors would have to be chosen). Repeatedly delete such a vertex and its incident edges, decrementing the budget each time; reject if it becomes negative. Delete all isolated vertices. With residual budget $b >= 0$, the maximum degree is at most $b$. If there is a cover $C$ of size at most $b$, all edges meet $C$, so there are at most $b^2$ edges. All vertices outside $C$ have a neighbor in $C$, so there are at most $b^2 + b$ vertices. Reject if either bound is exceeded, and otherwise return the residual instance. Since $b <= k$, this gives the claimed bounds on the residual graph.
]

Connecting directly to #part-ref(<dm-tw-chapter>, [Part XII, Chapter 9]) and Part I's logic, one of the broadest meta-theorems in algorithmic graph theory shows that *every* graph property expressible in monadic second-order logic ($"MSO"_2$, allowing quantification over vertex and edge sets) is fixed-parameter tractable parameterized by treewidth:
- *Courcelle's theorem (1990):* Every graph property definable by an $"MSO"_2$ sentence $phi$ can be decided in linear time $f(|phi|, "tw"(G)) dot.c |V(G)|$ on graphs of treewidth $"tw"(G)$ (translating $phi$ into a finite tree automaton evaluated bottom-up on a nice tree decomposition; see Cygan et al. [12, Theorem 7.12]).
- *Parameterized intractability ($W[1]$-hardness):* Unlike $k$-Vertex Cover, $k$-Clique (deciding whether $G$ has a clique of size $k$) is $W[1]$-complete under FPT reductions and is believed to have no $f(k) n^(O(1))$-time algorithm (under the Exponential Time Hypothesis, $k$-Clique requires $n^(Omega(k))$ time).

== Online Algorithms and Multiplicative Weights <tcs-u7-sec-online>

In an *online problem*, requests arrive one by one and the algorithm must make irrevocable decisions without knowing the future. An online algorithm $A$ is *$c$-competitive* if its cost is at most $c dot.c "OPT" + O(1)$ on every request sequence (for instance, deterministic Ski Rental has optimal competitive ratio $2$, while randomized Ski Rental achieves $e / (e - 1) approx 1.58$).

A remarkably universal online framework---bridging online optimization, zero-sum games, LP solving, and boosting (Extended Note 4)---is *Multiplicative Weights Update (MWU)* (or *Hedge*).

#theorem("Multiplicative Weights regret bound")[
  Suppose an online player chooses at each round $t = 1, dots, T$ a probability distribution $p^((t))$ over $n$ actions (experts), after which an adversary reveals a loss vector $ell^((t)) in [0, 1]^n$ and the player incurs expected loss $chevron.l p^((t)), ell^((t)) chevron.r$. Maintaining weights $w_i^((1)) = 1$, $p_i^((t)) = w_i^((t)) / Phi^((t))$ (where $Phi^((t)) := sum_(i=1)^n w_i^((t))$), and updating $w_i^((t + 1)) := w_i^((t)) (1 - eta ell_i^((t)))$ with step size $eta in (0, 1 / 2]$ guarantees that for *every* fixed action $i^* in {1, dots, n}$,
  $
    sum_(t=1)^T chevron.l p^((t)), ell^((t)) chevron.r <= (1 + eta) sum_(t=1)^T ell_(i^*)^((t)) + frac(ln n, eta).
  $
  For $n >= 2$ and $T >= 4 ln n$, setting $eta := sqrt((ln n) / T)$ gives average regret $O(sqrt((ln n) / T)) -> 0$. With one action the regret is identically zero.
] <tcs-u7-thm-mwu>

#proof[
  Track the potential function $Phi^((t)) = sum_(i=1)^n w_i^((t))$. At step $t$,
  $
    Phi^((t + 1)) = sum_(i=1)^n w_i^((t)) (1 - eta ell_i^((t))) = Phi^((t)) (1 - eta chevron.l p^((t)), ell^((t)) chevron.r) <= Phi^((t)) exp(- eta chevron.l p^((t)), ell^((t)) chevron.r).
  $
  Inducting from $Phi^((1)) = n$ gives $Phi^((T + 1)) <= n exp(- eta sum_(t=1)^T chevron.l p^((t)), ell^((t)) chevron.r)$. On the other hand, for any fixed expert $i^*$, using $1 - eta x >= (1 - eta)^x$ for $x in [0, 1]$ and $ln(1 - eta) >= - eta - eta^2$ for $eta in (0, 1 / 2]$,
  $
    Phi^((T + 1)) >= w_(i^*)^((T + 1)) = product_(t=1)^T (1 - eta ell_(i^*)^((t))) >= (1 - eta)^(sum_(t=1)^T ell_(i^*)^((t))).
  $
  Taking logarithms of both bounds yields
  $
    (- eta - eta^2) sum_(t=1)^T ell_(i^*)^((t)) <= ln Phi^((T + 1)) <= ln n - eta sum_(t=1)^T chevron.l p^((t)), ell^((t)) chevron.r,
  $
  and dividing by $eta > 0$ completes the proof.
]

== Streaming Algorithms and Linear Sketching <tcs-u7-sec-streaming>

In the *turnstile streaming model*, an initially zero frequency vector $f in ZZ^n$ receives coordinate updates $(i_t, Delta_t)$ ($f_(i_t) <- f_(i_t) + Delta_t$). Assume integer updates of bounded total variation $sum_t |Delta_t| <= B$, for some $B >= 1$. The goal is to estimate statistics such as the *second frequency moment* $F_2 := ||f||_2^2 = sum_(i=1)^n f_i^2$ without storing all of $f$.

#theorem("Alon\u{2013}Matias\u{2013}Szegedy (AMS) sketch for F_2")[
  Let $h : {1, dots, n} -> {-1, +1}$ be drawn from a $4$-wise independent hash family (using $O(log(n + 1))$ random bits via degree-$3$ polynomials over a finite field), and maintain the single linear counter $Z := sum_(i=1)^n h(i) f_i$. Then $EE[Z^2] = F_2$ and $"Var"(Z^2) <= 2 F_2^2$. For $epsilon, delta in (0, 1)$, averaging $t = ceil(6 / epsilon^2)$ independent copies and taking the median of $O(log(2 / delta))$ independent groups yields a $(1 plus.minus epsilon)$-approximation with probability at least $1 - delta$. Each counter satisfies $|Z| <= B$, so the space bound, including the hash seeds, is $O(epsilon^(-2) log(2 / delta) (log(n + 1) + log(B + 1)))$ bits.
] <tcs-u7-thm-ams>

#proof[
  Expanding $Z^2 = sum_(i, j) h(i) h(j) f_i f_j$ and using pairwise independence ($EE[h(i) h(j)] = delta_(i j)$) gives $EE[Z^2] = sum_i f_i^2 = F_2$. For the second moment,
  $
    EE[Z^4] = sum_(i, j, k, ell) EE[h(i) h(j) h(k) h(ell)] f_i f_j f_k f_ell.
  $
  By $4$-wise independence and $EE[h(i)] = 0$, any term in which an index appears an odd number of times vanishes! The surviving terms are $i = j = k = ell$ (giving $sum_i f_i^4$) and the $3$ pairings of two distinct indices $i != j$ (each appearing twice, giving $6 sum_(i < j) f_i^2 f_j^2$). Therefore
  $
    EE[Z^4] = sum_i f_i^4 + 6 sum_(i < j) f_i^2 f_j^2 = 3 (sum_i f_i^2)^2 - 2 sum_i f_i^4 <= 3 F_2^2,
  $
  so $"Var"(Z^2) = EE[Z^4] - (EE[Z^2])^2 <= 2 F_2^2$. Averaging $t$ independent copies shrinks variance to $<= 2 F_2^2 / t <= (epsilon^2 / 3) F_2^2$, so Chebyshev's inequality bounds the error probability by $1 / 3$, and taking the median of $O(log(1 / delta))$ independent group means boosts success probability to $1 - delta$ by Chernoff.
]

#key-idea[
  Beyond worst-case $"P"$, TCS achieves rigorous guarantees along four orthogonal axes: approximation ratios grounded in LP/SDP geometry (Set Cover $H_n$, Goemans--Williamson $0.878$, Knapsack FPTAS), parameterized tractability via kernels and treewidth ($"FPT"$, Courcelle), sublinear online regret via Multiplicative Weights ($O(sqrt((ln n) / T))$), and sublinear-space linear sketching via $k$-wise independence (AMS $F_2$).
]

#reference-note[
  Approximation algorithms follow Williamson--Shmoys [11, Chapters 1--6]; parameterized complexity follows Cygan et al. [12]; Multiplicative Weights follows Arora--Hazan--Kale [13]; and streaming sketches follow Alon--Matias--Szegedy (1999).
]

== Exercises <tcs-u7-sec-exercises>

#exercise("2-approximation for Vertex Cover via maximal matching \u{25C6}")[
  Prove that taking both endpoints of any maximal matching $M$ in a graph $G$ produces a vertex cover of size at most $2 dot.c "OPT"(G)$, and exhibit a graph where this ratio $2$ is tight.
] <tcs-u7-exer-vc-2approx>

#exercise("LP randomized rounding for MAX-SAT \u{25C6}")[
  Write the standard LP relaxation of MAX-SAT (variables $y_i in [0, 1]$ for Boolean variables $x_i$, and $z_j in [0, 1]$ for clauses). Show that setting each $x_i = 1$ independently with probability $y_i$ gives a $(1 - 1 / e)$-approximation in expectation, and that taking the better of this LP rounding and a uniform random assignment yields a $3 / 4$-approximation in expectation. Simplify repeated literals and account separately for tautological and empty clauses.
] <tcs-u7-exer-maxsat-lp>

#exercise("Minimax theorem from Multiplicative Weights \u{25C6}")[
  Show how running @tcs-u7-thm-mwu for the row player against best-responding column plays approximates the value of any two-player zero-sum matrix game $A in [0, 1]^(m times n)$ to additive accuracy $epsilon in (0, 1)$ in $O((ln m) / epsilon^2)$ rounds for $m >= 2$. Handle $m = 1$ directly.
] <tcs-u7-exer-mwu-minimax>

#exercise("Count-Min Sketch")[
  Design a streaming data structure using $d = O(log(2 n / delta))$ independent rows, each with a pairwise-independent hash into $w = ceil(e / epsilon)$ buckets. For a fixed final frequency vector $f >= 0$, the estimates should satisfy $f_i <= hat(f)_i <= f_i + epsilon ||f||_1$ for all $i$ simultaneously with probability at least $1 - delta$. Show that $d = O(log(2 / delta))$ suffices if the guarantee is only for one fixed $i$.
] <tcs-u7-exer-count-min>
