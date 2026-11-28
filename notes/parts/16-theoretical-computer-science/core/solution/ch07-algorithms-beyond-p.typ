#import "/notes/common/template.typ": solution

== Algorithms Beyond Worst-Case P

#solution(<tcs-u7-exer-vc-2approx>)[
  Let $M$ be a maximal matching and $C = V(M)$ be the set of its $2 |M|$ endpoints. Every edge $e in E(G)$ must share at least one endpoint with some edge of $M$ (otherwise $M union {e}$ would be a larger matching, contradicting maximality), so $C$ is a valid vertex cover. On the other hand, because the edges of $M$ are vertex-disjoint, *any* vertex cover must include at least one endpoint from each of the $|M|$ edges in $M$, giving $"OPT"(G) >= |M|$. Hence $|C| = 2 |M| <= 2 "OPT"(G)$. Tightness holds for a single edge $K_2$ (or any disjoint union of $k$ edges, where $"OPT" = k$ and $|C| = 2 k$).
]

#solution(<tcs-u7-exer-maxsat-lp>)[
  Remove repeated literals, set empty clauses aside since they are never satisfied, and count tautological clauses separately since every assignment satisfies them. Thus we may assume that each clause is nonempty and uses each variable at most once. Adding the tautological clauses back preserves any approximation ratio at most $1$.
  For a clause $C_j$ of length $k$ with positive literals $P_j$ and negative literals $N_j$, the LP enforces $sum_(i in P_j) y_i + sum_(i in N_j) (1 - y_i) >= z_j$. Under LP rounding, $C_j$ is unsatisfied with probability $product_(i in P_j) (1 - y_i) product_(i in N_j) y_i <= (1 - z_j / k)^k$ by AM--GM, so it is satisfied with probability at least $(1 - (1 - 1 / k)^k) z_j$. Under uniform random assignment, $C_j$ is satisfied with probability $1 - 2^(-k) >= (1 - 2^(-k)) z_j$. Since $1 - (1 - 1 / k)^k >= 1 - 1 / e$, LP rounding alone gives the claimed $(1 - 1 / e)$ guarantee after summing over the clauses. A uniform mixture of the two algorithms satisfies $C_j$ with probability at least $frac(1, 2) [(1 - (1 - 1 / k)^k) + (1 - 2^(-k))] z_j$. Checking $k = 1$ ($1 / 2 [1 + 1 / 2] = 3 / 4$), $k = 2$ ($1 / 2 [3 / 4 + 3 / 4] = 3 / 4$), and $k >= 3$ ($1 / 2 [(1 - 1 / e) + 7 / 8] > 0.75$) yields expected value $>= (3 / 4) sum_j z_j >= (3 / 4) "OPT"$. Taking the better of two sampled assignments gives at least their average on every trial.
]

#solution(<tcs-u7-exer-mwu-minimax>)[
  If $m = 1$, the single row and a maximizing column are optimal, with no MWU rounds needed. Otherwise let the row player run MWU over the $m$ rows with $eta = epsilon / 2$ and $T = ceil(4 (ln m) / epsilon^2)$ rounds. At round $t$, the column player chooses $j_t = arg max_j (p^((t)))^T A e_j$ (maximizing the row player's loss), setting $ell^((t)) = A e_(j_t) in [0, 1]^m$. By @tcs-u7-thm-mwu, for every mixed row strategy $p^*$,
  $
    frac(1, T) sum_(t=1)^T (p^((t)))^T A e_(j_t) <= (1 + eta) (p^*)^T A overline(q) + frac(ln m, eta T) <= (p^*)^T A overline(q) + epsilon,
  $
  where $overline(q) = frac(1, T) sum_(t=1)^T e_(j_t)$. For $overline(p) = frac(1, T) sum_(t=1)^T p^((t))$, the left-hand side is at least $max_q overline(p)^T A q$, since each $j_t$ maximizes the corresponding term. Minimizing the right-hand side over $p^*$ gives $max_q overline(p)^T A q - min_p p^T A overline(q) <= epsilon$. These two extrema bound the game value from above and below, respectively. Taking $epsilon -> 0$ also gives minimax equality.
]
