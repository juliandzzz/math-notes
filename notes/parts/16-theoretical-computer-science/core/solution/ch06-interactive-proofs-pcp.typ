#import "/notes/common/template.typ": solution

== Interactive Proofs, Zero Knowledge, and the PCP Theorem

#solution(<tcs-u6-exer-ip-amp>)[
  Run the base protocol $(P, V)$ sequentially $k$ times with fresh independent verifier randomness in each round. Even if a cheating prover $P^*$ adapts its strategy in round $j$ based on earlier transcripts, conditioned on any history of rounds $1, dots, j - 1$, $P^*$ still faces a fresh independent instance of $V$ and hence induces acceptance in round $j$ with probability at most $1 / 3$. Therefore the indicators $X_1, dots, X_k$ of round-$j$ acceptance are stochastically dominated by i.i.d. $"Bernoulli"(1 / 3)$ random variables (or via Azuma--Hoeffding on the supermartingale $sum_(j=1)^t (X_j - 1 / 3)$), so $"Pr"[sum X_j >= k / 2] <= exp(- k / 18) = 2^(-Omega(k))$. Completeness error decays identically.
]

#solution(<tcs-u6-exer-sharpsat-ip>)[
  Given a $3$-CNF formula $phi = and.big_(j=1)^m C_j$ on $n$ variables, reject $K$ outside $[0, 2^n]$. For each clause $C_j$, let $P_(C_j)$ be $1$ minus the product of the indicator factors for each of its literals to be false (e.g., $x_1 or not x_2 or x_3 |-> 1 - (1 - x_1) x_2 (1 - x_3)$). The product $P_phi := product_(j=1)^m P_(C_j)$ agrees with $phi$ on ${0, 1}^n$, has individual degree at most $3 m$ even with repeated literals, and can be evaluated in $O(m)$ field operations. Let $B := max(2, 2^n, 18 n m)$. The prover first supplies a prime $B < p < 2 B$, which exists by Bertrand's postulate; the verifier checks the range and primality in polynomial time. The count and $K$ are both less than $p$, so they agree modulo $p$ iff they are equal. Apply @tcs-u6-thm-sumcheck with a power-of-two challenge set $S subset.eq FF_p$ of size $|S| > p / 2$. The sum-check takes $n$ rounds with soundness error at most $3 n m / |S| < 1 / 3$ when $n m > 0$ (and zero error otherwise).
]

#solution(<tcs-u6-exer-vc-inapprox>)[
  If an empty clause occurs, the instance is already known to be on the no side of the Gap-3SAT promise. For all other instances, in the $"3SAT" <=_p "INDSET"$ reduction (@tcs-u3-thm-karp-graph), a formula $phi$ with $m$ nonempty clauses produces a graph $G_phi$ on $3 m$ vertices whose maximum independent set size $alpha(G_phi)$ equals the maximum number of simultaneously satisfiable clauses of $phi$. Hence the minimum vertex cover size is $tau(G_phi) = 3 m - alpha(G_phi)$. If $phi$ is satisfiable, $tau(G_phi) = 2 m$; if at most $(1 - epsilon_0) m$ clauses are satisfiable, $tau(G_phi) >= 3 m - (1 - epsilon_0) m = (2 + epsilon_0) m$. Thus distinguishing $tau <= 2 m$ from $tau >= (2 + epsilon_0) m$ is $"NP"$-hard, ruling out any approximation factor strictly less than $1 + epsilon_0 / 2$ unless $"P" = "NP"$ (for example, $1 + epsilon_0 / 4$).
]
