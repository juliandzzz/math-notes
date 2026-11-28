#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Fine-Grained Complexity, Electrical Flows, and Online Learning <p16-note-fine-grained-online>

Classical complexity theory separates polynomial time ($"P"$) from intractable classes such as $"NP"$ (#part-ref(<tcs-u3-thm-cook-levin>, [Part XVI, Chapter 3])), yet inside $"P"$ the difference between $O(n)$, $O(n^2)$, and $O(n^3)$ determines what is feasible on modern graphs, strings, and decision systems. Over the past two decades, three interconnected revolutions have transformed algorithms inside $"P"$: (1) *fine-grained complexity* replaces $"NP"$-hardness with conditional polynomial lower bounds anchored to SETH, Orthogonal Vectors, 3SUM, and APSP; (2) *continuous and spectral graph algorithms* break combinatorial bottlenecks for max-flow by interpreting flows as electrical currents on the graph Laplacian; and (3) *online convex optimization, bandits, and Blackwell approachability* unify multiplicative weights, Bregman mirror descent, and decentralized convergence to game-theoretic equilibria.

== Fine-Grained Complexity and Conditional Polynomial Lower Bounds <p16-fgo-sec-fine-grained>

Because unconditional super-linear lower bounds in general models remain open, fine-grained complexity classifies problems in $"P"$ by *fine-grained reductions* that preserve polynomial exponents.

#definition("Fine-grained reductions and the four core hypotheses")[
  Let $A$ and $B$ be computational problems with benchmark time bounds $a(n)$ and $b(n)$. Problem $A$ is *$(a, b)$-fine-grained reducible* to $B$ (written $A <=_(a, b) B$) if for every $epsilon > 0$ there exists $delta > 0$ and a Turing reduction solving $A$ on inputs of size $n$ in time $O(a(n)^(1 - delta))$ apart from oracle execution, while making calls $q_1, dots, q_k$ to $B$ with $sum_(i = 1)^k b(|q_i|)^(1 - epsilon) <= O(a(n)^(1 - delta))$. A deterministic reduction preserves deterministic algorithms. For a bounded-error randomized solver, amplify each call with fresh randomness and use a union bound over the calls; the resulting logarithmic overhead can be absorbed by a smaller exponent saving in the bounds below. The following conjectures can be stated in either model; each implication uses the same model on both sides:
  + *Strong Exponential Time Hypothesis (SETH):* For every $delta > 0$ there exists $k >= 3$ such that $k$-SAT on $N$ variables cannot be solved in $O(2^((1 - delta) N))$ time.
  + *Orthogonal Vectors Hypothesis (OVH):* Given two lists $A = (a^((1)), dots, a^((n)))$ and $B = (b^((1)), dots, b^((n)))$ of $n$ vectors in ${0, 1}^d$ with $d = omega(log n)$, deciding whether there exist $i, j in [n]$ with $chevron.l a^((i)), b^((j)) chevron.r = sum_(r = 1)^d a_r^((i)) b_r^((j)) = 0$ requires $n^(2 - o(1))$ time (precisely, no $O(n^(2 - epsilon) op("poly")(d))$ algorithm exists for any constant $epsilon > 0$; if literal sets are required, appending $2 ceil(log_2 n)$ disjoint coordinate-ID bits makes all vectors distinct without altering inner products).
  + *3SUM Conjecture:* Given a list of $n$ integers in $[-n^3, n^3]$, deciding whether the entries at three distinct indices sum to zero requires $n^(2 - o(1))$ time in the Word RAM model.
  + *APSP Conjecture:* Computing All-Pairs Shortest Paths in an $n$-vertex directed weighted graph with integer edge weights in $[-M, M]$ ($M = op("poly")(n)$) and no negative cycles requires $n^(3 - o(1))$ time (i.e., admits no *truly subcubic* $O(n^(3 - epsilon))$ algorithm for constant $epsilon > 0$).
] <p16-fgo-def-hypotheses>

Williams (2005) bridged exponential-time complexity and polynomial-time complexity via a deterministic reduction showing that SETH implies the quadratic lower bound for Orthogonal Vectors.

#theorem("Williams\u{2019} reduction: SETH implies quadratic OV hardness")[
  If Orthogonal Vectors on two lists of $n$ vectors in ${0, 1}^d$ (with $d = omega(log n)$) can be solved in $O(n^(2 - epsilon) d^c)$ time for constants $epsilon > 0$ and $c >= 1$, then SETH fails (in the same deterministic or bounded-error randomized model): setting $epsilon_0 := min(epsilon, 1)$, for every fixed $k >= 3$, canonical $k$-SAT on $N$ variables (with distinct clauses) is solvable in $O(2^((1 - epsilon_0 / 3) N))$ time.
] <p16-fgo-thm-seth-ov>

#proof[
  Let $phi$ be a canonical $k$-CNF formula on $N$ variables with $m$ distinct clauses $C_1, dots, C_m$ (so $m <= (2 N)^k$; for a raw encoding with duplicates, account separately for reading and deduplicating the input). Partition the variable set into two halves $V_1$ of size $floor(N / 2)$ and $V_2$ of size $ceil(N / 2)$, and let $n := 2^(ceil(N / 2))$. Set $d := max(m, ceil((log_2 n)^2)) = O((2 N)^k + N^2)$, so $d = omega(log n)$.
  For each partial assignment $alpha in {0, 1}^(V_1)$, define a vector $u(alpha) in {0, 1}^d$ by setting $u(alpha)_j := 0$ if $j <= m$ and $alpha$ satisfies at least one literal of $C_j$, $u(alpha)_j := 1$ if $j <= m$ and $alpha$ satisfies no literal of $C_j$, and $u(alpha)_j := 0$ for $m < j <= d$. Analogously, for each $beta in {0, 1}^(V_2)$, define $v(beta) in {0, 1}^d$ by setting $v(beta)_j := 0$ if $j <= m$ and $beta$ satisfies at least one literal of $C_j$, $v(beta)_j := 1$ if $j <= m$ and $beta$ satisfies no literal of $C_j$, and $v(beta)_j := 0$ for $m < j <= d$. Form the indexed list $A$ of all $2^(floor(N / 2))$ vectors $u(alpha)$ (if $floor(N / 2) < ceil(N / 2)$, duplicate the list or append copies of the vector having $1$ on $[m]$ and $0$ on $(m, d]$ so $|A| = n$) and the indexed list $B$ of all $n$ vectors $v(beta)$.
  Because every literal in $C_j$ belongs to either $V_1$ or $V_2$, the combined assignment $(alpha, beta)$ satisfies $C_j$ if and only if at least one of $alpha$ or $beta$ satisfies $C_j$, which holds if and only if $u(alpha)_j v(beta)_j = 0$. Since all coordinates are in ${0, 1}$ and padded coordinates are zero, $(alpha, beta)$ satisfies $phi$ if and only if
  $ chevron.l u(alpha), v(beta) chevron.r = sum_(j = 1)^m u(alpha)_j v(beta)_j = 0. $
  (Any padded $(1^m, 0^(d - m))$ vector is orthogonal to $v(beta)$ only when $beta$ alone satisfies every clause, in which case $(alpha, beta)$ is indeed satisfying for every $alpha$.) Constructing $A$ and $B$ takes $O(n d k)$ time. Invoking the hypothesized OV algorithm decides satisfiability of $phi$ in time
  $ O(n d k + n^(2 - epsilon_0) d^c) = O(2^(N / 2) op("poly")(N) + 2^((1 - epsilon_0 / 2) N) op("poly")(N)) = O(2^((1 - epsilon_0 / 3) N)), $
  since $epsilon_0 = min(epsilon, 1) <= 1$ and $op("poly")(N) = 2^(o(N))$ for every fixed $k, c$. This refutes SETH.
]

#remark("Tightening the dimension via the Sparsification Lemma")[
  The proof of @p16-fgo-thm-seth-ov uses one coordinate per clause before zero padding. For any fixed $k >= 3$ and $gamma > 0$, the Impagliazzo--Paturi--Zane Sparsification Lemma expresses a $k$-CNF on $N$ variables in time $2^(gamma N) op("poly")(N)$ as a disjunction of at most $2^(gamma N)$ formulas, each with at most $c(k, gamma) N$ clauses. Use the same split-and-list reduction on each sparse formula *without* the zero padding for the superlogarithmic promise. For a proposed OV saving $epsilon > 0$, put $epsilon_0 := min(epsilon, 1)$ and $gamma := epsilon_0 / 6$, then choose $k$ for SAT saving $gamma$ from SETH. A solver taking $O(n^(2 - epsilon))$ on $d <= C log n$ for a constant $C$ large enough for these formulas gives SAT time $2^((1 - epsilon_0 / 2 + gamma) N) op("poly")(N) = O(2^((1 - gamma) N))$, contradicting SETH. In the bounded-error model, amplify the solver on the disjuncts to total error at most $1/3$ at an extra $O(N)$ factor. Thus for every $epsilon > 0$ there is a constant $C = C(epsilon)$ ruling out this saving on logarithmic-dimensional OV.
] <p16-fgo-rem-sparsification>

In the cubic regime, Vassilevska Williams and Williams (2010) proved that APSP sits at the center of a large equivalence class of graph and matrix problems.

#theorem("Subcubic equivalence of APSP, Min-Plus Product, and Negative Weight Triangle")[
  For $n times n$ matrices $A, B$ with entries in $([-M, M] inter ZZ) union {+infinity}$ ($M = op("poly")(n)$), define the *Min-Plus (distance) product* $(A star B)_(i j) := min_(k in [n]) (A_(i k) + B_(k j))$. Let *Negative Weight Triangle (NWT)* be the problem of deciding whether an $n$-vertex directed graph with integer edge weights in $[-M, M]$ contains a directed triangle $(i, j, k)$ with $w(i, j) + w(j, k) + w(k, i) < 0$. The following are equivalent:
  + APSP admits a truly subcubic $O(n^(3 - epsilon))$ algorithm for some $epsilon > 0$.
  + Min-Plus Matrix Multiplication admits a truly subcubic $O(n^(3 - epsilon'))$ algorithm for some $epsilon' > 0$.
  + Negative Weight Triangle admits a truly subcubic $O(n^(3 - epsilon''))$ algorithm for some $epsilon'' > 0$.
] <p16-fgo-thm-apsp-equiv>

#proof[
  *(1) $==>$ (2):* Given $A, B in (([-M, M] inter ZZ) union {+infinity})^(n times n)$, form a $3 n$-vertex layered directed acyclic graph with parts $V_1, V_2, V_3$ of size $n$, putting edge $(u_i, v_k)$ of integer weight $A_(i k)$ whenever $A_(i k) < +infinity$ and $(v_k, w_j)$ of integer weight $B_(k j)$ whenever $B_(k j) < +infinity$. Because the graph is acyclic, it has no negative cycles, and the shortest-path distance from $u_i in V_1$ to $w_j in V_3$ equals $min_k (A_(i k) + B_(k j)) = (A star B)_(i j)$. One APSP call on $3 n$ vertices computes $A star B$ in $O((3 n)^(3 - epsilon)) = O(n^(3 - epsilon))$ time.

  *(2) $==>$ (1):* Let $G$ be an $n$-vertex integer-weighted directed graph without negative cycles, and define $W_(i i) := 0$, $W_(i j) := w(i, j)$ for $(i, j) in E$, and $+infinity$ otherwise. Because $G$ has no negative cycles, between every reachable pair of vertices there exists a simple shortest path using at most $n - 1$ edges (and no walk has strictly smaller weight), so the distance matrix equals the min-plus power $W^(star 2^r)$ for $r := ceil(log_2 n)$. Computing $W^(star 2), W^(star 4), dots, W^(star 2^r)$ by repeated squaring takes $r$ Min-Plus products. Moreover, since no negative cycle exists, every finite intermediate entry lies in $[-(n - 1) M, (n - 1) M] inter ZZ$, keeping weights polynomial in $n$. Total runtime is $O(n^(3 - epsilon') log n) = O(n^(3 - epsilon' / 2))$.

  *(2) $==>$ (3):* Given an $n$-vertex NWT instance with integer edge weights $w$, form $W$ with $W_(i i) := +infinity$ and $W_(i j) := w(i, j)$ for $i != j$ (or $+infinity$ if absent). Compute $P := W star W$ in $O(n^(3 - epsilon'))$ time. Since $W_(i i) = +infinity$, $P_(i k) = min_(j in.not {i, k}) (W_(i j) + W_(j k))$, so scanning all pairs $i != k$ to test $P_(i k) + W_(k i) < 0$ solves NWT in $O(n^(3 - epsilon') + n^2) = O(n^(3 - epsilon'))$ time.

  *(3) $==>$ (2):* Assume NWT on $N$-vertex graphs runs in time $T(N) = O(N^(3 - delta))$, where without loss of generality $0 < delta <= 1$. Replace $+infinity$ entries in $A, B$ by the integer $L := 3 M + 1$; then finite sums $A_(i k) + B_(k j) <= 2 M$ stay strictly below any sum involving $L$ (which is $>= 2 M + 1$), so all entries lie in $[-M, 3 M + 1] inter ZZ$ and an output above $2 M$ is converted back to $+infinity$ at the end. We compute $C = A star B$ by *parallel binary search* over $[-2 M, 6 M + 2] inter ZZ$ for every $(i, j) in [n]^2$ simultaneously.
  In each of $ceil(log_2(8 M + 3)) = O(log n)$ search rounds, let $m_(i j) := floor((L_(i j) + U_(i j)) / 2)$ be the midpoint of the current integer interval $[L_(i j), U_(i j)]$. Because all entries are integers, $(A star B)_(i j) <= m_(i j)$ if and only if there exists $k in [n]$ with $A_(i k) + B_(k j) - m_(i j) - 1 < 0$. Form the directed tripartite graph with edges $i -> k$ of weight $A_(i k)$, $k -> j$ of weight $B_(k j)$, and $j -> i$ of weight $-m_(i j) - 1$; all other edges are absent. Mark every pair $(i, j)$ whose edge $j -> i$ belongs to a negative triangle. For marked pairs set $U_(i j) := m_(i j)$, and for the others set $L_(i j) := m_(i j) + 1$; intervals already reduced to one value need no update.
  Choose a block count $g := ceil(n^(2 / 3))$ and partition each part $I, K, J$ into $g$ blocks $I_p, K_r, J_q$ of size at most $ceil(n / g)$. Iterate over the $g^3$ triples $(p, r, q) in [g]^3$. Repeatedly query the NWT oracle on the subgraph induced by $I_p, K_r, J_q$. Pad every query graph, including the smaller graphs used to isolate witnesses below, with isolated vertices to $3 ceil(n / g)$ vertices so the integer weights remain polynomial in the query size.
  + If the oracle answers NO, finish triple $(p, r, q)$ and proceed to the next triple.
  + If the oracle answers YES, isolate a witness pair $(i, j)$: split $I_p$ into two halves and query the first half together with $K_r$ and $J_q$. Recurse on the first half if the answer is YES and otherwise on the second half. After at most $ceil(log_2 |I_p|)$ calls this fixes $i$; repeat on $J_q$ to fix $j$. Mark $(i, j)$ as YES and remove the edge $j -> i$ for the rest of this search round. This removes only triangles witnessing the already marked pair, so the process can continue on the same block triple.
  Each NO call finishes one of the $g^3$ triples, and each YES discovery permanently eliminates one of the $n^2$ pairs $(i, j) in I times J$ at a cost of $O(log n)$ oracle calls. Constructing each $O(n / g)$-vertex query graph takes $O((n / g)^2) <= O((n / g)^(3 - delta))$ time (since $delta <= 1$). Thus one binary-search round takes time
  $ O((g^3 + n^2 log n) dot.c (n / g)^(3 - delta)) = O(n^2 log n dot.c n^((1 / 3) (3 - delta))) = O(n^(3 - delta / 3) log n). $
  Multiplying by $O(log n)$ rounds of parallel binary search computes $A star B$ in $O(n^(3 - delta / 3) log^2 n) = O(n^(3 - delta / 4))$ time. For bounded-error randomized oracles, amplify each answer to inverse-polynomial error and union bound over all calls; the extra logarithmic factor is absorbed by the same exponent slack.
]

Fine-grained reductions from OVH also establish tight conditional quadratic barriers for classic dynamic-programming problems on strings, including *Longest Common Subsequence* ($op("LCS")$) and *Levenshtein Edit Distance* ($op("ED")$), whose textbook algorithms run in $O(N^2)$ time.

#theorem("Conditional quadratic hardness of LCS and Edit Distance under OVH / SETH")[
  Assuming OVH (and hence assuming SETH by @p16-fgo-thm-seth-ov), neither Longest Common Subsequence nor Edit Distance on two binary strings of length at most $N$ (and in fact of equal length $N$) can be computed in $O(N^(2 - epsilon))$ time for any constant $epsilon > 0$.
] <p16-fgo-thm-lcs-ed>

#proof-sketch[
  We first verify the core single-pair *coordinate and vector-gadget* alignment mechanism for $op("LCS")$ over a 3-symbol alphabet ${0, 1, 2}$, valid for arbitrary dimension $d$. Encode each single bit $x, y in {0, 1}$ by the coordinate gadgets
  $ "CG"_A(0) := "01", quad "CG"_A(1) := "0", quad "CG"_B(0) := "0", quad "CG"_B(1) := "1", $
  for which direct inspection of all four pairs gives $op("LCS")("CG"_A(x), "CG"_B(y)) = 1 - x y$. Form the vector gadgets of length $O(d^2)$:
  $
    "VG"_A(a) := "2"^(d + 1) "CG"_A(a_1) "2"^(d + 1) dots "CG"_A(a_d) "2"^(d + 1),
    quad "VG"_B(b) := "2"^(d + 1) "CG"_B(b_1) "2"^(d + 1) dots "CG"_B(b_d) "2"^(d + 1).
  $
  Matching every $r$-th separator block $"2"^(d + 1)$ diagonally yields $(d + 1)^2 + sum_(r = 1)^d (1 - a_r b_r) = (d + 1)^2 + d - chevron.l a, b chevron.r$ matches. Conversely, suppose a common subsequence matches a data symbol from coordinate $r$ of $"VG"_A(a)$ to a data symbol from a *different* coordinate $s != r$ of $"VG"_B(b)$. By monotonicity of alignments, the matched copies of $"2"$ to the left of that edge number at most $min(r, s) (d + 1)$ and those to the right at most $min(d + 1 - r, d + 1 - s) (d + 1)$, summing to $(d + 1)^2 - |r - s| (d + 1) <= (d + 1)^2 - (d + 1)$. Because $"VG"_B(b)$ contains only $d$ symbols outside ${"2"}$, any subsequence with a cross-coordinate data match has length at most $(d + 1)^2 - 1$. Hence every optimal LCS matches data symbols only between identical coordinates $r = s$, proving
  $ op("LCS")("VG"_A(a), "VG"_B(b)) = (d + 1)^2 + d - chevron.l a, b chevron.r, $
  which attains $(d + 1)^2 + d$ if and only if $chevron.l a, b chevron.r = 0$.
  Lifting this single-pair alignment to a full OV reduction requires more than concatenation or fixed-length binary substitution. For example, the all-ones dummy has score $(d + 1)^2 + d - ||b||_1$, not an input-independent baseline. Abboud--Backurs--Vassilevska Williams (2015) and Backurs--Indyk (2015) use normalized gadgets and guarded alignments over 7-symbol alphabets for $op("LCS")$ and $op("ED")$, respectively. For the binary theorem, invoke the binary alignment-gadget reductions of Bringmann--K#("\u{00FC}")nnemann (2015, Theorems 1.2 and 3.3, Sections 4--5). They work for arbitrary dimension $d$ and output strings of length at most $N = O(n op("poly")(d))$.

  To obtain equal lengths, reduce $(x, y)$ to $X := x S y$ and $Y := y S x$, where $S := "0"^L "1"^L "0"^L$ and $L := 5 N + 1$. For either ordinary edit distance or insertion-deletion distance, writing $D$ for the distance between $x$ and $y$, two separate alignments give an upper bound $2 D <= 4 N$. In an optimal alignment the indices differ by at most $4 N$ (only insertions or deletions create an offset), so their positions relative to the starts of the guards differ by at most $5 N < L$. At the first change of guard symbol, the portion between the two crossings has only mismatched diagonal steps and costs at least the lag of the second index at entry. At the second change, the analogous portion costs at least the lead of the first index at exit. These portions are disjoint. Replace them and the part between them by insertions or deletions to close the lag at the first change, matches of the central $"1"^L$ blocks, and insertions or deletions to restore the lead at the second change. This costs no more and splits the alignment at synchronized guard positions. The prefix and suffix each cost at least $D$ by cancellation of common suffixes or prefixes. Thus the new distance is exactly $2 D$; for $op("LCS")$ use the identity between insertion-deletion distance and $|x| + |y| - 2 op("LCS")(x, y)$. A truly subquadratic algorithm on the equal-length binary instances therefore gives an $O(n^(2 - epsilon') op("poly")(d))$ OV algorithm for some $epsilon' > 0$, including construction time.
]

#remark("The three-pillar fine-grained landscape")[
  SETH/OV, 3SUM, and APSP appear largely incomparable (no reductions are known between them), yet together they explain the exact polynomial exponents of dozens of core problems: OV/SETH governs string distances, regular-expression matching, and graph diameter (@p16-fgo-exer-ov-diameter); 3SUM governs computational geometry (three collinear points) and triangle listing; and APSP governs graph radius, replacement paths, and minimum-weight cycles. Parameterized lower bounds under ETH/SETH likewise refine the FPT theory of #part-ref(<tcs-u7-sec-fpt>, [Part XVI, Chapter 7]).
] <p16-fgo-rem-landscape>

== Electrical Flows, Spectral Sparsification, and Modern Max-Flow <p16-fgo-sec-electrical>

While fine-grained complexity maps polynomial lower bounds, *Laplacian paradigm* algorithms have shattered longstanding combinatorial upper bounds for network flow (#part-ref(<dm-g-thm-maxflow>, [Part XII, Chapter 2]) and #part-ref(<oc-u6-sec-networks>, [Part XIV, Chapter 6])) by replacing augmenting paths with linear systems and continuous convex optimization.

#definition("Graph Laplacian, electrical flows, and effective resistance")[
  Let $G = (V, E, w)$ be a connected loopless undirected graph on $n = |V|$ vertices and $m = |E|$ edges with positive *conductances* (weights) $w_e > 0$ and *resistances* $r_e := 1 / w_e > 0$. Fix an arbitrary orientation for each edge $e = (u, v) in E$, and define the edge--vertex *incidence matrix* $B in RR^(m times n)$ whose $e$-th row is $b_e^T := (e_u - e_v)^T$, together with $W := op("diag")(w_e)$ and $R := W^(-1) = op("diag")(r_e)$. The *graph Laplacian* (#part-ref(<dm-s-sec-laplacian>, [Part XII, Chapter 8])) is the symmetric positive semidefinite matrix
  $ L := B^T W B = sum_(e in E) w_e b_e b_e^T in SS_+^n, quad phi^T L phi = sum_(e = (u, v) in E) w_e (phi(u) - phi(v))^2 >= 0. $
  Because $G$ is connected, $op("ker")(L) = op("span")(bold(1))$ (#part-ref(<dm-s-thm-components>, [Part XII, Chapter 8])), so $L$ is invertible on $bold(1)^perp := { d in RR^n : bold(1)^T d = 0 }$ with Moore--Penrose pseudoinverse $L^+$.
  A *balanced demand* $d in bold(1)^perp$ is *routed* by a flow $f in RR^m$ if $B^T f = d$ (flow conservation: net outflow at vertex $x$ equals $d_x$). The *electrical energy* of $f$ is $cal(E)(f) := sum_(e in E) r_e f_e^2 = f^T R f$. Given $d in bold(1)^perp$, the *electrical potentials* are $phi := L^+ d$ (satisfying $L phi = d$, unique up to an additive constant), and the *electrical flow* is induced by Ohm's law:
  $ i := W B phi = W B L^+ d, quad "so that" quad B^T i = B^T W B phi = L phi = d. $
  The *effective resistance* between vertices $u, v in V$ is $R_"eff"(u, v) := (e_u - e_v)^T L^+ (e_u - e_v)$ (the potential drop $phi(u) - phi(v)$ under a unit electrical $u$--$v$ flow); if $G$ is disconnected and $u, v$ lie in different components, we extend the definition by $R_"eff"(u, v) := +infinity$. For an edge $e = (u, v) in E$, write $R_"eff"(e) := b_e^T L^+ b_e$.
] <p16-fgo-def-laplacian-electrical>

Electrical flows enjoy an exact variational characterization---Thomson's principle---together with a spectral trace identity (Foster's theorem) that makes effective resistances natural sampling probabilities.

#theorem("Thomson\u{2019}s principle, Rayleigh monotonicity, and Foster\u{2019}s identity")[
  Let $G = (V, E, w)$ be a connected loopless weighted graph and $d in bold(1)^perp$ a balanced demand.
  + *(Thomson's principle.)* The electrical flow $i = W B L^+ d$ is the unique minimizer of electrical energy $cal(E)(f) = sum_(e in E) r_e f_e^2$ over all flows $f in RR^m$ satisfying $B^T f = d$, with minimum energy $cal(E)(i) = d^T L^+ d$. In particular, $R_"eff"(u, v) = min_(B^T f = e_u - e_v) sum_(e in E) r_e f_e^2$ (with the convention $inf emptyset = +infinity$ if $u, v$ are disconnected).
  + *(Dirichlet dual and Rayleigh monotonicity.)* $d^T L^+ d = max_(psi in RR^n) (2 d^T psi - psi^T L psi)$, and increasing any edge resistance $r_e$ (or deleting an edge, i.e., setting $r_e -> +infinity$) cannot decrease $R_"eff"(u, v)$.
  + *(Foster's identity / leverage scores.)* The quantities $tau_e := w_e R_"eff"(e)$ satisfy $0 <= tau_e <= 1$ for every $e in E$ and $sum_(e in E) w_e R_"eff"(e) = n - 1$.
] <p16-fgo-thm-thomson>

#proof[
  *(1)* Let $f in RR^m$ be any flow with $B^T f = d$, and write $f = i + c$, where $c := f - i$ is a *circulation* ($B^T c = d - d = 0$). Using $R i = W^(-1) (W B phi) = B phi$, the cross term vanishes: $c^T R i = c^T B phi = (B^T c)^T phi = 0$. Hence
  $ cal(E)(f) = (i + c)^T R (i + c) = i^T R i + 2 c^T R i + c^T R c = cal(E)(i) + cal(E)(c) >= cal(E)(i), $
  with equality if and only if $c^T R c = 0$, i.e., $c = 0$ (as $r_e > 0$ for all $e$). Moreover, $cal(E)(i) = (W B phi)^T W^(-1) (W B phi) = phi^T B^T W B phi = phi^T L phi = d^T L^+ d$.

  *(2)* Since $d = L phi$ and $L$ is symmetric PSD, for every $psi in RR^n$,
  $ 2 d^T psi - psi^T L psi = phi^T L phi - (psi - phi)^T L (psi - phi) <= phi^T L phi = d^T L^+ d, $
  with equality at $psi = phi$. If resistances increase to $r'_e >= r_e$, then $sum_e r'_e f_e^2 >= sum_e r_e f_e^2 >= R_"eff"(u, v)$ for every unit $u$--$v$ flow $f$; minimizing over $f$ gives $R'_"eff"(u, v) >= R_"eff"(u, v)$. Deleting an edge $e_0$ restricts Thomson's minimization to flows satisfying $f_(e_0) = 0$ (a smaller feasible set, becoming empty with infimum $+infinity$ if $u$ and $v$ are separated), so again $R'_"eff"(u, v) >= R_"eff"(u, v)$.

  *(3)* Define $Pi := W^(1 / 2) B L^+ B^T W^(1 / 2) in RR^(m times m)$. It is symmetric and idempotent:
  $ Pi^2 = W^(1 / 2) B L^+ (B^T W B) L^+ B^T W^(1 / 2) = W^(1 / 2) B L^+ L L^+ B^T W^(1 / 2) = Pi, $
  so $Pi$ is an orthogonal projection. Its $e$-th diagonal entry is $Pi_(e e) = w_e b_e^T L^+ b_e = w_e R_"eff"(e) = tau_e$, giving $0 <= tau_e = ||Pi e_e||_2^2 <= 1$. By cyclic invariance of trace,
  $ sum_(e in E) w_e R_"eff"(e) = op("tr")(Pi) = op("tr")(L^+ B^T W B) = op("tr")(L^+ L) = op("rank")(L) = n - 1. $
]

The leverage scores $tau_e = w_e R_"eff"(e)$ measure how essential edge $e$ is to the spectrum of $L_G$: a bridge has $tau_e = 1$, while every edge in an *unweighted* $n$-clique $K_n$ has $tau_e = 2 / n$ by symmetry. Sampling edges proportionally to $tau_e$ compresses any dense graph into a sparse graph with $O(n epsilon^(-2) log n)$ edges preserving *all* Laplacian quadratic forms simultaneously.

#theorem("Spielman\u{2013}Srivastava spectral sparsification")[
  Let $G = (V, E, w)$ be a connected loopless weighted graph on $n >= 2$ vertices (the case $n = 1$ is trivial with $L_G = 0$), and let $epsilon in (0, 1)$ and $c >= 1$. Define the sampling distribution $p_e := (w_e R_"eff"(e)) / (n - 1)$ on $E$ (valid by @p16-fgo-thm-thomson). Draw $q := ceil(3 (c + 1) (n - 1) epsilon^(-2) ln(2 n))$ independent edges $e_1, dots, e_q tilde.op p$ with replacement, and let $H$ be the reweighted graph with edge weights $tilde(w)_e := sum_(t : e_t = e) w_e / (q p_e)$. Then with probability at least $1 - n^(-c)$, $H$ is an *$epsilon$-spectral sparsifier* of $G$:
  $ (1 - epsilon) L_G prec.eq L_H prec.eq (1 + epsilon) L_G, $
  with at most $q = O((c + 1) n epsilon^(-2) log n)$ edges.
] <p16-fgo-thm-ss-sparsification>

#proof-sketch[
  Let $I_(bold(1)^perp) := (L_G^+)^(1 / 2) L_G (L_G^+)^(1 / 2)$ be the orthogonal projection onto $bold(1)^perp$. Because $op("ker")(L_H) supset.eq op("span")(bold(1)) = op("ker")(L_G)$, conjugating by $(L_G^+)^(1 / 2)$ shows that $(1 - epsilon) L_G prec.eq L_H prec.eq (1 + epsilon) L_G$ is equivalent to $(1 - epsilon) I_(bold(1)^perp) prec.eq (L_G^+)^(1 / 2) L_H (L_G^+)^(1 / 2) prec.eq (1 + epsilon) I_(bold(1)^perp)$. Write $(L_G^+)^(1 / 2) L_H (L_G^+)^(1 / 2) = sum_(t = 1)^q X_t$, where the independent rank-one PSD matrices $X_t$ are
  $ X_t := frac(w_(e_t), q p_(e_t)) (L_G^+)^(1 / 2) b_(e_t) b_(e_t)^T (L_G^+)^(1 / 2) succ.eq 0. $
  Their sum has exact expectation
  $ EE[sum_(t = 1)^q X_t] = q sum_(e in E) p_e dot.c frac(w_e, q p_e) (L_G^+)^(1 / 2) b_e b_e^T (L_G^+)^(1 / 2) = (L_G^+)^(1 / 2) L_G (L_G^+)^(1 / 2) = I_(bold(1)^perp). $
  Crucially, because $X_t$ is rank one and PSD, its spectral norm equals its trace, which is *uniformly* bounded across all edges by
  $ ||X_t||_"op" = op("tr")(X_t) = frac(w_(e_t), q p_(e_t)) b_(e_t)^T L_G^+ b_(e_t) = frac(w_(e_t) R_"eff"(e_t), q p_(e_t)) = frac(n - 1, q) =: R_"max". $
  Restricting to the $(n - 1)$-dimensional subspace $bold(1)^perp$ and invoking the *Matrix Chernoff bound* (Tropp, 2012---the operator generalization of scalar Chernoff concentration in #part-ref(<p11-hdp-thm-hoeffding-bernstein>, [Part XI, Extended Note 4]) proved via Lieb's concavity theorem) yields
  $ PP(lambda_max(sum_(t = 1)^q X_t) >= 1 + epsilon "or" lambda_min(sum_(t = 1)^q X_t) <= 1 - epsilon) <= 2 (n - 1) exp(- frac(epsilon^2, 3 R_"max")) <= n^(-c) $
  for $q = ceil(3 (c + 1) (n - 1) epsilon^(-2) ln(2 n))$.
]

#remark("Nearly-linear Laplacian solvers and approximate resistances")[
  Combining Johnson--Lindenstrauss projections (#part-ref(<p11-hdp-thm-jl>, [Part XI, Extended Note 4])) with nearly-linear-time Laplacian linear-system solvers $L phi = d$ in $tilde(O)(m log(1 / epsilon))$ time (Spielman--Teng, 2004; Koutis--Miller--Peng, 2010) computes, *with high probability*, $(1 plus.minus epsilon)$-approximations to all $m$ effective resistances $R_"eff"(e)$ in $tilde(O)(m epsilon^(-2))$ time, making spectral sparsification itself run in nearly linear time. Batson--Spielman--Srivastava (2012) further removed the $log n$ factor, constructing deterministic $epsilon$-spectral sparsifiers with $O(n / epsilon^2)$ edges.
] <p16-fgo-rem-laplacian-solvers>

To bridge electrical flows to fast maximum flow, we quantify exactly how much electrical energy jumps when a heavily loaded edge is deleted.

#lemma("Sherman\u{2013}Morrison energy jump under edge deletion")[
  Let $G = (V, E, w)$ be connected and let $e in E$ be a non-bridge edge (so $tau_e := w_e R_"eff"(e) < 1$ and $G' := G without {e}$ remains connected with Laplacian $L' := L - w_e b_e b_e^T$). Then
  $ (L')^+ = L^+ + frac(w_e L^+ b_e b_e^T L^+, 1 - tau_e). $
  Consequently, for any balanced demand $d in bold(1)^perp$ with electrical flow $i = W B L^+ d$ in $G$ and electrical flow $i'$ in $G'$, the minimum electrical energy jumps by
  $ cal(E)_(G')(i') - cal(E)_G(i) = frac(r_e i_e^2, 1 - tau_e) >= r_e i_e^2. $
] <p16-fgo-lem-edge-delete>

#proof[
  Let $M := L^+ + (w_e L^+ b_e b_e^T L^+) / (1 - tau_e)$. Clearly $M$ is symmetric and $M bold(1) = 0$. Since $L L^+ = I_(bold(1)^perp)$, $b_e in bold(1)^perp$, and $w_e b_e^T L^+ b_e = tau_e$, direct multiplication gives
  $ L' M = (L - w_e b_e b_e^T) M = I_(bold(1)^perp) + w_e b_e b_e^T L^+ (frac(1, 1 - tau_e) - 1 - frac(tau_e, 1 - tau_e)) = I_(bold(1)^perp), $
  confirming $M = (L')^+$. Evaluating $d^T ((L')^+ - L^+) d$ and using $i_e = w_e b_e^T L^+ d$ with $r_e = 1 / w_e$ yields
  $ cal(E)_(G')(i') - cal(E)_G(i) = frac(w_e (d^T L^+ b_e)^2, 1 - tau_e) = frac(w_e (i_e / w_e)^2, 1 - tau_e) = frac(r_e i_e^2, 1 - tau_e) >= r_e i_e^2. $
]

The breakthrough of Christiano--Kelner--M#("\u{0105}")dry--Spielman--Teng (2011) coupled nearly-linear Laplacian solvers, @p16-fgo-lem-edge-delete, and Multiplicative Weights Update (#part-ref(<tcs-u7-thm-mwu>, [Part XVI, Chapter 7])) to break the $O(m^(3 / 2))$ barrier for $(1 - epsilon)$-approximate undirected maximum flow.

#theorem("CKMST electrical-flow max-flow in tilde-O(m^(4/3)) time")[
  Given an undirected unit-capacity graph $G = (V, E)$ with $m$ edges, distinct terminals $s, t in V$, and $epsilon in (0, 1)$, a $(1 - epsilon)$-approximate maximum $s$--$t$ flow can be computed in $tilde(O)(m^(4 / 3) op("poly")(1 / epsilon))$ time (with a companion dual routine in CKMST extracting a $(1 + epsilon)$-approximate minimum $s$--$t$ cut in the same asymptotic time).
] <p16-fgo-thm-ckmst>

#proof-sketch[
  Assume $m >= 2$; the smaller cases are immediate. Use an internal accuracy $alpha in (0, 1 / 2)$ that is a sufficiently small constant multiple of the requested $epsilon$. By binary search on positive integer flow values $F <= m$, it suffices to design an approximate decision oracle: whenever $F <= F^*$ (the maximum flow value), it returns a feasible flow of value at least $(1 - O(alpha)) F$; if $F > F^*$, it may return such a flow or reject. Maintain weights $w_e^((t))$ on all original edges, initialized to $1$, and a growing set $H$ of deleted edges whose weights stay frozen.
  Reject if $s$ and $t$ are disconnected in $G without H$. Otherwise, on the component containing both terminals, use resistances $r_e^((t)) := w_e^((t)) + (alpha / (3 m)) ||w^((t))||_1$ and compute an approximate electrical flow $tilde(f)^((t))$ routing $F (e_s - e_t)$. Extend it by zero elsewhere. The Laplacian solver gives $cal(E)(tilde(f)^((t))) <= (1 + alpha / 3) cal(E)(f_"exact"^((t)))$ and per-edge energy accuracy (CKMST, Theorem 2.3). Reject if $cal(E)(tilde(f)^((t))) > (1 + alpha) ||w^((t))||_1$.
  Set $rho := 8 (m ln m)^(1 / 3) / alpha$. If some edge has $|tilde(f)_e^((t))| > rho$ after passing the energy test, add it to $H$ and recompute without advancing the MWU round. Otherwise update $w_e^((t + 1)) := w_e^((t))(1 + alpha |tilde(f)_e^((t))| / rho)$ for all edges, interpreting deleted-edge flows as zero. Take $T := ceil(2 rho ln m / alpha^2)$ accepted rounds.
  Deletions need not preserve exact feasibility of $F$. Instead, the resistance floor and the per-edge solver guarantee imply that each removed edge carries a fraction $Omega(alpha rho^2 / m)$ of the *exact* electrical energy just before deletion. The deletion lemma gives a multiplicative increase in effective resistance; between deletions resistances only increase. Before each deletion, the accepted energy test bounds effective resistance by $(1 + alpha) ||w^((t))||_1 / F^2$. By Cauchy--Schwarz, each accepted round increases the weight sum by a factor at most $1 + (alpha / rho) sqrt(1 + alpha)$, since $sum_e w_e^((t)) |tilde(f)_e^((t))|^2 <= (1 + alpha) ||w^((t))||_1$. Starting from resistance at least $1 / m$, this bounds the number of deletions by $O(m ln m / (alpha^2 rho^2))$, including the last deletion if it disconnects the terminals. CKMST (Lemmas 4.1 and 4.4) also bound their total original capacity by $u(H) <= 30 m F ln m / (alpha^2 rho^3) < alpha F / 12$ when $F <= F^*$.
  Thus if $F <= F^*$, the residual min-cut is at least $F^* - u(H) >= (1 - alpha / 12) F$. The residual graph admits a flow of value $F$ with congestion at most $(1 - alpha / 12)^(-1)$. By Thomson's principle and the relative solver guarantee, the approximate electrical energy is at most $(1 + alpha / 3)^2 (1 - alpha / 12)^(-2) ||w^((t))||_1 <= (1 + alpha) ||w^((t))||_1$, so neither rejection condition can occur. After $T$ accepted rounds the MWU analysis bounds the congestion of the average of the returned flows; scaling the average by $(1 - alpha)^2 / (1 + alpha)$ gives a feasible flow of value at least $(1 - O(alpha)) F$. There are $tilde(O)(m^(1 / 3) / alpha^3)$ Laplacian solves per probe, giving total time $tilde(O)(m^(4 / 3) op("poly")(1 / epsilon))$.
]

#remark("Bridge to almost-linear m^(1+o(1)) exact min-cost flow")[
  Replacing MWU with an *interior-point method (IPM)* on the flow polytope---using logarithmic barriers $-sum_e (ln(u_e - f_e) + ln(f_e - ell_e))$ whose Newton steps minimize a quadratic with a linear gradient term subject to $B^T Delta f = 0$, and therefore reduce to a single Laplacian / electrical-flow linear solve with resistances $r_e = (u_e - f_e)^(-2) + (f_e - ell_e)^(-2)$---enabled M#("\u{0105}")dry (2013, 2016) to achieve $tilde(O)(m^(10 / 7))$ exact unit-capacity max-flow, and Lee--Sidford (2014) to cut the iteration count from $tilde(O)(sqrt(m))$ to $tilde(O)(sqrt(n))$ via weighted barriers. Culminating this line, Chen--Kyng--Liu--Peng--Probst Gutenberg--Sachdeva (2022) solved *exact minimum-cost flow* (with integral capacities, demands, and costs bounded by $U$ and $C$) *with high probability* in *almost-linear time* $m^(1 + o(1)) log U log C$ (collapsing to $m^(1 + o(1))$ for polynomially bounded inputs): instead of solving a fresh $m$-edge Laplacian system per step, they execute $m^(1 + o(1))$ short $ell_1$-IPM cycle-update steps, maintaining approximate minimum-ratio cycles in $m^(o(1))$ amortized time via dynamic low-stretch spanning-tree hierarchies.
] <p16-fgo-rem-almost-linear>

== Online Convex Optimization and No-Regret Learning <p16-fgo-sec-oco>

The multiplicative weights primitive driving @p16-fgo-thm-ckmst is a special case of *Online Convex Optimization (OCO)*, where an agent makes sequential decisions in an adversarial environment without distributional assumptions.

#definition("Online Convex Optimization and external regret")[
  Let $K subset.eq RR^d$ be a nonempty compact convex decision set. Over rounds $t = 1, dots, T$, the learner selects $x_t in K$, an adversary reveals a continuous convex loss function $ell_t : K -> RR$, and the learner incurs loss $ell_t(x_t)$. The learner's *external regret* against the best fixed decision in hindsight is
  $ R_T := sum_(t = 1)^T ell_t(x_t) - min_(x in K) sum_(t = 1)^T ell_t(x) $
  (where continuity and compactness ensure the minimum is attained; for general convex losses one replaces $min$ by $inf$). An algorithm is *no-regret* (Hannan-consistent) if $lim sup_(T -> infinity) R_T / T <= 0$ on every bounded sequence of convex losses (note that signed regret $R_T$ can be negative). Whenever each $ell_t$ admits a subgradient $g_t in partial ell_t(x_t)$ at the learner's iterate $x_t$, convexity gives $ell_t(x_t) - ell_t(x) <= chevron.l g_t, x_t - x chevron.r$, reducing OCO to *online linear optimization*.
] <p16-fgo-def-oco>

Core Chapter 7 (#part-ref(<tcs-u7-thm-mwu>, [Part XVI, Chapter 7])) proved a $(1 + eta)$-multiplicative regret bound for linear-update MWU. Switching to exponential weights (*Hedge*) eliminates the multiplicative distortion and attains the sharp constant $sqrt((T / 2) ln n)$.

#theorem("Hedge / exponential-weights regret bound")[
  Consider online linear optimization over the simplex $K = Delta_n := { p in RR_(>= 0)^n : sum_(i = 1)^n p_i = 1 }$ with loss vectors $ell_t in [0, 1]^n$. The *Hedge* algorithm initializes $w_(1, i) := 1$, plays $p_(t, i) := w_(t, i) / W_t$ (where $W_t := sum_(j = 1)^n w_(t, j)$), and updates $w_(t + 1, i) := w_(t, i) exp(-eta ell_(t, i))$ with step size $eta > 0$. Then for every $T >= 1$,
  $ R_T = sum_(t = 1)^T chevron.l p_t, ell_t chevron.r - min_(i in [n]) sum_(t = 1)^T ell_(t, i) <= frac(ln n, eta) + frac(eta T, 8). $
  For $n = 1$, $R_T = 0$ identically; for $n >= 2$, setting $eta := sqrt((8 ln n) / T)$ yields $R_T <= sqrt((T / 2) ln n) = O(sqrt(T ln n))$.
] <p16-fgo-thm-hedge>

#proof[
  We first verify *Hoeffding's lemma* for any random variable $X in [0, 1]$: define $psi(lambda) := ln EE[e^(lambda X)]$. Then $psi(0) = 0$, $psi'(0) = EE[X]$, and
  $ psi''(lambda) = frac(EE[X^2 e^(lambda X)], EE[e^(lambda X)]) - (frac(EE[X e^(lambda X)], EE[e^(lambda X)]))^2 = op("Var")_(Q_lambda)(X), $
  where $Q_lambda$ is the exponentially tilted law on $[0, 1]$. Any random variable $Y in [0, 1]$ satisfies $op("Var")(Y) <= EE[(Y - 1 / 2)^2] <= 1 / 4$, so $psi''(lambda) <= 1 / 4$ everywhere. By Taylor's theorem with Lagrange remainder at $lambda = 0$, $psi(-eta) <= -eta EE[X] + eta^2 / 8$.
  Applying this to $X_t := ell_(t, I)$ with $I tilde.op p_t$ gives
  $ ln frac(W_(t + 1), W_t) = ln sum_(i = 1)^n p_(t, i) e^(-eta ell_(t, i)) <= -eta chevron.l p_t, ell_t chevron.r + frac(eta^2, 8). $
  Summing from $t = 1$ to $T$ (with $W_1 = n$) telescopes to $ln W_(T + 1) - ln n <= -eta sum_(t = 1)^T chevron.l p_t, ell_t chevron.r + eta^2 T / 8$. On the other hand, for every fixed action $i^* in [n]$, $ln W_(T + 1) >= ln w_(T + 1, i^*) = -eta sum_(t = 1)^T ell_(t, i^*)$. Combining the upper and lower bounds on $ln W_(T + 1)$ and dividing by $eta > 0$ gives
  $ sum_(t = 1)^T chevron.l p_t, ell_t chevron.r - sum_(t = 1)^T ell_(t, i^*) <= frac(ln n, eta) + frac(eta T, 8). $
  For $n = 1$, $R_T = 0$; for $n >= 2$, optimizing at $eta = sqrt((8 ln n) / T) > 0$ yields $R_T <= sqrt((T / 2) ln n)$.
]

Both Hedge and Online Gradient Descent are instances of a unified geometric theory built on strongly convex regularizers (#part-ref(<oc-u1-def-strong-convexity>, [Part XIV, Chapter 1])) and Bregman divergences (#part-ref(<p14-cs-def-mirror>, [Part XIV, Extended Note 3])).

#theorem("Follow-the-Regularized-Leader (FTRL) and Online Mirror Descent (OMD)")[
  Let $R : K -> RR$ be a continuous regularizer that is $mu$-strongly convex with respect to a norm $||dot||$ (dual norm $||dot||_*$). Assume each $ell_t$ admits a subgradient $g_t in partial ell_t(x_t)$ with $||g_t||_* <= G$ for $t = 1, dots, T$, and fix $eta > 0$.
  + *(FTRL.)* The iterates $x_t := arg min_(x in K) (eta sum_(s = 1)^(t - 1) chevron.l g_s, x chevron.r + R(x))$ (well defined and unique by strong convexity) satisfy, for every $u in K$,
    $ sum_(t = 1)^T (ell_t(x_t) - ell_t(u)) <= sum_(t = 1)^T chevron.l g_t, x_t - u chevron.r <= frac(R(u) - R(x_1), eta) + frac(eta, 2 mu) sum_(t = 1)^T ||g_t||_*^2. $
  + *(OMD.)* Assume the iterates $x_1, dots, x_(T + 1)$ are points of differentiability of $R$ relative to the affine hull of $K$. This holds, for example, if $R$ extends differentiably to an open neighborhood of $K$ in that affine hull. At such a point $y$, define $D_R(x || y) := R(x) - R(y) - chevron.l nabla R(y), x - y chevron.r >= (mu / 2) ||x - y||^2$ for $x in K$. The *Online Mirror Descent* update is $x_(t + 1) := arg min_(x in K) (eta chevron.l g_t, x chevron.r + D_R(x || x_t))$. Then for every $u in K$,
    $ sum_(t = 1)^T (ell_t(x_t) - ell_t(u)) <= sum_(t = 1)^T chevron.l g_t, x_t - u chevron.r <= frac(D_R(u || x_1), eta) + frac(eta, 2 mu) sum_(t = 1)^T ||g_t||_*^2. $
  In particular, taking $K = Delta_n$ and negative entropy $R(x) = sum_(i = 1)^n x_i ln x_i$ ($1$-strongly convex in $ell_1$ by Pinsker's inequality, #part-ref(<p11-ig-thm-pinsker>, [Part XI, Extended Note 3])), FTRL and OMD initialized at the uniform distribution $x_1 = (1 / n, dots, 1 / n)$ both coincide with uniform Hedge (with $D_R(u || x_1) = R(u) - R(x_1) <= ln n$) and recover $O(G_infinity sqrt(T ln n))$ regret by tuning $eta$ to balance the two terms. A nonuniform interior initialization for OMD instead gives exponential weights with that prior.
] <p16-fgo-thm-ftrl-omd>

#proof[
  *(1) FTRL:* Define $Phi_t(x) := eta sum_(s = 1)^(t - 1) chevron.l g_s, x chevron.r + R(x)$, so $Phi_1(x) = R(x)$, $Phi_(t + 1)(x) = Phi_t(x) + eta chevron.l g_t, x chevron.r$, and $x_t = arg min_(x in K) Phi_t(x)$. Because $Phi_t$ is $mu$-strongly convex in $||dot||$ and minimized at $x_t in K$, for any $y in K$ and $theta in (0, 1)$ we have
  $ Phi_t(x_t) <= Phi_t((1 - theta) x_t + theta y) <= (1 - theta) Phi_t(x_t) + theta Phi_t(y) - frac(mu, 2) theta (1 - theta) ||y - x_t||^2; $
  rearranging, dividing by $theta$, and letting $theta arrow.b 0$ yields the gradient-free quadratic growth bound $Phi_t(y) - Phi_t(x_t) >= (mu / 2) ||y - x_t||^2$ (valid even when $x_t in partial K$). Applying this at $y = x_(t + 1)$ gives
  $
    eta chevron.l g_t, x_t chevron.r + Phi_t(x_t) - Phi_(t + 1)(x_(t + 1))
    = eta chevron.l g_t, x_t - x_(t + 1) chevron.r - (Phi_t(x_(t + 1)) - Phi_t(x_t))
    <= eta ||g_t||_* ||x_t - x_(t + 1)|| - frac(mu, 2) ||x_t - x_(t + 1)||^2
    <= frac(eta^2, 2 mu) ||g_t||_*^2,
  $
  where the final step applies Young's inequality $a b - (mu / 2) b^2 <= a^2 / (2 mu)$. Summing from $t = 1$ to $T$ telescopes $Phi_t(x_t) - Phi_(t + 1)(x_(t + 1))$ to $R(x_1) - Phi_(T + 1)(x_(T + 1))$. Since $x_(T + 1)$ minimizes $Phi_(T + 1)$ over $K$, we have $-Phi_(T + 1)(x_(T + 1)) >= -Phi_(T + 1)(u) = -eta sum_(t = 1)^T chevron.l g_t, u chevron.r - R(u)$ for every $u in K$. Substituting and dividing by $eta > 0$ yields the claimed FTRL bound.

  *(2) OMD:* First-order optimality for $x_(t + 1)$ and the Bregman three-point identity give, exactly as in #part-ref(<p14-cs-thm-mirror-regret>, [Part XIV, Extended Note 3]),
  $ eta chevron.l g_t, x_t - u chevron.r <= D_R(u || x_t) - D_R(u || x_(t + 1)) - D_R(x_(t + 1) || x_t) + eta chevron.l g_t, x_t - x_(t + 1) chevron.r. $
  Bounding $eta chevron.l g_t, x_t - x_(t + 1) chevron.r - D_R(x_(t + 1) || x_t) <= eta ||g_t||_* ||x_t - x_(t + 1)|| - (mu / 2) ||x_t - x_(t + 1)||^2 <= (eta^2 / (2 mu)) ||g_t||_*^2$, telescoping over $t = 1, dots, T$, and dropping $-D_R(u || x_(T + 1)) <= 0$ completes the proof.
]

In *multi-armed bandits*, the learner faces partial (*bandit*) feedback: at each round $t$ only the payoff of the single chosen arm $I_t in [K]$ is revealed, forcing an explicit exploration--exploitation tradeoff.

#definition("Stochastic and adversarial K-armed bandits")[
  In a *$K$-armed bandit* over horizon $T$, at each round $t = 1, dots, T$ the learner selects an arm $I_t in [K]$ and observes only the outcome of arm $I_t$.
  + *(Stochastic bandit.)* Arm $i$ generates i.i.d. rewards $X_(i, s) in [0, 1]$ with unknown mean $mu_i$, optimal mean $mu^* := max_i mu_i$, and *suboptimality gap* $Delta_i := mu^* - mu_i$. Letting $N_i(t) := sum_(s = 1)^t bold(1)_[I_s = i]$, the *pseudo-regret* is $overline(R)_T := T mu^* - EE[sum_(t = 1)^T mu_(I_t)] = sum_(i : Delta_i > 0) Delta_i EE[N_i(T)]$.
  + *(Adversarial bandit.)* An oblivious adversary fixes loss vectors $ell_1, dots, ell_T in [0, 1]^K$ beforehand; the learner observes $ell_(t, I_t)$ and seeks to minimize expected regret $EE[sum_(t = 1)^T ell_(t, I_t)] - min_(i in [K]) sum_(t = 1)^T ell_(t, i)$.
] <p16-fgo-def-bandits>

#theorem("UCB1 regret bound for stochastic bandits")[
  In a stochastic $K$-armed bandit with rewards in $[0, 1]$, the *Upper Confidence Bound (UCB1)* algorithm pulls each arm once for $t = 1, dots, K$, and for $t = K + 1, dots, T$ pulls
  $ I_t in arg max_(i in [K]) (hat(mu)_(i, N_i(t - 1)) + sqrt(frac(2 ln t, N_i(t - 1)))), $
  where $hat(mu)_(i, s) := (1 / s) sum_(r = 1)^s X_(i, r)$ is the empirical mean of arm $i$ after $s$ pulls. Then for all $T >= K$,
  $ overline(R)_T <= sum_(i : Delta_i > 0) (frac(8 ln T, Delta_i) + 2 Delta_i) = O(sum_(i : Delta_i > 0) frac(log T, Delta_i)), $
  and consequently the problem-independent bound $overline(R)_T <= 4 sqrt(2 K T ln T) + 2 K$ holds uniformly over all gap profiles.
] <p16-fgo-thm-ucb>

#proof[
  Fix an optimal arm $i^*$ ($mu_(i^*) = mu^*$) and any suboptimal arm $i$ ($Delta_i > 0$). Set $m_i := ceil((8 ln T) / Delta_i^2)$. Because arm $i$ can be pulled at most $m_i$ times while $N_i(t - 1) < m_i$, we have $N_i(T) <= m_i + sum_(t = K + 1)^T bold(1)_[I_t = i "and" N_i(t - 1) >= m_i]$.
  Suppose $I_t = i$ with $s := N_i(t - 1) >= m_i$ and $s^* := N_(i^*)(t - 1) in {1, dots, t - 1}$. By the UCB1 selection rule, $hat(mu)_(i, s) + sqrt((2 ln t) / s) >= hat(mu)_(i^*, s^*) + sqrt((2 ln t) / s^*)$. At least one of the following three inequalities must hold:
  + $hat(mu)_(i^*, s^*) + sqrt((2 ln t) / s^*) <= mu^*$,
  + $hat(mu)_(i, s) - sqrt((2 ln t) / s) >= mu_i$, or
  + $mu^* - mu_i < 2 sqrt((2 ln t) / s)$.
  Indeed, if all three fail then $hat(mu)_(i^*, s^*) + sqrt((2 ln t) / s^*) > mu^* = mu_i + Delta_i >= mu_i + 2 sqrt((2 ln t) / s) > hat(mu)_(i, s) + sqrt((2 ln t) / s)$, contradicting $I_t = i$. Moreover, since $s >= m_i >= (8 ln T) / Delta_i^2 >= (8 ln t) / Delta_i^2$, we have $2 sqrt((2 ln t) / s) <= Delta_i = mu^* - mu_i$, so event (3) is impossible.
  Taking a union bound over all deterministic pull counts $s^* in {1, dots, t - 1}$ for event (1) and $s in {m_i, dots, t - 1}$ for event (2), Hoeffding's inequality for $[0, 1]$-valued i.i.d. averages (#part-ref(<p11-hdp-thm-hoeffding-bernstein>, [Part XI, Extended Note 4])) bounds each single event by $exp(-2 s dot.c (2 ln t) / s) = t^(-4)$, yielding
  $ PP(I_t = i "and" N_i(t - 1) >= m_i) <= (t - 1) t^(-4) + (t - 1) t^(-4) <= 2 t^(-3). $
  Summing over $t = K + 1 >= 2$ to $T$ and using $sum_(t = 2)^infinity t^(-3) <= integral_1^infinity x^(-3) d x = 1 / 2$ gives $EE[N_i(T)] <= m_i + 1 <= (8 ln T) / Delta_i^2 + 2$. Multiplying by $Delta_i$ and summing over $i$ proves the instance-dependent bound. For the gap-free bound, fix $Delta := sqrt((8 K ln T) / T)$: arms with $Delta_i <= Delta$ contribute at most $Delta T$, while arms with $Delta_i > Delta$ contribute at most $(8 K ln T) / Delta + 2 K$, giving $4 sqrt(2 K T ln T) + 2 K$.
]

When rewards are chosen by an adversary rather than i.i.d. distributions, combining Hedge with *importance-weighted unbiased loss estimators* yields the minimax-optimal $O(sqrt(K T log K))$ rate (up to $sqrt(log K)$).

#theorem("EXP3 regret bound for adversarial bandits")[
  In an oblivious adversarial $K$-armed bandit with losses $ell_t in [0, 1]^K$, the *EXP3* algorithm initializes $w_(1, i) := 1$; at round $t$, plays $I_t tilde.op p_t$ where $p_(t, i) := w_(t, i) / W_t$ ($W_t := sum_(j = 1)^K w_(t, j)$), forms the unbiased importance-weighted estimator $hat(ell)_(t, i) := (ell_(t, i) / p_(t, i)) bold(1)_[I_t = i]$, and updates $w_(t + 1, i) := w_(t, i) exp(-eta hat(ell)_(t, i))$. For $K = 1$, regret is identically zero; for $K >= 2$, setting $eta := sqrt((2 ln K) / (K T)) > 0$ guarantees
  $ EE[sum_(t = 1)^T ell_(t, I_t)] - min_(i in [K]) sum_(t = 1)^T ell_(t, i) <= sqrt(2 K T ln K). $
] <p16-fgo-thm-exp3>

#proof[
  The case $K = 1$ is trivial, so assume $K >= 2$ (whence $eta > 0$). Inductively $w_(t, i) > 0$ and $p_(t, i) > 0$ for all $t, i$, so $hat(ell)_(t, i) >= 0$ is well defined. Conditioned on the history $cal(F)_(t - 1)$ up to round $t - 1$, $EE_t[hat(ell)_(t, i)] = p_(t, i) (ell_(t, i) / p_(t, i)) = ell_(t, i)$ and the local second moment cancels $p_(t, i)$ completely:
  $ EE_t[sum_(i = 1)^K p_(t, i) hat(ell)_(t, i)^2] = sum_(i = 1)^K p_(t, i) dot.c p_(t, i) frac(ell_(t, i)^2, p_(t, i)^2) = sum_(i = 1)^K ell_(t, i)^2 <= K. $
  Because $eta hat(ell)_(t, i) >= 0$, the elementary inequality $e^(-x) <= 1 - x + x^2 / 2$ (valid for all $x >= 0$, as $(1 - x + x^2 / 2 - e^(-x))'' = 1 - e^(-x) >= 0$) together with $ln(1 + z) <= z$ yields
  $
    ln frac(W_(t + 1), W_t) = ln sum_(i = 1)^K p_(t, i) e^(-eta hat(ell)_(t, i))
    <= ln (1 - eta sum_(i = 1)^K p_(t, i) hat(ell)_(t, i) + frac(eta^2, 2) sum_(i = 1)^K p_(t, i) hat(ell)_(t, i)^2)
    <= -eta ell_(t, I_t) + frac(eta^2, 2) sum_(i = 1)^K p_(t, i) hat(ell)_(t, i)^2,
  $
  where we used $sum_(i = 1)^K p_(t, i) hat(ell)_(t, i) = p_(t, I_t) (ell_(t, I_t) / p_(t, I_t)) = ell_(t, I_t)$. Telescoping from $t = 1$ to $T$ (with $W_1 = K$) and applying $ln W_(T + 1) >= ln w_(T + 1, i^*) = -eta sum_(t = 1)^T hat(ell)_(t, i^*)$ for any fixed arm $i^* in [K]$ gives
  $ sum_(t = 1)^T ell_(t, I_t) - sum_(t = 1)^T hat(ell)_(t, i^*) <= frac(ln K, eta) + frac(eta, 2) sum_(t = 1)^T sum_(i = 1)^K p_(t, i) hat(ell)_(t, i)^2. $
  Taking total expectation by the tower law yields $EE[sum_(t = 1)^T ell_(t, I_t)] - sum_(t = 1)^T ell_(t, i^*) <= (ln K) / eta + (eta K T) / 2$. Choosing $eta = sqrt((2 ln K) / (K T))$ gives $sqrt(2 K T ln K)$.
]

== Blackwell Approachability and Game-Theoretic Equilibrium Convergence <p16-fgo-sec-blackwell>

Generalizing scalar zero-sum games (#part-ref(<p14-cs-thm-sion>, [Part XIV, Extended Note 3])) to vector-valued payoffs leads to Blackwell's approachability theorem, which both subsumes no-regret learning and illuminates why decentralized learning converges to game-theoretic equilibria.

#definition("Vector-valued repeated game and approachability")[
  Let $cal(X) subset.eq RR^m$ and $cal(Y) subset.eq RR^n$ be nonempty compact convex action sets, and let $u : cal(X) times cal(Y) -> RR^d$ be a bilinear vector-valued payoff map bounded by $||u(x, y)||_2 <= B$ for all $(x, y) in cal(X) times cal(Y)$. At each round $t = 1, dots, T$, Player 1 chooses $x_t in cal(X)$ based on past history, Player 2 chooses $y_t in cal(Y)$, and the average payoff is $overline(u)_T := (1 / T) sum_(t = 1)^T u(x_t, y_t)$. A nonempty closed convex target set $S subset.eq RR^d$ is *approachable* by Player 1 if there exists a strategy for Player 1 such that, against every sequence of moves by Player 2,
  $ op("dist")_2(overline(u)_T, S) := min_(s in S) ||overline(u)_T - s||_2 -> 0 quad "as" T -> infinity. $
] <p16-fgo-def-blackwell>

#theorem("Blackwell\u{2019}s approachability theorem")[
  A nonempty closed convex set $S subset.eq RR^d$ is approachable by Player 1 if and only if it satisfies the *halfspace (responseability) condition*: for every $lambda in RR^d$,
  $ exists x in cal(X) quad forall y in cal(Y), quad chevron.l lambda, u(x, y) chevron.r <= sup_(s in S) chevron.l lambda, s chevron.r, $
  equivalently (by Sion's minimax theorem, #part-ref(<p14-cs-thm-sion>, [Part XIV, Extended Note 3])), for every $y in cal(Y)$ there exists $x in cal(X)$ with $u(x, y) in S$. Whenever this condition holds, Blackwell's projection strategy guarantees $op("dist")_2(overline(u)_T, S) <= 2 B / sqrt(T)$ for all $T >= 1$.
] <p16-fgo-thm-blackwell>

#proof[
  *(Equivalence of the two conditions.)* For fixed $y in cal(Y)$, the image $U(y) := { u(x, y) : x in cal(X) }$ is compact and convex. By the separating hyperplane theorem (#part-ref(<oc-u1-thm-separation>, [Part XIV, Chapter 1])), $U(y) inter S != emptyset$ if and only if $min_(x in cal(X)) chevron.l lambda, u(x, y) chevron.r <= sup_(s in S) chevron.l lambda, s chevron.r$ for every $lambda in RR^d$. Taking $max_(y in cal(Y))$ and applying Sion's minimax theorem to the bilinear function $(x, y) |-> chevron.l lambda, u(x, y) chevron.r$ exchanges $max_y min_x = min_x max_y$, establishing the equivalence.

  *(Necessity.)* Suppose the halfspace condition fails for some unit vector $lambda in RR^d$. By compactness of $cal(X)$, there exists $delta > 0$ such that $min_(x in cal(X)) max_(y in cal(Y)) chevron.l lambda, u(x, y) chevron.r >= sup_(s in S) chevron.l lambda, s chevron.r + delta$. By Sion's minimax theorem, there exists a fixed $y^* in cal(Y)$ with $chevron.l lambda, u(x, y^*) chevron.r >= sup_(s in S) chevron.l lambda, s chevron.r + delta$ for *every* $x in cal(X)$. If Player 2 plays $y_t = y^*$ at every round, then for every $s in S$, $||overline(u)_T - s||_2 >= chevron.l lambda, overline(u)_T - s chevron.r >= delta > 0$, so $S$ is not approachable.

  *(Sufficiency and rate.)* Assume the responseability condition holds, and replace $S$ by the bounded closed convex subset $S_B := S inter overline(B)_2(0, B)$. Because $||u(x, y)||_2 <= B$ for all $(x, y)$, we have $u(x, y) in S <==> u(x, y) in S_B$, so $S_B$ is nonempty and satisfies the same responseability condition, while $op("dist")_2(overline(u)_T, S) <= op("dist")_2(overline(u)_T, S_B)$.
  Define Player 1's *projection strategy*: choose $x_1 in cal(X)$ arbitrarily. After round $t >= 1$, let $p_t := Pi_(S_B)(overline(u)_t) = arg min_(s in S_B) ||overline(u)_t - s||_2$ be the unique Euclidean projection onto $S_B$. If $overline(u)_t in S_B$, choose $x_(t + 1) in cal(X)$ arbitrarily. If $overline(u)_t in.not S_B$, set $lambda_t := overline(u)_t - p_t != 0$. By the variational characterization of Euclidean projection onto a closed convex set (#part-ref(<oc-u1-thm-separation>, [Part XIV, Chapter 1])), $chevron.l lambda_t, s - p_t chevron.r <= 0$ for all $s in S_B$, so $sup_(s in S_B) chevron.l lambda_t, s chevron.r = chevron.l lambda_t, p_t chevron.r$. By the halfspace condition for $lambda_t$, pick $x_(t + 1) in cal(X)$ such that $chevron.l lambda_t, u(x_(t + 1), y) - p_t chevron.r <= 0$ for all $y in cal(Y)$.
  Let $D_t := op("dist")_2(overline(u)_t, S_B)^2 = ||overline(u)_t - p_t||_2^2$. Since $p_t in S_B subset.eq overline(B)_2(0, B)$ and $||u_(t + 1)||_2 <= B$, we have $||u_(t + 1) - p_t||_2 <= 2 B$, and similarly $D_1 <= 4 B^2$. Writing $overline(u)_(t + 1) = (t / (t + 1)) overline(u)_t + (1 / (t + 1)) u_(t + 1)$ and using $p_t in S_B$,
  $
    D_(t + 1) <= ||overline(u)_(t + 1) - p_t||_2^2
    = frac(t^2, (t + 1)^2) D_t + frac(2 t, (t + 1)^2) chevron.l overline(u)_t - p_t, u_(t + 1) - p_t chevron.r + frac(1, (t + 1)^2) ||u_(t + 1) - p_t||_2^2.
  $
  The cross term vanishes if $overline(u)_t in S_B$ and is $<= 0$ if $overline(u)_t in.not S_B$ by choice of $x_(t + 1)$. Multiplying by $(t + 1)^2$ gives $(t + 1)^2 D_(t + 1) <= t^2 D_t + 4 B^2$. By induction from $1^2 D_1 <= 4 B^2$, we obtain $T^2 D_T <= 4 B^2 T$, hence $op("dist")_2(overline(u)_T, S) <= sqrt(D_T) <= 2 B / sqrt(T)$.
]

No-regret learning is an immediate corollary of Blackwell approachability---and executing Blackwell's projection on the nonpositive orthant yields *external-regret matching* (the external-regret counterpart of Hart and Mas-Colell's internal-regret matching rule, cf. @p16-fgo-exer-internal-ce).

#proposition("Reduction of no-regret learning to Blackwell approachability (external-regret matching)")[
  Online linear optimization over $cal(X) = Delta_n$ against losses $ell_t in cal(Y) = [0, 1]^n$ reduces to approaching $S := RR_(<= 0)^n$ under the bilinear vector payoff $u(p, ell)_i := chevron.l p, ell chevron.r - ell_i$ ($i = 1, dots, n$). Blackwell's projection strategy plays proportional to positive cumulative external regrets:
  $ p_(t + 1, i) := frac((R_(t, i))_+, sum_(j = 1)^n (R_(t, j))_+) quad "where" quad R_(t, i) := sum_(tau = 1)^t (chevron.l p_tau, ell_tau chevron.r - ell_(tau, i)), $
  (or arbitrarily if all $R_(t, i) <= 0$), achieving external regret $R_T <= sqrt(n T)$ without requiring knowledge of the horizon $T$.
] <p16-fgo-prop-regret-blackwell>

#proof[
  For any $ell in [0, 1]^n$, choosing $i^* in arg min_i ell_i$ gives $u(e_(i^*), ell)_i = ell_(i^*) - ell_i <= 0$ for all $i$, so $u(e_(i^*), ell) in RR_(<= 0)^n = S$ and Blackwell's condition holds. Because $overline(u)_t = R_t / t$, the Euclidean projection of $overline(u)_t$ onto $RR_(<= 0)^n$ is the coordinatewise negative part, so the outward normal is $lambda_t = (R_t)_+ / t in RR_(>= 0)^n$ with $sup_(s in S) chevron.l lambda_t, s chevron.r = 0$. Setting $p_(t + 1) := (R_t)_+ / ||(R_t)_+||_1 in Delta_n$ satisfies, for every $ell in [0, 1]^n$,
  $ chevron.l (R_t)_+, u(p_(t + 1), ell) chevron.r = sum_(i = 1)^n (R_(t, i))_+ (chevron.l p_(t + 1), ell chevron.r - ell_i) = ||(R_t)_+||_1 chevron.l p_(t + 1), ell chevron.r - chevron.l (R_t)_+, ell chevron.r = 0. $
  Coordinatewise, $((a + b)_+)^2 <= (a_+ + b)^2$ for all $a, b in RR$ (trivial if $a + b <= 0$, and $0 < a + b <= a_+ + b$ otherwise). Applying this to $R_(t + 1) = R_t + u_(t + 1)$ with $||u_(t + 1)||_2^2 <= n$ gives
  $ ||(R_(t + 1))_+||_2^2 <= ||(R_t)_+ + u_(t + 1)||_2^2 = ||(R_t)_+||_2^2 + 2 chevron.l (R_t)_+, u_(t + 1) chevron.r + ||u_(t + 1)||_2^2 <= ||(R_t)_+||_2^2 + n. $
  Summing from $t = 0$ to $T - 1$ yields $||(R_T)_+||_2^2 <= n T$, and therefore $R_T = max_i R_(T, i) <= ||(R_T)_+||_2 <= sqrt(n T)$.
]

Finally, while computing a mixed Nash equilibrium of a general finite game is $"PPAD"$-complete (#part-ref(<p16-ag-def-ppad>, [Part XVI, Extended Note 6])), the joint time averages of decentralized no-regret learners approach the *Coarse Correlated Equilibrium* set in general games. In two-player zero-sum games the time-averaged marginals approach the Nash equilibrium set, with payoffs tending to the minimax value.

#theorem("No-regret dynamics converge to Coarse Correlated Equilibria and minimax value")[
  Consider a finite $k$-player normal-form game with strategy sets $S_1, dots, S_k$ and cost functions $c_i : S_1 times dots times S_k -> RR$ (#part-ref(<p16-ag-def-nash>, [Part XVI, Extended Note 6])). For $epsilon >= 0$, a joint distribution $sigma in Delta(S_1 times dots times S_k)$ is an *$epsilon$-Coarse Correlated Equilibrium ($epsilon$-CCE)* if for every player $i in [k]$ and every fixed deviation $s'_i in S_i$, $EE_(s tilde.op sigma)[c_i(s)] <= EE_(s tilde.op sigma)[c_i(s'_i, s_(-i))] + epsilon$.
  + *(General $k$-player games.)* If each player $i in [k]$ independently plays a mixed strategy $sigma_i^((t)) in Delta(S_i)$ at rounds $t = 1, dots, T$ against the expected cost vector $ell_i^((t))(s_i) := EE_(s_(-i) tilde.op sigma_(-i)^((t)))[c_i(s_i, s_(-i))]$ with external regret at most $R_T^((i))$, then the time-averaged empirical joint distribution $overline(sigma) := (1 / T) sum_(t = 1)^T (sigma_1^((t)) times dots times sigma_k^((t)))$ is an $epsilon$-CCE with $epsilon := max(0, max_i R_T^((i)) / T)$.
  + *(Two-player zero-sum games.)* Let $A in [-1, 1]^(m times n)$ be a zero-sum payoff matrix where Player 1 minimizes $x^T A y$ over $Delta_m$ and Player 2 maximizes $x^T A y$ over $Delta_n$. If both players run no-regret algorithms with nonnegative regret bounds $R_T^((1)), R_T^((2)) >= 0$, then the time-averaged marginals $overline(x) := (1 / T) sum_(t = 1)^T x_t$ and $overline(y) := (1 / T) sum_(t = 1)^T y_t$ satisfy
    $ v^* - epsilon <= min_(x in Delta_m) x^T A overline(y) <= overline(x)^T A overline(y) <= max_(y in Delta_n) overline(x)^T A y <= v^* + epsilon, $
    where $v^* := min_(x in Delta_m) max_(y in Delta_n) x^T A y = max_(y in Delta_n) min_(x in Delta_m) x^T A y$ is the minimax value and $epsilon := (R_T^((1)) + R_T^((2))) / T$. In particular, $(overline(x), overline(y))$ is an $epsilon$-Nash equilibrium (approaching the minimax value and the Nash equilibrium set as $epsilon -> 0$, even when the equilibrium is non-unique).
] <p16-fgo-thm-cce-minimax>

#proof[
  *(1)* Fix any player $i in [k]$ and any deviation $s'_i in S_i$. Letting $sigma^((t)) := sigma_1^((t)) times dots times sigma_k^((t))$, linearity of expectation gives
  $ EE_(s tilde.op overline(sigma))[c_i(s)] - EE_(s tilde.op overline(sigma))[c_i(s'_i, s_(-i))] = frac(1, T) sum_(t = 1)^T (chevron.l sigma_i^((t)), ell_i^((t)) chevron.r - ell_i^((t))(s'_i)) <= frac(R_T^((i)), T) <= epsilon, $
  which is precisely the definition of an $epsilon$-CCE.

  *(2)* Define $v_- := max_(y in Delta_n) min_(x in Delta_m) x^T A y <= min_(x in Delta_m) max_(y in Delta_n) x^T A y =: v_+$ and let $overline(v) := (1 / T) sum_(t = 1)^T x_t^T A y_t$. Player 1's regret bound against losses $A y_t$ yields, for every $x in Delta_m$, $overline(v) - x^T A overline(y) = (1 / T) sum_(t = 1)^T (x_t^T A y_t - x^T A y_t) <= R_T^((1)) / T$, so $overline(v) <= min_(x in Delta_m) x^T A overline(y) + R_T^((1)) / T$. Symmetrically, Player 2's regret bound as maximizer of $x_t^T A y$ yields, for every $y in Delta_n$, $overline(x)^T A y - overline(v) = (1 / T) sum_(t = 1)^T (x_t^T A y - x_t^T A y_t) <= R_T^((2)) / T$, so $max_(y in Delta_n) overline(x)^T A y - R_T^((2)) / T <= overline(v)$. Chaining the two bounds gives
  $ v_+ <= max_(y in Delta_n) overline(x)^T A y <= min_(x in Delta_m) x^T A overline(y) + epsilon <= v_- + epsilon. $
  Applying Hedge (@p16-fgo-thm-hedge) to the affine-rescaled $[0, 1]$-valued losses $tilde(ell)_t^((1)) := (A y_t + bold(1)) / 2$ and $tilde(ell)_t^((2)) := (bold(1) - A^T x_t) / 2$ (which rescales regrets by $2$) makes $epsilon = O(sqrt((ln(m n)) / T)) -> 0$ as $T -> infinity$, giving a constructive proof of von Neumann's minimax theorem $v_+ = v_- =: v^*$. Finally, since $min_(x in Delta_m) x^T A overline(y) <= v^* <= max_(y in Delta_n) overline(x)^T A y$, the chain immediately implies $max_y overline(x)^T A y <= v^* + epsilon$ and $min_x x^T A overline(y) >= v^* - epsilon$.
]

#remark("Equilibrium hierarchy, smoothness, and randomized play")[
  Every finite game obeys the inclusion chain $"PNE" subset.eq "MNE" subset.eq "CE" subset.eq "CCE"$, where $"CE"$ denotes Correlated Equilibria (@p16-fgo-exer-internal-ce); the inclusions are proper in general, though equalities can occur in individual games. Remarkably, Roughgarden's *smoothness framework* shows that smoothness-derived Price of Anarchy bounds such as the Roughgarden--Tardos $4 / 3$ bound (#part-ref(<p16-ag-thm-poa>, [Part XVI, Extended Note 6])) extend verbatim from Nash equilibria to *all* Coarse Correlated Equilibria: even when finding a Nash equilibrium is $"PPAD"$-hard, uncoupled no-regret learners still attain the same smoothness-derived welfare guarantee in time-average. Moreover, when players sample pure actions from $sigma_i^((t))$ (or in randomized Blackwell games), Azuma--Hoeffding martingale concentration transfers the convergence of realized empirical frequencies with $O(sqrt((log(2 / delta)) / T))$ error at probability $1 - delta$ for any fixed horizon $T$, and (via Borel--Cantelli) $O(sqrt((log T) / T))$ error almost surely; even Bernoulli sampling need not have $O(T^(-1 / 2))$ error almost surely.
] <p16-fgo-rem-smooth-poa>

#key-idea[
  A single continuous--combinatorial engine connects these four topics: *regularized online learning* (MWU / Hedge / FTRL / OMD) turns approximate oracle solves into fast optimization and equilibrium dynamics---driving electrical-flow max-flow via resistance reweighting (@p16-fgo-thm-ckmst), adversarial bandits via importance-weighted unbiased estimators (@p16-fgo-thm-exp3), and game-theoretic equilibrium convergence via Blackwell projection (@p16-fgo-thm-blackwell, @p16-fgo-thm-cce-minimax). Conversely, *fine-grained complexity* (@p16-fgo-thm-seth-ov, @p16-fgo-thm-apsp-equiv, @p16-fgo-thm-lcs-ed) charts the exact polynomial exponents where continuous and algebraic speedups encounter conditional complexity barriers.
] <p16-fgo-key-synthesis>

#reference-note[
  Fine-grained reductions (SETH, OV, 3SUM, APSP, LCS/Edit Distance) follow V. Vassilevska Williams, *On Some Fine-Grained Questions in Algorithms and Complexity* (ICM 2018), Williams (2005), Vassilevska Williams--Williams (2018), Backurs--Indyk (2015), Abboud--Backurs--Vassilevska Williams (2015), and Bringmann--K#("\u{00FC}")nnemann (2015). Electrical flows, Thomson's principle, spectral sparsification, and electrical/IPM max-flow follow D. A. Spielman, *Spectral and Algebraic Graph Theory*, Spielman--Srivastava (2011), Christiano--Kelner--M#("\u{0105}")dry--Spielman--Teng (2011), and Chen--Kyng--Liu--Peng--Probst Gutenberg--Sachdeva (2022). Online convex optimization, bandits, and Blackwell approachability follow E. Hazan, *Introduction to Online Convex Optimization*, T. Lattimore and C. Szepesv#("\u{00E1}")ri, *Bandit Algorithms*, N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Blackwell (1956), and T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory* (Lectures 17--18).
]

== Exercises <p16-fgo-sec-exercises>

#exercise("Graph diameter 2 vs. 3 is hard under OVH")[
  Given an OV instance consisting of lists $A, B$ of $n$ vectors in ${0, 1}^d$ with no all-zero vectors, form an undirected graph $G$ on the disjoint union of labeled vertex sets $V_A, V_D, V_B, {u_A, u_B}$ (of sizes $n, d, n, 2$, indexing $A$, $[d]$, and $B$ respectively) by adding edges $(v_a, v_j)$ iff $a_j = 1$, $(v_b, v_j)$ iff $b_j = 1$, $(u_A, u_B)$, $(u_A, x)$ for all $x in V_A union V_D$, and $(u_B, y)$ for all $y in V_B union V_D$. Prove that $G$ has diameter $3$ if there exists an orthogonal pair $(a, b) in A times B$, and diameter $2$ otherwise. Deduce that distinguishing diameter $2$ from $3$ in an $N$-vertex, $M$-edge graph (here $N = O(n + d)$ and $M = O(n d + n + d)$, so $M = N^(1 + o(1))$ when $d = n^(o(1))$) requires $M^(2 - o(1))$ time under OVH. Explain why a zero vector can be handled directly and why the construction yields $M = O(N log N)$ for the logarithmic-dimensional instances from SETH.
] <p16-fgo-exer-ov-diameter>

#exercise("Effective resistance metric and the cycle graph")[
  Let $G = (V, E, w)$ be a connected weighted graph.
  + Show that $sqrt(R_"eff"(u, v)) = ||(L^+)^(1 / 2) (e_u - e_v)||_2$ defines a Euclidean metric on $V$, and use Thomson's principle (@p16-fgo-thm-thomson) to show that $R_"eff"(u, v)$ itself satisfies the triangle inequality $R_"eff"(u, w) <= R_"eff"(u, v) + R_"eff"(v, w)$.
  + For the unweighted $n$-cycle $C_n$ ($w_e = 1$ for all $e$), compute $R_"eff"(e)$ directly for every edge $e$ by parallel-resistor combination and verify Foster's identity $sum_(e in E) R_"eff"(e) = n - 1$.
] <p16-fgo-exer-resistance-metric>

#exercise("Anytime regret via the doubling trick")[
  Suppose an online learning algorithm (such as Hedge or EXP3) configured for a horizon parameter $T'$ achieves regret at most $C sqrt(T')$ on every prefix of length $t <= T'$ (a full-horizon bound suffices if the loss class permits padding a partial epoch with zero losses without changing its regret). Consider the *doubling trick*, which runs the algorithm in consecutive epochs $j = 0, 1, 2, dots$ of length $T_j = 2^j$, restarting fresh at each epoch with horizon parameter $T_j$. Prove that for *every* unknown horizon $T >= 1$, the cumulative regret is at most $(2 + sqrt(2)) C sqrt(T)$.
] <p16-fgo-exer-doubling>

#exercise("Swap regret, Correlated Equilibria, and Blackwell approachability")[
  For online linear optimization over $Delta_n$ with losses $ell_t in [0, 1]^n$, define the *swap regret* $R_T^"swap" := max_(phi : [n] -> [n]) sum_(t = 1)^T sum_(i = 1)^n p_(t, i) (ell_(t, i) - ell_(t, phi(i)))$.
  + Prove that if every player in a finite $k$-player game attains $R_T^"swap" / T <= epsilon$, then the time-averaged joint distribution $overline(sigma)$ is an *$epsilon$-Correlated Equilibrium*: for every player $i$ and every strategy-modification map $phi_i : S_i -> S_i$, $EE_(s tilde.op overline(sigma))[c_i(s)] <= EE_(s tilde.op overline(sigma))[c_i(phi_i(s_i), s_(-i))] + epsilon$.
  + Define the matrix-valued payoff $U(p, ell)_(i, j) := p_i (ell_i - ell_j) in RR^(n times n)$ and target set $S := RR_(<= 0)^(n times n)$. Verify Blackwell's responseability condition for $S$ (hint: use the stationary distribution of the Markov chain induced by $lambda_(i, j) >= 0$), thereby obtaining a $O(n sqrt(T))$ swap-regret algorithm from @p16-fgo-thm-blackwell.
] <p16-fgo-exer-internal-ce>
