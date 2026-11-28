#import "/notes/common/template.typ": definition, theorem, proposition, lemma, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide

= Random Graphs and Thresholds <dm-rg-chapter>

Imagine building an $n$-vertex network by flipping a biased coin independently for each of the $binom(n, 2)$ pairs, keeping each edge with probability $p = p(n)$. When $p = c slash n$, Chebyshev's inequality shows that the total edge count concentrates tightly around $c n slash 2$ for every $c > 0$. Yet the global topology shifts dramatically across $c = 1$: below $c = 1$, all connected components have size $O(log n)$, whereas above $c = 1$ a single giant component spans a positive fraction of all vertices---while hundreds of vertices simultaneously remain isolated until $p$ reaches $(log n) slash n$.

Why does edge-count concentration miss these structural phase transitions, and how do moments identify the exact threshold functions $p_c (n)$ where triangles appear, a giant component emerges, and the last isolated vertex disappears?

#prerequisites[
  - *Formal Part XII Core:* Falling factorials $(n)_v$ (@dm-c-def-perm); graphs, subgraphs, components, and automorphisms (@dm-g-def-graph, @dm-g-def-connected, @dm-g-def-hom, @dm-g-def-subgraph); asymptotic notation and the uniform binomial bound (@dm-a-def-asymptotics, @dm-a-lem-binomial-bound); and finite probability spaces, linearity of expectation, Boole's union bound, Markov's inequality, variance, the second-moment inequality, and Chebyshev's inequality (@dm-p-def-space, @dm-p-lem-linearity, @dm-p-thm-union-bound, @dm-p-thm-markov, @dm-p-def-variance, @dm-p-thm-second-moment, @dm-p-thm-chebyshev).
  - *Formal Part XI Core:* Independence of finite collections of events and random variables from Part XI, #part-ref(<ps-u1-def-independence>, [Chapter 1, Probability and Random Variables]).
  - *Informal intuition (for motivation only):* Poisson limits and branching-process exploration heuristics guide intuition for critical windows and are never substituted for Core proofs.
]

#reading-guide((
  ([The binomial random graph], [Bollob#("\u{00E1}")s, *Random Graphs*, 2nd ed., Ch. 2], [#("\u{00A7}")1]),
  ([Subgraph counts and threshold functions], [Bollob#("\u{00E1}")s, Ch. 4; Janson--#("\u{0141}")uczak--Ruci#("\u{0144}")ski, *Random Graphs*], [#("\u{00A7}")#("\u{00A7}")2--3]),
  ([Connectivity and the giant component], [Bollob#("\u{00E1}")s, Chs. 5--6], [#("\u{00A7}")4]),
))

== The binomial model <dm-rg-sec-model>

#definition("The binomial random graph model")[
  Fix a labeled vertex set $[n]$ ($n >= 1$) and a probability $0 <= p <= 1$. The *binomial random graph* $G(n, p)$ is the finite probability space on all $2^(binom(n, 2))$ simple graphs with vertex set $[n]$ in which each unordered pair ${u, v}$ is included independently as an edge with probability $p$; each graph $G$ on $[n]$ receives probability
  $
    P(G(n, p) = G) = p^(|E(G)|) (1 - p)^(binom(n, 2) - |E(G)|).
  $
] <dm-rg-def-model>

At the boundary, $p = 0$ puts all probability on the edgeless graph and $p = 1$ puts all probability on $K_n$. Whenever the event of having exactly $m$ edges has positive probability, conditioning $G(n, p)$ on that event yields the uniform *Erd#("\u{0151}")s--R#("\u{00E9}")nyi model* $G(n, m)$ among all $binom(binom(n, 2), m)$ graphs with $m$ edges. In $G(n, m)$ with $0 < m < binom(n, 2)$, distinct edge indicators are negatively correlated rather than independent; at the two endpoints the indicators are deterministic.

#example("Hand-checking G(3, p) and G(4, 1/2)")[
  On $n = 3$ vertices, there are $binom(3, 2) = 3$ pairs and $2^3 = 8$ labeled graphs. In $G(3, p)$, a triangle occurs with probability $p^3$, a spanning $2$-edge path occurs with probability $3 p^2 (1 - p)$ (three choices of the missing edge), and connectedness holds whenever at least $2$ edges appear, with probability $3 p^2 (1 - p) + p^3$. At $p = 1 slash 2$, each of the $8$ graphs has probability $1 slash 8$, giving $E[|E|] = 3 slash 2$ and connectedness probability $4 slash 8 = 1 slash 2$.
] <dm-rg-ex-small-model>

Writing $X = |E(G(n, p))|$ as a sum of $binom(n, 2)$ independent Bernoulli indicators shows how edge counts concentrate around their mean whenever $n^2 p -> infinity$.

#proposition("Concentration of the edge count")[
  Let $X = |E(G(n, p))|$ in $G(n, p)$. Then $E[X] = p binom(n, 2)$ and $"Var"(X) = p (1 - p) binom(n, 2)$. Consequently, if $n^2 p -> infinity$ and $epsilon > 0$ is fixed, then as $n -> infinity$,
  $ P(|X - E[X]| >= epsilon E[X]) -> 0 . $
] <dm-rg-prop-edge-concentration>

#proof[
  Write $X = sum_e 1_e$ over the $N = binom(n, 2)$ unordered vertex pairs $e$. Each indicator has $E[1_e] = p$ and $"Var"(1_e) = E[1_e^2] - (E[1_e])^2 = p - p^2 = p (1 - p)$. By linearity of expectation (@dm-p-lem-linearity), $E[X] = N p$. For distinct pairs $e != e'$, independence gives $E[1_e 1_(e')] = p^2 = E[1_e] E[1_(e')]$, so all cross-terms cancel in
  $
    "Var"(X)
    &= E[X^2] - (E[X])^2 \
    &= sum_e (E[1_e] - p^2) + sum_(e != e') (E[1_e 1_(e')] - p^2) \
    &= N p (1 - p) .
  $
  Applying Chebyshev's inequality (@dm-p-thm-chebyshev) with $t = epsilon E[X]$ (for $E[X] > 0$) yields
  $
    P(|X - E[X]| >= epsilon E[X])
    <= frac("Var"(X), epsilon^2 (E[X])^2)
    = frac(1 - p, epsilon^2 binom(n, 2) p) -> 0
  $
  as $n^2 p -> infinity$.
]

Edge-count concentration alone misses structural transitions: at $p = c slash n$, $E[X] tilde.op c n slash 2$ concentrates smoothly for every $c > 0$, even though the component structure jumps qualitatively at $c = 1$. To detect specific subgraphs $H$, we first compute their expected copy count.

#lemma("Expected number of fixed subgraphs")[
  Let $H$ be a fixed finite graph with $v$ vertices, $e$ edges, and automorphism group of size $a$. If $N_H$ counts (not necessarily induced) copies of $H$ in $G(n, p)$, then
  $ E[N_H] = frac((n)_v, a) dot p^e , $
  where $(n)_v = n (n - 1) dots.c (n - v + 1)$ counts injections of $V(H)$ into $[n]$.
] <dm-rg-lem-subgraph-count>

#proof[
  Two injections $f_1, f_2 : V(H) -> [n]$ determine the exact same subgraph copy of $H$ in $K_n$ if and only if $f_2 = f_1 compose sigma$ for some automorphism $sigma$ of $H$. Hence the $(n)_v$ injections partition into $(n)_v slash a$ distinct candidate copies of $H$ on $[n]$. Each candidate copy is present in $G(n, p)$ precisely when all $e$ of its edges appear (non-edges of $H$ are unconstrained), which occurs with probability $p^e$ by edge independence. Summing the indicators of all candidate copies via @dm-p-lem-linearity yields $E[N_H] = ((n)_v slash a) p^e$.
]

#example("Expected triangles")[
  For $H = K_3$, we have $v = 3$, $e = 3$, and $a = 3! = 6$, so $G(n, p)$ contains an expected $(n)_3 p^3 slash 6$ triangles. As $n -> infinity$, at $p = n^(-1)$ this expectation tends to $1 slash 6$, identifying $n^(-1)$ as the candidate threshold scale; at $p = n^(-2 slash 3)$ it grows as $Theta(n)$. Expectation alone does not prove a probability limit; @dm-rg-thm-subgraph-threshold below proves that triangles appear with high probability whenever $n p -> infinity$.
] <dm-rg-ex-triangles>

== Threshold functions <dm-rg-sec-thresholds>

#recall("First-moment and second-moment criteria")[
  By @dm-p-thm-markov, a nonnegative integer-valued variable $X$ satisfies $P(X >= 1) <= E[X]$, so $E[X] -> 0$ forces $P(X = 0) -> 1$. By @dm-p-thm-second-moment, $P(X > 0) >= (E[X])^2 slash E[X^2]$ whenever $E[X^2] > 0$, so proving $"Var"(X) = o((E[X])^2)$ forces $P(X > 0) -> 1$.
]

To formalize asymptotic transitions in $G(n, p)$ as $n -> infinity$, we isolate increasing properties, high-probability statements, and threshold functions.

#definition("Monotone property, high probability, and threshold function")[
  A *graph property* $cal(P)$ is a family of graphs closed under isomorphism; it is *increasing* (or *monotone*) if adding edges preserves membership. A sequence of events $(cal(E)_n)_(n >= 1)$ in $G(n, p(n))$ holds *with high probability* (abbreviated *whp*) if $lim_(n -> infinity) P(cal(E)_n) = 1$:
  $
    cal(P) "is a graph property" &<=> forall G tilde.equiv H, space (G in cal(P) ==> H in cal(P)), \
    cal(P) "is increasing" &<=> forall G subset.eq H, \
      &quad ((V(G) = V(H) and G in cal(P)) ==> H in cal(P)), \
    (cal(E)_n) "holds whp" &<=> lim_(n -> infinity) P(cal(E)_n) = 1.
  $
  A positive sequence $p_c (n)$ is a *threshold function* for an increasing property $cal(P)$ if, as $n -> infinity$, both the $0$-statement and $1$-statement hold:
  $
    p(n) slash p_c (n) -> 0 &==> lim_(n -> infinity) P(G(n, p(n)) in cal(P)) = 0, \
    p(n) slash p_c (n) -> infinity &==> lim_(n -> infinity) P(G(n, p(n)) in cal(P)) = 1.
  $
] <dm-rg-def-threshold>

Multiplying a threshold function by a positive constant leaves both statements unchanged: if $p_c (n)$ is a threshold function, so is $5 p_c (n)$. The $1$-statement is vacuous unless the scale tends to zero. By contrast, a *sharp threshold* narrows the $0$-to-$1$ jump to $(1 - epsilon) p_c (n)$ versus $(1 + epsilon) p_c (n)$ (or an even tighter additive window, as for connectivity in @dm-rg-sec-connectivity).

#definition("Maximum subgraph density")[
  For a finite graph $H$ with at least one edge, its *maximum subgraph density* is
  $ m(H) = max_(J subset.eq H, space e(J) > 0) frac(e(J), v(J)) , $
  where the maximum runs over all subgraphs $J$ of $H$ with $e(J) = |E(J)| > 0$ and $v(J) = |V(J)|$.
] <dm-rg-def-density>

Why does $m(H)$ govern appearance instead of the global ratio $e(H) slash v(H)$? Because containing $H$ requires containing every subgraph $J subset.eq H$; if $H$ attaches a sparse tail onto a dense core $J$, the sparser global expectation $n^(v(H)) p^(e(H))$ can already diverge while $G(n, p)$ does not yet contain a single copy of the bottleneck $J$!

#example("An unbalanced graph whose dense core delays appearance")[
  Let $H$ consist of $K_4$ ($4$ vertices, $6$ edges) together with a $3$-edge path attached to one vertex of $K_4$, so $v(H) = 7$ and $e(H) = 9$. The whole-graph density is $9 slash 7 < 3 slash 2$, whereas the subgraph $J = K_4$ has density $6 slash 4 = 3 slash 2$. At $p = n^(-7 slash 9 + 0.05)$, we have $n^7 p^9 -> infinity$, yet
  $
    E[N_(K_4)] <= n^4 p^6 = n^(4 - 6(7 slash 9 - 0.05)) = n^(-2 slash 3 + 0.3) -> 0 ,
  $
  so whp no $K_4$ (and hence no $H$) exists!
] <dm-rg-ex-unbalanced>

#theorem("Threshold for a fixed subgraph")[
  Let $H$ be a fixed finite graph with at least one edge, and let $m(H)$ be its maximum subgraph density (@dm-rg-def-density). The increasing property that $G(n, p)$ contains a copy of $H$ has threshold function $p_c (n) = n^(-1 slash m(H))$.
] <dm-rg-thm-subgraph-threshold>

#proof-sketch[
  *Lower regime ($0$-statement, proved in full).* Suppose $p slash n^(-1 slash m(H)) -> 0$. Choose a subgraph $J subset.eq H$ attaining $m(H) = e(J) slash v(J)$. Because any copy of $H$ contains a copy of $J$, Markov's inequality (@dm-p-thm-markov) and @dm-rg-lem-subgraph-count give
  $
    P(G(n, p) supset.eq H)
    <= P(N_J >= 1)
    <= E[N_J]
    <= n^(v(J)) p^(e(J))
    = (n p^(m(H)))^(v(J)) -> 0 ,
  $
  since $n p^(m(H)) = (p slash n^(-1 slash m(H)))^(m(H)) -> 0$.

  *Upper regime ($1$-statement, omitted variance bound).* When $p slash n^(-1 slash m(H)) -> infinity$, one applies the second-moment inequality (@dm-p-thm-second-moment) to $N_H$: write $N_H = sum_i I_i$ over all candidate copies $H_i$, expand $"Var"(N_H) = sum_(i, j) (E[I_i I_j] - E[I_i] E[I_j])$, and note that pairs sharing no edges have zero covariance. Overlapping pairs sharing a subgraph $K = H_i inter H_j$ with $e(K) >= 1$ contribute $O(n^(2 v(H) - v(K)) p^(2 e(H) - e(K)))$, which is $o((E[N_H])^2)$ because $e(K) slash v(K) <= m(H)$ forces $n^(v(K)) p^(e(K)) -> infinity$. See Bollob#("\u{00E1}")s, *Random Graphs*, 2nd ed., Ch. 4, or Janson--#("\u{0141}")uczak--Ruci#("\u{0144}")ski, *Random Graphs*, Ch. 3, for the complete overlap accounting.
]

#example("Three subgraph scales")[
  For a triangle, $m(K_3) = 1$, giving threshold $p_c (n) = n^(-1)$. For a four-cycle, $m(C_4) = 1$, so the threshold is also $n^(-1)$. For $K_4$, $m(K_4) = 3 slash 2$, so the threshold is $n^(-2 slash 3)$. Each of these three graphs is *balanced* ($m(H) = e(H) slash v(H)$), whereas adding a pendant edge to $K_4$ keeps $m(H) = 3 slash 2$ while lowering $e(H) slash v(H)$ to $7 slash 5$.
] <dm-rg-ex-scales>

== Isolated vertices and connectivity <dm-rg-sec-connectivity>

Even after small subgraphs appear, $G(n, p)$ remains disconnected as long as isolated vertices persist. Write $I$ for the number of isolated vertices in $G(n, p)$. Each vertex $v in [n]$ is isolated precisely when all $n - 1$ incident pairs are absent, which happens with probability $(1 - p)^(n - 1)$; hence by linearity,
$ E[I] = n (1 - p)^(n - 1) . $
Using $1 - p approx e^(-p)$ for small $p$, setting $p = (log n + c) slash n$ yields $E[I] -> e^(-c)$ as $n -> infinity$, pinpointing $p = (log n) slash n$ as the exact window where the last isolated vertices disappear.

#theorem("Connectivity threshold")[
  Let $p = (log n + c_n) slash n$ (clamped to $[0, 1]$). If $c_n -> +infinity$, then $G(n, p)$ is connected whp; if $c_n -> -infinity$ and $p >= 0$, then $G(n, p)$ is connected with probability tending to $0$. For fixed real $c$, let $"Conn"_n$ denote the set of connected graphs on $[n]$; then
  $ P(G(n, (log n + c) slash n) in "Conn"_n) -> exp(-e^(-c)) . $
] <dm-rg-thm-connectivity-threshold>

#proof-sketch[
  *Upper regime ($c_n -> +infinity$, proved in full).* Since connectedness is increasing, it suffices to prove the result after replacing $c_n$ by $min(c_n, log n)$. The resulting $c_n$ still tends to $+infinity$, and for all large $n$ the resulting $p = (log n + c_n) slash n$ lies in $[0, 1]$ without clamping. Any disconnected graph on $[n]$ has a connected component $S$ of size $k$ with $1 <= k <= floor(n slash 2)$, which has zero edges to $[n] without S$. Let $q_k$ be the probability that such a set $S$ of size $k$ exists. By Boole's union bound (@dm-p-thm-union-bound) and $1 - p <= e^(-p)$:
  - For $1 <= k <= floor(sqrt(n))$, using $binom(n, k) <= n^k$ and $n - k >= n - sqrt(n)$,
    $
      q_k #pdf-math-align <= binom(n, k) (1 - p)^(k (n - k)) #pdf-math-break
      #pdf-math-align <= (n exp(-(1 - n^(-1 slash 2)) (log n + c_n)))^k #pdf-math-break
      #pdf-math-align = (n^(n^(-1 slash 2)) exp(-(1 - n^(-1 slash 2)) c_n))^k .
    $
    Because $n^(n^(-1 slash 2)) -> 1$ and $c_n -> +infinity$, the base is less than $e^(-c_n slash 2) < 1 slash 2$ for all large $n$, so
    $
      sum_(k = 1)^(floor(sqrt(n))) q_k <= sum_(k >= 1) e^(-k c_n slash 2) -> 0 .
    $
  - For $floor(sqrt(n)) < k <= floor(n slash 2)$, @dm-a-lem-binomial-bound gives $binom(n, k) <= (e n slash k)^k$ and $n - k >= n slash 2$, so using $log k >= (1 slash 2) log n$ yields $e n slash k <= e sqrt(n)$ and
    $
      q_k #pdf-math-align <= ((e n slash k) e^(-p (n - k)))^k #pdf-math-break
      #pdf-math-align <= (e sqrt(n) exp(-(log n + c_n) slash 2))^k #pdf-math-break
      #pdf-math-align = (e exp(-c_n slash 2))^k .
    $
    Since $e exp(-c_n slash 2) < 1 slash 2$ for large $n$, $sum_(k > sqrt(n))^(floor(n slash 2)) q_k -> 0$ as well.
  Thus
  $
    P(G(n, p) in.not "Conn"_n) <= sum_(k = 1)^(floor(n slash 2)) q_k -> 0 .
  $

  *Lower regime and critical window (omitted Poisson and component estimates).* When $c_n -> -infinity$, $E[I] -> infinity$; a second-moment estimate on $I$ (checking pairs of vertices share only $1$ potential edge, as in @dm-rg-exer-isolates) shows $I >= 1$ whp, forcing disconnectedness. At fixed $c$, the crude cut union bound $binom(n, k) (1 - p)^(k (n - k))$ without internal connectedness fails to vanish even at $k = 2$, where it tends to $e^(-2 c) slash 2$ because pairs of isolated vertices are also counted. Requiring each $k$-set $S$ to be connected (for instance by summing over its $k^(k - 2)$ candidate spanning trees, adding a factor $k^(k - 2) p^(k - 1)$) restores decay across $2 <= k <= floor(n slash 2)$, making connectivity asymptotically equivalent to $I = 0$, while joint factorial moments show $I$ converges in distribution to a Poisson($e^(-c)$) variable whose probability of being $0$ is $exp(-e^(-c))$. See Bollob#("\u{00E1}")s, *Random Graphs*, 2nd ed., Ch. 5.
]

Far below $p = (log n) slash n$, at the constant-expected-degree scale $p = c slash n$, a graph cannot yet be connected---yet a macroscopic component still emerges as soon as $c$ crosses $1$.

#theorem("Giant-component transition")[
  Let $c > 0$ be fixed and let $L_1$ be the size of the largest component of $G(n, c slash n)$. For $c < 1$, $L_1 = O(log n)$ whp. For $c > 1$, there is a unique giant component of size $(rho(c) + o(1)) n$ whp, while all other components have size $O(log n)$, where $rho(c) > 0$ is the unique positive solution of
  $ rho(c) = 1 - exp(-c rho(c)) . $
] <dm-rg-thm-giant-component>

#proof-sketch[
  Exploring a component breadth-first from a uniformly chosen vertex encounters a binomial number of new neighbors at each step, approximated locally by a Poisson($c$) Galton--Watson branching process whose extinction probability $q$ satisfies $q = exp(-c (1 - q))$. For $c < 1$, the branching process is subcritical ($q = 1$), and exponential tail bounds on total explored size combined with a union bound over all $n$ starting vertices yield $L_1 = O(log n)$ whp. For $c > 1$, $q < 1$ gives survival fraction $rho(c) = 1 - q$, and a two-round "sprinkling" argument merges all linear-size explored components into a single giant component. Full proofs are in Bollob#("\u{00E1}")s, *Random Graphs*, 2nd ed., Ch. 6.
]

#example("Giant component coexisting with isolated vertices at p = 2 / n")[
  Set $n = 1000$ and $p = 2 slash n = 0.002$ ($c = 2 > 1$). The survival equation $rho = 1 - e^(-2 rho)$ solves numerically to $rho(2) approx 0.797$, so $G(n, 2 slash n)$ typically contains a giant component of roughly $800$ vertices. Simultaneously, the expected number of isolated vertices is $1000 (1 - 0.002)^999 approx 1000 e^(-2) approx 135$: roughly $13.5\%$ of all vertices remain completely isolated! The scale for the disappearance of isolated vertices is $(log n) slash n approx 0.0069$, a factor of $(log n) slash 2$ above $2 slash n$. At that central value the probability of having no isolated vertices tends to $e^(-1)$ as $n$ grows; they disappear whp when $n p - log n -> +infinity$.
] <dm-rg-ex-coexistence>

#remark("What a threshold does not say")[
  A threshold function locates the coarse transition scale but does not specify exact probabilities inside the critical window. The connectivity scale $(log n) slash n$ is a sharp transition with an explicit additive shift $c slash n$ and limiting probability $exp(-e^(-c))$, whereas the fixed-subgraph threshold $n^(-1 slash m(H))$ in @dm-rg-thm-subgraph-threshold identifies only the coarse exponent. Monotonicity alone never determines a threshold location.
]

Returning to the opening paradox, edge-count concentration fails to detect phase transitions because global edge density smooths out local bottlenecks: fixed subgraphs wait for their densest subgraph $J subset.eq H$, component sizes leap when expected degree crosses $1$, and global connectivity waits until degree $(log n) slash n$ clears the last isolated vertices. Chapter 8 shifts from random edge ensembles to deterministic graphs, showing how Laplacian eigenvalues certify cut expansion and connectivity without probability.

#key-idea[
  In $G(n, p)$, first-moment bounds identify candidate threshold scales and prove $0$-statements, while second-moment, factorial-moment, and cut union-bound arguments turn those predictions into $1$-statements whp. Always distinguish a subgraph's densest core $m(H)$ from its global ratio, and separate local giant-component emergence ($p = 1 slash n$) from global connectivity ($p = (log n) slash n$).
]

#reference-note[
  B#("\u{00E9}")la Bollob#("\u{00E1}")s, *Random Graphs*, 2nd ed. (Cambridge University Press, 2001), Chs. 2 and 4--6, is the main source for the binomial model, subgraph thresholds, components, and connectivity. Svante Janson, Tomasz #("\u{0141}")uczak, and Andrzej Ruci#("\u{0144}")ski, *Random Graphs* (Wiley, 2000), gives a systematic complementary treatment of subgraph counts and variance methods. This chapter proves edge concentration, expected subgraph counts, the $0$-statement of @dm-rg-thm-subgraph-threshold, and the $c_n -> +infinity$ upper regime of @dm-rg-thm-connectivity-threshold, while marking the second-moment overlap bound, Poisson isolation limit, and branching-process giant-component analysis as cited steps.
]

== Exercises <dm-rg-sec-exercises>

#exercise("Edge and triangle counts")[
  In $G(n, p)$ let $X$ count edges and $Y$ count triangles. Compute $E[X]$, $"Var"(X)$, and $E[Y]$. For $p = n^(-1)$, evaluate the limiting expectation of $Y$. Explain why this expectation is not itself a proof that a triangle occurs with probability $1 slash 6$.
] <dm-rg-exer-counts>

#exercise("A fixed-subgraph threshold")[
  Compute $m(H)$ for a path on four vertices, a triangle, and $K_4$. Use the threshold theorem to state the three appearance scales. For the path, compare the density of the whole graph with that of its two-edge subgraph.
] <dm-rg-exer-subgraphs>

#exercise("Isolated vertices")[
  (a) Derive $E[I] = n (1 - p)^(n - 1)$. (b) If $p = (log n + c) slash n$ for fixed $c$, show directly that $E[I] -> e^(-c)$. (c) Explain why $E[I] -> 0$ implies there are no isolated vertices with high probability, and why $E[I] -> infinity$ alone does not imply that an isolated vertex exists with high probability.
] <dm-rg-exer-isolates>

#exercise("Two transitions")[
  Compare the scales $1 slash n$ and $(log n) slash n$ for the giant-component and connectivity transitions. Give a graph-theoretic reason that a giant component can coexist with many isolated vertices.
] <dm-rg-exer-transitions>
