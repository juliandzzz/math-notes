#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide

= Extremal Combinatorics <dm-e-chapter>

Suppose you wish to choose as large a collection of subsets of ${1, dots, n}$ as possible such that no chosen subset is contained inside another---or build the densest network on $n$ servers without creating a single triangle. Intuition suggests picking all subsets of size $floor(n slash 2)$ in the first problem and dividing the servers into two halves with all cross-edges in the second. Could some clever, irregular mixing of sizes or edges beat those symmetric candidates?

Extremal combinatorics asks exactly how large a discrete structure can grow once a forbidden local pattern is excluded, and when the extremal configurations are forced to be rigid. A parallel question replaces one forbidden pattern by an unavoidable clash: if every connection between $N$ vertices is colored red or blue, how large must $N$ be before every coloring is forced to contain a monochromatic clique?

#prerequisites[
  - *Formal Part I & Part IV Core:* Partial orders, chains, and antichains from Part I, #part-ref(<co3-def-partial-order>, [Chapter 3, Relations and Orders])\; the finite pigeonhole principle from Part I, #part-ref(<co3-lem-pigeonhole>, [Chapter 4])\; and the finite-dimensional Cauchy--Schwarz inequality from Part IV, #part-ref(<co3-thm-cauchy-schwarz>, [Chapter 5, Linear Operators]).
  - *Formal Part XII Core:* Bijections, binomial coefficients, and double counting (@dm-c-sec-double-counting, @dm-c-lem-binom-sym); simple graphs, subgraphs, degrees, complete bipartite graphs, and the handshake identity (@dm-g-def-graph, @dm-g-def-subgraph, @dm-g-thm-handshake, @dm-g-def-bipartite, @dm-g-prop-coloring); and asymptotic notation (@dm-a-def-asymptotics).
  - *Informal intuition (for motivation only):* Visualizing subsets of $[n]$ ordered by inclusion as ranked layers, and visualizing edge colorings as competing subgraphs, motivate the proofs without replacing any formal step.
]

#reading-guide((
  ([Antichains, LYM and Sperner], [Jukna, *Extremal Combinatorics*, 2nd ed.], [#("\u{00A7}")1]),
  ([Forbidden subgraphs and Tur#("\u{00E1}")n's theorem], [Diestel, *Graph Theory*, 6th ed., Ch. 7; Jukna], [#("\u{00A7}")#("\u{00A7}")2--3]),
  ([Stability, supersaturation and Ramsey theory], [Jukna, *Extremal Combinatorics*], [#("\u{00A7}")#("\u{00A7}")3--4]),
))

== Extremal set systems <dm-e-sec-sets>

#recall("Chains, antichains, and double counting")[
  In a partially ordered set (#part-ref(<co3-def-partial-order>, [Part I, Chapter 3])), a *chain* is a pairwise comparable subset and an *antichain* is a pairwise incomparable subset. By @dm-c-sec-double-counting, counting one finite set of incidences in two ways turns structural exclusions into numerical bounds.
]

#definition("Set system and antichain")[
  A *set system* on a finite ground set $X$ is a family $cal(F) subset.eq cal(P)(X)$ of subsets of $X$. It is an *antichain* if no two distinct members are comparable by inclusion:
  $
    cal(F) "is an antichain" &<=> forall A, B in cal(F), space (A subset.eq B ==> A = B) \
      &<=> forall A, B in cal(F), space (A != B ==> A subset.eq.not B).
  $
  We write $[n] = {1, dots, n}$, with $[0] = emptyset$, and use $binom(n, k)$ for the number of $k$-element subsets of $[n]$.
] <dm-e-def-antichain>

Before proving the general bound, notice the subtlety between an inclusion-maximal antichain and a maximum-size one: picking a small set like ${1}$ blocks every subset containing $1$, shrinking the remaining available ranks.

#example("Middle rank versus a lopsided antichain on [4]")[
  On $[4]$, the middle-rank family of all $2$-element subsets has size $binom(4, 2) = 6$, and no $2$-subset contains another. By contrast, $cal(F) = {{1}, {2, 3, 4}}$ is an antichain of size $2$ that cannot be extended by any subset of $[4]$: any set containing $1$ contains ${1}$, and any set avoiding $1$ is contained in ${2, 3, 4}$. Weighting each $A in cal(F)$ by $1 slash binom(4, |A|)$ gives $6 dot 1 slash 6 = 1$ for the middle rank versus $1 slash 4 + 1 slash 4 = 1 slash 2 < 1$ for $cal(F)$.
] <dm-e-ex-antichain-lym>

The Lubell--Yamamoto--Meshalkin (LYM) inequality makes that $1 slash binom(n, |A|)$ budget exact by counting maximal chains passing through $cal(F)$.

#theorem("The LYM inequality")[
  Let $cal(F)$ be an antichain in $cal(P)([n])$, where $n >= 0$. Then
  $ sum_(A in cal(F)) frac(1, binom(n, |A|)) <= 1 . $
] <dm-e-thm-lym>

*Proof strategy.* Double-count pairs $(A, C)$ where $A in cal(F)$ lies on a maximal chain $C$ in $cal(P)([n])$. An antichain can meet each of the $n!$ maximal chains at most once, while each $A$ of size $k$ belongs to $k! (n - k)!$ maximal chains.

#proof[
  A *maximal chain* in $cal(P)([n])$ is a chain $emptyset = C_0 subset C_1 subset dots subset C_n = [n]$ containing exactly one set of each size $0, 1, dots, n$. Such a chain is specified by the order in which the $n$ elements are added, so there are $n!$ maximal chains (for $n = 0$, the single chain $(emptyset)$ has count $0! = 1$). For a fixed set $A$ of size $k$, exactly $k! (n - k)!$ maximal chains contain $A$: order the elements of $A$ in the first $k$ additions and the remaining $n - k$ elements in the last $n - k$ additions.

  Count pairs $(A, C)$ with $A in cal(F)$ and $C$ a maximal chain containing $A$. Because $cal(F)$ is an antichain, no chain can contain two distinct members of $cal(F)$, so each of the $n!$ maximal chains contributes at most $1$ pair. Counting instead by $A$ gives
  $ sum_(A in cal(F)) |A|! (n - |A|)! <= n! . $
  Dividing by $n!$ and using $|A|! (n - |A|)! slash n! = 1 slash binom(n, |A|)$ proves the inequality.
]

#theorem("Sperner's theorem")[
  If $cal(F)$ is an antichain in $cal(P)([n])$, then
  $ |cal(F)| <= binom(n, floor(n slash 2)) . $
  This bound is attained by the family of all subsets of size $floor(n slash 2)$.
] <dm-e-thm-sperner>

#proof[
  The binomial coefficients $binom(n, k)$ are maximized at the middle rank: the consecutive ratio $binom(n, k + 1) slash binom(n, k) = (n - k) slash (k + 1)$ is at least $1$ for $k < floor(n slash 2)$ and at most $1$ for $k >= floor(n slash 2)$. Hence $binom(n, |A|) <= binom(n, floor(n slash 2))$ for every $A in cal(F)$, so every summand in @dm-e-thm-lym is at least $1 slash binom(n, floor(n slash 2))$. Therefore
  $
    frac(|cal(F)|, binom(n, floor(n slash 2)))
    &<= sum_(A in cal(F)) frac(1, binom(n, |A|))
    <= 1 .
  $
  The family of all $floor(n slash 2)$-subsets is an antichain of size $binom(n, floor(n slash 2))$, proving sharpness. When $n$ is odd, $floor(n slash 2)$ and $ceil(n slash 2)$ yield equal rank sizes, so either middle rank is extremal.
]

The LYM inequality is strictly stronger than Sperner's cardinality bound because it charges each set $A$ according to its rank share $1 slash binom(n, |A|)$: choosing sets from small ranks spends a larger fraction of maximal chains and leaves less room at other ranks. Restricting all members to size at most $k <= floor(n slash 2)$ immediately tightens the maximum size from $binom(n, floor(n slash 2))$ to $binom(n, k)$ (@dm-e-exer-lym).

== Extremal graph theory <dm-e-sec-graphs>

We now apply the same extremal viewpoint---upper bound plus sharp construction---to simple graphs avoiding a fixed subgraph $H$.

#definition("Forbidden subgraph and extremal number")[
  All graphs in this chapter are finite and simple. Let $H$ be a fixed finite simple graph with at least one edge. A graph $G$ is *$H$-free* if it contains no subgraph isomorphic to $H$ (subgraphs need not be induced), and for $n >= 0$ the *extremal number* $"ex"(n, H)$ is the maximum edge count over all $n$-vertex $H$-free simple graphs:
  $
    G "is" H"-free" &<=> not exists G' subset.eq G, space G' tilde.equiv H, \
    "ex"(n, H) &= max {|E(G)| : |V(G)| = n "and" G "is" H"-free"}.
  $
] <dm-e-def-ex>

The edgeless graph on $n$ vertices is $H$-free, and there are only finitely many simple graphs on those labeled vertices, so $"ex"(n, H)$ is always attained. Notice that omitting inducedness matters: a complete graph $K_n$ is $C_4$-free as an *induced* subgraph, yet contains many $C_4$ subgraphs as soon as $n >= 4$. Proving $"ex"(n, H) = M$ requires both an upper bound valid for every $H$-free graph and an explicit $H$-free construction with $M$ edges.

#example("Triangle-free graphs on 5 and 6 vertices")[
  On $n = 5$ vertices, $K_5$ has $10$ edges and many triangles, while the $5$-cycle $C_5$ is triangle-free with $5$ edges (and is not bipartite). The complete bipartite graph $K_(2, 3)$ is also triangle-free---every edge crosses between its two parts, so every cycle has even length---and has $2 dot 3 = 6$ edges, beating $C_5$. On $n = 6$ vertices, $K_(3, 3)$ is triangle-free with $3 dot 3 = 9$ edges; adding a single edge inside either part immediately creates $3$ triangles.
] <dm-e-ex-mantel-small>

#recall("Handshake lemma and Cauchy\u{2013}Schwarz")[
  By @dm-g-thm-handshake, $sum_(v in V(G)) d(v) = 2 |E(G)|$. By the Cauchy--Schwarz inequality (#part-ref(<co3-thm-cauchy-schwarz>, [Part IV, Chapter 5])) applied to $(d(v))_(v in V)$ and $(1)_(v in V)$, we have $n sum_(v in V) d(v)^2 >= (sum_(v in V) d(v))^2$.
]

#theorem("Mantel's theorem")[
  For every $n >= 0$,
  $ "ex"(n, K_3) = floor(n^2 slash 4) . $
] <dm-e-thm-mantel>

*Proof strategy.* Triangle-freeness forbids any edge $u v$ from having a common neighbor, so $d(u) + d(v) <= n$. Summing this bound over all $m$ edges converts into $sum_v d(v)^2 <= n m$, which Cauchy--Schwarz bounds below by $4 m^2 slash n$.

#proof[
  The empty graph establishes the claim when $n = 0$. Let $n >= 1$, let $G$ be a triangle-free graph on $n$ vertices with $m = |E(G)|$, and assume $m > 0$ (the case $m = 0$ is immediate). For every edge $u v in E(G)$, the neighborhoods $N(u)$ and $N(v)$ are disjoint, since any $w in N(u) inter N(v)$ would form a triangle $u v w$. Thus $d(u) + d(v) <= n$.

  Summing over all $m$ edges, each vertex $v$ appears as an endpoint in exactly $d(v)$ edges and therefore contributes $d(v)$ exactly $d(v)$ times:
  $
    sum_(v in V(G)) d(v)^2
    &= sum_(u v in E(G)) (d(u) + d(v))
    <= n m .
  $
  By Cauchy--Schwarz and the handshake identity,
  $
    sum_(v in V(G)) d(v)^2 >= frac((sum_(v in V(G)) d(v))^2, n) = frac(4 m^2, n) ,
  $
  so $4 m^2 slash n <= n m$. Since $m > 0$, dividing by $m$ gives $m <= n^2 slash 4$, and integrality of $m$ yields $m <= floor(n^2 slash 4)$.

  Conversely, the complete bipartite graph $K_(floor(n slash 2), ceil(n slash 2))$ has no odd cycles (@dm-g-thm-odd-cycle), hence no triangles, and has $floor(n slash 2) ceil(n slash 2) = floor(n^2 slash 4)$ edges, attaining the bound.
]

The sole step using triangle-freeness is $N(u) inter N(v) = emptyset$ for every edge $u v$. Replacing $0$ by $|N(u) inter N(v)|$ when $m > floor(n^2 slash 4)$ turns the same inequality into triangle supersaturation (@dm-e-thm-supersaturation), while replacing $K_3$ by $K_(r + 1)$ generalizes balanced bipartite graphs to balanced complete $r$-partite graphs.

== Tur#("\u{00E1}")n-type bounds, stability and supersaturation <dm-e-sec-turan>

#definition("Complete r-partite graph and Tur\u{00E1}n graph")[
  For $r >= 1$, a graph $G$ is *complete $r$-partite* if $V(G)$ admits a partition into $r$ (possibly empty) pairwise disjoint sets $V_1, dots, V_r$ such that two vertices are adjacent if and only if they belong to different parts:
  $
    G "is complete" r"-partite" &<=> exists (V_1, dots, V_r), \
      &(V(G) = union.big_(i = 1)^r V_i and forall 1 <= i < j <= r, space V_i inter V_j = emptyset) \
      &and forall u, v in V(G), space (u ~ v <=> exists i != j, space (u in V_i and v in V_j)).
  $
  The *Tur#("\u{00E1}")n graph* $T_r (n)$ is the complete $r$-partite graph on $n$ vertices whose part sizes are as equal as possible: writing $n = q r + s$ with $0 <= s < r$, it has $s$ parts of size $q + 1$ and $r - s$ parts of size $q$.
] <dm-e-def-turan-graph>

Every complete $r$-partite graph is $K_(r + 1)$-free by the pigeonhole principle: any $r + 1$ vertices must put two in the same independent part. Conversely, Tur#("\u{00E1}")n's theorem asserts that no $K_(r + 1)$-free graph on $n$ vertices has more edges than $T_r (n)$.

#example("Constructing and counting edges in T_3(7)")[
  To forbid $K_4$ ($r = 3$) on $n = 7$ vertices, divide $7 = 2 dot 3 + 1$, giving $s = 1$ part of size $3$ and $r - s = 2$ parts of size $2$. Every pair of vertices in distinct parts is joined, yielding
  $ |E(T_3(7))| = 3 dot 2 + 3 dot 2 + 2 dot 2 = 16 $
  edges, equivalently $(7^2 - (3^2 + 2^2 + 2^2)) slash 2 = (49 - 17) slash 2 = 16$. This exceeds the Mantel triangle-free maximum $floor(49 slash 4) = 12$ ($K_(3, 4)$), while staying below $binom(7, 2) = 21$.
] <dm-e-ex-turan-example>

#theorem("Tur\u{00E1}n's theorem")[
  Let $r >= 1$ and $n >= 0$. If $G$ is a simple graph on $n$ vertices with no $K_(r + 1)$ subgraph, then
  $
    |E(G)|
    &<= |E(T_r (n))|
    = frac(1, 2) (n^2 - ((r - s) q^2 + s (q + 1)^2)) ,
  $
  where $n = q r + s$ and $0 <= s < r$. The bound is attained by the Tur#("\u{00E1}")n graph $T_r (n)$. In particular, $|E(T_2(n))| = floor(n^2 slash 4)$, recovering Mantel's theorem.
] <dm-e-thm-turan>

#proof-sketch[
  The standard proof uses *Zykov symmetrization*. Whenever two nonadjacent vertices $x$ and $y$ have $d(x) <= d(y)$, deleting $x$'s edges and cloning $y$'s neighborhood onto $x$ does not decrease $|E(G)|$ and creates no $K_(r + 1)$: any clique containing $x$ after cloning uses only neighbors of $y$, so replacing $x$ with $y$ recovers a $K_(r + 1)$ that was already present.

  The omitted step is the finite convergence argument showing that symmetrization steps can be ordered to terminate at a complete multipartite graph (where nonadjacency, including equality, is an equivalence relation; see Jukna, *Extremal Combinatorics*, 2nd ed., or Diestel, *Graph Theory*, 6th ed., Ch. 7). Let $k$ be the number of nonempty parts at termination. Choosing one vertex from each nonempty part gives a clique, so $k <= r$. If $k < min(r, n)$, splitting a part of size at least $2$ increases edges, and if two parts differ by at least $2$ in size, moving one vertex from the larger part ($a$) to the smaller ($b$) adds $(a - 1) - b >= 1$ edges. Thus the resulting complete multipartite graph can be changed into the balanced graph $T_r (n)$ without decreasing its edge count. The balanced graph has edge count $(n^2 - sum_(i=1)^r a_i^2) slash 2$, where the $a_i$ are its part sizes, including any empty parts.
]

Tur#("\u{00E1}")n's theorem pins down $"ex"(n, K_(r + 1))$ exactly for every finite $n$, with asymptotic edge density $(1 - 1 slash r + o(1)) binom(n, 2)$ as $n -> infinity$. For an arbitrary forbidden graph $H$, the Erd#("\u{0151}")s--Stone theorem shows that the leading quadratic density depends only on the chromatic number $chi(H)$ (@dm-g-prop-coloring)---falling to $o(n^2)$ when $H$ is bipartite ($chi(H) = 2$, $r = 1$).

#reference-note[
  *Erd#("\u{0151}")s--Stone theorem (quoted, not proved).* If $H$ is a fixed finite simple graph with at least one edge and chromatic number $chi(H) = r + 1$ for $r >= 1$, then as $n -> infinity$,
  $ "ex"(n, H) = (1 - 1 slash r + o(1)) binom(n, 2) . $
  Thus the leading quadratic density of the largest $H$-free graph depends only on $chi(H)$. For $H = K_(r + 1)$, Tur#("\u{00E1}")n's theorem gives the exact finite-$n$ maximum rather than just the asymptotic leading term. See Jukna, *Extremal Combinatorics*, 2nd ed., and Diestel, *Graph Theory*, 6th ed., Ch. 7.
] <dm-e-ref-erdos-stone>

What happens right around Mantel's threshold $floor(n^2 slash 4)$? Below the threshold, *stability* says that a triangle-free graph with nearly $n^2 slash 4$ edges cannot look arbitrary: for every $epsilon > 0$, there exist $delta > 0$ and $n_0$ such that for all $n >= n_0$, any triangle-free $n$-vertex graph with at least $(1 slash 4 - delta) n^2$ edges can be made into a balanced complete bipartite graph by editing at most $epsilon n^2$ edges. Above the threshold, *supersaturation* shows that exceeding Mantel's bound by $epsilon n^2$ edges forces not merely one triangle, but $Omega(n^3)$ triangles.

#theorem("A triangle supersaturation bound")[
  Let $G$ be a simple graph on $n >= 1$ vertices with $m$ edges and $t$ triangles. Then
  $ t >= frac(m (4 m - n^2), 3 n) . $
  In particular, if $m >= (1 slash 4 + epsilon) n^2$ for some $epsilon > 0$, then $t >= (epsilon slash 3) n^3$.
] <dm-e-thm-supersaturation>

*Proof strategy.* Refine Mantel's inequality $d(u) + d(v) <= n$ by adding the exact overlap $|N(u) inter N(v)|$ on the right, then sum over all edges so each triangle is counted three times.

#proof[
  For every edge $u v$, let $c_(u v) = |N(u) inter N(v)|$ be the number of common neighbors. Since $N(u) union N(v) subset.eq V(G)$, inclusion--exclusion for two sets gives
  $
    d(u) + d(v)
    &= |N(u) union N(v)| + c_(u v)
    <= n + c_(u v) .
  $
  Summing over all $m$ edges, each triangle $u v w$ contributes $1$ to $c_(u v)$, $c_(v w)$, and $c_(w u)$, so $sum_(u v in E(G)) c_(u v) = 3 t$. Hence
  $
    sum_(v in V(G)) d(v)^2
    &= sum_(u v in E(G)) (d(u) + d(v))
    <= n m + 3 t .
  $
  Combining this with Cauchy--Schwarz ($sum_v d(v)^2 >= 4 m^2 slash n$) yields $4 m^2 slash n <= n m + 3 t$, and rearranging gives $t >= m (4 m - n^2) slash (3 n)$. If $m >= (1 slash 4 + epsilon) n^2$, then $4 m - n^2 >= 4 epsilon n^2$ and $m >= n^2 slash 4$, so $t >= (n^2 slash 4) dot 4 epsilon n^2 slash (3 n) = (epsilon slash 3) n^3$.
]

#example("Supersaturation just above Mantel's threshold")[
  On $n = 6$ vertices, $K_(3, 3)$ has $m = 9$ edges and $t = 0$ triangles, matching the bound $9 (36 - 36) slash 18 = 0$. Adding a single edge inside one of the $3$-vertex parts raises $m$ to $10$, and @dm-e-thm-supersaturation guarantees at least $10 (40 - 36) slash 18 = 20 slash 9 > 2$ triangles, so $t >= 3$. Indeed, the new edge forms a triangle with each of the $3$ vertices in the opposite part, yielding exactly $3$ triangles.
] <dm-e-ex-supersaturation>

#reference-note[
  *Triangle stability theorem (quoted, not proved).* The near-extremal stability statement above explains why a triangle-free graph close to the Mantel edge maximum must closely resemble a balanced complete bipartite graph. Precise dependence of $delta$ on $epsilon$ and the proof are omitted; see Jukna, *Extremal Combinatorics*, 2nd ed.
] <dm-e-ref-stability>

== Ramsey theory <dm-e-sec-ramsey>

Instead of forbidding one clique while allowing arbitrarily many edges, suppose every edge of the complete graph $K_N$ is colored either red or blue. Can a large enough $K_N$ avoid *both* a red $K_s$ and a blue $K_t$?

#definition("Graph Ramsey number")[
  For positive integers $s, t$, the *Ramsey number* $R(s, t)$ is the least positive integer $N$ such that every red--blue coloring of the edges of $K_N$ contains either a red $K_s$ or a blue $K_t$:
  $
    &R(s, t) = min {N >= 1 : forall c : E(K_N) -> {"red", "blue"}, \
    &quad (exists S subset.eq [N], space (|S| = s and forall u, v in S, space (u != v ==> c({u, v}) = "red"))) \
    &quad or (exists T subset.eq [N], space (|T| = t and forall u, v in T, space (u != v ==> c({u, v}) = "blue")))}.
  $
  (A monochromatic $K_1$ is present on any nonempty vertex set, so $R(1, t) = R(s, 1) = 1$.) Equivalently, identifying red edges with edges of a graph $G$ and blue edges with non-edges, $R(s, t)$ is the least $N$ such that every $N$-vertex graph contains a clique of size $s$ or an independent set of size $t$.
] <dm-e-def-ramsey>

Before computing $R(3, 3)$, note that the existence of $R(s, t)$ as a finite number is not obvious from the definition; it is proved simultaneously with the recursive upper bound below.

#theorem("Ramsey recurrence")[
  For all positive integers $s, t$, $R(s, t)$ is finite, with $R(1, t) = R(s, 1) = 1$ and $R(2, t) = t$. For $s, t >= 2$,
  $ R(s, t) <= R(s - 1, t) + R(s, t - 1) . $
] <dm-e-thm-ramsey-rec>

#proof[
  For $t >= 2$, $R(2, t) = t$: in any coloring of $K_t$, either some edge is red (giving a red $K_2$) or all edges are blue (giving a blue $K_t$), whereas an all-blue $K_(t - 1)$ avoids both. Now induct on $s + t$, with boundary cases $s = 1$ or $t = 1$ immediate. For $s, t >= 2$, set $a = R(s - 1, t)$ and $b = R(s, t - 1)$, finite by induction, and consider any red--blue coloring of $K_(a + b)$.

  Fix a vertex $v$; its remaining $a + b - 1$ incident edges split into red edges and blue edges. By the pigeonhole principle (@dm-c-thm-pigeonhole), either $v$ has at least $a$ red neighbors or it has at least $b$ blue neighbors. If $v$ has at least $a$ red neighbors, the induced coloring on $a$ of them contains a red $K_(s - 1)$ (which together with $v$ forms a red $K_s$) or a blue $K_t$. Symmetrically, if $v$ has at least $b$ blue neighbors, $b$ of them contain either a red $K_s$ or a blue $K_(t - 1)$ (which together with $v$ forms a blue $K_t$). Thus every coloring of $K_(a + b)$ contains one of the target cliques, proving finiteness and the recurrence.
]

#theorem("The small Ramsey number R(3, 3)")[
  $ R(3, 3) = 6 . $
] <dm-e-thm-r33>

#proof[
  @dm-e-thm-ramsey-rec gives $R(3, 3) <= R(2, 3) + R(3, 2) = 3 + 3 = 6$. For the lower bound, arrange the $5$ vertices of $K_5$ around a pentagon, color the $5$ perimeter edges red, and color the $5$ inner diagonal edges blue. The red subgraph is $C_5$ and the blue subgraph is also $C_5$; neither contains a triangle, so $R(3, 3) > 5$. Hence $R(3, 3) = 6$.
]

#example("Tightness at R(3, 3) versus strict inequality at R(3, 4)")[
  At $R(3, 3)$, the recurrence bound $3 + 3 = 6$ is exact because any vertex in $K_6$ has $5$ neighbors and must have at least $3$ of one color. For $R(3, 4)$, the recurrence gives $R(3, 4) <= R(2, 4) + R(3, 3) = 4 + 6 = 10$, whereas in fact $R(3, 4) = 9$:
  - *Upper bound ($R(3, 4) <= 9$):* In any red--blue coloring of $K_9$ avoiding both a red $K_3$ and a blue $K_4$, every vertex has at most $3$ red neighbors (otherwise $R(2, 4) = 4$ forces a red $K_2$ with $v$, making a red $K_3$, or a blue $K_4$) and at most $5$ blue neighbors (otherwise $R(3, 3) = 6$ forces a red $K_3$ or a blue $K_3$ with $v$, making a blue $K_4$). Since $d_R (v) + d_B (v) = 8$, every vertex must have red degree $d_R (v) = 3$, giving red degree sum $9 dot 3 = 27$---odd, contradicting the handshake lemma (@dm-g-thm-handshake).
  - *Lower bound ($R(3, 4) > 8$):* Label $V(K_8)$ by $ZZ slash 8 ZZ$, color the $8$-cycle edges ${i, i + 1}$ and the $4$ antipodal diameters ${i, i + 4}$ red, and color the remaining edges blue. The red graph has no triangle (no three cyclic steps in ${+1, -1, 4}$ sum to $0$ modulo $8$). Any $4$-vertex independent set of $C_8$ must pick one vertex from each disjoint pair ${0, 1}, {2, 3}, {4, 5}, {6, 7}$ without adjacent picks, leaving only the two alternating sets ${0, 2, 4, 6}$ and ${1, 3, 5, 7}$; each contains antipodal red edges ($0 4$ and $1 5$), so the blue graph contains no $K_4$. Thus $R(3, 4) = 9$.
] <dm-e-ex-ramsey-small>

#theorem("General diagonal Ramsey bounds")[
  For every integer $k >= 2$,
  $
    floor(2^((k - 1) slash 2))
    &< R(k, k) \
    &<= binom(2 k - 2, k - 1)
    < 4^(k - 1) .
  $
] <dm-e-thm-ramsey-bounds>

*Proof strategy.* Induct on $s + t$ using Pascal's identity (@dm-c-lem-pascal) for the binomial upper bound. For the lower bound, count all $2^(binom(N, 2))$ edge colorings of $K_N$ and show that the total number of colorings containing at least one monochromatic $K_k$ is strictly less than $2^(binom(N, 2))$.

#proof[
  We first prove $R(s, t) <= binom(s + t - 2, s - 1)$ by induction on $s + t$. When $s = 1$ or $t = 1$, $R(1, t) = 1 = binom(t - 1, 0)$ and $R(s, 1) = 1 = binom(s - 1, s - 1)$. For $s, t >= 2$, @dm-e-thm-ramsey-rec and Pascal's identity (@dm-c-lem-pascal) give
  $
    R(s, t)
    <= binom(s + t - 3, s - 2) + binom(s + t - 3, s - 1)
    = binom(s + t - 2, s - 1) .
  $
  Setting $s = t = k$ gives $R(k, k) <= binom(2 k - 2, k - 1)$. Since $binom(2 k - 2, k - 1)$ is strictly one middle term of $sum_(j=0)^(2k-2) binom(2 k - 2, j) = 2^(2 k - 2) = 4^(k - 1)$ (for $k >= 2$, other terms like $binom(2 k - 2, 0) = 1$ are positive), the final strict inequality holds.

  For the lower bound, set $N = floor(2^((k - 1) slash 2))$. When $k = 2$, $N = 1 < 2 = R(2, 2)$; when $k >= 3$ and $N < k$, no $K_k$ exists in $K_N$, so $R(k, k) > N$ immediately. Assume $k >= 3$ and $N >= k$. There are $2^(binom(N, 2))$ red--blue edge colorings of $K_N$. For any fixed $k$-element vertex subset $S subset.eq [N]$, there are $2$ ways to color all $binom(k, 2)$ edges of $S$ the same color (all red or all blue), and $2^(binom(N, 2) - binom(k, 2))$ ways to color the remaining edges. Summing over all $binom(N, k)$ subsets $S$, the number of colorings containing at least one monochromatic $K_k$ is at most
  $
    2 binom(N, k) dot 2^(binom(N, 2) - binom(k, 2))
    &<= 2 dot frac(N^k, k!) dot 2^(-k (k - 1) slash 2) dot 2^(binom(N, 2)) \
    &<= frac(2, k!) dot (N dot 2^(-(k - 1) slash 2))^k dot 2^(binom(N, 2))
    <= frac(2, k!) dot 2^(binom(N, 2)) < 2^(binom(N, 2)) ,
  $
  because $N <= 2^((k - 1) slash 2)$ and $k! >= 6 > 2$ for $k >= 3$. Hence strictly fewer than all $2^(binom(N, 2))$ colorings contain a monochromatic $K_k$, so at least one coloring avoids both a red $K_k$ and a blue $K_k$, proving $R(k, k) > N$.
]

Dividing the bad-coloring count above by $2^(binom(N, 2))$ expresses the exact same bound as the expected number of monochromatic $K_k$'s under a uniformly random edge coloring---an example of the *first-moment method* developed systematically in @dm-p-chapter. As $k -> infinity$, @dm-e-thm-ramsey-bounds pins the exponential base of $R(k, k)$ between $sqrt(2)$ and $4$ (with Stirling's formula @dm-a-thm-stirling sharpening the upper bound to $O(4^k slash sqrt(k))$), while the nonconstructive lower bound leaves open how to exhibit an explicit graph on $floor(2^((k - 1) slash 2))$ vertices with no $K_k$ or independent set of size $k$.

== Connections and outlook <dm-e-sec-connections>

Returning to the opening questions, double counting over maximal chains settles Sperner's antichain problem at the middle binomial rank, while neighborhood-disjointness plus Cauchy--Schwarz settles Mantel's triangle-free threshold at the balanced bipartite graph $K_(floor(n slash 2), ceil(n slash 2))$. Across the chapter, exact counting tools from Chapters 1 and 3 join structural graph bounds from Chapter 2; conversely, the nonconstructive counting lower bound for $R(k, k)$ sets the stage for @dm-p-chapter, where replacing global counts by expectation, variance, and local dependency graphs isolates existence proofs in full generality.

#key-idea[
  To determine an extremal threshold, prove a matching upper bound by double counting incidences (chains in LYM, vertex degrees in Mantel and supersaturation) or local symmetrization (Tur#("\u{00E1}")n), and exhibit a symmetric construction attaining equality. When explicit extremal constructions fail, counting bad configurations over all $2^(binom(N, 2))$ colorings still yields exponential lower bounds such as $R(k, k) > floor(2^((k - 1) slash 2))$.
]

#reference-note[
  This chapter uses Stasys Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed. (Springer, 2011), and Reinhard Diestel, *Graph Theory*, 6th ed., Ch. 7. The Tur#("\u{00E1}")n symmetrization convergence step, the Erd#("\u{0151}")s--Stone asymptotic theorem, and the triangle-stability statement are explicitly marked as cited results or omitted steps; the LYM, Sperner, Mantel, triangle-supersaturation, and Ramsey arguments are proved in full.
] <dm-e-ref-sources>

== Exercises <dm-e-sec-exercises>

#exercise("A maximal antichain need not be maximum")[
  In $cal(P)([4])$, consider $cal(F) = {{1}, {2, 3, 4}}$. Prove that it is an antichain and is maximal under inclusion among antichains: no further subset of $[4]$ can be added. Compare its size with the maximum given by Sperner's theorem.
] <dm-e-exer-maximal>

#exercise("A restricted-rank LYM bound")[
  Let $n >= 1$, and let $cal(F)$ be an antichain in $cal(P)([n])$ whose members all have size at most $k$, where $0 <= k <= floor(n slash 2)$. Use the LYM inequality and the monotonicity of $binom(n, j)$ for $j <= floor(n slash 2)$ to show $|cal(F)| <= binom(n, k)$. Give an example attaining the bound.
] <dm-e-exer-lym>

#exercise("Mantel at a concrete order")[
  Determine $"ex"(17, K_3)$ and give a triangle-free graph attaining it. State the two part sizes and the degrees of vertices in each part.
] <dm-e-exer-mantel>

#exercise("A Tur\u{00E1}n number")[
  Compute $"ex"(10, K_4)$ from Tur#("\u{00E1}")n's theorem. Give the balanced part sizes and verify the edge count directly by summing the products of pairs of distinct part sizes.
] <dm-e-exer-turan>

#exercise("Count triangles above the Mantel threshold")[
  Let $G$ be a simple graph on $n >= 1$ vertices with $m$ edges and $t$ triangles. Reproduce the common-neighbor double count in the proof of the supersaturation bound. If $m >= (1 slash 4 + epsilon) n^2$, show explicitly that $t >= (epsilon slash 3) n^3$.
] <dm-e-exer-supersat>

#exercise("Ramsey recurrence and coloring")[
  Prove $R(2, t) = t$ directly from the definition. Then use the recurrence to show $R(3, 4) <= 10$. Explain why an upper bound from the recurrence alone does not prove equality.
] <dm-e-exer-ramsey>

#exercise("The probabilistic lower-bound method")[
  In the random two-coloring argument for $R(k, k)$, calculate the expected number of monochromatic $K_k$'s from first principles. Identify exactly where the expectation-below-one argument is used, and explain why the candidate clique events need not be mutually independent.
] <dm-e-exer-probability>
