#import "/notes/common/template.typ": definition, theorem, proposition, lemma, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide

= Advanced Treewidth and Graph Decompositions <dm-tw-chapter>

Chapter 2 defined treewidth as the minimum width of a tree decomposition and showed that trees with at least one edge have treewidth $1$ (the singleton tree has treewidth $0$) while complete graphs $K_n$ have treewidth $n - 1$. Given an arbitrary graph $G$, however, three algorithmic and structural questions remain open: how can we decompose $G$ into small pieces to support divide-and-conquer recursion, how do we construct tree decompositions systematically from vertex orderings and normalize them for dynamic programming, and how can we *certify* that no decomposition of width at most $k$ exists without checking every tree?

This chapter answers all three questions via three dual viewpoints: weighted balanced separators from decomposition centroids, vertex elimination orderings and nice bag interfaces, and touching connected subgraphs called brambles.

#prerequisites[
  - *Formal Part XII Core:* Simple graphs, trees, subgraphs, paths, cycles, and minors (@dm-g-def-graph, @dm-g-def-tree, @dm-g-def-subgraph, @dm-g-def-minor); tree decompositions, adhesion sets, width, minor monotonicity, and the Helly property of subtrees of a tree (@dm-g-def-treedecomp, @dm-g-def-treewidth, @dm-g-prop-tw-minor, @dm-g-example-tw).
  - *Formal Part I Core:* Natural-number and strong induction from Part I, #part-ref(<co5-thm-induction>, [Chapter 5, Induction, Recursion and Types]).
  - *Informal intuition (for motivation only):* Divide-and-conquer recursion trees and dynamic-programming tables motivate the decomposition normal forms and recurrences.
]

#reading-guide((
  ([Tree decompositions and treewidth], [Diestel, *Graph Theory*, 6th ed., #("\u{00A7}")#("\u{00A7}")12.3--12.4], [#("\u{00A7}")#("\u{00A7}")1--2]),
  ([Elimination orders and chordal completion], [Bodlaender, "A Tourist Guide through Treewidth" (1993)], [#("\u{00A7}")2]),
  ([Dynamic programming and bramble duality], [Bodlaender (1993); Diestel, #("\u{00A7}")#("\u{00A7}")12.3--12.4], [#("\u{00A7}")#("\u{00A7}")3--4]),
))

== Separators from a decomposition <dm-tw-sec-separators>

#recall("Tree decompositions, adhesion sets, and Helly property")[
  By @dm-g-def-treedecomp, a tree decomposition $(T, (B_t)_(t in V(T)))$ covers every vertex (T1) and edge (T2), and each vertex $v in V(G)$ occurs on a connected subtree $T_v = {t in V(T) : v in B_t}$ (T3). Its width is $max_t |B_t| - 1$. By @dm-g-example-tw, any finite family of pairwise intersecting subtrees of $T$ shares a common node (the *Helly property*).
]

Whenever an edge $t t'$ of $T$ is deleted, $T$ splits into two subtrees meeting across the *adhesion set* $B_t inter B_(t')$. Any vertex appearing on both sides must lie in $B_t inter B_(t')$ by (T3), so removing $B_t inter B_(t')$ separates vertices exclusive to one side from vertices exclusive to the other. Choosing a weight-balanced node of $T$ turns this into a small vertex separator that splits any nonnegative vertex weights roughly in half.

#definition("Weighted balanced separator")[
  Let $G = (V, E)$ be a finite graph with vertex weights $w : V -> RR_(>= 0)$ of total weight $W = sum_(v in V) w(v)$. A subset $S subset.eq V$ is a *balanced separator* (for $w$) if every connected component of $G - S$ carries at most half the total weight:
  $
    S "is a balanced separator" &<=> S subset.eq V \
      &quad and forall C "component of" G - S, space sum_(v in V(C)) w(v) <= frac(W, 2).
  $
] <dm-tw-def-separator>

#example("A weighted centroid separator on a path")[
  Consider the $6$-vertex path $v_1 - v_2 - v_3 - v_4 - v_5 - v_6$ with standard width-$1$ bags $B_i = {v_i, v_(i + 1)}$ ($1 <= i <= 5$) arranged as a path $B_1 - dots - B_5$. If every vertex has weight $1$ ($W = 6$), the unweighted middle bag $B_3 = {v_3, v_4}$ leaves components ${v_1, v_2}$ and ${v_5, v_6}$ of weight $2 <= 3$. Instead assign weights $(0, 0, 0, 1, 2, 5)$ ($W = 8$): now the unweighted center $B_3$ leaves ${v_5, v_6}$ of weight $7 > 4$, failing balance, whereas assigning vertex weights to bags places weight $5$ at $B_5 = {v_5, v_6}$, making $B_5$ the balanced separator (all remaining weight $1$ lies in ${v_1, v_2, v_3, v_4}$ with $1 <= 4$).
] <dm-tw-ex-weighted-separator>

#theorem("Balanced separator from treewidth")[
  Let $G$ be a finite graph with a tree decomposition $(T, (B_t)_(t in V(T)))$ of width at most $k$, and let $w : V(G) -> RR_(>= 0)$ be vertex weights of total weight $W$. There is a bag $B_t$ of size at most $k + 1$ that is a balanced separator for $w$: every component of $G - B_t$ has total weight at most $W slash 2$.
] <dm-tw-thm-balanced-separator>

*Proof strategy.* Push each vertex's weight onto one bag containing it, walk greedily in $T$ toward any subtree carrying strictly more than $W slash 2$ weight until reaching a centroid node $t$, and use (T2)--(T3) to confine every component of $G - B_t$ to a single subtree of $T - t$.

#proof[
  If $V(G) = emptyset$, any empty bag works (or $W = 0$ holds vacuously). Otherwise, assign the weight $w(v)$ of each vertex $v in V(G)$ to one chosen node $phi(v) in V(T)$ with $v in B_(phi(v))$ (using (T1)). This defines node weights on $T$ summing to $W$.

  We first locate a *centroid node* $t in V(T)$ such that every connected component of $T - t$ receives assigned weight at most $W slash 2$. Starting at any node $r$, if some neighbor $r'$ of $r$ sits in a component of $T - r$ of total assigned weight strictly greater than $W slash 2$, move from $r$ to $r'$. Moving back toward $r$ cannot happen: the component of $T - r'$ containing $r$ has weight strictly less than $W - W slash 2 = W slash 2$. Since $T$ is finite and no node is revisited, the walk terminates at a centroid $t$.

  Let $S = B_t$; by the width bound, $|S| <= k + 1$. For any vertex $v in V(G) without S$, its occurrence subtree $T_v$ avoids $t$ and therefore lies entirely inside a single component of $T - t$ (in particular, the one containing $phi(v)$). For every edge $u v$ of $G - S$, condition (T2) gives a node $s$ with $u, v in B_s$, so $T_u$ and $T_v$ intersect at $s != t$ and must lie in the *same* component of $T - t$. Consequently, each connected component $C$ of $G - S$ maps all of its vertices $v$ (and hence all $phi(v)$) into one component of $T - t$, giving total weight at most $W slash 2$.
]

== Chordal graphs and elimination orderings <dm-tw-sec-elimination>

A tree decomposition describes bags statically. An equivalent dynamic view builds bags by eliminating vertices one by one, turning each eliminated vertex's remaining neighbors into a clique.

#definition("Elimination ordering, fill graph, and elimination width")[
  Let $G = (V, E)$ be a finite nonempty graph with $n = |V|$. An *elimination ordering* is a linear ordering $pi = (v_1, dots, v_n)$ of $V$. Set $G_0 = G$. At step $i = 1, dots, n$, let $N_i^+$ be the neighbors of $v_i$ among ${v_(i + 1), dots, v_n}$ in $G_(i - 1)$, connect every nonadjacent pair in $N_i^+$ by a *fill edge*, and delete $v_i$ to form $G_i$:
  $
    N_i^+ &= {v_j : j > i "and" {v_i, v_j} in E(G_(i - 1))}, \
    E(G_i) &= E(G_(i - 1) - v_i) union {{u, w} : u, w in N_i^+, space u != w}, \
    "width"(pi) &= max_(1 <= i <= n) |N_i^+|, \
    G_pi^+ &= (V, space E union union.big_(i = 1)^n {{u, w} : u, w in N_i^+, space u != w}).
  $
  Here $"width"(pi)$ is the *width* of $pi$ and $G_pi^+$ is the *fill graph*.
] <dm-tw-def-elimination>

Watch how fill edges accumulate: even when $G$ has small maximum degree, a poor ordering creates dense fill cliques among remaining neighbors, whereas a good ordering keeps $|N_i^+|$ bounded by $"tw"(G)$.

#definition("Chordal graph and perfect elimination ordering")[
  A finite graph $H$ is *chordal* if every cycle of length at least $4$ in $H$ has a *chord* (an edge of $H$ joining two nonconsecutive vertices on the cycle). An ordering $pi = (v_1, dots, v_n)$ of $V(H)$ is a *perfect elimination ordering* (PEO) if for every $i$, the later-neighbor set $N_i^+ = {v_j : j > i, space {v_i, v_j} in E(H)}$ already forms a clique in $H$ (adding zero fill edges):
  $
    H "is chordal" &<=> forall "cycle" u_0 u_1 dots u_(k - 1) u_0 "in" H, \
      &quad (k >= 4 ==> exists i, j, space (|i - j| in.not {0, 1, k - 1} \
      &quad and {u_i, u_j} in E(H))), \
    pi "is a PEO" &<=> forall 1 <= i <= n, space forall u, w in N_i^+, \
      &quad (u != w ==> {u, w} in E(H)).
  $
] <dm-tw-def-chordal>

#example("Cycles and fill edges: C_4 versus a chordal completion")[
  + *Cycles and width 2:* On the $4$-cycle $v_1 - v_2 - v_3 - v_4 - v_1$ (@dm-tw-ex-cycle below), eliminating $v_1$ connects its later neighbors $N_1^+ = {v_2, v_4}$ with the fill edge $v_2 v_4$. The filled graph $G_pi^+$ consists of two triangles sharing $v_2 v_4$, so every cycle of length $4$ now has a chord, and $N_2^+ = {v_3, v_4}$, $N_3^+ = {v_4}$, $N_4^+ = emptyset$ give width $2$.
  + *Chordality:* $C_4$ itself is *not* chordal (no diagonal chord), whereas $G_pi^+$ is chordal and admits $(v_1, v_2, v_3, v_4)$ as a PEO with maximum clique size $3 = "tw"(C_4) + 1$.
] <dm-tw-ex-cycle>

#theorem("Elimination characterization of treewidth")[
  For every nonempty finite graph $G$, its treewidth $"tw"(G)$ equals the minimum width of an elimination ordering $pi = (v_1, dots, v_n)$ of $G$. Moreover, every elimination ordering of width $k$ produces a chordal supergraph $G_pi^+ supset.eq G$ whose largest clique has size at most $k + 1$.
] <dm-tw-thm-elimination>

*Proof strategy.* From an ordering $pi$ of width $k$, build bags $B_i = {v_i} union N_i^+$ and link each $B_i$ to the earliest bag among its later neighbors; fill edges force any vertex $v_m in B_i$ ($i < m$) to stay in the parent bag, proving (T3). Conversely, induct on $|V(G)|$ by locating a vertex appearing in only one leaf bag of a width-$k$ decomposition and eliminating it first.

#proof[
  *Ordering width $>=$ treewidth.* Let $pi = (v_1, dots, v_n)$ be an elimination ordering of width $k$, and put $B_i = {v_i} union N_i^+$ for $1 <= i <= n$, so $|B_i| <= k + 1$. Form a tree $T$ on ${1, dots, n}$ rooted at $n$: for each $i < n$, if $N_i^+ != emptyset$, make $j = min{m > i : v_m in N_i^+}$ the parent of $i$; if $N_i^+ = emptyset$, make $n$ the parent of $i$. Because every edge directs strictly upward ($i < j$), $T$ is a tree.

  Condition (T1) holds since $v_i in B_i$. For (T2), every edge $v_i v_m in E(G)$ with $i < m$ puts $v_m in N_i^+ subset.eq B_i$. For (T3), fix any vertex $v_m$ and any node $i < m$ with $v_m in B_i$ (so $v_m in N_i^+$). Let $j$ be the parent of $i$. Either $j = m$ (so $v_m in B_m$), or $i < j < m$ with $v_j, v_m in N_i^+$; in the latter case, the fill rule at step $i$ ensures $v_j v_m in E(G_pi^+)$, hence $v_m in N_j^+ subset.eq B_j$. Climbing parent pointers from any $i$ with $v_m in B_i$ stays inside bags containing $v_m$ until reaching $m$, so ${i : v_m in B_i}$ is connected in $T$. Thus $(T, (B_i))$ is a tree decomposition of $G$ of width at most $k$, giving $"tw"(G) <= k$.

  *Treewidth $>=$ ordering width.* We prove by induction on $n = |V(G)| >= 1$ that every graph $G$ with $"tw"(G) <= k$ admits an elimination ordering of width at most $k$. For $n = 1$, width $0 <= k$ is trivial. For $n >= 2$, take a tree decomposition $(T, (B_t))$ of $G$ of width at most $k$. Whenever a leaf $t$ of $T$ with unique neighbor $s$ satisfies $B_t subset.eq B_s$, deleting node $t$ keeps (T1)--(T3) and width at most $k$; repeat until either $|V(T)| = 1$ or every leaf $t$ has $B_t without B_s != emptyset$.

  If $|V(T)| = 1$, all $n$ vertices lie in one bag of size at most $k + 1$, so $n - 1 <= k$ and any ordering has width at most $n - 1 <= k$. Otherwise, pick a leaf $t$ with neighbor $s$ and choose $v_1 in B_t without B_s$. By (T3), $v_1$ belongs *only* to bag $B_t$, so every neighbor of $v_1$ in $G$ lies in $B_t without {v_1}$, which has size at most $k$. Eliminating $v_1$ first adds fill edges only between pairs inside $B_t without {v_1}$, all of which are already covered by $B_t$. Thus replacing $B_t$ by $B_t without {v_1}$ yields a tree decomposition of width at most $k$ for the reduced graph $G_1$ on $n - 1$ vertices. By induction, $G_1$ has an elimination ordering $(v_2, dots, v_n)$ of width at most $k$, and prepending $v_1$ yields an ordering of $G$ of width at most $k$.

  *Chordality and clique bound.* In the fill graph $G_pi^+$, take any cycle $C$ of length at least $4$ and let $v_i$ be its vertex of smallest index in $pi$. Both neighbors of $v_i$ on $C$ lie in $N_i^+$, and the elimination rule ensures $N_i^+$ is a clique in $G_pi^+$, supplying a chord across $C$; hence $G_pi^+$ is chordal. Similarly, if $K$ is any clique in $G_pi^+$ and $v_i$ is its earliest vertex in $pi$, then $K subset.eq {v_i} union N_i^+ = B_i$, so $|K| <= k + 1$.
]

#reference-note[
  The converse chordal-completion statement---that every chordal graph $H$ has a perfect elimination ordering (Dirac's theorem), so $"tw"(G) <= k$ holds if and only if $G$ is a subgraph of a chordal graph of clique size at most $k + 1$---is cited from Diestel, #("\u{00A7}")#("\u{00A7}")12.3--12.4, and Bodlaender, "A Tourist Guide through Treewidth" (1993).
]

== Decomposition trees as dynamic-programming interfaces <dm-tw-sec-dynamic>

Arbitrary tree decompositions allow bags to jump by many vertices along a single tree edge or have high degree, complicating dynamic-programming casework. Normalizing the decomposition into four elementary operations eliminates ad-hoc transitions without increasing the width.

#definition("Nice tree decomposition")[
  A rooted tree decomposition $(T, (B_t)_(t in V(T)))$ is *nice* if every node $t in V(T)$ belongs to one of four types:
  + *Leaf node:* $t$ has no children and $B_t = emptyset$.
  + *Introduce node:* $t$ has one child $u$ and $B_t = B_u union {v}$ for a vertex $v in.not B_u$.
  + *Forget node:* $t$ has one child $u$ and $B_t = B_u without {v}$ for a vertex $v in B_u$.
  + *Join node:* $t$ has two children $u, w$ and $B_t = B_u = B_w$.
  To normalize an arbitrary width-$k$ tree decomposition $(T, (B_t))$ of an $n$-vertex graph ($n >= 1$), first repeatedly contract any tree edge $t u$ with $B_t subset.eq B_u$ (eliminating duplicate and redundant bags) to obtain a reduced width-$k$ decomposition of at most $n$ nodes (each non-root node contains a vertex absent from its parent, hence unseen outside its subtree by (T3)). Next, at every branching node $t$ with $c >= 2$ children $u_1, dots, u_c$, replace $t$ by a binary tree of $c - 1$ join nodes all carrying bag $B_t$ and attach each original child $u_i$ below a distinct copy $t_i$ of $B_t$ (even when $c = 2$, inserting a copy of $B_t$ on each child edge ensures $t$ becomes a join node whose two children match $B_t$ before edge subdivision). Finally, insert leaf-to-empty introduce chains below every leaf and subdivide each remaining parent--child edge $(s, u)$ into single-vertex forget steps (removing $B_u without B_s$) followed by single-vertex introduce steps (adding $B_s without B_u$)---so every intermediate bag has size at most $max(|B_s|, |B_u|) <= k + 1$---yielding a width-$k$ nice tree decomposition with $O((k + 1) n)$ nodes (avoiding degeneracy at $k = 0$, and $O(n)$ for fixed $k$).
] <dm-tw-def-nice>

For a fixed decomposition of width $k$, dynamic programming stores at each node $t$ an optimal value for every local boundary configuration $S subset.eq B_t$ on the subgraph $G[V_t]$ formed by all vertices occurring in the subtree rooted at $t$. By (T3), a forgotten vertex never reappears outside $V_t$, so the boundary $B_t$ encapsulates every interaction between $V_t$ and the rest of $G$.

  Take the $4$-vertex graph $G$ with triangle $a b c$ and pendant edge $c d$ (width $2$). Build a nice decomposition bottom-up by joining two branches at bag ${c}$: a triangle branch $emptyset -> {a} -> {a, b} -> {a, b, c} -> {b, c} -> {c}$ and a pendant branch $emptyset -> {c} -> {c, d} -> {c}$, keeping every bag of size at most $3$. At node $u$ with bag ${c, d}$ (from child ${c}$), the independent-set table records $"DP"_u (emptyset) = 0$, $"DP"_u ({c}) = 1$, $"DP"_u ({d}) = 1$, while ${c, d}$ is infeasible since $c d in E(G)$. Forgetting $d$ at parent $u'$ with bag ${c}$ sets $"DP"_(u')(emptyset) = max(0, 1) = 1$ (keeping the choice of $d$) and $"DP"_(u')({c}) = 1$. Joining at ${c}$ with the triangle branch (where $"DP"_w (emptyset) = 1$ and $"DP"_w ({c}) = 1$) gives $"DP"_t (emptyset) = 1 + 1 - 0 = 2$ and $"DP"_t ({c}) = 1 + 1 - 1 = 1$, recovering the maximum independent set size $2$ (such as ${a, d}$).

#theorem("Independent-set dynamic program")[
  Root a nice tree decomposition of width $k$ at $t_0$, and let $V_t$ be the union of all bags in the subtree rooted at $t$. For each independent set $S subset.eq B_t$ in $G[B_t]$, define
  $ "DP"_t (S) = max { |I| : I subset.eq V_t, space I "is independent in" G[V_t], space I inter B_t = S } , $
  with $"DP"_t (S) = -infinity$ when $S$ is not independent. Then:
  + *Leaf:* $"DP"_t (emptyset) = 0$.
  + *Introduce* ($B_t = B_u union {v}$, $v in.not B_u$): $"DP"_t (S) = "DP"_u (S)$ if $v in.not S$, and $"DP"_t (S) = "DP"_u (S without {v}) + 1$ if $v in S$ (and $S$ is independent).
  + *Forget* ($B_t = B_u without {v}$, $v in B_u$): $"DP"_t (S) = max("DP"_u (S), "DP"_u (S union {v}))$.
  + *Join* ($B_t = B_u = B_w$): $"DP"_t (S) = "DP"_u (S) + "DP"_w (S) - |S|$.
  The maximum independent set size of $G$ is $max_(S subset.eq B_(t_0)) "DP"_(t_0)(S)$. On a nice tree decomposition with $O((k + 1) n)$ nodes, the table has $O((k + 1) 2^k n)$ entries and all transitions run in $O(2^k n)$ time up to factors polynomial in $k + 1$; starting from an arbitrary unreduced decomposition $(T, (B_t))$ adds $O(|V(T)|(k + 1))$ preprocessing time to read and contract redundant bags.
] <dm-tw-thm-independent-set-dp>

*Proof strategy.* Prove every transition by bottom-up induction on the tree $T$, checking that feasible independent sets $I subset.eq V_t$ with $I inter B_t = S$ correspond bijectively to feasible sub-solutions at child nodes---using (T3) at introduce nodes (so $v$ has no neighbors in $V_u without B_u$) and at join nodes (so $V_u inter V_w = B_t$).

#proof[
  Induct from leaves to the root $t_0$.
  - *Leaf:* $V_t = B_t = emptyset$, so $I = emptyset$ is the unique independent set and $"DP"_t (emptyset) = 0$.
  - *Introduce* ($B_t = B_u union {v}$): Since $v in.not B_u$ and $t$ separates $u$ from the rest of $T$, condition (T3) forces $v in.not V_u$, so $V_t = V_u union {v}$. If $v$ is adjacent to a vertex $w in V_u$, (T2) places both endpoints in a bag outside the subtree of $u$; (T3) then puts $w$ in $B_u$. Thus, if $S subset.eq B_t$ is independent and $v in.not S$, the feasible sets at $t$ are exactly the feasible child sets with intersection $S$, giving $"DP"_t (S) = "DP"_u (S)$. If $v in S$ and $S$ is independent, $v$ has no edges to $S without {v}$ and hence no edges to any $I' subset.eq V_u$ with $I' inter B_u = S without {v}$. Setting $I = I' union {v}$ gives a bijection that increases sizes by one, yielding $"DP"_t (S) = "DP"_u (S without {v}) + 1$.
  - *Forget* ($B_t = B_u without {v}$): Here $V_t = V_u$, so an independent set $I subset.eq V_t$ satisfies $I inter B_t = S$ iff either $I inter B_u = S$ (when $v in.not I$) or $I inter B_u = S union {v}$ (when $v in I$), giving the maximum of the two child entries.
  - *Join* ($B_t = B_u = B_w$): By (T3), any vertex in $V_u inter V_w$ must lie on the path between the two subtrees, hence in $B_t$; likewise by (T2), no edge joins $V_u without B_t$ to $V_w without B_t$. Therefore a subset $I subset.eq V_t = V_u union V_w$ with $I inter B_t = S$ is independent in $G[V_t]$ iff $I_u = I inter V_u$ and $I_w = I inter V_w$ are independent in $G[V_u]$ and $G[V_w]$ with $I_u inter B_u = S = I_w inter B_w$. Moreover,
    $
      |I|
      &= |I_u| + |I_w| - |I_u inter I_w| \
      &= |I_u| + |I_w| - |S| ,
    $
    so maximizing over $I_u$ and $I_w$ independently yields $"DP"_t (S) = "DP"_u (S) + "DP"_w (S) - |S|$.

  At the root $t_0$, $V_(t_0) = V(G)$ by (T1), so maximizing $"DP"_(t_0)(S)$ over $S subset.eq B_(t_0)$ returns the maximum independent set size of $G$. Each bag has size at most $k + 1$, giving at most $2^(k + 1)$ subsets $S$ per node and $O((k + 1) 2^k n)$ entries across the $O((k + 1) n)$ nice-decomposition nodes (after $O(|V(T)|(k + 1))$ edge-contraction preprocessing if an arbitrary unreduced decomposition $(T, (B_t))$ is supplied).
]

#remark("A structural parameter, not a promise of easy input")[
  The $O(2^k n dot "poly"(k + 1))$ dynamic-programming bound applies once a small-width decomposition is supplied (plus linear time in the input decomposition size if redundant bags must first be contracted). Complete graphs have treewidth $n - 1$ and large grids have large treewidth, so the runtime guarantee is parameterized by $"tw"(G)$ rather than polynomial uniformly across all graphs.
] <dm-tw-rem-parameter>

== Brambles and the obstruction to narrow decompositions <dm-tw-sec-brambles>

Elimination orderings provide *upper bounds* on $"tw"(G)$, and a decomposition of low width guarantees small weighted balanced separators. How do we certify a *lower bound* $"tw"(G) >= k$? A minor like $K_(k + 1)$ certifies $"tw"(G) >= k$, yet planar grids have arbitrarily large treewidth without containing $K_5$ minors! The true dual obstruction is a family of mutually touching connected subgraphs.

#definition("Bramble, hitting set, and bramble order")[
  Let $G$ be a finite graph. Two vertex sets $X, Y subset.eq V(G)$ *touch* if they intersect or an edge joins them; a *bramble* in $G$ is a family $cal(B)$ of pairwise touching nonempty connected vertex sets; a *hitting set* (or *cover*) of $cal(B)$ meets every $X in cal(B)$; and the *order* of $cal(B)$ is the minimum size of a hitting set:
  $
    X "and" Y "touch" &<=> X inter Y != emptyset or exists x in X, exists y in Y, space x ~ y, \
    cal(B) "is a bramble" &<=> (forall X in cal(B), space X != emptyset and G[X] "is connected") \
      &quad and (forall X, Y in cal(B), space X "and" Y "touch"), \
    H "hits" cal(B) &<=> H subset.eq V(G) and forall X in cal(B), space H inter X != emptyset, \
    "order"(cal(B)) &= min {|H| : H "hits" cal(B)}.
  $
] <dm-tw-def-bramble>

#example("A grid cross-bramble certifying high treewidth")[
  Let $G_(3 times 3)$ be the $3 times 3$ grid with vertices $(i, j)$ ($1 <= i, j <= 3$). For each $1 <= i, j <= 3$, let $X_(i j)$ be the union of row $i$ and column $j$ (a connected "cross" of $5$ vertices). Any two crosses $X_(i j)$ and $X_(i' j')$ intersect at $(i, j')$, so $cal(B) = {X_(i j) : 1 <= i, j <= 3}$ is a bramble. Any single row hits all $9$ crosses, so the order is at most $3$. Conversely, any set $H$ of $2$ vertices hits at most $2$ rows and $2$ columns, leaving some row $i_0$ and column $j_0$ completely untouched by $H$, hence missing $X_(i_0 j_0)$. Thus $cal(B)$ has order exactly $3$. In a $k times k$ grid, the same family of full-grid crosses has order $k$ and certifies treewidth at least $k - 1$.

  For the stronger bound $"tw"(G_(k times k)) >= k$ when $k >= 2$, instead take all crosses of the upper-left $(k - 1) times (k - 1)$ subgrid, the full last row, and the last column with its bottom vertex removed. Each of the two boundary sets is connected and touches every core cross, and they touch each other by the edge from $(k, k)$ to $(k - 1, k)$. The three regions are disjoint, so a hitting set needs at least $k - 1$ vertices for the core crosses and one from each boundary set. A core row plus one vertex from each boundary set attains $k + 1$, proving the stronger bound.
] <dm-tw-ex-grid-bramble>

The easy half of bramble duality follows directly from the Helly property of subtrees (@dm-g-example-tw): every bramble forces some single bag to hit every one of its sets.

#proposition("Tree decompositions bound bramble order")[
  If a finite graph $G$ has a tree decomposition $(T, (B_t)_(t in V(T)))$ of width at most $k$, then every bramble $cal(B)$ in $G$ has order at most $k + 1$.
] <dm-tw-prop-bramble-upper>

#proof[
  For each $X in cal(B)$, define its subtree of intersecting bags by
  $
    T_X = {t in V(T) : B_t inter X != emptyset} = union.big_(v in X) T_v .
  $
  Because $G[X]$ is connected and adjacent vertices share a bag by (T2), $T_X$ is a connected subtree of $T$. If $X, Y in cal(B)$ touch, either they share a vertex $v$ (so $T_v subset.eq T_X inter T_Y$) or an edge joins them (whose endpoints share a bag by (T2)), so $T_X inter T_Y != emptyset$. By the Helly property for subtrees of a tree (@dm-g-example-tw), there exists a single node $t_0 in V(T)$ lying in $inter.big_(X in cal(B)) T_X$. Thus $B_(t_0)$ hits every $X in cal(B)$, showing that $cal(B)$ has order at most $|B_(t_0)| <= k + 1$.
]

#theorem("Treewidth\u{2013}bramble duality")[
  For every finite nonempty graph $G$ and every $k in NN$, $"tw"(G) >= k$ if and only if $G$ has a bramble of order at least $k + 1$.
] <dm-tw-thm-bramble>

#reference-note[
  The "if" direction ($cal(B)$ of order $>= k + 1$ implies $"tw"(G) >= k$) is the contrapositive of @dm-tw-prop-bramble-upper, proved above in full. The converse (Seymour--Thomas min--max theorem: $"tw"(G) >= k$ guarantees a bramble of order $>= k + 1$) is a substantial structural theorem cited without proof from Diestel, *Graph Theory*, 6th ed., #("\u{00A7}")12.4, and Bodlaender (1993). It is a structural duality, not an efficient algorithm for computing $"tw"(G)$ or an optimal bramble.
]

Returning to the opening questions, we now have a complete structural toolkit around treewidth: elimination orderings and chordal fill construct decompositions of width $k$, nice decompositions normalize bag interfaces for $O(2^k n)$ dynamic programming, balanced centroids enable recursive divide-and-conquer, and brambles dualize width lower bounds without requiring clique minors.

#key-idea[
  Treewidth measures the minimum interface size needed to organize a graph into a tree of overlapping bags: elimination orderings build decompositions from local fill cliques, nice decompositions carry exact dynamic-programming state tables across adhesion sets, centroid bags yield balanced separators of size at most $k + 1$, and brambles provide dual lower-bound certificates.
]

#reference-note[
  Reinhard Diestel, *Graph Theory*, 6th ed., #("\u{00A7}")#("\u{00A7}")12.3--12.4, is the primary source for tree decompositions, treewidth, and brambles. Hans L. Bodlaender, "A Tourist Guide through Treewidth," *Acta Cybernetica* 11(1--2) (1993), 1--21, surveys elimination orderings, nice decompositions, and algorithmic DP interfaces. Balanced separators, the elimination-ordering equality, the DP transitions, and the upper bramble bound are proved here; Dirac's chordal PEO characterization and the converse direction of bramble duality are cited.
]

== Exercises <dm-tw-sec-exercises>

#exercise("A balanced bag")[
  Apply @dm-tw-thm-balanced-separator to a path with nonnegative vertex weights. Describe a bag of size at most two whose deletion leaves components of weight at most half the total. Compare the bag with the ordinary middle vertex when the weights are concentrated at one endpoint.
] <dm-tw-exer-separator>

#exercise("Elimination order and fill")[
  For the four-cycle $v_1 v_2 v_3 v_4 v_1$, eliminate $v_1$ and record the fill edge. Continue the ordering, list each later-neighbor set, and compute its width. Repeat with the ordering $v_1, v_2, v_3, v_4$ and explain why the maximum is unchanged.
] <dm-tw-exer-elimination>

#exercise("Chordal completion")[
  Show that every tree is chordal and has a perfect elimination ordering obtained by repeatedly deleting a leaf. Give an ordering of $C_5$ whose fill graph is chordal, and identify its largest clique.
] <dm-tw-exer-chordal>

#exercise("Independent-set states")[
  On a rooted tree decomposition, define a table for counting independent sets whose intersection with a bag is exactly $S$. State the compatibility rule across an adhesion set and explain why the running-intersection condition is needed to avoid counting a forgotten vertex again.
] <dm-tw-exer-dp>

#exercise("Bramble certificate")[
  In $K_n$, consider the bramble consisting of all singleton vertex sets. Compute its order and compare it with $"tw"(K_n)$. In a path, consider the family of all initial segments ending at each vertex. Find a hitting set of minimum size and explain why this family does not certify large treewidth.
] <dm-tw-exer-bramble>
