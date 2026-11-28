#import "/notes/common/template.typ": definition, theorem, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide

= Coloring, Planarity, and Connectivity <dm-cp-chapter>

Greedy coloring colors any graph with at most $Delta(G) + 1$ colors by assigning each vertex a color unused by its neighbors. Yet on a star graph $K_(1, 100)$, the maximum degree is $100$ even though $2$ colors suffice! Why does maximum degree wildly overestimate the chromatic number of sparse graphs, and what happens when a graph can be drawn in the plane without crossing edges?

In this chapter, ordering vertices so each looks forward to only a few neighbors (*degeneracy*) tightens coloring bounds from maximum degree to subgraph sparsity. In a planar graph, Euler's formula forces a low-degree vertex in every nonempty subgraph, yielding $6$-colorability at once and $5$-colorability via a two-color recoloring trick. Finally, decomposing a connected graph along its cut vertices reveals a tree of blocks: maximal $2$-connected subgraphs, bridges, and isolated vertices where applicable.

#prerequisites[
  - *Formal Part XII Core:* Simple graphs, degrees, subgraphs, paths, cycles, trees, bipartiteness, and the handshake lemma (@dm-g-def-graph, @dm-g-def-walk, @dm-g-thm-handshake, @dm-g-thm-edge-count, @dm-g-def-subgraph, @dm-g-prop-coloring, @dm-g-thm-odd-cycle); vertex and edge connectivity and Menger's theorem (@dm-g-def-connectivity, @dm-g-thm-menger, @dm-g-thm-connectivity-ineq).
  - *Formal Part I Core:* Natural-number and strong induction from Part I, #part-ref(<co5-thm-induction>, [Chapter 5, Induction, Recursion and Types]).
  - *Informal intuition (for motivation only):* Drawing edges as continuous curves in $RR^2$ and using Jordan-curve separation between inside and outside regions motivate planar faces and the five-color step.
]

#reading-guide((
  ([Vertex coloring and degeneracy], [Diestel, *Graph Theory*, 6th ed., Ch. 5; West, *Introduction to Graph Theory*, Ch. 5], [#("\u{00A7}")1]),
  ([Planar embeddings and Euler's formula], [Diestel, Ch. 4; West, Ch. 6], [#("\u{00A7}")2]),
  ([Connectivity, blocks and disjoint paths], [Diestel, Ch. 3; Chapter 2 #("\u{00A7}")5], [#("\u{00A7}")3]),
))

== Coloring from local structure <dm-cp-sec-coloring>

#recall("Proper colorings and chromatic number")[
  By @dm-g-prop-coloring, a proper $k$-coloring assigns each vertex one of $k$ colors so adjacent vertices receive distinct colors (equivalently, a homomorphism $G -> K_k$), and $chi(G)$ is the least such $k$.
]

Coloring greedily in an arbitrary vertex order only promises $Delta(G) + 1$ colors because a high-degree hub might be colored after all its neighbors. Ordering vertices so that high-degree vertices are colored *early*---or equivalently, peeling away low-degree vertices from the outside in---replaces $Delta(G)$ by the worst minimum degree across all subgraphs.

#definition("Degeneracy")[
  A finite graph $G$ is *$d$-degenerate* (for $d in NN$) if every nonempty subgraph $H subset.eq G$ has a vertex of degree at most $d$ in $H$, equivalently, if the vertices of $G$ admit a *degeneracy ordering* $(v_1, dots, v_n)$ in which each $v_i$ has at most $d$ neighbors among its *later* neighbors $v_(i + 1), dots, v_n$:
  $
    G "is" d"-degenerate" &<=> forall H subset.eq G, \
      &quad (V(H) != emptyset ==> exists v in V(H), space d_H (v) <= d) \
      &<=> exists "ordering" (v_1, dots, v_n) "of" V(G), \
      &quad forall 1 <= i <= n, space |N(v_i) inter {v_(i + 1), dots, v_n}| <= d.
  $
] <dm-cp-def-degenerate>

Notice why *every* subgraph appears in the definition: a sparse graph can have average degree $2$ overall while still hiding a dense $K_10$ clique inside it, so requiring a low-degree vertex only in $G$ itself would not prevent coloring bottlenecks inside subgraphs.

#example("Degeneracy versus maximum degree")[
  + *Trees and forests:* Every nonempty subgraph of a forest is a forest, and every finite tree with at least $2$ vertices has a leaf of degree $1$ (@dm-g-lem-leaf). Thus every finite forest is $1$-degenerate---even the star $K_(1, 100)$ with $Delta = 100$---so $chi <= 2$.
  + *Hiding a dense core:* Take $K_5$ together with $20$ isolated vertices (or $20$ degree-$1$ leaves attached to one vertex). The full graph has minimum degree $0$ (or $1$), yet the subgraph $K_5$ has minimum degree $4$, so the graph is $4$-degenerate, not $1$-degenerate.
] <dm-cp-ex-degeneracy>

#theorem("The degeneracy coloring bound")[
  Every finite $d$-degenerate graph is $(d + 1)$-colorable. In particular, every finite graph of maximum degree $Delta$ is $(Delta + 1)$-colorable.
] <dm-cp-thm-degenerate-coloring>

*Proof strategy.* Build the degeneracy ordering by peeling off a vertex of degree at most $d$ repeatedly, then color greedily in the reverse order so each vertex sees at most $d$ already-colored neighbors.

#proof[
  Let $G$ have $n$ vertices. Construct $v_1, dots, v_n$ inductively: having chosen $v_1, dots, v_(i - 1)$, the remaining induced subgraph $H_i = G - {v_1, dots, v_(i - 1)}$ is nonempty and hence has a vertex $v_i$ of degree at most $d$ in $H_i$, i.e., with at most $d$ neighbors among $v_(i + 1), dots, v_n$. Now color the vertices in *reverse* order $v_n, v_(n - 1), dots, v_1$ from palette ${1, dots, d + 1}$. When $v_i$ is colored, its only already-colored neighbors lie in ${v_(i + 1), dots, v_n}$, of which there are at most $d$. At least one color in ${1, dots, d + 1}$ remains unused, giving a proper $(d + 1)$-coloring. For the second statement, every nonempty subgraph of $G$ has maximum degree at most $Delta$, hence every vertex has degree at most $Delta$, so $G$ is $Delta$-degenerate.
]

When $G$ is connected and $d$-regular, $Delta = d$, yet @dm-cp-thm-degenerate-coloring still allows $Delta + 1$ colors. Brooks's theorem shows that only complete graphs and odd cycles actually force that extra $(Delta + 1)$-th color.

#theorem("Brooks's theorem")[
  Let $G$ be a connected finite graph with maximum degree $Delta$. If $G$ is neither a complete graph nor an odd cycle, then $chi(G) <= Delta$. Conversely, every complete graph $K_(Delta + 1)$ has $chi(K_(Delta + 1)) = Delta + 1$, and every odd cycle has $Delta = 2$ and $chi(C_(2 k + 1)) = 3$.
] <dm-cp-thm-brooks>

#reference-note[
  Brooks's theorem is stated here without proof. The proof picks a nonadjacent pair of neighbors of a chosen root (possible whenever $G$ is neither complete nor an odd cycle, in the $2$-connected case) so that coloring the root last still finds both neighbors sharing the same color, freeing one of the $Delta$ colors for the root. See Diestel, *Graph Theory*, 6th ed., Ch. 5.
]

== Planar graphs and Euler's formula <dm-cp-sec-planar>

#definition("Planar graph, plane embedding, and faces")[
  A *plane graph* (or *planar embedding* of $G$) is a drawing of $G$ in $RR^2$ whose vertices are distinct points and whose edges are simple curves meeting only at shared endpoints. A graph $G$ is *planar* if it admits at least one planar embedding. The *faces* of a plane graph are the connected regions of $RR^2 without G$ (including the unique unbounded *outer face*). When $G$ is connected (with at least one edge), the boundary of each face is traversed by a single closed *facial walk* (where any bridge edge is traversed once in each direction). When $G$ is disconnected, however, a face separating multiple components (such as the shared outer face of two disjoint triangles) has a disconnected boundary requiring multiple closed facial walks (and isolated vertices).
] <dm-cp-def-planar>

Notice that a plane graph carries a fixed embedding, whereas planarity is an intrinsic property of the abstract graph $G$: different plane embeddings of the same graph can have different face-degree distributions, yet for every finite nonempty plane graph the total number of faces $f$ is fixed by Euler's invariant $n - m + f = 1 + "cc"(G)$ (specializing to $n - m + f = 2$ when $G$ is connected).

#example("Plane embeddings of K_4 and the cube")[
  Drawing $K_4$ as a triangle with a central vertex joined to all three corners produces $n = 4$ vertices, $m = 6$ edges, and $f = 4$ triangular faces (three inner triangles plus the outer triangular face), giving $4 - 6 + 4 = 2$. Drawing the $3$-cube $Q_3$ as two nested squares with matching corners joined gives $n = 8$, $m = 12$, and $f = 6$ quadrilateral faces, again satisfying $8 - 12 + 6 = 2$. Note that connectedness matters: two disjoint triangles in the plane have $n = 6$, $m = 6$, and $f = 3$ (two inner triangles plus one shared outer face), giving $n - m + f = 3 = 1 + "cc"(G)$.
] <dm-cp-ex-euler-polyhedra>

#theorem("Euler's formula")[
  For a finite connected plane graph with $n$ vertices, $m$ edges, and $f$ faces,
  $ n - m + f = 2 . $
  More generally, for every finite plane graph $G$ with $n >= 1$ vertices, $m$ edges, $f$ faces, and $"cc"(G)$ connected components,
  $ n - m + f = 1 + "cc"(G) . $
] <dm-cp-thm-euler>

*Proof strategy.* Induct on the number of cycle edges outside a spanning forest: a plane forest has $m = n - "cc"(G)$ edges and $f = 1$ face, while deleting one cycle edge leaves $"cc"(G)$ unchanged and decreases both $m$ and $f$ by $1$.

#proof[
  Induct on the number of cycle edges $m - (n - "cc"(G)) >= 0$. If $G$ is acyclic (a forest with $"cc"(G)$ components), then $m = n - "cc"(G)$ (summing @dm-g-thm-edge-count over the components) and $G$ encloses no bounded region, so $f = 1$ and $n - m + f = n - (n - "cc"(G)) + 1 = 1 + "cc"(G)$. If $G$ contains a cycle, pick an edge $e$ on a cycle. Because $e$ lies on a cycle, deleting $e$ does not change $"cc"(G)$, while $e$ separates two distinct faces of the plane drawing (an interior region of the cycle and an exterior region) that merge into one face in $G - e$. Hence $n$ and $"cc"(G)$ stay fixed while both $m$ and $f$ decrease by $1$, preserving $n - m + f = 1 + "cc"(G)$. Setting $"cc"(G) = 1$ yields $n - m + f = 2$.
]

#corollary("Edge bounds for planar graphs")[
  A finite simple planar graph with $n >= 3$ vertices has at most $3 n - 6$ edges. If it is also bipartite, it has at most $2 n - 4$ edges.
] <dm-cp-cor-planar-edge-bounds>

*Proof strategy.* Double-count edge--face incidences around facial walks ($2 m = sum_F "len"(F)$) using minimum facial walk length $3$ (or $4$ when bipartite has no triangles), then substitute into Euler's formula.

#proof[
  Suppose first that $G$ is connected. If $G$ is a tree, $m = n - 1 <= 2 n - 4 <= 3 n - 6$ for $n >= 3$. Otherwise $G$ contains a cycle, so $f >= 2$ and every face boundary contains a cycle of length at least $3$ in a simple graph (or at least $4$ in a simple bipartite graph, which has no odd cycles by @dm-g-thm-odd-cycle). Since each edge appears twice across all facial walks (once on each side, or twice along one walk if it is a bridge), summing facial lengths gives $3 f <= 2 m$, and $4 f <= 2 m$ in the bipartite case. Substituting $f = 2 - n + m$ from @dm-cp-thm-euler gives $3 (2 - n + m) <= 2 m$, hence $m <= 3 n - 6$, and $2 (2 - n + m) <= m$, hence $m <= 2 n - 4$.

  If $G$ is disconnected with components $G_1, dots, G_c$, any component with $n_i >= 3$ satisfies $m_i <= 3 n_i - 6$ (respectively $2 n_i - 4$), while components with $n_i <= 2$ satisfy $m_i <= n_i - 1$ (which is $0$ for $n_i = 1$ and $1$ for $n_i = 2$). Summing over components, if at least one component has $n_i >= 3$, adding each smaller component increases the bound $3 n - 6$ (or $2 n - 4$) by at least $3$ (or $2$) while adding at most $1$ edge. If all components have $n_i <= 2$, then $m <= floor(n slash 2) <= 2 n - 4 <= 3 n - 6$ for $n >= 3$.
]

By @dm-cp-cor-planar-edge-bounds and the handshake lemma (@dm-g-thm-handshake), every simple planar graph with $n >= 3$ has degree sum $2 m <= 6 n - 12 < 6 n$, forcing at least one vertex of degree at most $5$ (and for $n <= 2$, every vertex has degree at most $1 <= 5$). Since every subgraph of a planar graph is planar, every finite simple planar graph is $5$-degenerate---and therefore $6$-colorable by @dm-cp-thm-degenerate-coloring! Recoloring along two-color paths pushes this down to $5$ colors.

#theorem("The five-color theorem")[
  Every finite simple planar graph is $5$-colorable.
] <dm-cp-thm-five-color>

*Proof strategy.* Induct on $|V(G)|$ at a vertex $v$ of degree at most $5$. When all $5$ neighbors of $v$ use distinct colors $1, dots, 5$, swap colors along a $1$--$3$ Kempe component or---if a $1$--$3$ path blocks the swap by forming a cycle with $v$---use planar separation to swap colors on a $2$--$4$ component instead.

#proof-sketch[
  Induct on $n = |V(G)|$. For $n <= 5$, $5$ colors suffice trivially. For $n >= 6$, embed $G$ in the plane and pick a vertex $v$ with $d(v) <= 5$. By induction, $G - v$ admits a proper $5$-coloring. If fewer than $5$ colors appear on $N(v)$, assign an unused color to $v$.

  Otherwise $d(v) = 5$, and its neighbors $u_1, dots, u_5$ in cyclic order around $v$ receive distinct colors $1, 2, 3, 4, 5$. Let $H_(1, 3)$ be the subgraph of $G - v$ induced by vertices colored $1$ or $3$. If $u_1$ and $u_3$ lie in different connected components of $H_(1, 3)$, swap colors $1$ and $3$ inside $u_1$'s component; the coloring of $G - v$ stays proper (all boundary edges of that component go to colors $2, 4, 5$) and frees color $1$ for $v$. If $u_1$ and $u_3$ lie in the same component of $H_(1, 3)$, a $1$--$3$ path $P$ from $u_1$ to $u_3$ together with $v u_1$ and $v u_3$ forms a cycle in the plane separating $u_2$ from $u_4$. Consequently, $u_2$ and $u_4$ cannot belong to the same connected component of the $2$--$4$ induced subgraph $H_(2, 4)$ (any $2$--$4$ path would have to cross the $1$--$3$--$v$ cycle, impossible without sharing a vertex). Swapping colors $2$ and $4$ on $u_2$'s component in $H_(2, 4)$ frees color $2$ for $v$. The omitted topological step is the Jordan curve separation theorem guaranteeing that the cycle $P + v$ separates $u_2$ and $u_4$ in $RR^2$; see Diestel, *Graph Theory*, 6th ed., Ch. 5.
]

#reference-note[
  The four-color theorem strengthens $5$-colorability to $4$-colorability for every finite planar graph; its proof relies on discharging and computer-verified reducible configurations and is cited without proof. Planarity itself is characterized structurally by Kuratowski's theorem (a finite graph is planar if and only if it contains no subdivision of $K_5$ or $K_(3, 3)$); that theorem is also cited rather than proved.
]

== Connectivity and decomposition into blocks <dm-cp-sec-connectivity>

#recall("Vertex connectivity, edge connectivity, and Menger's theorem")[
  By @dm-g-def-connectivity and @dm-g-thm-connectivity-ineq, vertex connectivity $kappa(G)$, edge connectivity $lambda(G)$, and minimum degree $delta(G)$ satisfy $kappa(G) <= lambda(G) <= delta(G)$ for every nonempty finite graph. By @dm-g-thm-menger, a finite graph on at least $3$ vertices has $kappa(G) >= 2$ if and only if every pair of distinct nonadjacent vertices is joined by two internally vertex-disjoint paths (equivalently, lies on a cycle).
]

When a connected graph has $kappa(G) = 1$, it splits at one-vertex bottlenecks. Grouping maximal bottleneck-free pieces reveals a canonical tree decomposition.

#definition("Cut vertex, bridge, and block")[
  Let $G$ be a finite graph. A *cut vertex* is a vertex whose deletion increases the number of connected components; a *bridge* is an edge whose deletion increases the number of components; and a *block* of $G$ is a maximal connected subgraph $B subset.eq G$ having no cut vertex of $B$ itself (including single-bridge blocks and isolated vertices):
  $
    v "is a cut vertex" &<=> v in V(G) and "cc"(G - v) > "cc"(G), \
    e "is a bridge" &<=> e in E(G) and "cc"(G - e) > "cc"(G), \
    B "is a block of" G &<=> B subset.eq G "is connected" \
      &quad and (forall x in V(B), space "cc"(B - x) <= 1) \
      &quad and forall H subset.eq G, space ((B subset.eq H "is connected and" \
      &quad forall x in V(H), space "cc"(H - x) <= 1) ==> H = B).
  $
] <dm-cp-def-block>

#example("Blocks of a barbell versus a bottleneck")[
  + *Connectivity gap:* Take two copies of $K_4$ and identify one vertex $v$ (@dm-cp-ex-bottleneck below). Then $v$ is the unique cut vertex, the two $K_4$'s are the two blocks, and they intersect only at $v$.
  + *Bridges and cycles:* Take a triangle $1 - 2 - 3 - 1$ attached at vertex $3$ to an edge $3 - 4$ and then a $4$-cycle $4 - 5 - 6 - 7 - 4$. Its cut vertices are $3$ and $4$, and its three blocks are the triangle ${1, 2, 3}$, the bridge block ${3, 4}$, and the $4$-cycle ${4, 5, 6, 7}$.
] <dm-cp-ex-blocks-intro>

#theorem("Block-cut tree")[
  For a finite connected graph $G$, form the bipartite incidence graph $T(G)$ whose two parts are the set of blocks of $G$ and the set of cut vertices of $G$, with an edge between a block $B$ and a cut vertex $c$ whenever $c in V(B)$. Then $T(G)$ is a tree.
] <dm-cp-thm-block-cut-tree>

*Proof strategy.* First prove that distinct blocks share at most one vertex and that any vertex shared by two blocks must be a cut vertex of $G$. Then lift paths in $G$ to walks in $T(G)$ for connectedness, and show that any cycle in $T(G)$ would weld its participating blocks into a larger cut-vertex-free subgraph, contradicting maximality.

#proof[
  First, every edge $e = u v$ forms a $K_2$ subgraph without cut vertices, hence lies in at least one maximal such subgraph (a block); if $G = K_1$, its single vertex is its sole block. Thus the blocks cover $V(G)$ and $E(G)$.

  Second, two distinct blocks $B_1 != B_2$ share at most one vertex. Suppose for contradiction that $|V(B_1) inter V(B_2)| >= 2$. Then $H = B_1 union B_2$ is connected, and for any $z in V(H)$, both $B_1 - z$ and $B_2 - z$ remain connected and still share at least one vertex of $V(B_1) inter V(B_2) without {z}$; hence $H - z$ is connected. Thus $H$ has no cut vertex, contradicting maximality of $B_1$ and $B_2$.

  Third, if a vertex $v$ belongs to two distinct blocks $B_1$ and $B_2$, then $v$ is a cut vertex of $G$. Indeed, if $G - v$ were connected, there would exist a shortest path $P$ in $G - v$ from $V(B_1) without {v}$ to $V(B_2) without {v}$ (these sets are nonempty because distinct blocks cannot have $V(B_1) = {v}$). Set $H = B_1 union B_2 union P$. Deleting $v$ leaves $B_1 - v$ and $B_2 - v$ connected and linked by $P$; deleting any $z in V(B_1) without {v}$ leaves $B_1 - z$ connected (containing $v$), $B_2$ connected (containing $v$), and every remaining piece of $P$ attached to either $B_1 - z$ or $B_2$; deleting any internal vertex $z$ of $P$ leaves the prefix of $P$ attached to $B_1$ and the suffix attached to $B_2$, both meeting at $v$. Thus $H$ has no cut vertex, contradicting maximality of $B_1$.

  We now verify that $T(G)$ is connected and acyclic. If $G$ has a single block, $T(G)$ is a single vertex (with no cut vertices), which is a tree. Otherwise, given two blocks $B$ and $B'$, connectedness of $G$ gives a path $v_0 v_1 dots v_k$ from $V(B)$ to $V(B')$. Each edge $v_(i - 1) v_i$ lies in a unique block (since two blocks share at most one vertex); whenever consecutive edges lie in distinct blocks, their shared vertex belongs to two blocks and is therefore a cut vertex by the third claim, producing a walk from $B$ to $B'$ in $T(G)$. Since every cut vertex lies in at least two blocks (as deleting it splits $G$), $T(G)$ is connected.

  Finally, suppose $T(G)$ contained a cycle; taking a shortest cycle gives distinct blocks $B_1, dots, B_k$ and distinct cut vertices $c_1, dots, c_k$ ($k >= 2$) with $c_i in V(B_i) inter V(B_(i + 1))$ (indices mod $k$). The case $k = 2$ is impossible because $B_1$ and $B_2$ would share $c_1 != c_2$. For $k >= 3$, consider $H = union.big_(i = 1)^k B_i$. Each $B_i$ contains two distinct vertices $c_(i - 1), c_i$, so for any $z in V(H)$, every $B_i - z$ is nonempty and connected, and at most one $c_j$ equals $z$; the remaining $k - 1$ cut vertices still link all $k$ graphs $B_i - z$ into one connected component. Hence $H$ has no cut vertex, contradicting maximality of $B_1$. Therefore $T(G)$ is connected and acyclic, i.e., a tree.
]

By @dm-g-thm-menger, a finite connected graph of order at least $3$ with no cut vertex is $2$-connected: every pair of nonadjacent vertices is joined by two internally vertex-disjoint paths (adjacent pairs cannot be separated by deleting other vertices because their edge remains). Conversely, a single cut vertex caps the number of internally vertex-disjoint paths across it at $1$, even when minimum degree and edge connectivity remain large.

#example("Connectivity can differ from degree")[
  Take two copies of $K_4$ and identify one vertex. The shared vertex is a cut vertex, so $kappa(G) = 1$, while every vertex has degree $3$ or $6$ (so $delta(G) = 3$) and $3$ edges from the shared vertex to either copy must be removed to separate it, giving $lambda(G) = 3$. Thus a graph can have high minimum degree and edge connectivity despite a single-vertex bottleneck.
] <dm-cp-ex-bottleneck>

Returning to the opening question, replacing global maximum degree $Delta$ by subgraph-hereditary degeneracy $d$ resolves why sparse graphs like stars or planar graphs need far fewer than $Delta + 1$ colors: Euler's formula guarantees every planar graph is $5$-degenerate ($6$-colorable), Kempe recoloring sharpens this to $5$ colors, and block-cut decomposition isolates $1$-vertex separators cleanly into a tree of blocks and cut vertices. These structural invariants feed directly into spectral bottlenecks (@dm-s-chapter), treewidth separators (@dm-tw-chapter), and local coloring algorithms (@dm-sb-chapter).

#key-idea[
  A planar drawing imposes Euler's topological constraint $n - m + f = 1 + "cc"(G)$ ($= 2$ when connected), which forces every nonempty subgraph to have a low-degree vertex ($5$-degeneracy) and leads to a small chromatic number ($5$-colorability via Kempe recoloring). On the structural side, distinct blocks overlap only at cut vertices and assemble into the block-cut tree.
]

#reference-note[
  Reinhard Diestel, *Graph Theory*, 6th ed., Chs. 3--5, develops connectivity, planar graphs, and vertex coloring; Douglas B. West, *Introduction to Graph Theory*, 2nd ed., Chs. 5--6, is a supplementary text. This chapter proves degeneracy coloring, Euler's formula, the planar edge bounds, and the block-cut tree theorem in full; Brooks's, Kuratowski's, and the four-color theorems are cited, and the five-color theorem is presented as a proof sketch naming its omitted Jordan-curve separation step.
]

== Exercises <dm-cp-sec-exercises>

#exercise("Degeneracy and edge counts")[
  Prove that a $d$-degenerate graph on $n >= d$ vertices has at most $d n - binom(d + 1, 2)$ edges by deleting vertices in a degeneracy ordering until $d$ remain. Explain why this total edge bound alone does not certify $d$-degeneracy: for $d = 2$, exhibit a $3$-regular graph with at least six vertices that satisfies the total bound but is not $2$-degenerate. Then use degeneracy to obtain a coloring bound.
] <dm-cp-exer-degenerate>

#exercise("Euler and planar edge bounds")[
  Use Euler's formula to show that a simple planar graph with $n >= 3$ has a vertex of degree at most five. Show that if the graph is bipartite, it has a vertex of degree at most three. State where connectedness is used and how to handle disconnected graphs.
] <dm-cp-exer-euler>

#exercise("The five-color recoloring")[
  In the proof sketch of the five-color theorem, explain why a $1$--$3$ alternating path between the first and third neighbors, together with their edges to $v$, separates the second and fourth neighbors in a plane embedding. Deduce that the second and fourth neighbors lie in different $2$--$4$ components, and verify that swapping colors in one of them frees a color at $v$. Explain why such a $2$--$4$ swap would not free a color if those neighbors belonged to the same component.
] <dm-cp-exer-five-color>

#exercise("Blocks and separators")[
  Find the blocks and cut vertices of a path on five vertices, a cycle on five vertices, and two triangles sharing exactly one vertex. Draw each block-cut incidence graph and verify that it is a tree. For each graph, relate its cut vertices to the number of internally vertex-disjoint paths between a suitable pair of vertices.
] <dm-cp-exer-blocks>

#exercise("Apply the edge bound")[
  Prove that $K_5$ and $K_(3, 3)$ are nonplanar using the respective planar edge bounds. Explain why these two examples are obstructions to planarity, but why this calculation alone does not prove Kuratowski's theorem.
] <dm-cp-exer-obstructions>
