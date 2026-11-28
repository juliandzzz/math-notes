#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/diagrams.typ": dgm-image


= Graph Theory <dm-g-chapter>

When a network is specified solely by pairwise connections between vertices, two foundational questions arise immediately: how can we tell when two drawings represent the same underlying structure---or when a simpler structure sits inside a larger one---and what structural bottlenecks force two terminals to be separated by a single vertex, an edge cut, or a narrow family of subsets?

Answers depend sharply on whether the vertex set is finite: reachability and component partitions extend effortlessly to infinite graphs, whereas degree parity, leaf peeling, bipartite matching saturation, and flow--cut min--max theorems require explicit finiteness hypotheses. Starting from adjacency as a symmetric irreflexive relation, this chapter develops trees, structure-preserving maps, bipartite matchings, connectivity, network flows, and treewidth.

#prerequisites[
  - *Formal Part I & Part II Core:* Relations, equivalence classes, quotients, and reflexive--transitive closure from Part I, #part-ref(<co3>, [Chapter 3, Relations and Orders]) and #part-ref(<co5>, [Chapter 5, Induction, Recursion and Types]) (#part-ref(<co5-thm-induction>, [induction]), #part-ref(<co5-def-structural-induction>, [structural induction])); optional categorical framing from Part II, #part-ref(<co2-unit-categories>, [Chapter 1, Categories and Morphisms]).
  - *Formal Part XII Core:* Finite sets, bijections, pigeonhole principle, and double counting (@dm-c-def-cardinality, @dm-c-sec-double-counting, @dm-c-thm-pigeonhole).
  - *Informal intuition (for motivation only):* Drawings of vertices and edges in the plane and flow pipes with capacities motivate definitions and are never used inside Core proofs.
]

#reading-guide((
  ([Graphs, degree, paths and cycles], [Diestel #("\u{00A7}")#("\u{00A7}")1.1--1.3], [#("\u{00A7}")1]),
  ([Connectivity and components], [Diestel #("\u{00A7}")#("\u{00A7}")1.4, 3.1], [#("\u{00A7}")1, #("\u{00A7}")5]),
  ([Trees and forests], [Diestel #("\u{00A7}")1.5], [#("\u{00A7}")2]),
  ([Bipartite graphs], [Diestel #("\u{00A7}")1.6], [#("\u{00A7}")4]),
  ([Contraction and minors], [Diestel #("\u{00A7}")1.7], [#("\u{00A7}")3]),
  ([Matching in bipartite graphs], [Diestel #("\u{00A7}")2.1], [#("\u{00A7}")4]),
  ([Menger's theorem], [Diestel #("\u{00A7}")3.3], [#("\u{00A7}")5]),
  ([Flows in networks], [Diestel #("\u{00A7}")#("\u{00A7}")6.1--6.2], [#("\u{00A7}")6]),
  ([Tree-decompositions and tree-width], [Diestel #("\u{00A7}")#("\u{00A7}")12.3--12.4], [#("\u{00A7}")7]),
))

Throughout this chapter, we track exactly where finiteness enters: reachability, components, homomorphisms, and the finite-sequence minor relation require no finiteness assumption, whereas degree sums, leaf induction, neighbor counting, and min--max theorems fail without finiteness (for example, the bi-infinite path has no leaf and no finite edge count).

== Graphs, walks and connectivity <dm-g-sec-walks>

#definition("Simple, directed and multi-graphs")[
  A *simple graph* $G = (V, E)$ consists of a vertex set $V$ and an edge set $E$ of two-element subsets of $V$; we write $u ~ v$ when ${u, v} in E$ ($u$ and $v$ are *adjacent*). A *directed graph* $D = (V, A)$ has arc set $A subset.eq V times V$, where $(u, v)$ is directed from $u$ to $v$ and loops $u = v$ are allowed:
  $
    E &subset.eq {{u, v} : u, v in V, space u != v}, \
    u ~ v &<=> {u, v} in E, \
    A &subset.eq V times V quad "(for a directed graph" D = (V, A) ")."
  $
  A *multigraph* replaces the edge set by a set $E$ together with a map assigning to each edge an unordered pair of endpoints, so parallel edges are distinct; a *pseudograph* also permits loops. This chapter works with simple graphs unless a statement says otherwise.
] <dm-g-def-graph>

The degree of a vertex is the number of edges incident with it; for a finite nonempty graph,
$
  d(v) &= |{u in V : u ~ v}|, \
  quad delta(G) &= min_(v in V) d(v), \
  quad Delta(G) &= max_(v in V) d(v).
$
In a multigraph a loop contributes $2$ to the degree, and parallel edges each contribute $1$. In a directed graph one distinguishes the *outdegree* $d^+(v) = |{u : (v, u) in A}|$ from the *indegree* $d^-(v) = |{u : (u, v) in A}|$; a loop contributes $1$ to each. For an infinite graph degrees may be infinite cardinals. Under the usual axiom of choice, the set of degrees of a nonempty graph has a least cardinal, so $delta(G)$ is defined; without choice, statements about a minimum degree require that the set of degrees have a least element.

#definition("Walk, trail, path and cycle")[
  A *walk* of length $k$ from $v_0$ to $v_k$ is a sequence
  $ v_0, e_1, v_1, e_2, v_2, dots, e_k, v_k $
  in which each $e_i$ is an edge with endpoints $v_(i-1)$ and $v_i$ (in a simple graph we write $v_0 v_1 dots v_k$); its *length* is $k$. The walk is *closed* when $v_0 = v_k$; a *trail* repeats no edge; a *path* repeats no vertex (including the trivial walk of length $0$); and a *cycle* is a closed trail of length $k >= 2$ whose vertices $v_0, dots, v_(k-1)$ are distinct:
  $
    "closed:" quad &v_0 = v_k, \
    "trail:" quad &forall 1 <= i < j <= k, space e_i != e_j, \
    "path:" quad &forall 0 <= i < j <= k, space v_i != v_j, \
    "cycle:" quad &k >= 2 and v_0 = v_k \
      &and (forall 0 <= i < j < k, space v_i != v_j) \
      &and (forall 1 <= i < j <= k, space e_i != e_j).
  $
  In a simple graph a cycle has length at least $3$; in a multigraph a cycle of length $2$ uses two parallel edges.
] <dm-g-def-walk>

A walk can always be shortened to a path with the same endpoints: if a vertex occurs twice, delete the segment between two consecutive occurrences, including one copy of the repeated vertex, and repeat. The procedure terminates because the length decreases, and the result has no repeated vertex. Consequently reachability can be tested with paths instead of walks. A closed walk need not itself be a cycle: even traversing one edge out and back gives a positive-length closed walk in a simple graph. When a closed walk has a repeated vertex among its internal positions, splitting there decomposes it into shorter closed walks; cycle extraction must distinguish these from backtracks.

#definition("Connected graph, reachability and component")[
  Two vertices $u$ and $v$ of $G$ are *reachable*, written $R_G (u, v)$, if some walk in $G$ joins $u$ to $v$. The graph $G$ is *connected* if it is nonempty and every pair of vertices is reachable (the empty graph is not connected, and a one-vertex graph is connected), and the *component* of $v$ is the subgraph induced by all vertices reachable from $v$:
  $
    R_G (u, v) &<=> exists "a walk from" u "to" v "in" G, \
    G "is connected" &<=> V(G) != emptyset and forall u, v in V(G), space R_G (u, v), \
    "component of" v &= G[{u in V(G) : R_G (v, u)}].
  $
  A subset $U subset.eq V$ is connected if the induced graph $G[U]$ is connected.
] <dm-g-def-connected>

For an undirected graph, reversing a walk makes reachability symmetric, so the components partition the vertices. In a directed graph, directed walks define directed reachability; two vertices are *strongly connected* when each is reachable from the other. Mutual reachability is an equivalence relation, and its classes are the *strongly connected components*. In the directed 3-cycle $a -> b -> c -> a$ all vertices lie in one strong component, whereas in the directed path $a -> b -> c$ the strong components are singletons. If directions are ignored, both examples are weakly connected. Strong connectivity is the directed counterpart of connected components, not simply connectedness applied to the underlying undirected graph.

#proposition("Reachability is an equivalence relation")[
  For every graph $G$, the relation $R_G$ is reflexive, symmetric and transitive. Its equivalence classes are exactly the vertex sets of the components of $G$, so a graph is connected precisely when $R_G$ has one class.
] <dm-g-prop-reach>

#proof[
  Reflexivity is the trivial walk of length $0$ at $v$. Symmetry reverses a walk: if $v_0, e_1, dots, e_k, v_k$ runs from $u$ to $v$, then $v_k, e_k, dots, e_1, v_0$ runs from $v$ to $u$. Transitivity concatenates walks at the common endpoint: a walk from $u$ to $v$ of length $m$ followed by one from $v$ to $w$ of length $n$ is a walk from $u$ to $w$ of length $m + n$. The class of $v$ is the set of vertices reachable from $v$, which is the component of $v$ by definition; one class therefore means every pair of vertices is reachable.
]

#theorem("Handshake lemma")[
  Let $G = (V, E)$ be a finite simple graph. Then
  $ sum_(v in V) d(v) = 2 |E|. $
  Consequently the number of vertices of odd degree is even.
] <dm-g-thm-handshake>

#proof[
  Count the pairs $(v, e)$ with $v in V$, $e in E$ and $v$ incident with $e$. Grouping by vertices gives $sum_(v in V) d(v)$ pairs, because $v$ is incident with exactly $d(v)$ edges. Grouping by edges gives $2 |E|$ pairs, because every edge has exactly two endpoints. This proves the identity. The right-hand side is even, so the sum of the degrees is even; a sum of integers is even exactly when it contains an even number of odd summands, so the number of odd-degree vertices is even.
]

The same count works for a finite multigraph if a loop contributes $2$ to the degree: each non-loop edge is counted twice and each loop twice as well. For a finite directed graph, counting pairs $(v, a)$ with $a$ leaving $v$ gives
$
  sum_v d^+(v) = |A|,
$
and counting pairs with $a$ entering $v$ gives
$
  sum_v d^-(v) = |A|;
$
loops are counted once on each side, which is consistent with the convention above.

#example("A graph with two components")[
  Let $V = {1, 2, 3, 4, 5, 6, 7}$ and let $E$ consist of
  $ 12, 23, 31, 34, 45, 56, 46. $
  There are seven edges. The degrees are
  $
    d(1) &= 2, quad d(2) = 2, quad d(3) = 3, quad d(4) = 3, \
    d(5) &= 2, quad d(6) = 2, quad d(7) = 0,
  $
  and their sum is $14 = 2 dot 7$, as the handshake lemma requires. The components are ${1, 2, 3, 4, 5, 6}$ and ${7}$: the first six vertices are linked by the edges $12, 23, 34, 45, 56$ and the remaining edges $31$ and $46$ close the two triangles $1-2-3-1$ and $4-5-6-4$. A spanning tree of the first component is the path
  $ 1 - 2 - 3 - 4 - 5 - 6, $
  obtained by deleting $31$ and $46$; it has five edges on six vertices. The sequence $1, 2, 3, 1, 2$ is a walk but not a trail, because the edge $12$ occurs twice. The sequence $1, 2, 3, 4, 5, 6, 4$ is a trail from $1$ to $4$ but not a path, because $4$ occurs twice. The cycle $1-2-3-1$ is a closed trail whose vertices are distinct.
] <dm-g-example-small>

When $V$ is infinite, the degree of a vertex may be an infinite cardinal and the sum in the handshake lemma needs a convention for infinite sums. The one-way infinite ray with vertices $0, 1, 2, dots$ and edges between consecutive integers is connected and acyclic; it has one vertex of degree $1$ and all others of degree $2$. There is no finite edge count to compare with the degree sum, and the parity conclusion fails: there is exactly one odd-degree vertex.

The Lean module records the equivalence behind the definition of reachability in a region that this chapter does not display. Its declaration `reachable_iff` states
`G.Reachable u v <-> Relation.ReflTransGen G.Adj u v`
for an arbitrary vertex type: a graph walk and a finite chain of adjacent steps are the same relation. The two displayed regions later are the tree statements and Hall's theorem; this third region is the bridge between #("\u{00A7}")1 and the closure language of Part I.

== Trees and forests <dm-g-sec-trees>

#recall("Natural-number and structural induction")[
  By #part-ref(<co5-thm-induction>, [Part I, Chapter 5]), induction on $|V(G)|$ handles finite graphs by peeling a vertex, while #part-ref(<co5-def-structural-induction>, [structural induction]) applies to rooted trees built recursively from child subtrees.
]

#definition("Forest, tree, leaf and spanning tree")[
  A *forest* is a graph with no cycles, a *tree* is a nonempty connected forest, a *leaf* is a vertex of degree $1$ (vertices of degree at least $2$ are *inner*), and a *spanning tree* of $G$ is a spanning subgraph that is a tree:
  $
    G "is a forest" &<=> "no subgraph of" G "is a cycle", \
    T "is a tree" &<=> T "is a forest and" T "is connected", \
    v "is a leaf of" T &<=> d_T (v) = 1, \
    T "is a spanning tree of" G &<=> T subset.eq G and V(T) = V(G) and T "is a tree".
  $
  Similarly, a *spanning forest* is a spanning subgraph that is a forest. A single vertex with no edges is a tree and has no leaf under this definition.
] <dm-g-def-tree>

Specifying one distinguished vertex turns an unrooted tree into a parent--child hierarchy once we verify that paths between vertices are unique (@dm-g-thm-unique-path below).

#definition("Rooted tree")[
  A *rooted tree* is a tree $T$ together with a distinguished vertex $r$, its *root*. For $v != r$, the *parent* of $v$ is the unique neighbor of $v$ on the path from $r$ to $v$; the *children* of $v$ are the neighbors whose parent is $v$, and the *subtree* $T_v$ rooted at $v$ is the subgraph induced by $v$ and all vertices whose path from $r$ passes through $v$:
  $
    "children of" v &= {u in V(T) without {r} : "parent"(u) = v}, \
    T_v &= T[{w in V(T) : v "lies on the path from" r "to" w}].
  $
  The *height* of the rooted tree is the supremum of the distances from $r$ to its vertices, with height $infinity$ when those distances are unbounded.
] <dm-g-def-rooted>

The parent is well defined by the unique-path property proved below, but the definition is stated first because the induction principle for rooted trees is used in the proof of the edge count. The structural-induction principle in #part-ref(<co5-def-structural-induction>, [Part I Core, Chapter 5]) specializes to finite rooted trees: prove $P(T)$ for the one-vertex tree and prove it for a root whose child subtrees all satisfy $P$. This is ordinary induction on $|V(T)|$ by #part-ref(<co5-thm-induction>, [Part I Core, Chapter 5, natural-number induction]), since every proper subtree has fewer vertices. The leaf induction used below is a different induction on the same finite cardinality; both are instances of well-founded induction on the number of vertices.

#lemma("Leaves of a finite tree")[
  Let $T$ be a finite tree with at least two vertices. Then $T$ has at least two leaves. Moreover, if $v$ is a leaf, then $T - v$ is a tree.
] <dm-g-lem-leaf>

#proof[
  Let $v_0 v_1 dots v_k$ be a path of maximum length in $T$; since $T$ has an edge, $k >= 1$. We claim that $v_0$ is a leaf. If $v_0$ had a neighbor $w$ different from $v_1$, then $w$ cannot lie on the path, because a repetition of a vertex would give a cycle in the tree; hence $w v_0 v_1 dots v_k$ would be a longer path, contradicting maximality. Thus $v_0$ has exactly one neighbor, and the same argument at the other end shows that $v_k$ is a leaf. For the second claim, $T - v$ is acyclic because it is a subgraph of a tree. It is connected: any path in $T$ between two vertices of $T - v$ that passed through $v$ would have to enter and leave $v$ through two distinct edges, but $v$ has only one incident edge, so no such path exists. Hence $T - v$ is a nonempty connected forest, that is, a tree.
]

#theorem("Trees and unique paths")[
  A *nonempty* graph $T$ is a tree if and only if for every pair of vertices $u, v in V(T)$ there is exactly one path from $u$ to $v$.
] <dm-g-thm-unique-path>

#proof[
  Suppose first that $T$ is a tree. Existence is connectedness. If two distinct paths join $u$ to $v$, choose a first vertex $x$ after which they differ and the next vertex $y$ at which they meet again; the two segments from $x$ to $y$ have no internal vertex in common and together form a cycle, contradicting acyclicity. For $u = v$, the trivial path is the only path, because a path has no repeated vertices and a nontrivial closed walk repeats its endpoint. Conversely, suppose every pair has exactly one path. Then $T$ is connected, because a path exists. If $T$ contained a cycle and $u, v$ were two distinct vertices on it, the two arcs of the cycle would be two distinct paths from $u$ to $v$, a contradiction. Hence $T$ is acyclic.
]

#example("Connectedness alone does not give unique paths")[
  In the triangle $C_3$ with vertices $1, 2, 3$, there are two paths from $1$ to $2$: the edge $12$ and the path $1-3-2$. The graph is connected and has a cycle, so it satisfies the hypothesis of connectedness but not acyclicity, and the conclusion of @dm-g-thm-unique-path fails. This shows that both halves of the definition of a tree are used in the unique-path theorem.
] <dm-g-example-cycle-counter>

#theorem("Edge count for finite trees")[
  Let $G$ be a finite graph with $n$ vertices. The following are equivalent:
  + $G$ is a tree;
  + $G$ is connected and $|E(G)| = n - 1$;
  + $G$ is acyclic and $|E(G)| = n - 1$.
] <dm-g-thm-edge-count>

#proof[
  *(i) implies (ii).* Induct on $n$ using #part-ref(<co5-thm-induction>, [Part I Core, Chapter 5, natural-number induction]). For $n = 1$ there are no edges. For $n >= 2$, @dm-g-lem-leaf gives a leaf $v$; the graph $G - v$ is a tree on $n - 1$ vertices, so by induction it has $n - 2$ edges. The vertex $v$ is incident with exactly one edge of $G$, and that edge is not in $G - v$, so $G$ has $n - 1$ edges. Connectedness is part of the definition of a tree.

  *(i) implies (iii).* A tree is acyclic by definition, and the edge count is the one just proved.

  *(ii) implies (i).* Let $T$ be a spanning tree of $G$. Such a tree exists: choose an inclusion-minimal connected spanning subgraph; if it contained a cycle, deleting an edge of that cycle would leave it connected, contradicting minimality. By the already proved direction, $T$ has $n - 1$ edges. Since $T$ is a subgraph of $G$ and $G$ also has $n - 1$ edges, $T = G$, so $G$ is acyclic.

  *(iii) implies (i).* Let $c$ be the number of components of $G$, with component sizes $n_1, dots, n_c$. Each component is a tree, so by the first direction it has $n_i - 1$ edges. Hence
  $
    |E(G)| = sum_i (n_i - 1) = n - c.
  $
  Since $|E(G)| = n - 1$, we get $c = 1$, so $G$ is connected and therefore a tree.
]

#remark("Two further characterizations")[
  A finite nonempty graph is a tree exactly when it is *minimally connected*: connected, and deleting any edge disconnects it. It is also a tree exactly when it is *maximally acyclic*: acyclic, and adding any missing edge creates a cycle. The first follows because in a connected graph an edge lies on a cycle precisely when deleting it leaves the graph connected; the second because a missing edge $u v$ closes a cycle exactly when $u$ and $v$ are already joined by a path. Minimal connectedness extracts a spanning tree in *(ii) implies (i)* of @dm-g-thm-edge-count.
]

The finiteness hypothesis in @dm-g-thm-edge-count cannot be dropped. Let $T$ be the graph with vertex set $ZZ$ and edges ${i, i+1}$ for all $i in ZZ$. It is connected: from $i$ to $j$ one walks monotonically along the intervening integers. It is acyclic: a cycle would have a leftmost vertex, and that vertex would need two incident edges going right, which the graph does not have. But every vertex has degree $2$, so $T$ has no leaf, and the leaf induction has no starting point. The finite conclusion $|E| = |V| - 1$ is not even meaningful for this countable graph.

#lean-source("/lean/DiscreteMathematics/GraphTheory.lean", "p5-graph-tree")
#block(width: 100%)[
  #scale(90%, reflow: true, origin: left+top)[
    #lean-snippet("/lean/DiscreteMathematics/GraphTheory.lean", "p5-graph-tree")
  ]
]

The region displays two checked statements. The first,
`tree_unique_path {V : Type*} {G : SimpleGraph V} (h : G.IsTree) (v w : V) : exists ! p : G.Walk v w, p.IsPath`,
says that a tree has a unique *walk* that is a path between any two vertices, with no finiteness hypothesis at all. Here `G.IsTree` is mathlib's predicate combining connectedness and acyclicity, `G.Walk v w` is the inductive type of walks from $v$ to $w$, and `p.IsPath` says that the walk has no repeated vertices. The uniqueness is literal uniqueness of the walk, which is stronger than uniqueness of the vertex sequence; in a simple graph the two agree, because an edge is determined by its endpoints. The second statement,
`tree_edge_count {V : Type*} {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet] (h : G.IsTree) : G.edgeFinset.card + 1 = Fintype.card V`,
is the finite edge count in the form $|E| + 1 = |V|$, which avoids truncated subtraction on `Nat`. Both `Fintype V` and `Fintype G.edgeSet` are explicit hypotheses: the first makes the vertex set finite, the second makes the edge set finite so that `G.edgeFinset` is available. The statement does not assert the converse characterizations of @dm-g-thm-edge-count; it is the single implication from a tree to its edge count, and the other directions are proved above in ordinary mathematics.

== Homomorphisms, subgraphs and minors <dm-g-sec-maps>

#definition("Homomorphism, isomorphism and embedding")[
  A *homomorphism* $f : G -> H$ is a map $f : V(G) -> V(H)$ such that
  $ forall u, v in V(G), space (u ~_G v ==> f(u) ~_H f(v)). $
  An *isomorphism* is a bijective homomorphism whose inverse is also a homomorphism. Equivalently, a bijection $f$ satisfying
  $ forall u, v in V(G), space (u ~_G v <=> f(u) ~_H f(v)). $
  An *embedding* is an injective homomorphism that reflects adjacency:
  $ forall u, v in V(G), space (u ~_G v <=> f(u) ~_H f(v)). $
  We write $G tilde.equiv H$ when an isomorphism exists. The identity map is a homomorphism, and a composition of homomorphisms is a homomorphism, so simple graphs and homomorphisms form a category; this is one of the examples of the categorical language developed in Part II (#part-ref(<co2-unit-categories>, [Chapter 1])).
] <dm-g-def-hom>

The distinction between a bijective homomorphism and an isomorphism is the distinction between preserving adjacency and reflecting it. A bijection can collapse two non-adjacent vertices onto an adjacent pair; then the inverse fails to preserve adjacency. This is not a pathology of small examples: it is exactly what a graph homomorphism is allowed to do, and it is why colorings, which map a graph into a complete graph, are homomorphisms rather than embeddings.

#definition("Subgraph, induced subgraph and deletion")[
  A *subgraph* $H subset.eq G$ has $V(H) subset.eq V(G)$ and $E(H) subset.eq E(G)$ with every edge of $H$ keeping its endpoints in $G$; it is *spanning* if $V(H) = V(G)$. For $U subset.eq V(G)$, the *induced subgraph* $G[U]$ retains all edges of $G$ with both endpoints in $U$:
  $
    H subset.eq G &<=> V(H) subset.eq V(G) \
      &quad and E(H) subset.eq {{u, v} in E(G) : u, v in V(H)}, \
    H "is spanning in" G &<=> H subset.eq G and V(H) = V(G), \
    G[U] &= (U, space {{u, v} in E(G) : u, v in U}), \
    G - U &= G[V without U], quad G - v = G[V without {v}], \
    G - e &= (V(G), space E(G) without {e}).
  $
] <dm-g-def-subgraph>

Deletions can only shrink degrees and keep vertices distinct, whereas contracting an edge merges two adjacent endpoints into one vertex; for example, deleting an edge of $C_4$ yields $P_4$, while contracting an edge of $C_4$ yields $C_3$.

#definition("Contraction and minor")[
  Let $e = u v$ be an edge of $G$. The *contraction* $G slash e$ is obtained by deleting $u$ and $v$, adding a new vertex $x$, and replacing every edge incident with $u$ or $v$ by an edge incident with $x$; loops are deleted and parallel edges are merged, so the result is again a simple graph. A graph $H$ is a *minor* of $G$, written $H prec.curly.eq G$, if $H$ can be obtained from $G$ by a finite sequence of vertex deletions, edge deletions and edge contractions. For finite graphs, equivalently, $H prec.curly.eq G$ holds if and only if there exists a family $(B_x)_(x in V(H))$ of *branch sets* in $V(G)$ satisfying:
  $
    &(forall x in V(H), space B_x != emptyset and G[B_x] "is connected") \
    &and (forall x, y in V(H), space (x != y ==> B_x inter B_y = emptyset)) \
    &and (forall {x, y} in E(H), space exists u in B_x, exists v in B_y, space u ~_G v).
  $
  For infinite graphs, only the finite-sequence definition is used here; the branch-set equivalence is asserted only for finite graphs.
] <dm-g-def-minor>

#reference-note[For finite graphs, the equivalence between the operational definition and the branch-set description is standard; Diestel #("\u{00A7}")1.7 develops it, and we use only the description, not a new proof. We do not assert this equivalence for the finite-sequence convention on infinite graphs. Contracting an edge of a $4$-cycle produces a triangle, so $C_3 prec.curly.eq C_4$; deleting a vertex of $K_4$ produces $K_3$, so $K_3 prec.curly.eq K_4$.]

#example("A bijective homomorphism that is not an isomorphism")[
  Let $G$ be the path $0 - 1 - 2$ and let $H$ be the triangle $K_3$ on ${0, 1, 2}$. The identity map $f : V(G) -> V(H)$ is bijective. It is a homomorphism: the only edges of $G$ are $01$ and $12$, and their images $01$ and $12$ are edges of $H$. It is not an isomorphism, because $f^(-1)$ is not a homomorphism: $0$ and $2$ are adjacent in $H$ but not in $G$. Equivalently, $f$ does not reflect adjacency. The same phenomenon occurs for the identity from the empty graph on two vertices to $K_2$.
] <dm-g-example-bijective>

A graph homomorphism sends walks to walks, because adjacent steps remain adjacent steps. It sends cycles to closed walks, but the image of a cycle need not be a cycle: a path of length $2$ can be folded onto a single edge, and a $4$-cycle can be folded onto a $2$-edge path. Because homomorphisms may identify non-adjacent vertices, they model colorings and constraint assignments, whereas embeddings reflect adjacency and therefore preserve induced subgraphs.

#proposition("Colorings are homomorphisms to complete graphs")[
  Let $G$ be a graph and $n >= 1$. A proper $n$-coloring of $G$ is a map $c : V(G) -> {1, dots, n}$ with
  $ forall u, v in V(G), space (u ~ v ==> c(u) != c(v)). $
  Proper $n$-colorings of $G$ are exactly homomorphisms $G -> K_n$. If $G$ is nonempty and admits a proper finite coloring, its chromatic number $chi(G)$ is the least positive integer $n$ for which a homomorphism $G -> K_n$ exists. In particular, a nonempty edgeless graph has $chi(G) = 1$.
] <dm-g-prop-coloring>

#proof[
  In $K_n$, two vertices are adjacent exactly when they are distinct. The homomorphism condition $u ~ v => c(u) ~ c(v)$ therefore says precisely that adjacent vertices of $G$ receive distinct values in ${1, dots, n}$, which is the definition of a proper coloring. In the finitely colorable nonempty case, the chromatic number is by definition the least such $n$. If $G$ has no edges, the constant map to $K_1$ is a homomorphism, and no graph with an edge maps to $K_1$, since $K_1$ has no edge to receive the image of an edge.
]

#remark("The minor relation")[
  The minor relation is reflexive, because the identity sequence of operations is allowed, and transitive, because sequences of deletions and contractions compose. On isomorphism classes of finite graphs it is a partial order: if $H prec.curly.eq G$ and $G prec.curly.eq H$, then each graph has at least as many vertices as its minor, so the two vertex counts agree. No vertex deletion or contraction can occur in either sequence. Only edge deletions remain, and the edge counts likewise cannot decrease in either direction; hence the edge sets agree up to isomorphism. The graph minor theorem --- that finite graphs are well-quasi-ordered by $prec.curly.eq$ --- is not proved here; Diestel #("\u{00A7}")12.1 develops the well-quasi-ordering framework in which it is stated.

  Antisymmetry fails for the finite-sequence convention on infinite graphs. Let $G$ be the complete graph on countably infinitely many vertices, and let $H$ be obtained by deleting one edge $a b$. Deleting $a b$ gives $H prec.curly.eq G$. Choose a third vertex $c$ and contract the edge $a c$ in $H$. The merged vertex is adjacent to $b$ via $c b$ and to every other remaining vertex, while all pairs of remaining vertices are adjacent; the result is complete and countably infinite, so $G prec.curly.eq H$. Yet $G$ and $H$ are not isomorphic, since $G$ is complete and $H$ is not. Thus the relation on isomorphism classes of arbitrary graphs is a preorder, not a partial order.
]

== Bipartite graphs and matchings <dm-g-sec-matching>

#definition("Bipartite graph and bipartition")[
  A graph $G$ is *bipartite* if there is a partition $V(G) = A union B$ into disjoint parts such that every edge joins $A$ to $B$:
  $
    A inter B = emptyset, quad A union B = V(G), \
    forall u, v in V(G), space (u ~ v ==> ((u in A and v in B) or (u in B and v in A))).
  $
  The pair $(A, B)$ is a *bipartition* (allowing an empty part). A graph with no edges is bipartite for every partition of its vertices. The *complete bipartite graph* $K_(m,n)$ has parts of sizes $m$ and $n$ and all edges between the parts. A connected bipartite graph has a bipartition unique up to swapping the two parts; a disconnected graph has one independent choice per component.
] <dm-g-def-bipartite>

#theorem("Bipartite graphs and odd cycles")[
  A finite graph is bipartite if and only if it has no cycle of odd length.
] <dm-g-thm-odd-cycle>

#proof[
  Suppose first that $G$ is bipartite with bipartition $(A, B)$. Every edge crosses between $A$ and $B$, so along a cycle the vertices alternate between the two parts. A closed walk that returns to its starting part must have even length, so every cycle has even length.

  Conversely, suppose $G$ has no odd cycle. It is enough to color each component separately, so assume $G$ is connected and choose a vertex $r$. For each vertex $v$, let $d(v)$ be the minimum length of a walk from $r$ to $v$; this is finite because $G$ is connected. Put $A = {v : d(v) " is even"}$ and $B = {v : d(v) " is odd"}$. For an edge $u v$, the inequality $|d(u) - d(v)| <= 1$ holds, since a shortest walk to $u$ followed by $u v$ is a walk to $v$, and symmetrically. If $d(u) = d(v)$, then the two shortest walks together with $u v$ form a closed walk of odd length $2 d(u) + 1$. A shortest odd closed walk is a cycle: if it repeated an internal vertex, splitting it there would produce a shorter odd closed walk. This would be an odd cycle, contrary to hypothesis. Hence $d(u)$ and $d(v)$ have opposite parity, every edge crosses between $A$ and $B$, and $G$ is bipartite.
]

The finiteness in @dm-g-thm-odd-cycle is used to choose a root in each component without invoking a choice principle for an arbitrary set of components. The equivalence itself is also true for infinite graphs under a suitable formulation, but the shortest-walk argument needs every vertex to be at finite distance from a chosen root, which is exactly connectedness; the finite hypothesis is the inexpensive way to handle all components at once.

#definition("Matching, saturation and vertex cover")[
  A *matching* in $G$ is a set $M subset.eq E(G)$ of pairwise disjoint edges; it *saturates* $S subset.eq V(G)$ if every vertex of $S$ meets an edge of $M$, and is *perfect* if it saturates $V(G)$. A *vertex cover* is a set $C subset.eq V(G)$ meeting every edge:
  $
    M "is a matching" &<=> M subset.eq E(G) \
      &quad and forall e, e' in M, space (e != e' ==> e inter e' = emptyset), \
    M "saturates" S &<=> forall v in S, exists e in M, space v in e, \
    M "is perfect" &<=> forall v in V(G), exists e in M, space v in e, \
    C "is a vertex cover" &<=> C subset.eq V(G) \
      &quad and forall e in E(G), space C inter e != emptyset.
  $
  For finite $G$, the *matching number* is $nu(G) = max{|M| : M "is a matching"}$ and the *vertex-cover number* is $tau(G) = min{|C| : C "is a vertex cover"}$.
] <dm-g-def-matching>

Every edge of a matching needs a distinct vertex of a vertex cover, so $nu(G) <= tau(G)$ for every graph. In a finite bipartite graph the two numbers are equal (@dm-g-thm-konig), while Hall's theorem characterizes when a matching saturates one entire side.

#theorem("Hall's marriage theorem")[
  Let $G$ be a finite bipartite graph with bipartition $(A, B)$. Write $N(S) = union.big_(s in S) N(s)$ for the neighborhood of $S subset.eq A$. Then:
  $
    (exists "matching" M "saturating" A) &<=> (forall S subset.eq A, space |N(S)| >= |S|).
  $
] <dm-g-thm-hall>

*Proof strategy.* Necessity is immediate from distinct matched partners. For sufficiency, induct on $|A|$ by splitting into whether some proper nonempty subset $S subset A$ is tight ($|N(S)| = |S|$)---decomposing into $S union N(S)$ and the complement---or every proper nonempty subset has slack ($|N(S)| > |S|$), allowing one arbitrary match without breaking Hall's condition.

#proof[
  If a matching saturates $A$, the partners of the vertices of $S$ are distinct vertices of $N(S)$, so $|N(S)| >= |S|$. This proves necessity.

  For sufficiency, induct on $|A|$. The case $A = emptyset$ is trivial. Assume $A$ is nonempty and Hall's condition holds.

  *Case 1: some proper nonempty $S subset A$ satisfies $|N(S)| = |S|$.* The induced bipartite graph on $S union N(S)$ is smaller, and it satisfies Hall's condition: for $T subset.eq S$, its neighborhood there is $N(T)$, and $|N(T)| >= |T|$ by hypothesis. By induction it has a matching saturating $S$. Let $A' = A without S$ and $B' = B without N(S)$, and consider the remaining graph on $A' union B'$. For $T subset.eq A'$, the set $N(S union T)$ is contained in $N(S) union N(T)$, so
  $
    |S| + |T| &<= |N(S union T)| \
    &<= |N(S)| + |N(T) without N(S)| \
    &= |S| + |N_(G')(T)|.
  $
  Hence $|N_(G')(T)| >= |T|$, and induction gives a matching saturating $A'$. The two matchings are disjoint because they use disjoint vertex sets, and together they saturate $A$.

  *Case 2: every proper nonempty $S subset A$ satisfies $|N(S)| > |S|$.* Choose any $a in A$ and any $b in N(a)$; the set $N(a)$ is nonempty by Hall's condition applied to ${a}$. Match $a$ with $b$ and remove both vertices, leaving $A' = A without {a}$ and $B' = B without {b}$. For $T subset.eq A'$, the neighborhood in the remaining graph is $N(T) without {b}$ if $b in N(T)$, and $N(T)$ otherwise. If $T = emptyset$, Hall's condition in the remaining graph is immediate. For nonempty $T subset.eq A'$, it is a proper nonempty subset of $A$, so the strict inequality of this case gives $|N(T)| >= |T| + 1$. If $b in N(T)$, then $|N_(G')(T)| = |N(T)| - 1 >= |T|$; if $b in.not N(T)$, then $|N_(G')(T)| = |N(T)| >= |T| + 1$. Thus Hall's condition persists, and induction yields a matching saturating $A'$; adding the edge $a b$ saturates $A$.
]

#figure(
  grid(
    columns: 2,
    gutter: 0.35cm,
    align(center)[
      #text(size: 9pt, weight: "bold")[A matching saturates $A$]
      #dgm-image("discrete-mathematics-chapters-ch02-graph-244-hall-saturating")
    ],
    align(center)[
      #text(size: 9pt, weight: "bold")[Hall failure: $|S|=3$, $|N(S)|=2$]
      #dgm-image("discrete-mathematics-chapters-ch02-graph-244-hall-failure")
    ],
  ),
  caption: [Left: the green edges form a matching saturating all three vertices of $A$. Right: the highlighted set $S=A$ has exactly two neighbors, $b_1$ and $b_2$, so $|N(S)|=2<3=|S|$; $b_3$ is isolated.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <dm-g-hall-visualization>

#theorem("K\u{00F6}nig's theorem")[
  In a finite bipartite graph, the maximum size of a matching equals the minimum size of a vertex cover:
  $ nu(G) = tau(G). $
] <dm-g-thm-konig>

#reference-note[K#("\u{00F6}")nig's theorem can be deduced from Hall's theorem (Diestel #("\u{00A7}")2.1); we quote it here rather than reproducing that reduction. The inequality $nu(G) <= tau(G)$ is immediate in every graph and was noted above. While Hall decides whether one side of a bipartition can be saturated and K#("\u{00F6}")nig equates the two numerical invariants $nu(G)$ and $tau(G)$, the alternating-reachability search below builds a minimum vertex cover witnessing $nu(G) = tau(G)$ directly from a maximum matching.]

#theorem("Berge's augmenting-path theorem")[
  Let $G$ be finite and let $M$ be a matching. An *$M$-augmenting path* is a path whose endpoints are not saturated by $M$ and whose edges alternate between outside and inside $M$, starting and ending with edges outside $M$. Then $M$ is maximum if and only if no $M$-augmenting path exists.
] <dm-g-thm-augmenting-path>

#proof[
  If $P$ is an augmenting path, replacing its edges in $M$ by its edges outside $M$ gives a matching with one more edge. Conversely, let $M'$ be a maximum matching with $|M'| > |M|$. The graph formed by the edges belonging to exactly one of $M$ and $M'$ has components that are alternating paths and cycles. Since $M'$ has more edges, at least one path component has one more $M'$-edge; its endpoints are unmatched by $M$, so it is an $M$-augmenting path.
]

In a bipartite graph with parts $A$ and $B$, orient unmatched edges from $A$ to $B$ and matched edges from $B$ to $A$. A search from unmatched vertices of $A$ to an unmatched vertex of $B$ finds an augmenting path when one exists. Repeating the search and toggling along each path terminates after at most $floor(|V| slash 2)$ augmentations; Berge's theorem certifies that the final matching $M$ is maximum. When no augmenting path remains, let $Z subset.eq A union B$ be the set of vertices reachable via these directed alternating paths from the $M$-unmatched vertices of $A$ (including those unmatched vertices themselves). Every vertex in $B inter Z$ must be matched (an unmatched one would end an augmenting path), and no edge joins $A inter Z$ to $B without Z$ (an unmatched edge would enter $Z$, while a matched edge into $a in A inter Z$ is the unique way $Z$ can enter $a$ and forces its $B$-partner into $Z$). Hence $C = (A without Z) union (B inter Z)$ is a vertex cover, and each edge of $M$ contributes exactly one endpoint to $C$ (either its $A$-endpoint lies outside $Z$, or its $A$-endpoint lies in $Z$ and pulls its $B$-partner into $B inter Z$), so $|C| = |M|$ and $C$ witnesses K#("\u{00F6}")nig's equality (@dm-g-thm-konig). For example, if the bipartite graph has edges $a_1b_1$, $a_2b_1$ and $a_1b_2$, the one-edge matching ${a_1b_1}$ is improved along the augmenting path $a_2b_1a_1b_2$ to ${a_2b_1, a_1b_2}$. The augmentation explicitly undoes an earlier choice rather than merely adding a new edge.

#lean-source("/lean/DiscreteMathematics/GraphTheory.lean", "p5-graph-hall")
#block(width: 100%)[
  #scale(90%, reflow: true, origin: left+top)[
    #lean-snippet("/lean/DiscreteMathematics/GraphTheory.lean", "p5-graph-hall")
  ]
]

The displayed region contains `hall_marriage`:
`hall_marriage {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {p_1 p_2 : Set V} (hb : G.IsBipartiteWith p_1 p_2) (h : forall  s <= p_1, s.ncard <= (\u{22C3} x in s, G.neighborSet x).ncard) : exists  M : G.Subgraph, p_1 <= M.verts /\ M.IsMatching`.
The hypothesis `G.IsBipartiteWith p_1 p_2` says that $p_1$ and $p_2$ are disjoint and that every edge has one end in each; it does not require $p_1 union p_2$ to be all of $V$, so vertices outside both parts are unconstrained. `G.LocallyFinite` says that every neighbor set is finite, which is what makes `s.ncard` and the union of neighbor sets well behaved; the vertex type itself is not assumed finite. The hypothesis $h$ is Hall's condition for every subset $s$ of $p_1$, written with `Set.ncard`; for infinite $s$ that cardinal is $0$ by convention, so the substantive content is on finite $s$. The conclusion is a subgraph $M$ whose vertex set contains $p_1$ and whose edge set is a matching, so every vertex of $p_1$ is covered. The Lean declaration verifies Hall's matching criterion, not K#("\u{00F6}")nig's min--max theorem (@dm-g-thm-konig) or Menger's disjoint-paths theorem (@dm-g-thm-menger).

== Connectivity and Menger's theorem <dm-g-sec-connectivity>

#definition("Vertex and edge connectivity")[
  A *vertex cut* of $G$ is a set $X subset.eq V(G)$ such that $G - X$ is disconnected or has one vertex; an *edge cut* is a set $F subset.eq E(G)$ such that $G - F$ is disconnected; and for $k >= 1$, $G$ is *$k$-connected* if $|V(G)| > k$ and $G - X$ stays connected whenever $|X| < k$:
  $
    X "is a vertex cut" &<=> X subset.eq V(G) \
      &quad and (G - X "is disconnected or" |V(G - X)| = 1), \
    F "is an edge cut" &<=> F subset.eq E(G) and G - F "is disconnected", \
    G "is" k"-connected" &<=> |V(G)| > k \
      &quad and forall X subset.eq V(G), space (|X| < k ==> G - X "is connected").
  $
  The *vertex connectivity* $kappa(G)$ is the least size of a vertex cut (with $kappa(K_n) = n - 1$ for $n >= 1$ and $kappa(G) = 0$ if disconnected), and the *edge connectivity* $lambda(G)$ is the least size of an edge cut (with $lambda(K_n) = n - 1$ for $n >= 2$, $lambda(K_1) = 0$, and $lambda(G) = 0$ if disconnected). Equivalently, $G$ is $k$-connected iff $kappa(G) >= k$ and $|V(G)| > k$.
] <dm-g-def-connectivity>

The convention for complete graphs makes the inequalities below uniform: $K_n$ has no vertex cut of size smaller than $n - 1$, because deleting fewer than $n - 1$ vertices leaves at least two vertices, and any two vertices of a complete graph are adjacent. For a path $P_n$ with $n >= 3$, removing an internal vertex disconnects the path, so $kappa(P_n) = 1$, and removing one edge disconnects it, so $lambda(P_n) = 1$. The two connectivity numbers can differ from each other and from the minimum degree: two copies of $K_4$ sharing exactly one vertex have $kappa = 1$, $lambda = 3$ and $delta = 3$. The shared vertex alone is a vertex cut; three edges from it to one copy form an edge cut; and no smaller edge cut exists because each $K_4$ is $3$-edge-connected.

#definition("Separators and A-B paths")[
  Let $A, B subset.eq V(G)$ be disjoint vertex sets. For paths $P = v_0 v_1 dots v_r$ and $Q$ in $G$, write $"Int"(P) = V(P) without {v_0, v_r}$ for the internal vertices of $P$. Then an *$A$--$B$ path*, a *separator* $X subset.eq V(G)$, and the three path-disjointness relations are characterized by:
  $
    P "is an" A"--"B "path" &<=> v_0 in A and v_r in B \
      &quad and "Int"(P) inter (A union B) = emptyset, \
    X "separates" A "from" B &<=> X subset.eq V(G) \
      &quad and forall A"--"B "path" R "in" G, space V(R) inter X != emptyset, \
    P, Q "internally disjoint" &<=> "Int"(P) inter V(Q) = emptyset \
      &quad and "Int"(Q) inter V(P) = emptyset, \
    P, Q "vertex-disjoint" &<=> V(P) inter V(Q) = emptyset, \
    P, Q "edge-disjoint" &<=> E(P) inter E(Q) = emptyset.
  $
  Equivalently, $X$ separates $A$ from $B$ iff $G - X$ contains no $A$--$B$ path (so $X$ may meet $A$ or $B$). Internally vertex-disjoint paths may share endpoints, whereas vertex-disjoint paths share no vertices at all; local vertex Menger uses the former and set vertex Menger uses the latter. Disjointness of $A$ and $B$ rules out length-zero paths.
] <dm-g-def-separator>

To see how these disjointness conditions differ, take $K_4$ minus an edge $u v$ ($A = {u}$, $B = {v}$): the two length-$2$ paths through the remaining vertices are internally vertex-disjoint and edge-disjoint, whereas in two triangles sharing a single vertex $x$, a pair of vertices from opposite triangles other than $x$ admits exactly $1$ internally vertex-disjoint path but $2$ edge-disjoint paths. For triangles $x a b$ and $x c d$, the paths $a - x - c$ and $a - b - x - d - c$ share the internal vertex $x$ but share no edge; the degree of $a$ rules out a third edge-disjoint path. Menger's theorem equates these maximum path counts with minimum separator sizes in every finite graph.

#theorem("Menger's theorem")[
  Let $G$ be a finite graph.
  + *(Local vertex form.)* For distinct nonadjacent vertices $u, v$, the maximum number of internally vertex-disjoint $u$--$v$ paths equals the minimum size of a set $X subset.eq V(G) without {u, v}$ such that $G - X$ contains no $u$--$v$ path. The endpoint exclusion makes the minimum separator well-defined even though paths may share $u$ and $v$.
  + *(Set vertex form.)* For disjoint sets $A, B subset.eq V(G)$, the maximum number of pairwise vertex-disjoint $A$--$B$ paths equals the minimum size of a set $X subset.eq V(G)$ such that $G - X$ contains no $A$--$B$ path. Separators may include terminals; this is necessary when an edge joins $A$ directly to $B$, since deleting internal vertices cannot meet that path.
  + *(Connectivity form.)* For $k >= 1$ and $|V(G)| > k$, $G$ is $k$-connected if and only if every pair of distinct nonadjacent vertices is joined by $k$ internally vertex-disjoint paths.
  + *(Edge form.)* For distinct vertices $u, v$, the maximum number of pairwise edge-disjoint $u$--$v$ paths equals the minimum size of an edge set $F subset.eq E(G)$ such that $G - F$ contains no $u$--$v$ path. More generally, for disjoint sets $A, B subset.eq V(G)$, the maximum number of pairwise edge-disjoint $A$--$B$ paths equals the minimum size of an edge set whose deletion leaves no $A$--$B$ path. Edge-disjoint paths may share endpoints.
] <dm-g-thm-menger>

#reference-note[These are the finite vertex and edge forms of Menger's theorem; the proof is not reproduced. Diestel #("\u{00A7}")3.3, Theorem 3.3.1 gives the local vertex theorem and discusses the corresponding edge form; the set formulations are its standard set versions. The endpoint and disjointness conventions are stated explicitly here, in particular to cover directly adjacent terminals in the set and edge forms. We make no infinite-graph min--max claim; the elementary inequality $kappa <= lambda <= delta$ is proved below by a direct counting argument.]

The hard direction of Menger's theorem constructs the stated disjoint paths from the absence of a small separator. For the easy inequality, a vertex separator meets every path in a family of vertex-disjoint $A$--$B$ paths at a distinct vertex; in the local form it meets each internally vertex-disjoint $u$--$v$ path at an internal vertex distinct from those on the other paths. An edge separator meets each edge-disjoint path at a distinct edge. Thus in each form, the number of paths is at most the size of the corresponding separator. The inequality $kappa <= lambda <= delta$ is a quantitative relative of the same idea: a small edge cut produces a small vertex cut, and a vertex of small degree produces a small edge cut.

#theorem("Connectivity is bounded by edge connectivity and minimum degree")[
  For every nonempty finite graph $G$,
  $ kappa(G) <= lambda(G) <= delta(G). $
] <dm-g-thm-connectivity-ineq>

*Proof strategy.* Isolate a minimum-degree vertex for $lambda(G) <= delta(G)$, and then convert an inclusion-minimal edge cut $F$ of size $lambda(G)$ into a vertex cut of size at most $|F|$ either by collecting its endpoints inside one component or by injecting a vertex's neighborhood into $F$.

#proof[

  The second inequality is immediate. If $G$ is disconnected, then $lambda(G) = 0 <= delta(G)$. If $G = K_1$, all three numbers are $0$. Otherwise choose a vertex $v$ of minimum degree. The set of edges incident with $v$ is an edge cut: deleting them isolates $v$, and if $G = K_n$ it leaves $K_(n-1)$ on the other vertices together with $v$. Hence $lambda(G) <= d(v) = delta(G)$.

  For the first inequality, if $G$ is disconnected then $kappa(G) = lambda(G) = 0$; if $G = K_n$ then both are $n - 1$; and if $G = K_1$ both are $0$. Assume therefore that $G$ is connected, not complete, and has at least two vertices. Let $F$ be an edge cut of size $lambda(G)$, chosen inclusion-minimal among the edge cuts of that size.

  If some vertex $v$ is incident with no edge of $F$, let $C$ be the component of $G - F$ containing $v$. No edge of $F$ has both endpoints in $C$: otherwise deleting that edge from $F$ would still leave every edge between $C$ and the rest of the graph, so $G - (F without {e})$ would still be disconnected, contradicting the minimality of $F$. Hence each edge of $F$ has at most one endpoint in $C$, and the set $X$ of endpoints in $C$ has $|X| <= |F| = lambda(G)$. Since $G - F$ is disconnected, $C$ is not all of $V$, and $X$ separates $C without X$, which contains $v$, from $V without C$. Thus $kappa(G) <= |X| <= lambda(G)$.

  If every vertex is incident with an edge of $F$, choose a nonadjacent pair
  $v,w$ (which exists because $G$ is not complete), and let $C$ be the component
  of $G - F$ containing $v$. Assign an edge of $F$ to each neighbor $u$ of $v$.
  If $v u in F$, assign $v u$; then $u$ lies outside $C$, since no edge of $F$
  has both endpoints in $C$. Otherwise $v u$ remains in $G-F$, so $u in C$;
  choose an edge $f_u in F$ incident with $u$. It has exactly one endpoint in
  $C$, by the minimality argument above. These assignments are injective:
  distinct outside neighbors give distinct edges $v u$, and distinct inside
  neighbors give distinct crossing edges $f_u$; no $f_u$ can equal $v u'$ for
  $u'$ outside $C$, because the unique endpoint of $v u'$ in $C$ is $v$, not
  $u$. Thus $d(v) <= |F| = lambda(G)$. Finally, the chosen $w$ is nonadjacent to
  $v$, so both $v$ and $w$ remain in $G - N(v)$, and $v$ is isolated there.
  Hence $G - N(v)$ is disconnected and $kappa(G) <= d(v) <= lambda(G)$.
]

The finite hypothesis in Menger's theorem is essential to its proof, not to the definition of connectivity, whereas @dm-g-thm-connectivity-ineq is a direct counting argument that does not invoke Menger. Specializing Menger's theorem gives two standard characterizations: $k = 1$ is connectedness on at least two vertices, and $k = 2$ states that a finite graph on at least three vertices is $2$-connected exactly when any two distinct vertices lie on a common cycle.

== Cuts and flows <dm-g-sec-flows>

#definition("Network, feasible flow and value")[
  A *network* $N = (D, s, t, c)$ consists of a finite directed graph $D = (V, A)$, two distinct vertices $s$ and $t$, and a capacity function $c : A -> RR_(>= 0)$. Writing $A^-(v)$ and $A^+(v)$ for the arcs entering and leaving $v$, a function $f : A -> RR$ is a *feasible flow* with *value* $|f|$ when
  $
    &forall a in A, quad 0 <= f(a) <= c(a), \
    &forall v in V without {s, t}, quad sum_(a in A^-(v)) f(a) = sum_(a in A^+(v)) f(a), \
    &|f| = sum_(a in A^+(s)) f(a) - sum_(a in A^-(s)) f(a).
  $
] <dm-g-def-network>

For instance, along a directed path $s -> v -> t$ with capacities $c(s v) = 3$ and $c(v t) = 2$, setting $f(s v) = f(v t) = 2$ respects every capacity and conservation at $v$, giving a feasible flow of value $|f| = 2$. To bound $|f|$ from above, we examine source--sink cuts.

#definition("Cut, capacity and flow across a cut")[
  A *cut* of $N$ is a partition $(S, T)$ of $V$ with $s in S$, $t in T$, $S inter T = emptyset$, and $S union T = V$. Writing $A(S, T) = {(u, v) in A : u in S, space v in T}$ for the forward arcs across the cut, its *capacity* and the *flow across* it are
  $
    c(S, T) &= sum_(a in A(S, T)) c(a), \
    f(S, T) &= sum_(a in A(S, T)) f(a) - sum_(a in A(T, S)) f(a).
  $
  Only arcs leaving $S$ contribute to the capacity; arcs entering $S$ do not, which is the convention that makes the min--cut theorem true for directed networks.
] <dm-g-def-cut>

Subtracting the backward flow $sum_(a in A(T, S)) f(a)$ ensures that internal flow circulating inside $S$ cancels out, matching the net source outflow $|f|$ across *every* cut $(S, T)$.

#theorem("Weak duality for flows")[
  Let $N$ be a network, let $f$ be a feasible flow and let $(S, T)$ be a cut. Then
  $ |f| = f(S, T) <= c(S, T). $
] <dm-g-thm-weak-duality>

#proof[
  Sum the net outflow $sum_(a in A^+(v)) f(a) - sum_(a in A^-(v)) f(a)$ over all $v in S$. Since $s in S$ and $t in.not S$, every vertex $v in S without {s}$ satisfies flow conservation and contributes $0$, so the sum equals the net outflow at $s$, namely $|f|$. Regrouping by arcs, every arc with both endpoints in $S$ contributes $+f(a)$ at its tail and $-f(a)$ at its head, so all internal arcs cancel. The only remaining terms are arcs between $S$ and $T$: arcs from $S$ to $T$ contribute $+f(a)$ and arcs from $T$ to $S$ contribute $-f(a)$, so the same sum equals $f(S, T)$. Therefore $|f| = f(S, T)$. Since $0 <= f(a) <= c(a)$ for every arc, the positive part of $f(S, T)$ is at most $c(S, T)$ while the subtracted reverse-flow term is nonnegative, giving $f(S, T) <= c(S, T)$.
]

Weak duality shows that every cut capacity bounds every flow value from above. Conversely, the maximum flow always closes this gap and saturates a minimum cut.

#theorem("Max-flow min-cut")[
  In a finite network with nonnegative real capacities, the maximum value of a feasible flow equals the minimum capacity of a cut:
  $
    max_(f "feasible") |f| = min_((S, T) "cut") c(S, T).
  $
] <dm-g-thm-maxflow>

*Proof strategy.* Take a maximizing feasible flow $f$ (existing by compactness), form the residual network of remaining forward capacity and reversible backward flow, and take $S$ to be all vertices reachable from $s$: absence of an augmenting path keeps $t$ outside $S$ and forces $f(S, T) = c(S, T)$.

#proof-sketch[
  Let $f$ be a flow of maximum value. The feasible flows form a nonempty closed bounded polytope in $RR^(|A|)$ and the value function is continuous, so a maximizing flow exists by compactness; this analytic existence step is omitted here. Build the *residual network* as a directed multigraph, keeping every residual arc tagged with its original arc and whether it is forward or backward: for each arc $a = u v$ with $f(a) < c(a)$ add a forward arc $u v$ of residual capacity $c(a) - f(a)$, and for each arc with $f(a) > 0$ add a backward arc $v u$ of residual capacity $f(a)$. If there were a path from $s$ to $t$ in the residual network, adding the minimum residual capacity to the flow on each original arc used forward and subtracting it on each original arc used backward would increase $|f|$, contradicting maximality. Let $S$ be the set of vertices reachable from $s$ in the residual network; then $t in.not S$. Every arc from $S$ to $T$ is saturated, since otherwise its forward residual arc would leave $S$; every arc from $T$ to $S$ carries zero flow, since otherwise its backward residual arc would leave $S$. Therefore $f(S, T) = c(S, T)$, and @dm-g-thm-weak-duality gives $|f| = c(S, T)$. The integral-capacity augmentation argument in the next result is a separate algorithmic proof: integer increments force termination, whereas augmenting paths with arbitrary real capacities need not terminate.
]

While real capacities relied on compactness to obtain an optimal flow, restricting to integer capacities ensures that each augmenting path adds at least $1$ unit of flow, turning the residual argument into a finite constructive algorithm.

#corollary("Integral maximum flow")[
  If all capacities of a finite network are integers, then some maximum flow is integral.
] <dm-g-cor-integral>

#proof[
  Start with the zero flow and repeatedly augment along a path from $s$ to $t$ in the residual network. All residual capacities are integers throughout: the initial capacities are integers, the flow values are integers, and the residual capacities are differences of integers. The bottleneck of an augmenting path is therefore a positive integer, and the value increases by at least $1$ at each step. The value is bounded above by the capacity of the cut $({s}, V without {s})$, which is a finite integer, so the procedure terminates. At termination there is no augmenting path, and the residual reachable set $S$ from the proof of @dm-g-thm-maxflow satisfies $|f| = c(S, T)$; by weak duality $f$ is maximum, and it is integral by construction.
]

#example("A maximum flow and a minimum cut")[
  Let $N$ have vertices $s, a, b, c, d, t$ and arcs with capacities
  $
    c(s a) = 5, quad c(s b) = 4, quad c(a b) = 2, quad c(a c) = 3,
  $
  $
    c(b c) = 1, quad c(b d) = 4, quad c(c t) = 4, quad c(d t) = 5.
  $
  Define a flow by
  $
    f(s a) = 4, quad f(s b) = 4, quad f(a b) = 1, quad f(a c) = 3,
  $
  $
    f(b c) = 1, quad f(b d) = 4, quad f(c t) = 4, quad f(d t) = 4.
  $
  Every value lies between $0$ and its capacity. Conservation holds at the four internal vertices:
  $
    a: 4 &= 1 + 3, quad b: 4 + 1 = 1 + 4, \
    quad c: 3 + 1 &= 4, quad d: 4 = 4.
  $
  The value is $f(s a) + f(s b) = 8$. The cut $S = {s, a, b}$, $T = {c, d, t}$ has capacity
  $ c(a c) + c(b c) + c(b d) = 3 + 1 + 4 = 8, $
  so weak duality proves that the flow is maximum and the cut is minimum. The residual network at this flow has residual capacity $1$ on $s a$ and on $a b$, residual capacity $1$ on $d t$, and residual capacity $0$ on $a c$, $b c$, $b d$ and $s b$. Hence the set reachable from $s$ is exactly ${s, a, b} = S$, the cut produced by the proof. The flow is integral, as @dm-g-cor-integral predicts.
] <dm-g-example-flow>

== Tree decompositions and treewidth <dm-g-sec-treewidth>

#definition("Tree decomposition, bags and adhesion")[
  A *tree decomposition* of a finite graph $G$ is a pair $(T, (V_t)_(t in V(T)))$ consisting of a finite tree $T$ and a family of subsets $V_t subset.eq V(G)$, the *bags*, such that
  + $ union.big_(t in V(T)) V_t = V(G) $;
  + $ forall {u, v} in E(G), space exists t in V(T), space {u, v} subset.eq V_t $;
  + $ forall v in V(G), space T[{t in V(T) : v in V_t}] "is connected" $.
  The third condition is equivalent to the requirement that whenever $t_2$ lies on the path from $t_1$ to $t_3$ in $T$,
  $ V_(t_1) inter V_(t_3) subset.eq V_(t_2). $
  For an edge $t t'$ of $T$, the *adhesion set* is $V_t inter V_(t')$. The *width* of the decomposition is $max_(t in V(T)) |V_t| - 1$.
] <dm-g-def-treedecomp>

For instance, on a $3$-vertex path $1 - 2 - 3$, joining the two bags $V_1 = {1, 2}$ and $V_2 = {2, 3}$ along an edge covers every vertex and edge, meets at adhesion set ${2}$, and keeps vertex $2$'s occurrences connected, giving width $2 - 1 = 1$.

#definition("Treewidth")[
  The *treewidth* of a finite graph $G$, written $"tw"(G)$, is the minimum width of a tree decomposition of $G$:
  $
    "tw"(G) = min {max_(t in V(T)) |V_t| - 1 : (T, (V_t)) "is a tree decomposition of" G}.
  $
  For the empty graph, one empty bag gives treewidth $-1$. For nonempty graphs, the treewidth is a nonnegative integer: an edgeless nonempty graph has treewidth $0$ (via singleton bags), while a graph with at least one edge has treewidth at least $1$ (some bag contains both endpoints of an edge).
] <dm-g-def-treewidth>

Subtracting $1$ in the width formula ensures that every tree with an edge has width $1$ and $K_n$ has width $n - 1$. The third condition prevents a vertex from reappearing in a distant branch of $T$, so removing any adhesion set $V_t inter V_(t')$ separates the vertices appearing only on one side of the tree edge $t t'$ from those appearing only on the other. This separation property enables separator-based recursion and connects treewidth to connectivity and Menger's theorem.

#proposition("Treewidth is monotone under minors")[
  If $H prec.curly.eq G$ are finite graphs, then $"tw"(H) <= "tw"(G)$.
] <dm-g-prop-tw-minor>

#proof[
  It is enough to check the three operations. Deleting a vertex or an edge restricts every bag to the remaining graph and keeps conditions (T1)--(T3). For a contraction $G slash e$, with $e = u v$, replace every occurrence of $u$ and $v$ in every bag by the new vertex $x$; the resulting family of bags has size at most the old maximum, covers the contracted graph, covers every contracted edge, and the set of bags containing a vertex other than $x$ is unchanged, while the set containing $x$ is the union of the two connected subtrees for $u$ and $v$, which intersect because $u v$ is an edge and some bag contains both. Hence the width does not increase. A general minor is a sequence of these operations, so the inequality follows.
]

#example("Treewidth of trees, complete graphs and cycles")[
  *Trees and forests.* A forest with at least one edge has treewidth $1$. For the upper bound, take one bag for each edge, containing its two endpoints, and one singleton bag for each isolated vertex. For each vertex $v$ of the forest, connect the bags of the edges incident with $v$ in a path; because the forest has no cycle, the resulting graph on the bags is a forest, and joining its components arbitrarily gives a tree. Every bag has size at most $2$, so the width is at most $1$; an edge forces width at least $1$ by @dm-g-def-treewidth. A nonempty edgeless graph has treewidth $0$.

  *Complete graphs.* $"tw"(K_n) = n - 1$. For $n = 0$ this is the empty-graph convention. For $n >= 1$, the upper bound is the decomposition with the single bag $V(K_n)$. For the lower bound, let $(T, (V_t))$ be any decomposition. For each vertex $v$, the set $T_v = {t : v in V_t}$ is a connected subtree of $T$. Every two of these subtrees intersect, because the edge between the corresponding vertices lies in some bag. Subtrees of a tree have the Helly property: pairwise intersecting subtrees have a common node. To see this, root $T$ at any node and, for each subtree, let its *top* be the vertex closest to the root. Choose a vertex $v_0$ whose subtree $T_(v_0)$ has a top $h$ of maximum depth. For any other subtree $S$, pick $x in S inter T_(v_0)$; the top of $S$ lies on the path from the root to $x$, and so does $h$; since $h$ is at least as deep as the top of $S$, $h$ lies between that top and $x$, and connectivity of $S$ puts $h in S$. Thus $h$ belongs to every subtree, and the bag at $h$ contains all $n$ vertices. Its size is at least $n$, so the width is at least $n - 1$.

  *Cycles.* $"tw"(C_n) = 2$ for $n >= 3$. For the upper bound, take a path of bags
  $
    B_1 &= {v_0, v_1, v_2}, quad B_2 = {v_0, v_2, v_3}, quad dots, \
    B_(n-2) &= {v_0, v_(n-2), v_(n-1)}, quad B_(n-1) = {v_0, v_(n-1)},
  $
  with $B_i$ adjacent to $B_(i+1)$. Every edge is covered, and each vertex appears in a consecutive block of bags, so this is a tree decomposition of width $2$. For the lower bound, $C_n$ has $K_3$ as a minor: contract edges of the cycle until three vertices remain. By @dm-g-prop-tw-minor and the complete-graph case, $"tw"(C_n) >= "tw"(K_3) = 2$.
] <dm-g-example-tw>

#remark("Dynamic programming interface for treewidth")[
  A tree decomposition of width $k$ has bags of size at most $k + 1$ and supports dynamic programming on the decomposition tree. For maximum independent set, root the decomposition tree and, for each node $t$ and each subset $S subset.eq V_t$, store the best size of a partial solution in the subtree below $t$ whose intersection with $V_t$ is exactly $S$. Combine the tables of the children, requiring agreement on the adhesion set $V_t inter V_(t')$, and forget a vertex when it no longer appears in any bag above the current node. Condition (T3) is what makes forgetting safe: once a vertex has disappeared from the bags on the path to the root, it can never reappear in another branch, so no constraint involving it remains. For a given decomposition with $|V(T)|$ bags, this dynamic program takes $O(2^(k+1) |V(T)|)$ time up to polynomial factors in $k$. With a nice decomposition normalized to $O(n)$ bags, where $n=|V(G)|$, this becomes $O(2^(k+1) n)$ (again up to polynomial factors in $k$), which is linear in $n$ for each fixed $k$. These bounds assume a decomposition of width $k$ is given; finding one and characterizing treewidth via elimination orderings and brambles are developed in Chapter 9.
]

By @dm-g-prop-tw-minor, any graph containing a large grid minor has large treewidth; the converse is the grid minor theorem (Diestel Ch. 12), which is cited without proof.

== Connections and algorithmic reading <dm-g-sec-connections>

*Reachability as closure.* The relation $R_G$ of @dm-g-def-connected is the reflexive--transitive closure of the adjacency relation: the least relation containing $~$ that is reflexive and transitive. The structures chapter of Part I (#part-ref(<co5>, [Chapter 5])) defines this closure for an arbitrary relation and proves its induction principle, and #part-ref(<co3-def-quotient>, [Part I, Chapter 3]) constructs quotients by equivalence relations (see also the #note-ref(<extF-order-theory>, [Part II Extended Note: Order Theory and Thin Categories]) for the preorder perspective). In a graph, the equivalence classes are the components, the quotient $V slash R_G$ is the set of components, and a graph is connected exactly when this quotient has one element. The Lean declaration `reachable_iff` (#("\u{00A7}")1) states this identification formally.

*Counting and enumeration.* The Combinatorics chapter of these notes (@dm-c-chapter) develops binomial coefficients, inclusion--exclusion, generating functions and orbit counting. Its double-counting method is visible in the handshake lemma (@dm-g-thm-handshake), which counts vertex--edge incidences in two ways. Hall's condition (@dm-g-thm-hall) is a structured no-collision condition: every subset of one side has at least as many neighbors, connecting matching theory with the pigeonhole principle (@dm-c-thm-pigeonhole). Burnside's lemma and P#("\u{00F3}")lya enumeration (@dm-c-thm-burnside, @dm-c-thm-polya) apply to graph colorings modulo automorphisms. Cayley's formula, that there are $n^(n-2)$ labeled trees on $n$ vertices, and the chromatic polynomial $chi_G (k)$, which counts proper $k$-colorings and is a polynomial in $k$ whose coefficients encode more than the single number $chi(G)$, are further graph-counting examples; the formulas $chi_(K_n)(k) = k (k - 1) dots.c (k - n + 1)$ and $chi_(C_n)(k) = (k - 1)^n + (-1)^n (k - 1)$ are stated for context, not proved here.

*Algorithms.* Breadth-first search and depth-first search compute the components and test bipartiteness in time linear in $|V| + |E|$; breadth-first search also computes unweighted shortest-path lengths. Dijkstra's algorithm computes single-source shortest paths when edge weights are nonnegative, using a priority queue. The augmenting-path proof of @dm-g-thm-maxflow terminates as an algorithm when capacities are integral (@dm-g-cor-integral), and its residual reachable set constructs the minimum cut. On a tree decomposition of width $k$, the dynamic program in #("\u{00A7}")7 runs in linear time in $|V|$ for each fixed $k$.

*Finite and infinite.* The finite hypotheses across #("\u{00A7}")1--#("\u{00A7}")7 enter for distinct reasons: the handshake lemma needs a finite sum, the tree edge count needs a finite leaf induction, Hall's theorem counts finite neighborhoods, Menger and max-flow min-cut are finite min--max statements, and treewidth uses finite bags. Furthermore, spanning-tree existence for arbitrary infinite connected graphs requires a choice principle that finite minimal-subgraph selection avoids.

#key-idea[
  Graph structure splits cleanly between relational reachability (homomorphisms, minors, and components) and finite min--max duality (Hall--K#("\u{00F6}")nig matching, Menger disjoint paths, max-flow min-cut, and treewidth separators). Making finiteness hypotheses explicit explains why finite induction and augmenting paths succeed on finite graphs while infinite trees such as $ZZ$ need not have leaves.
]

#remark("Spanning trees and greedy optimality via matroids")[
  Acyclic edge subsets (forests) of a graph satisfy the same exchange axiom as linearly independent vectors, forming a *graphic matroid*; #note-ref(<p12-note-species-matroids>, [Part XII Extended Note 1]) develops matroid duality and the Rado--Edmonds theorem characterizing exactly when greedy algorithms are optimal.
]

== Exercises <dm-g-sec-exercises>

#exercise("(foundational) Bijective homomorphisms")[
  Let $G$ be the path $0 - 1 - 2$ and let $H = K_3$ on ${0, 1, 2}$.
  + Show that the identity map on ${0, 1, 2}$ is a bijective homomorphism $G -> H$ but not an isomorphism.
  + Prove that a bijective homomorphism $f : G -> H$ is an isomorphism if and only if it reflects adjacency: for all $u, v in V(G)$, $f(u) ~_H f(v)$ implies $u ~_G v$.
] <dm-g-exer-hom>

#exercise("A graph to analyze")[
  Let $G$ have vertex set ${1, dots, 8}$ and edge set
  $ {12, 23, 34, 41, 35, 56, 63, 78}. $
  Determine the components of $G$, the degree of every vertex, and a spanning forest. Decide whether $G$ is bipartite; if it is not, exhibit an odd cycle and explain why no bipartition can exist.
] <dm-g-exer-calc>

#exercise("Edge count for forests")[
  Let $F$ be a finite forest with $n$ vertices and $c$ components. Prove that $|E(F)| = n - c$. Deduce the edge count of a finite tree, and explain exactly where the finiteness of $F$ is used in your argument.
] <dm-g-exer-forest>

#exercise("The leaf lemma without finiteness")[
  Let $T$ be the graph with vertex set $ZZ$ and edge set ${ {i, i+1} : i in ZZ }$.
  + Show that $T$ is connected and acyclic.
  + Show that every vertex of $T$ has degree $2$, so $T$ has no leaf.
  + Explain which step of the proof of @dm-g-lem-leaf fails for $T$, and why the finite hypothesis cannot be removed from that lemma.
] <dm-g-exer-infinite>

#exercise("(cross-Part) Reachability as closure")[
  Let $G$ be a graph and let $R_G$ be its reachability relation. Show that $R_G$ is the reflexive--transitive closure of the adjacency relation $~$ in the sense of the structures chapter of Part I (#part-ref(<co5>, [Chapter 5])). Show that the equivalence classes of $R_G$ are the components of $G$, so that the quotient $V slash R_G$ is the set of components. Identify the order-theoretic construction in the #note-ref(<extF-order-theory>, [Part II Extended Note: Order Theory and Thin Categories]) that corresponds to passing from a preorder to its poset of equivalence classes.
] <dm-g-exer-closure>

#exercise("Regular bipartite graphs")[
  Let $G$ be a finite $k$-regular bipartite graph with $k >= 1$ and bipartition $(A, B)$. Prove that $|A| = |B|$ and that $G$ has a perfect matching. Use Hall's theorem and count the edges leaving a subset of $A$.
] <dm-g-exer-regular>
