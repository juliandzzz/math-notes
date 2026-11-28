#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide
#import "@preview/cetz:0.5.3"

= Locality and Complexity Lower Bounds <dm-lb-chapter>

In Chapter 11, Cole--Vishkin $3$-colored an $n$-cycle with $O(log n)$-bit identifiers in $O(log^* n)$ rounds, while naive flooding and ID-priority greedy coloring took $Theta(n)$ rounds. Could an even cleverer deterministic protocol $3$-color an $n$-cycle in a constant $O(1)$ number of rounds, or compute a minimum spanning tree in $O(log n)$ rounds if message sizes are unlimited?

To prove *impossibility* results against every conceivable distributed algorithm, we exploit two distinct physical obstructions: in LOCAL, information crosses at most one edge per round, forcing any $t$-round decision to depend solely on a vertex's radius-$t$ view; in CONGEST, $O(log n)$-bit links create a cut-bandwidth bottleneck even across short-diameter networks.

#prerequisites[
  - *Formal Part XII Core:* Distributed algorithms, synchronous rounds, LOCAL and CONGEST models, and round complexity (@dm-da-def-computational-model, @dm-da-def-synchronous, @dm-da-def-local-congest, @dm-da-def-complexity); cycle impossibility and deterministic cycle $3$-coloring (@dm-sb-thm-cycle-impossibility, @dm-sb-thm-cycle-3coloring); and spanning trees, cycles, proper colorings, and edge cuts (@dm-g-def-tree, @dm-g-prop-coloring, @dm-g-def-connectivity).
  - *Informal intuition (for motivation only):* Light-cone causality in networks and two-party communication across a bridge motivate the neighborhood-indistinguishability and cut-bandwidth bounds.
]

#reading-guide((
  ([Local views and locality], [Hirvonen and Suomela, *Distributed Algorithms* (2020), Ch. 8], [#("\u{00A7}")1]),
  ([Lower bounds and symmetry breaking], [Hirvonen and Suomela, Ch. 11; Linial (1992)], [#("\u{00A7}")#("\u{00A7}")2--3]),
  ([Models and communication complexity], [Ghaffari, MIT Distributed Algorithms (Fall 2025), #("\u{00A7}")#("\u{00A7}")1.2.2, 1.3.1], [#("\u{00A7}")#("\u{00A7}")1, 4]),
))

== Local views and indistinguishability <dm-lb-sec-locality>

#recall("LOCAL and CONGEST round models")[
  By @dm-da-def-synchronous and @dm-da-def-local-congest, every round lets each processor send messages only to immediate neighbors. LOCAL places no limit on message bit length, whereas CONGEST caps each channel message at $O(log n)$ bits per round.
]

#definition("Radius-t input neighborhood")[
  Let $B_t (v)$ be the ball of vertices at graph distance at most $t$ from $v$:
  $
    B_t (v) = {u in V(G) : "dist"_G (v, u) <= t}.
  $
  The *radius-$t$ input neighborhood* $N_t (v)$ of $v$ is the rooted subgraph $G[B_t (v)]$ with root $v$ together with the complete initial local input of every vertex in $B_t (v)$ (identifiers, local port labels, and incident edge data---including weights or labels on boundary edges joining $B_t (v)$ to $V without B_t (v)$, stored at their $B_t (v)$-endpoints). Two radius-$t$ neighborhoods $N_t (v)$ and $N'_t (v')$ have the same *type* (written $N_t (v) tilde.equiv N'_t (v')$) if there exists a bijection $phi : B_t (v) -> B'_t (v')$ with $phi(v) = v'$ that is a graph isomorphism preserving all initial vertex inputs, port data, and incident edge weights (both internal to $B_t (v)$ and on boundary edges leaving $B_t (v)$).
] <dm-lb-def-neighborhood>

Notice that $N_t (v)$ depends on $t$ hops around $v$, not on global topology outside $B_t (v)$: two vertices in completely different graphs---say a $6$-cycle and a $100$-cycle---can have indistinguishable radius-$1$ neighborhoods.

#example("Identical radius-1 views in distinct cycles")[
  Consider two labeled cycles with consistent clockwise/counterclockwise ports: $C_6$ with ID sequence $(1, 2, 3, 4, 5, 6)$ and $C_7$ with ID sequence $(1, 2, 3, 4, 7, 5, 6)$. At vertex $v$ with ID $3$, the radius-$1$ neighborhood $N_1(v)$ in both cycles is the $3$-vertex path $2 - 3 - 4$ with identical IDs and port orientations. Any $1$-round deterministic LOCAL algorithm must therefore assign ID $3$ the exact same output on both cycles, even if $n$ is different---unless $n$ itself was supplied as a common parameter!
] <dm-lb-ex-radius-view>

#theorem("Locality principle")[
  Fix a deterministic synchronous LOCAL algorithm, a round bound $t >= 0$, and an output rule determined by a vertex's state after $t$ rounds. Assume each vertex's initial state is a function only of its radius-$0$ local input/ID and explicitly supplied common parameters (such as $n$ or $Delta$), and communication occurs only along graph edges. Then a vertex's output after $t$ rounds is a function solely of its radius-$t$ input neighborhood $N_t (v)$ and the common parameters; in particular, isomorphic radius-$t$ views force identical outputs:
  $
    (N_t (v) tilde.equiv N'_t (v') "and identical common parameters") ==> "out"_G (v) = "out"_(G') (v').
  $
] <dm-lb-thm-locality>

*Proof strategy.* Induct on the round index $r = 0, 1, dots, t$: after $r$ rounds, every vertex's state depends only on $N_r (v)$, and in round $r + 1$ a vertex receives messages solely from immediate neighbors $u in N_1(v)$ whose radius-$r$ views sit inside $N_(r + 1)(v)$.

#proof[
  Induct on $r >= 0$ to show that the state of every vertex $v$ after $r$ rounds is determined by $N_r (v)$ and the common parameters. At $r = 0$, before any messages are exchanged, $v$'s state depends solely on its own local input and ID (i.e., $N_0(v)$) and the common parameters.

  Assume the claim holds for round $r$. In round $r + 1$, the message received by $v$ along each incident port $p$ comes from the neighbor $u$ attached to port $p$ and is a deterministic function of $u$'s round-$r$ state and the port label at $u$. By the induction hypothesis, $u$'s round-$r$ state is determined by $N_r (u)$ and common parameters. Because every vertex within distance $r$ of $u$ lies within distance $r + 1$ of $v$ (triangle inequality for graph distance), $N_r (u)$ together with the edge $u v$ and its endpoint ports is completely contained in $N_(r + 1)(v)$. Since $v$ updates deterministically from its own round-$r$ state (determined by $N_r (v) subset.eq N_(r + 1)(v)$) and the port-indexed incoming messages, its round-$(r + 1)$ state is a deterministic function of $N_(r + 1)(v)$ and the common parameters. Setting $r = t$ proves the theorem; any isomorphism of rooted radius-$t$ views preserves this inductive computation step by step.
]

@dm-lb-thm-locality bounds only *distance* ($t$ hops), never message bit length: even sending gigabytes per edge per round cannot beat $t$ hops when the distinguishing input lies at distance $t + 1$.

== Cycles: anonymity and identifiers <dm-lb-sec-cycles>

Separating *anonymous* impossibility from *ID-based* round bounds prevents a common confusion: anonymous cycles fail at *every* round count because symmetry is unbroken, whereas unique IDs break symmetry yet still impose a growing radius lower bound $Omega(log^* n)$ for $3$-coloring.

#theorem("Anonymous-cycle impossibility")[
  Let $n >= 3$ and consider the anonymous synchronous LOCAL model on the unlabeled cycle $C_n$ with no identifiers, distinct ports, or vertex asymmetry. No deterministic algorithm can produce a proper vertex coloring of $C_n$ with any finite number of colors, regardless of how many rounds it runs.
] <dm-lb-thm-anonymous>

#proof[
  Every vertex starts in the identical initial state. By induction on round $t$, if all vertices share the same state before round $t + 1$, they send identical messages across their indistinguishable incident links and apply the identical deterministic update rule to reach the same state afterward. Thus every vertex outputs the same color, violating properness along every edge.
]

Why can't unique IDs solve $3$-coloring in $O(1)$ rounds once symmetry is broken? Testing a single fixed ID assignment misses the point: a legal algorithm must succeed on *every* permutation of IDs from $[n^C]$, forcing neighboring radius-$t$ views to map to distinct colors in $K_3$.

#example("Why 0-round and small-palette colorings hit conflicts")[
  In $t = 0$ rounds, fix identical initial local data other than IDs and fix any common parameters. A vertex's color depends only on its own ID. For $n >= 4$ choose four distinct IDs in the allowed universe $[n^C]$. Any function from those four IDs to ${1, 2, 3}$ assigns the same color to two of them, say $a$ and $b$, by the pigeonhole principle (@dm-c-thm-pigeonhole). Place $a$ and $b$ next to each other and fill the remaining $n - 2$ vertices with distinct unused IDs to break properness. At $t = 1$, a vertex on an oriented cycle sees a triple $(x, y, z)$ of adjacent IDs; adjacent vertices with views $(x, y, z)$ and $(y, z, w)$ must receive distinct colors across all legal distinct quadruples $(x, y, z, w)$. These pairs define edges in a graph that the algorithm must $3$-color.
] <dm-lb-ex-linial-intuition>

#theorem("Linial's 3-coloring lower bound")[
  There is a constant $c > 0$ such that for all sufficiently large $n$, every deterministic LOCAL algorithm that is given $n$ and outputs a proper $3$-coloring on every $n$-cycle and every pairwise-distinct identifier assignment from $[n^C]$ (for fixed constant $C >= 1$) requires at least $c log^* n$ rounds in the worst case:
  $
    exists c > 0, space exists n_0, space forall n >= n_0, space forall cal(A) "running in" t "rounds", \
    (forall "distinct" "id" : V(C_n) -> [n^C], space cal(A)(C_n, "id") "is a proper" 3"-coloring") \
    ==> t >= c log^* n.
  $
] <dm-lb-thm-linial>

#proof-sketch[
  It suffices to consider consistently oriented cycles. If $2 t + 2 > n$, the claimed lower bound already holds, so suppose $2 t + 2 <= n$. A $t$-round algorithm induces a proper $3$-coloring of the shift graph on strictly increasing $(2 t + 1)$-tuples from $[n^C]$: two tuples are adjacent when one is the prefix and the other the suffix of an increasing $(2 t + 2)$-tuple. Such a tuple can be placed consecutively on a legal input cycle and extended with unused IDs, so the locality principle @dm-lb-thm-locality forces their colors to differ.

  A proper $k$-coloring of the shift graph on increasing $ell$-tuples gives a coloring of the graph on $(ell - 1)$-tuples with at most $2^k$ colors. Color each shorter tuple by the set of colors on its increasing right extensions. For adjacent shorter tuples, the color of their concatenation with overlap appears in the first set but cannot appear in the second: every right extension of the second tuple is adjacent to that concatenation. Applying this one-coordinate reduction $2 t$ times produces a coloring on singleton tuples with at most a tower of $2$'s of height $O(t)$ starting from $3$. The singleton shift graph is complete on $n^C >= n$ IDs, so $t = Omega(log^* n)$. See Linial (1992) and Hirvonen--Suomela, Ch. 11.
]

Notice the quantifiers: $n$ is supplied as common knowledge and IDs are unique, yet demanding correctness across *all* legal ID assignments from $[n^C]$ forces $Omega(log^* n)$ rounds---matching Cole--Vishkin's upper bound (@dm-sb-thm-cycle-3coloring) up to constant factors!

== Radius and bandwidth: two different bottlenecks <dm-lb-sec-bandwidth>

Unlike LOCAL, CONGEST restricts each channel to $O(log n)$ bits per round. Even on a graph of tiny diameter $3$, forcing massive information across a small edge cut creates a *bandwidth* lower bound independent of distance.

#definition("Cut-bandwidth capacity in CONGEST")[
  Let $F subset.eq E(G)$ be an edge cut separating $V(G)$ into disjoint nonempty sets $A$ and $B = V without A$ ($|F| = k$):
  $
    A union.sq B = V(G), quad A, B != emptyset, quad {{u, v} in E(G) : u in A, space v in B} subset.eq F.
  $
  Suppose each directed channel in CONGEST transmits at most $B_0 log_2 n$ payload bits per round (for fixed model constant $B_0$). The *raw-payload one-way cut capacity* over $t$ synchronous rounds is $k t B_0 log_2 n$ bits (and $2 k t B_0 log_2 n$ bits across both directions combined). When messages may have variable length, their lengths are also observable, so the transcript-counting bound below allows one extra bit per channel-round.
] <dm-lb-def-cut-bandwidth>

#proposition("Cut-bandwidth lower bound")[
  Assume $k >= 1$ and $n >= 2$. Suppose a CONGEST task has $M$ legal instances on the same topology and cut $F$, with identical initial information on side $A$ (including common parameters), that require pairwise distinct collections of outputs on side $A$. Then any deterministic algorithm requires at least $ceil((log_2 M) slash (k (B_0 log_2 n + 1)))$ rounds in the worst case. The extra $1$ allows for variable message lengths; if every channel-round carries a fixed-length frame with no additional signal, the $+ 1$ can be dropped.
] <dm-lb-prop-cut-bandwidth>

#proof[
  Fixing all initial inputs in $A$ and the topology, the sequence of messages arriving in $A$ along the $k$ cut edges during rounds $1, dots, t$ determines all final states and outputs in $A$ (by induction on rounds, since $A$ communicates with $B$ solely across $F$). There are $sum_(j=0)^(floor L) 2^j < 2^(L + 1)$ bit strings of length at most $L = B_0 log_2 n$. Even if silence is distinct from the empty string, the number of possibilities per channel-round is at most $2^(L + 1)$; hence the $k t$ incoming channel-round messages encode at most $2^(k t (L+1))$ distinct transcripts. Correctness across $M$ distinguishable outputs in $A$ requires $2^(k t (B_0 log_2 n + 1)) >= M$, giving $t >= (log_2 M) slash (k (B_0 log_2 n + 1))$. Since $t$ is an integer, it is at least the ceiling of this ratio.
]

#example("Separating LOCAL and CONGEST across a single bridge")[
  Join two complete graphs $K_n$ with $n >= 2$ ($A$ and $B$, total $2 n$ vertices, diameter $3$) by a single bridge edge $u v$ ($k = 1$). Suppose vertex $b in B$ holds an $n$-bit vector $x in {0, 1}^n$ ($M = 2^n$ possibilities) that vertex $a in A$ must output. In LOCAL, $b$ sends $x$ to $v$ (if $b != v$), $v$ forwards $x$ across $u v$, and $u$ forwards $x$ to $a$---finishing in $3$ rounds regardless of $n$! In CONGEST, @dm-lb-prop-cut-bandwidth with $k = 1$ and $log_2 M = n$ forces at least $n slash (B_0 log_2 (2 n) + 1) = Omega(n slash log n)$ rounds, even though the graph has diameter $3$.
] <dm-lb-ex-local-vs-congest>

== A global task: minimum spanning trees <dm-lb-sec-mst>

Finally, we exhibit a problem where even *unbounded* messages in LOCAL still fail in sublinear time because correctness depends on distant edge weights.

#definition("Distributed exact MST output convention")[
  Let $G$ be a finite connected graph whose edges carry pairwise-distinct real weights, with each edge's weight initially known only to its two endpoints, and let $T^*$ be the unique minimum spanning tree of $G$. An *exact distributed MST algorithm* requires every vertex $u$ to output a decision $"out"_u (e) in {0, 1}$ for each incident edge $e$ that agrees with the other endpoint and matches membership in $T^*$:
  $
    forall e = {u, v} in E(G), quad "out"_u (e) = "out"_v (e) = cases(1 & "if" e in E(T^*), 0 & "if" e in.not E(T^*)).
  $
] <dm-lb-def-mst-output>

#example("MST edge flip on an 8-cycle for t = 1")[
  Let $C_8$ have vertices $v_0, dots, v_7$ in cyclic order, target edge $e = v_0 v_1$ of weight $2$, opposite edge $f = v_4 v_5$, and fixed weights on the other six edges: $w(v_7 v_0) = 0.1$, $w(v_1 v_2) = 0.2$, $w(v_2 v_3) = 0.3$, $w(v_3 v_4) = 0.4$, $w(v_5 v_6) = 0.5$, and $w(v_6 v_7) = 0.6$. Compare two weightings: $I_-$ sets $w(f) = 1$ (so $e$ is the unique heaviest edge and is *excluded* from the unique MST), whereas $I_+$ sets $w(f) = 3$ (so $f$ is heaviest and $e$ is *included*!).

  What can $v_0$ and $v_1$ observe within $t = 1$ round? Their combined radius-$1$ balls are $B_1 (v_0) union B_1 (v_1) = {v_7, v_0, v_1, v_2}$. In LOCAL, $v_7$ and $v_2$ could forward their complete initial incident edge data to $v_0$ and $v_1$ in round $1$. The input neighborhoods $N_1 (v_0)$ and $N_1 (v_1)$ jointly see the three internal edges ($v_7 v_0$ of weight $0.1$, $v_0 v_1$ of weight $2$, and $v_1 v_2$ of weight $0.2$) *together with* the two boundary half-edges extending outside $B_1 (v_0) union B_1 (v_1)$: $v_6 v_7$ of weight $0.6$ (known to $v_7$) and $v_2 v_3$ of weight $0.3$ (known to $v_2$) (@dm-lb-fig-mst-c8). Crucially, *all five* of these weights are identical in $I_-$ and $I_+$, because the flipped edge $f = v_4 v_5$ is incident to neither $v_7$ nor $v_2$; thus no $1$-round LOCAL algorithm can decide $e$ correctly on both instances.
] <dm-lb-ex-mst-flip>

#figure(
  cetz.canvas(length: 1.0cm, padding: 0.2, {
    import cetz.draw: *
    let ink = rgb("#243B53")
    let muted = rgb("#94A3B8")
    let accent = rgb("#1D4ED8")
    let warm = rgb("#C2410C")

    // Octagon vertices: e = v0-v1 at top, f = v4-v5 at bottom
    let angs = (112.5deg, 67.5deg, 22.5deg, -22.5deg, -67.5deg, -112.5deg, -157.5deg, 157.5deg)
    let R = 1.85
    let pts = angs.map(a => (R * calc.cos(a), R * calc.sin(a)))
    let mid(a, b, frac: 0.5) = (a.at(0) + frac * (b.at(0) - a.at(0)), a.at(1) + frac * (b.at(1) - a.at(1)))

    // Shaded radius-1 horizon covering {v7, v0, v1, v2} plus boundary half-edges
    rect((-2.45, -0.05), (2.45, 2.3), radius: 0.45, fill: rgb("#EFF6FF"), stroke: (paint: accent, thickness: 0.9pt, dash: "dashed"))
    content((0.0, 2.52), text(size: 8pt, fill: accent)[Visible in $N_1(v_0) union N_1(v_1)$])

    // Distant bottom edges (outside horizon)
    line(pts.at(3), pts.at(4), stroke: (paint: muted, thickness: 1pt, dash: "dashed"))
    line(pts.at(5), pts.at(6), stroke: (paint: muted, thickness: 1pt, dash: "dashed"))
    line(pts.at(4), pts.at(5), stroke: warm + 1.6pt)
    // Outer halves of boundary edges v2-v3 and v7-v6 (outside horizon)
    let m23 = mid(pts.at(2), pts.at(3))
    let m76 = mid(pts.at(7), pts.at(6))
    line(m23, pts.at(3), stroke: (paint: muted, thickness: 1pt, dash: "dashed"))
    line(m76, pts.at(6), stroke: (paint: muted, thickness: 1pt, dash: "dashed"))
    // Visible half-edges extending from boundary vertices v2 and v7
    line(pts.at(2), m23, stroke: accent + 1.5pt)
    line(pts.at(7), m76, stroke: accent + 1.5pt)
    // Internal edges inside {v7, v0, v1, v2}
    line(pts.at(7), pts.at(0), stroke: accent + 1.4pt)
    line(pts.at(0), pts.at(1), stroke: ink + 1.7pt)
    line(pts.at(1), pts.at(2), stroke: accent + 1.4pt)

    // Edge weight labels
    content((0.0, 2.02), text(size: 8pt, weight: "bold", fill: ink)[$e: 2$])
    content((-1.48, 1.42), text(size: 7.5pt, fill: accent)[$0.1$])
    content((1.48, 1.42), text(size: 7.5pt, fill: accent)[$0.2$])
    content((-2.08, 0.36), text(size: 7.5pt, weight: "bold", fill: accent)[$0.6$])
    content((2.08, 0.36), text(size: 7.5pt, weight: "bold", fill: accent)[$0.3$])
    content((-1.48, -1.42), text(size: 7.5pt, fill: muted)[$0.5$])
    content((1.48, -1.42), text(size: 7.5pt, fill: muted)[$0.4$])
    content((0.0, -2.14), text(size: 8pt, weight: "bold", fill: warm)[$f: 1 "vs." 3$])

    // Draw vertices and labels
    let voffs = ((-0.22, 0.24), (0.22, 0.24), (0.35, 0.08), (0.35, -0.08), (0.28, -0.24), (-0.28, -0.24), (-0.35, -0.08), (-0.35, 0.08))
    for i in range(8) {
      let p = pts.at(i)
      let in-ball = (i in (7, 0, 1, 2))
      let fcol = if in-ball { rgb("#DBEAFE") } else { white }
      let scol = if in-ball { accent } else { muted }
      circle(p, radius: 0.14, fill: fcol, stroke: scol + 1.1pt)
      let off = voffs.at(i)
      content((p.at(0) + off.at(0), p.at(1) + off.at(1)), text(size: 7.5pt, fill: if in-ball { ink } else { muted })[$v_#i$])
    }
  }),
  caption: [Radius-$1$ visibility on $C_8$ around $e = v_0 v_1$. Besides the three internal edges ($0.1, 2, 0.2$), $v_7$ and $v_2$ carry the weights of the two boundary half-edges ($0.6$ and $0.3$) extending out of ${v_7, v_0, v_1, v_2}$. Both half-edge weights stay fixed between $I_-$ and $I_+$, while the flipped edge $f = v_4 v_5$ sits strictly outside the horizon.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <dm-lb-fig-mst-c8>

#theorem("Linear LOCAL lower bound for exact MST on cycles")[
  For all sufficiently large $n$, every deterministic LOCAL algorithm that is given $n$ and unique IDs from $[n^C]$ and outputs the exact minimum spanning tree on every weighted $n$-cycle with pairwise-distinct edge weights requires $Omega(n)$ rounds in the worst case.
] <dm-lb-thm-mst>

*Proof strategy.* For any $t < n slash 8$, place two edges $e$ and $f$ roughly opposite on $C_n$ so $f$'s endpoints sit outside $B_t (u)$ for both endpoints $u$ of $e$, and toggle $w(f)$ across $w(e)$ to flip $e$'s MST membership without changing $N_t (u)$.

#proof[
  Fix $n >= 16$ and suppose an algorithm runs in $t < n slash 8$ rounds. Place $e = v_0 v_1$ and $f = v_m v_(m + 1)$ with $m = floor(n slash 2)$ on $C_n$. Along the shorter cyclic arc between ${v_0, v_1}$ and ${v_m, v_(m + 1)}$, the distance from either endpoint of $e$ to either endpoint of $f$ is at least $floor(n slash 2) - 2 > n slash 4 > t$ (for $n >= 16$).

  Assign all edges other than $e$ and $f$ fixed distinct weights in $(0, 1)$, give $e$ weight $2$, and keep the same vertex IDs and port labels in two instances: $I_-$ gives $f$ weight $1$, while $I_+$ gives $f$ weight $3$. In a weighted cycle with distinct weights, the unique MST deletes the unique heaviest edge: in $I_-$, $e$ is heaviest and *excluded* from the MST; in $I_+$, $f$ is heaviest and $e$ is *included*.

  Because every edge incident with $f$ lies strictly outside radius $t$ of both $v_0$ and $v_1$, the rooted radius-$t$ input neighborhoods $N_t (v_0)$ and $N_t (v_1)$---and common parameter $n$---are identical in $I_-$ and $I_+$. By the locality principle (@dm-lb-thm-locality), $v_0$ and $v_1$ output the exact same inclusion decision for $e$ on both instances, failing on at least one. Hence any correct algorithm requires $t >= n slash 8 = Omega(n)$ rounds.
]

Returning to the opening question, @dm-lb-thm-locality explains both why no clever LOCAL encoding can $3$-color a cycle in $O(1)$ rounds (neighborhood-graph coloring demands $Omega(log^* n)$ rounds) and why exact MST takes $Omega(n)$ rounds (distant edge weights flip global cycles outside radius $t$), while @dm-lb-prop-cut-bandwidth isolates the orthogonal $O(log n)$-bit cut-bandwidth barrier of CONGEST.

#key-idea[
  To prove a deterministic LOCAL time lower bound of $t$ rounds, exhibit two legal instances whose radius-$t$ views around a decision-maker are isomorphic while their required outputs differ; the locality principle (@dm-lb-thm-locality) forces any $t$-round algorithm to fail on one of them. Separately, to prove a CONGEST bandwidth lower bound, combine a small edge cut $F$ with a large information transfer $M$ across $F$.
]

#reference-note[
  N. Linial, "Locality in Distributed Graph Algorithms," *SIAM Journal on Computing* 21(1) (1992), 193--201, proves the $Omega(log^* n)$ $3$-coloring lower bound cited in @dm-lb-thm-linial. J. Hirvonen and J. Suomela, *Distributed Algorithms* (2020), Chapters 8 and 11, and M. Ghaffari, *Distributed Graph Algorithms* (MIT Fall 2025), #("\u{00A7}")#("\u{00A7}")1.2.2 and 1.3.1, cover local neighborhoods, indistinguishability, and CONGEST communication bottlenecks. The locality principle, anonymous impossibility, cut-bandwidth bound, and MST lower bound are proved in full here; Linial's neighborhood-graph reduction is presented as a cited proof sketch.
] <dm-lb-ref-sources>

== Exercises <dm-lb-sec-exercises>

#exercise("Unlabeled cycles")[
  Identify exactly which assumptions are used in @dm-lb-thm-anonymous. Give an example of additional local information that invalidates its identical-state induction, and explain why this does not itself give an efficient coloring algorithm.
] <dm-lb-exer-anonymous>

#exercise("What locality can and cannot say")[
  For a deterministic $t$-round LOCAL algorithm, prove that vertices with isomorphic rooted radius-$t$ input neighborhoods and the same common parameters have identical outputs. Then explain why the proof gives no bound on the number of bits sent in a round.
] <dm-lb-exer-locality>

#exercise("MST edge flip")[
  In the construction of @dm-lb-thm-mst, verify that each input has distinct edge weights and a unique MST. Draw or describe a choice of $e$ and $f$ whose endpoint neighborhoods remain unchanged for $t < n slash 8$ (for all sufficiently large $n$).
] <dm-lb-exer-mst>

#exercise("LOCAL versus CONGEST")[
  Suppose a graph has a cut consisting of one edge. State the maximum number of bits that can cross this cut in $r$ CONGEST rounds under the $O(log n)$-bit message convention. Contrast this with LOCAL, and say which fact would have to be combined with a problem-specific argument to obtain a round lower bound.
] <dm-lb-exer-congest>
