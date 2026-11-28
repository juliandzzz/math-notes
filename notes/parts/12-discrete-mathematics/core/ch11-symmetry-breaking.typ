#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide
#import "@preview/cetz:0.5.3"

= Symmetry Breaking <dm-sb-chapter>

In Chapter 10, flooding and tree broadcast relied on a single pre-designated root vertex. What happens when a distributed network starts completely *unrooted*---for instance, a ring of identical processors that must elect one leader, assign adjacent processors distinct time-slots (a proper coloring), or select a maximal set of non-interfering active nodes?

Without a unique root, deterministic processors running identical code on identical local views can get trapped outputting identical answers forever! Breaking this symmetry cleanly requires either structural asymmetry in the graph, unique identifiers (yielding linear greedy coloring or dramatically faster $O(log^* n)$ bit-compression coloring on cycles), or independent local coin flips via Luby's randomized algorithm.

#prerequisites[
  - *Formal Part XII Core:* Distributed algorithms, synchronous rounds, LOCAL and CONGEST models, and round complexity (@dm-da-def-computational-model, @dm-da-def-synchronous, @dm-da-def-local-congest, @dm-da-def-complexity); proper vertex colorings, graph homomorphisms, and independent sets (@dm-g-prop-coloring); and finite probability spaces, events, and probability bounds (@dm-p-def-space, @dm-p-thm-union-bound).
  - *Informal intuition (for motivation only):* Parallel conflict resolution and symmetry under rotation motivate deterministic and randomized tie-breaking.
]

#reading-guide((
  ([Distributed models and symmetry breaking], [Hirvonen and Suomela, *Distributed Algorithms* (2020), Chs. 1, 4, 6], [#("\u{00A7}")#("\u{00A7}")1--3]),
  ([Symmetry breaking and randomized algorithms], [Ghaffari, *Distributed Graph Algorithms*, MIT Fall 2025 notes, #("\u{00A7}")#("\u{00A7}")1.2.1, 1.4, 1.6], [#("\u{00A7}")#("\u{00A7}")1--4]),
  ([Maximal independent set], [Luby, "A simple parallel algorithm for the maximal independent set problem" (STOC 1985)], [#("\u{00A7}")4]),
))

== Local views and indistinguishability <dm-sb-sec-symmetry>

#recall("Synchronous LOCAL and CONGEST models")[
  By @dm-da-def-synchronous and @dm-da-def-local-congest, processors communicate in synchronous rounds over bidirectional channels: LOCAL allows unbounded messages per edge per round, while CONGEST restricts each channel message to $O(log n)$ bits.
]

Throughout this chapter, $G = (V, E)$ is a finite simple graph with $n >= 1$ vertices and maximum degree $Delta$. To characterize exactly when symmetry blocks deterministic protocols, we formalize anonymous networks and the leader-election task.

#definition("Anonymous model, port symmetry, and leader election")[
  In an *anonymous* distributed algorithm, processors are not supplied unique vertex identifiers. They run the same local rule, but their inputs may differ (for example, one processor may have a root flag), and randomized algorithms may use private coin flips. A *symmetry* (or *port-preserving automorphism*) of an input instance is a graph automorphism $sigma : V -> V$ preserving all initial vertex inputs and port labelings.

  In the *leader election* problem on a connected graph $G$, every vertex produces an output $"out"(v)$ such that exactly one vertex outputs `leader`:
  $
    (forall v in V, space "out"(v) in {"leader", "nonleader"}) \
    and (exists! v in V, space "out"(v) = "leader").
  $
] <dm-sb-def-symmetry-election>

For a deterministic algorithm, induction on rounds shows that any port-preserving automorphism $sigma$ keeps every orbit vertex in the exact same state at every round $t$: if vertices $v$ and $sigma(v)$ start in identical states and receive identical messages on each corresponding port, their deterministic update rules keep them identical forever.

#theorem("No deterministic leader on an anonymous cycle")[
  No deterministic anonymous algorithm can solve leader election on every cycle $C_n$ with $n >= 3$ when all vertices have identical initial input and the two incident ports are consistently oriented (say, labeled `left` and `right` around the cycle). The impossibility holds regardless of the number of rounds.
] <dm-sb-thm-cycle-impossibility>

#proof[
  Let $sigma$ be the one-step rotation around $C_n$. Rotation preserves adjacency, preserves the consistent `left`/`right` port labels, and preserves the identical initial vertex state. Induct on the round number $t$: at $t = 0$, every vertex holds the same state. If all vertices hold the same state before round $t + 1$, then every vertex sends the same message on `left` and the same message on `right`, hence receives identical incoming messages on `left` and `right`, and applies the same deterministic transition function to reach a common state after round $t + 1$. Thus at any termination round all $n >= 3$ vertices must produce the same output---either $0$ leaders or $n$ leaders, never $1$.
]

#example("Odd versus even anonymous paths")[
  On an anonymous path $P_n$ ($n >= 3$), endpoints have degree $1$ while internal vertices have degree $2$, so vertices distinguish endpoints from internal nodes---yet whether a single leader can be elected depends on *parity* and *port symmetry* (@dm-sb-fig-paths):
  - *Odd paths ($P_5$, or any $P_(2 k + 1)$):* The reflection $sigma(v_i) = v_(6 - i)$ swaps the two endpoints $v_1 <-> v_5$ and $v_2 <-> v_4$, but *fixes the unique center $v_3$*. Even without identifiers or distinguishing port rules, synchronous leaf-peeling (each round deactivates all remaining degree-$1$ vertices and notifies neighbors) leaves $v_3$ as the sole active vertex after $k = 2$ rounds, electing $v_3$ leader. (Moreover, with distinct local ports ${1, 2}$ at $v_3$, reflection cannot even preserve ports.)
  - *Even paths ($P_6$, or any $P_(2 k)$) with mirror-symmetric ports:* Reflection $sigma(v_i) = v_(7 - i)$ has *no fixed point* ($v_1 <-> v_6$, $v_2 <-> v_5$, $v_3 <-> v_4$). If endpoints label their single edge with port $1$ and internal vertices label the port toward the nearer endpoint $1$ and toward the center $2$, then $sigma$ is a port-preserving automorphism with no fixed points, forcing $"out"(v_i) = "out"(v_(7 - i))$ in every deterministic execution and making leader election impossible. If instead ports break reflection (for instance, consistent left $=$ $1$, right $=$ $2$ at internal vertices, so edge $v_3 v_4$ has port $2$ at $v_3$ and $1$ at $v_4$), then $sigma$ no longer preserves ports and $v_3, v_4$ can break the tie.
] <dm-sb-ex-symmetry>

#figure(
  cetz.canvas(length: 0.92cm, padding: 0.15, {
    import cetz.draw: *
    let ink = rgb("#243B53")
    let muted = rgb("#64748B")
    let ok = rgb("#15803D")
    let warm = rgb("#C2410C")

    // Left: P_5
    let p5x = (-5.1, -4.1, -3.1, -2.1, -1.1)
    content((-3.1, 1.3), text(size: 8.5pt, weight: "bold", fill: ink)[$P_5$: reflection fixes $v_3$])
    line((-5.1, 0.0), (-1.1, 0.0), stroke: ink + 1.1pt)
    line((-3.1, -0.14), (-3.1, 0.88), stroke: (paint: ok, thickness: 1pt, dash: "dashed"))
    line((-3.1, -0.58), (-3.1, -0.82), stroke: (paint: ok, thickness: 1pt, dash: "dashed"))
    content((-3.1, 1.02), text(size: 7.5pt, fill: ok)[$sigma(v_3) = v_3$])
    for i in range(5) {
      let x = p5x.at(i)
      let is-c = (i == 2)
      circle((x, 0.0), radius: 0.14, fill: if is-c { rgb("#F0FDF4") } else { white }, stroke: (if is-c { ok } else { ink }) + 1.1pt)
      content((x, -0.36), text(size: 8pt, fill: if is-c { ok } else { ink })[$v_#(i + 1)$])
    }

    // Right: P_6 with mirror-symmetric ports
    let p6x = (0.4, 1.4, 2.4, 3.4, 4.4, 5.4)
    content((2.9, 1.3), text(size: 8.5pt, weight: "bold", fill: ink)[$P_6$: mirror ports, no fixed point])
    line((0.4, 0.0), (5.4, 0.0), stroke: ink + 1.1pt)
    line((2.9, -0.7), (2.9, 0.9), stroke: (paint: warm, thickness: 1pt, dash: "dashed"))
    content((2.9, 1.02), text(size: 7.5pt, fill: warm)[$sigma(v_i) = v_(7 - i)$])
    for i in range(6) {
      let x = p6x.at(i)
      circle((x, 0.0), radius: 0.14, fill: white, stroke: ink + 1.1pt)
      content((x, -0.36), text(size: 8pt, fill: ink)[$v_#(i + 1)$])
    }
    // Mirror-symmetric port labels near each vertex-edge incidence
    let ports = ((0.64, "1"), (1.16, "1"), (1.64, "2"), (2.16, "1"), (2.64, "2"), (3.16, "2"), (3.64, "1"), (4.16, "2"), (4.64, "1"), (5.16, "1"))
    for (px, pl) in ports {
      content((px, 0.24), text(size: 7pt, fill: warm)[#pl])
    }
  }),
  caption: [Side-by-side comparison of $P_5$ and $P_6$. On $P_5$, reflection fixes the unique center $v_3$, which synchronous leaf-peeling elects. On $P_6$ with the shown mirror-symmetric port numbering, reflection $sigma$ preserves every port and has no fixed point, blocking leader election.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <dm-sb-fig-paths>

== Deterministic leader election and coloring <dm-sb-sec-deterministic>

#recall("Proper colorings")[
  By @dm-g-prop-coloring, a proper $k$-coloring assigns every vertex a color in ${1, dots, k}$ such that adjacent vertices receive distinct colors.
]

When the graph is connected and every vertex holds a distinct identifier from a totally ordered set (such as $[1, n^c]$), each vertex can propagate the smallest ID it has seen. The estimates stabilize to the global minimum within $D <= n - 1$ rounds. If $D$ or $n$ is known, all processors can stop at the corresponding bound and output `leader` exactly at the vertex whose own ID is that minimum. For coloring, turning unique IDs into a priority schedule produces a proper $(Delta + 1)$-coloring in at most $n$ rounds.

#theorem("ID-priority greedy coloring")[
  Assume every vertex has a distinct totally ordered identifier, initially knows its neighbors' identifiers, and communicates in synchronous rounds. A deterministic distributed algorithm computes a proper $(Delta + 1)$-coloring on any $n$-vertex graph in at most $n$ rounds using only identifier comparisons and neighbor colors; in CONGEST, $O(log n)$-bit messages suffice when IDs lie in $[1, n^c]$.
] <dm-sb-thm-greedy-coloring>

*Proof strategy.* Let each vertex wait until every neighbor with a strictly smaller ID has broadcast its chosen color, then pick the smallest color in ${1, 2, dots}$ not yet taken by those neighbors; induct on global ID rank for the $n$-round bound.

#proof[
  Rank the vertices in increasing order of ID: $v_1, dots, v_n$. Each vertex $v$ partitions its neighbors into lower-ID neighbors $N^-(v)$ and higher-ID neighbors $N^+(v)$ (known initially). Once $v$ has received colors from every neighbor in $N^-(v)$, it chooses the least positive integer not appearing among those colors, outputs it, and broadcasts that color to $N^+(v)$. Since $|N^-(v)| <= d(v) <= Delta$, at most $Delta$ colors are forbidden, so the chosen color lies in ${1, dots, Delta + 1}$ without requiring global knowledge of $Delta$. Every edge connects a lower-ID endpoint to a higher-ID endpoint, and the latter avoids the former's color, so the coloring is proper.

  By induction on rank $i >= 1$, vertex $v_i$ chooses and sends its color by round at most $i$: for $i = 1$, $N^-(v_1) = emptyset$ so $v_1$ acts in round $1$; for $i > 1$, every neighbor in $N^-(v_i)$ has rank $< i$, hence picks its color by round $i - 1$ and delivers it by the end of round $i - 1$ (so $v_i$ acts in round at most $i$). Hence all vertices finish within $n$ rounds. Each transmitted ID and color (at most $n$) uses $O(log n)$ bits in CONGEST.
]

#example("A greedy order can use an extra color")[
  Let $P_5$ have vertices $v_1 - v_2 - v_3 - v_4 - v_5$ and assign identifiers in the order $v_1 < v_2 < v_4 < v_3 < v_5$. In round $1$, $v_1$ and $v_4$ act (having no lower-ID neighbors) and both pick color $1$. In round $2$, $v_2$ sees $v_1$ (color $1$) and picks $2$, while $v_5$ sees $v_4$ (color $1$) and picks $2$. In round $3$, $v_3$ sees $v_2$ (color $2$) and $v_4$ (color $1$), forcing $v_3$ to use color $3$---meeting the $Delta + 1 = 3$ bound even though $P_5$ is bipartite ($chi(P_5) = 2$).
] <dm-sb-ex-coloring>

On a monotone ID path $1 < 2 < dots < n$, ID-priority coloring takes $n$ full rounds because each vertex waits for its predecessor. Remarkably, on cycles with $n^C$-bounded IDs, *Cole--Vishkin color reduction* breaks long ID chains in a single step by comparing binary representations with a neighbor, shrinking the palette exponentially every round!

  Suppose three consecutive vertices along an oriented cycle hold distinct $4$-bit colors $c(u) = 0110_2$, $c(v) = 0101_2$, and $c(w) = 1001_2$ (indexing bits $0, 1, 2, 3$ from the least significant bit). Vertex $v$ compares $c(v)$ with its right neighbor $c(w)$: they first differ at bit index $i = 2$ (where $c(v)$ has bit $1$ and $c(w)$ has bit $0$), so $v$ sets its new color to the pair $(i, b_i (v)) = (2, 1)$ (encoded in $3$ bits as $101_2 = 5$). Simultaneously, $u$ compares $0110_2$ with $0101_2$, differing first at bit index $0$, giving new color $(0, 0) = 0$. Crucially, whenever $u$ compares with $v$, if $u$ and $v$ happened to select the *same* bit index $i$, then $i$ is the index where $c(u)$ differs from $c(v)$, forcing $b_i (u) != b_i (v)$ and hence $(i, b_i (u)) != (i, b_i (v))$! Thus a $16$-color palette drops cleanly to an $8$-color proper palette in a single round.

#theorem("Deterministic cycle 3-coloring")[
  For every $n >= 3$ and fixed integer $C >= 1$, an $n$-cycle with pairwise distinct identifiers from $[n^C]$ has a deterministic LOCAL algorithm that computes a proper $3$-coloring in $O(log^* n)$ rounds (where $log^* n$ counts how many times $log_2$ must be iterated to reach at most $2$).
] <dm-sb-thm-cycle-3coloring>

#proof-sketch[
  Encode the $O(log n)$-bit identifiers starting at zero to obtain the initial proper coloring. On an oriented cycle each vertex compares its current $k$-bit color with its successor's color and records the lowest differing bit position $i$ and its own bit $b_i$. This gives a proper coloring using at most $2 k$ colors. Starting with palette bound $n^C$ and using $k = ceil(log_2 q)$ for a $q$-color palette (encoded starting at zero), iteration reaches a palette of size at most $6$ in $O(log^* n)$ rounds. The number of rounds can be prescribed using the initial palette bound. Relabel these colors in ${1, dots, 6}$ and eliminate colors $6$, $5$, and $4$ in that order. Each eliminated color class is independent, and each vertex in it recolors to a color in ${1, 2, 3}$ unused by its at most two neighbors.

  No orientation is needed: compare with both neighbors and use the set of the resulting two pairs as the new color. For an edge $u v$, the pair that $u$ records when comparing with $v$ cannot occur in $v$'s set, since its bit differs from $v$'s bit at that position. Thus neighboring sets are different, and encoding a set as a sorted pair, repeating its sole entry when it has size one, uses at most $(2 k)^2$ colors. The recurrence $q -> (2 ceil(log_2 q))^2$ reaches a constant palette in $O(log^* n)$ rounds: for all sufficiently large $q$, two iterations reduce the bound to at most $log_2 q$. Eliminate all colors above $3$ one class at a time as before. The matching lower bound appears in @dm-lb-thm-linial.
]

== Maximal independent sets <dm-sb-sec-mis>

Coloring and symmetry breaking meet cleanly in the problem of selecting a *maximal independent set* (MIS): every vertex in an MIS decides to be active while guaranteeing that no two neighbors conflict and every inactive vertex has an active neighbor.

#definition("Maximal independent set")[
  For a graph $G = (V, E)$, a subset $I subset.eq V$ is a *maximal independent set* (MIS) if no edge of $G$ has both endpoints in $I$ (*independence*) and every vertex outside $I$ has a neighbor in $I$ (*maximality*, equivalently no independent set strictly contains $I$):
  $
    I "is independent" &<=> forall u, v in I, space {u, v} in.not E, \
    I "is an MIS" &<=> I "is independent" \
      &quad and forall v in V without I, exists u in I, space {u, v} in E \
      &<=> I "is independent" \
      &quad and forall J subset.eq V, space ((I subset.eq J and J "is independent") ==> J = I).
  $
] <dm-sb-def-mis>

Notice the distinction between *maximal* and *maximum*: in the star $K_(1, 3)$, the center vertex alone is a maximal independent set of size $1$, whereas the three leaves form the unique maximum independent set of size $3$. Just as with coloring, processing vertices sequentially in ID order produces an MIS deterministically---yet on a monotone path $1 - 2 - dots - n$, vertex $i$ cannot decide membership until vertex $i - 1$ finishes, forcing $n$ sequential rounds.

== Randomized symmetry breaking and Luby's algorithm <dm-sb-sec-randomized>

To break long sequential ID chains in $O(log n)$ rounds---and even without unique identifiers---we equip every vertex with independent private random bits. Analyzing randomized distributed algorithms separates three distinct guarantees: (i) *always-correct* output whenever the algorithm terminates, (ii) *expected* round complexity, and (iii) round complexity *with high probability* (whp), meaning that for $n >= 2$ and every fixed constant $c > 0$ there exists $C_c$ such that termination occurs within $C_c log n$ rounds with probability at least $1 - n^(-c)$.

#definition("Luby's randomized MIS algorithm")[
  Maintain an active induced subgraph $H subset.eq G$ (initially $H = G$) and an output set $I = emptyset$. Each iteration executes three synchronous steps on $H$:
  + *Candidate selection:* Each active vertex $v in V(H)$ uses fresh private randomness to mark itself a *candidate* with probability $1 slash (2 d_H (v))$ if $d_H (v) > 0$, and with probability $1$ if $d_H (v) = 0$.
  + *Conflict resolution:* Active vertices exchange candidate status and current degrees with active neighbors. A candidate $v$ is *accepted* into $I$ if none of its active neighbors in $H$ is also a candidate of degree at least $d_H(v)$. If two adjacent candidates have the same degree, neither can be accepted.
  + *Deactivation:* Every accepted vertex and every neighbor of an accepted vertex in $H$ is deactivated (removed from $H$), and active degrees $d_H (v)$ are updated for the next iteration until $V(H) = emptyset$.
] <dm-sb-def-luby>

Each iteration uses three synchronous message exchanges: active vertices exchange candidate status and degree, then announce acceptance to neighbors, then announce deactivation so remaining vertices can update their active degrees. No unique IDs are needed, and constant-size flags and $O(log n)$-bit degrees fit in CONGEST messages.

#example("One iteration on a three-vertex path")[
  Let $H$ be the path $a - b - c$. The active degrees are $d_H (a) = d_H (c) = 1$ (candidate probability $1 slash 2$) and $d_H (b) = 2$ (candidate probability $1 slash 4$).
  - If $a$ is the sole candidate, $a$ is accepted, deactivating $a$ and $b$ and leaving $c$ isolated; in iteration $2$, $c$ marks itself with probability $1$ and is accepted, returning the MIS ${a, c}$.
  - If $b$ is the sole candidate, $b$ is accepted and deactivates $a, b, c$, returning ${b}$ in $1$ iteration.
  - If both $a$ and $b$ become candidates, $b$ has the higher degree and is accepted, whereas $a$ is blocked by $b$. The algorithm returns ${b}$ in that iteration.
] <dm-sb-ex-luby-path>

#lemma("Luby's procedure returns an MIS")[
  Whenever Luby's algorithm terminates, the resulting set $I$ is a maximal independent set of $G$.
] <dm-sb-lem-luby-correct>

#proof[
  Two adjacent vertices $u, v$ can never both enter $I$: if they become candidates in the same iteration, the lower-degree vertex is blocked, or both are blocked if their degrees tie. If one is accepted earlier, its neighbor is deactivated in that same iteration and cannot enter $I$ later. Hence $I$ is independent. Because the algorithm terminates only when $V(H) = emptyset$, every vertex $v in V(G)$ was deactivated in some iteration, meaning either $v in I$ or $v$ was adjacent to an accepted vertex in $I$. Thus $I$ is maximal.
]

#theorem("Luby MIS round complexity")[
  For every finite graph $G$ with $n >= 2$ vertices, Luby's randomized algorithm terminates with probability $1$ and returns a maximal independent set. Its expected number of rounds is $O(log n)$, and it terminates in $O(log n)$ rounds with high probability:
  $
    forall c > 0, space exists C_c > 0, space forall G "with" |V(G)| = n >= 2, \
    P("termination within" C_c log n "rounds") >= 1 - n^(-c).
  $
  For $n = 1$, the lone vertex is accepted in one iteration. Whenever it terminates, its output is always correct.
] <dm-sb-thm-luby-complexity>

#proof[
  Condition on the active graph $H$ at the start of an iteration. Write $d(v) = d_H(v)$, and for nonisolated $v$ let $p_v = 1 slash (2 d(v))$. Given that $v$ marks itself, the probability that a neighbor of degree at least $d(v)$ also marks itself is at most $d(v) slash (2 d(v)) = 1 slash 2$ by the union bound over such neighbors. Thus $v$ is accepted with probability at least $p_v slash 2$.

  Call a nonisolated vertex $v$ *good* if at least $d(v) slash 3$ of its neighbors have degree at most $d(v)$. Their marking probabilities total at least $1 slash 6$. Choose a subset of these neighbors whose marking probabilities sum to $s in [1 slash 6, 2 slash 3]$, by adding neighbors until the sum reaches $1 slash 6$ (each term is at most $1 slash 2$). The probability that at least one chosen neighbor is accepted is at least $s slash 2 - s^2 slash 2 >= 1 slash 36$: sum their acceptance probabilities and subtract all pairwise joint probabilities, which are at most the products of their marking probabilities by independent marking. A good vertex is therefore deactivated with probability at least $1 slash 36$.

  Orient each active edge from the lower-degree endpoint to the higher-degree endpoint, breaking ties arbitrarily for this counting argument. The total number of edges directed into vertices that are not good is at most $sum_(v "not good") d(v) slash 3 <= 2 |E(H)| slash 3$. Thus at least $|E(H)| slash 3$ edges touch a good vertex, and the expected number of removed edges is at least $|E(H)| slash 108$. After $j$ iterations, the probability any edge remains is at most $n^2 (1 - 1 slash 108)^j$ by geometric decay and Markov's inequality. One further iteration removes any remaining isolated vertices. This exponential tail gives the claimed high-probability bound and, by summing it after $O(log n)$ iterations, the expected bound and almost-sure termination.
]

Returning to the opening dilemma, anonymous symmetries prevent deterministic leader election on cycles, whereas unique identifiers unlock $O(n)$-round greedy coloring and $O(log^* n)$ Cole--Vishkin coloring, and private random bits eliminate IDs altogether to reach an MIS in $O(log n)$ rounds whp. What remains is to prove *lower bounds*: why can no deterministic LOCAL algorithm beat $Omega(log^* n)$ for cycle $3$-coloring, or compute a global MST faster than $Omega(n)$ rounds?

#key-idea[
  Symmetry breaking produces locally distinct outputs from locally similar views. Anonymous deterministic algorithms preserve every port-preserving graph automorphism and fail on rings; unique identifiers break symmetry deterministically (slowly via ID chains, or in $O(log^* n)$ rounds via Cole--Vishkin bit differences), while independent private coin flips break symmetry in $O(log n)$ rounds whp via Luby's algorithm.
]

#reference-note[
  The distributed model and symmetry-breaking development follow J. Hirvonen and J. Suomela, *Distributed Algorithms* (2020), Chapters 1, 4, and 6, and M. Ghaffari, *Distributed Graph Algorithms* (MIT Fall 2025 course notes), #("\u{00A7}")#("\u{00A7}")1.2.1, 1.4, and 1.6. The randomized MIS framework is from M. Luby, "A simple parallel algorithm for the maximal independent set problem," *STOC* 1985 / *SIAM J. Comput.* 15(4) (1986), 1036--1053. Cycle impossibility, ID-priority coloring, and correctness and edge decay for the degree-priority MIS variant are proved here.
]

== Exercises <dm-sb-sec-exercises>

#exercise("Symmetry and election")[
  Formalize the rotation argument for an anonymous cycle as induction on the round number. Which assumptions on ports, initial states and output timing are needed? Give an input decoration or identifier assignment that destroys the rotational symmetry, and explain why that only removes this impossibility argument rather than proving an election-time bound.
] <dm-sb-exer-symmetry>

#exercise("Greedy distributed coloring")[
  Prove the $(Delta + 1)$ color bound for the ID-priority algorithm by induction on identifier order. Construct an $n$-vertex graph and identifier order for which its dependency chain has length $n - 1$, and use it to explain why this analysis does not establish a sublinear round bound.
] <dm-sb-exer-coloring>

#exercise("MIS certificates and rounds")[
  Explain why the selected vertices are independent after any one iteration, and why maximality holds once no active vertices remain. For the path on four vertices, list the outcomes when the first iteration's candidate set is respectively the first and third vertices, the second vertex alone, and the first vertex together with the fourth. Explain how candidates that conflict are handled and why maximality is not the same as maximum cardinality. State separately what Luby's theorem gives about expected time and about a high-probability bound.
] <dm-sb-exer-mis>
