#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide

= Models and Fundamental Algorithms <dm-da-chapter>

In Chapter 2, breadth-first search and depth-first search ran on a single central computer with instant access to every vertex and edge of $G$. Now suppose instead that each vertex of $G$ is an independent processor inside a communication network: a processor initially sees only its own local inputs and its incident communication links, and information can hop across at most one edge per time step.

How many synchronous rounds does it take a designated root processor to build a shortest-path tree across the network and collect a global sum back at the root---and how do message-size limits ($O(log n)$ bits versus unbounded messages) and missing global parameters (such as unknown $n$) restrict what local processors can compute or even know when to stop?

#prerequisites[
  - *Formal Part XII Core:* Simple graphs, walks, paths, graph distance, connected components, trees, rooted trees, height, and the handshake lemma (@dm-g-def-graph, @dm-g-def-walk, @dm-g-def-connected, @dm-g-thm-handshake, @dm-g-def-tree, @dm-g-def-rooted, @dm-g-thm-edge-count).
  - *Formal Part I Core:* Natural-number induction from Part I, #part-ref(<co5-thm-induction>, [Chapter 5, Induction, Recursion and Types]).
  - *Informal intuition (for motivation only):* Synchronous message-passing routers and clock rounds motivate the formal distributed state-machine definitions.
]

#reading-guide((
  ([Local computation, synchronous models, and basic algorithms], [Hirvonen & Suomela, *Distributed Algorithms* (2020), Chapters 3--5], [#("\u{00A7}")#("\u{00A7}")1--5]),
  ([Flooding, BFS, broadcast and convergecast], [Ghaffari, MIT 6.5250/18.437 Distributed Algorithms (Fall 2025), Lecture 2], [#("\u{00A7}")#("\u{00A7}")3--4]),
))

== Local state and communication models <dm-da-sec-models>

#definition("Distributed graph algorithm")[
  A *distributed graph algorithm* assigns a processor to every vertex of an input graph $G = (V, E)$, giving each processor local memory and allowing it to exchange messages only along edges incident to it. An execution specifies each processor's initial local input, the communication schedule, and its deterministic state-transition rule. Unless stated otherwise, this chapter assumes finite simple undirected graphs, reliable bidirectional channels, and deterministic algorithms.
] <dm-da-def-computational-model>

Each processor distinguishes its incident channels using local *port numbers* $1, dots, d(v)$. Crucially, a port number is local to one endpoint: an edge $u v$ may carry port $3$ at $u$ and port $1$ at $v$. Whether the network provides unique vertex identifiers, a distinguished root bit, or global bounds such as $n$ or diameter $D$ is part of the problem specification rather than an implicit assumption.

#definition("Synchronous rounds")[
  In a *synchronous* distributed algorithm, execution proceeds in discrete *rounds* $t = 1, 2, dots$. In round $t$, every processor: (1) prepares a (possibly distinct) message for each incident port from its current state, (2) sends those messages and receives all messages sent to it during round $t$, and (3) applies its state-transition function to update its state before round $t + 1$.
] <dm-da-def-synchronous>

Synchronous rounds separate *when* messages arrive (one hop per round) from *how much* information each message may carry. Varying only the per-edge bandwidth yields the two fundamental message-passing models.

#definition("LOCAL and CONGEST")[
  In the *LOCAL model*, a processor may send an arbitrarily long message on each incident channel in each round. In the *CONGEST model*, each message sent across one channel in one direction in one round is limited to $O(log n)$ bits, where $n = |V|$. Unless stated otherwise, unique vertex identifiers come from $[1, n^c]$ (for a fixed constant $c$) so each ID fits in $O(log n)$ bits, while arbitrary vertex input data need not.
] <dm-da-def-local-congest>

For example, if every vertex starts with an $n$-bit array and needs to send it across a single link, LOCAL transmits the array in $1$ round whereas CONGEST requires $Omega(n slash log n)$ rounds. Separately from bandwidth, *ID models* supply pairwise distinct identifiers to all vertices, whereas *anonymous models* supply no identifiers (only local port numbers and possible input flags such as "root").

#remark("Initial knowledge is part of the problem")[
  A common convention gives each vertex its own ID, its degree, and possibly $n$, while withholding the global topology. Changing these inputs alters what is computable: knowing $n$ lets processors schedule a common stop after $n - 1$ rounds, once all BFS parent outputs are ready. Without such a bound, local silence in plain flooding is not a certificate of global completion.
]

== Complexity and locality <dm-da-sec-complexity>

#definition("Round and message complexity")[
  The *round complexity* of an execution is the number of synchronous rounds until every processor has produced its required output; the *message complexity* is the total number of directed messages sent across all channels during the execution (in CONGEST, one may also count total transmitted bits). Worst-case complexities take the maximum over all legal input graphs and assignments in the specified class.
] <dm-da-def-complexity>

Write $D$ for the diameter of a connected input graph and $m = |E|$. Even in LOCAL, where messages have unbounded size, a signal traverses at most one edge per round. By induction on $t$, a processor's state after $t$ rounds depends solely on initial inputs and port/ID labels within graph distance $t$ (formalized in full in @dm-lb-thm-locality).

#example("A locality lower bound")[
  Suppose a task requires every vertex to learn a bit initially held only at a designated root $r$. On a connected graph, a vertex $v$ at distance $d$ from $r$ cannot depend on $r$'s bit before round $d$ in either LOCAL or CONGEST: every causal chain of messages from $r$ to $v$ traverses at least $d$ edges. Thus any rooted broadcast requires at least the root's eccentricity $e(r) = max_(v in V) "dist"(r, v)$ rounds---giving $D$ rounds when $r$ is an endpoint of a diameter-$D$ path.
] <dm-da-ex-locality>

== Flooding and rooted BFS construction <dm-da-sec-flooding>

#recall("Graph distance, eccentricity, and rooted trees")[
  By @dm-g-def-walk and @dm-g-def-rooted, the graph distance $ell(v)$ from a root $r$ to $v$ is the minimum length of an $r$--$v$ walk (finite in a connected graph), $e(r) = max_(v in V) ell(v)$ is the root's eccentricity, and a *rooted spanning tree* assigns every non-root vertex a unique parent closer to $r$ in tree distance, not necessarily in $G$.
]

Assume a connected finite graph $G = (V, E)$ ($n >= 1$), a distinguished root $r$, and synchronous reliable channels. Remarkably, building a shortest-path (BFS) tree requires neither unique IDs nor prior knowledge of $n$ or $D$.

#definition("Flooding")[
  In *flooding*, the root $r$ starts informed at time $0$, has no parent, and sends an `INFORM` message on all its incident channels in round $1$; all other vertices start uninformed. Whenever an uninformed vertex receives one or more `INFORM` messages during round $t$, it becomes informed at the end of round $t$, sets one sender (chosen by a fixed local port rule) as its *parent*, and sends `INFORM` on all its incident channels in round $t + 1$. Already-informed vertices ignore later `INFORM` messages.
] <dm-da-def-flooding>

#example("Tracing flooding on a 4-cycle with a chord")[
  Let $G$ have vertices $r, a, b, c$ and edges $r a, r b, a b, a c, b c$ ($n = 4, m = 5$). At round $0$, $r$ is informed. In round $1$, $r$ sends `INFORM` to $a$ and $b$ ($2$ messages); both become informed with parent $r$. In round $2$, $a$ sends `INFORM` to $r, b, c$ and $b$ sends `INFORM` to $r, a, c$ ($6$ messages); $r, a, b$ ignore the messages, while $c$ becomes informed at distance $2$ and chooses $a$ (say, lower port) as parent. In round $3$, $c$ sends `INFORM` to $a$ and $b$ ($2$ messages), both ignored. Every vertex is informed by round $e(r) = 2$, the parent edges ${r a, r b, a c}$ form a rooted BFS tree omitting $a b$ and $b c$, and total directed messages equal $2 + 6 + 2 = 10 = 2 m$.
] <dm-da-ex-flooding-trace>

#theorem("Flooding constructs a rooted BFS tree")[
  On every finite connected graph $G = (V, E)$ with root $r$, flooding informs every vertex $v$ at the end of round $ell(v)$ (hence all vertices by round $e(r) <= D$), constructs a spanning tree rooted at $r$ whose root-to-$v$ path has length $ell(v)$ (a BFS tree), and sends at most $2 m$ directed messages. These bounds hold in both LOCAL and CONGEST (even without IDs), since `INFORM` needs only $1$ bit.
] <dm-da-thm-flooding-bfs>

*Proof strategy.* Prove by induction on round $t$ that vertices informed at round $t$ are precisely those at distance $t$ from $r$. Parent pointers strictly decrease first-informed round, ruling out cycles and guaranteeing shortest tree paths, while summing transmissions over vertices via the handshake lemma caps messages at $2 m$.

#proof[
  Let $ell(v)$ be the graph distance from $r$ to $v$. We prove by induction on $t >= 0$ that a vertex $v$ is first informed at the end of round $t$ if and only if $ell(v) = t$. For $t = 0$, only $r$ is informed at time $0$ and $ell(r) = 0$. Suppose the claim holds for all rounds $0, dots, t - 1$ ($t >= 1$). If $ell(v) = t$, any shortest $r$--$v$ path has a penultimate neighbor $u$ with $ell(u) = t - 1$; by induction $u$ was first informed at round $t - 1$ and sends `INFORM` to $v$ in round $t$, so $v$ is informed no later than round $t$. Conversely, if $v$ receives an `INFORM` message in round $t$, its sender $u$ was first informed at round $t - 1$, so by induction $ell(u) = t - 1$ and hence $ell(v) <= ell(u) + 1 = t$. Therefore no vertex with $ell(v) > t$ receives `INFORM` in round $t$, and a vertex with $ell(v) = t$ could not have been informed at any earlier round $r < t$ (which would force $ell(v) <= r < t$). Thus every $v in V$ is first informed at round $ell(v)$.

  Because every vertex is connected to $r$, $ell(v) <= e(r)$ is finite, so every vertex is informed by the end of round $e(r) <= D$. Each non-root vertex $v$ selects a parent $p(v)$ that sent `INFORM` in round $ell(v)$, so $ell(p(v)) = ell(v) - 1$; following parent pointers strictly decreases $ell$ and therefore reaches $r$ without cycles, proving that parent edges form a spanning tree of shortest paths.
  Finally, every vertex sends `INFORM` at most once on each incident channel (on the single round after it is first informed), so the total number of directed messages is at most $sum_(v in V) d(v) = 2 m$ by the handshake lemma (@dm-g-thm-handshake). (For $n = 1$, $e(r) = m = 0$ and no messages are sent.)
]

#example("A cycle rooted at one vertex")[
  On an even cycle $C_(2 k)$ with root $r$, flooding informs vertices symmetrically outward and reaches the antipodal vertex $z$ from both neighbors simultaneously in round $k$. Picking either neighbor by local port tie-breaking yields a valid BFS spanning tree of height $k$, while the unused incident edge of $z$ is excluded from the tree.
] <dm-da-ex-cycle>

Observe two boundaries of flooding: $e(r)$ rounds is tight when a farthest node must be informed, and this particular protocol sends exactly $2 m$ messages, whether or not every transmission is necessary. Plain flooding does not signal global completion when no upper bound on $e(r)$ is known. A separate acknowledgment phase can detect completion even without a bound: neighbors announce their chosen parents as they forward `INFORM`, and each vertex, once it has heard from all its neighbors, acknowledges to its parent after all its children have acknowledged.

#example("Plain flooding does not signal global completion")[
  Run plain flooding from an endpoint $r$ of $P_3$ ($r - v_1 - v_2$) or $P_100$ ($r - v_1 - dots - v_99$), with no global size or distance bound. In both cases $r$ sends `INFORM` to $v_1$ in round $1$, receives one reply in round $2$, and hears nothing further. By round $2$, every vertex in $P_3$ is informed, but the last vertex of $P_100$ is not informed until round $99$. The root cannot distinguish these outcomes using just its flooding transcript.
] <dm-da-ex-termination>

== Broadcast, convergecast, and exploration <dm-da-sec-tree-communication>

Once a rooted spanning tree $T$ is built (for example, by flooding), global dissemination and aggregation reduce to tree depth rather than graph edge count.

Let $T$ be a rooted tree with root $r$ and height $h$, with a fixed local ordering of children at every internal vertex. In *broadcast*, $r$ starts with a value $x_r$ and every vertex $v in V(T)$ must output $x_r$. In *convergecast* with an associative binary operator $plus.o$, each vertex $v$ holds an initial local value $a_v$, and $r$ must output the preorder traversal product $plus.o.big_(v in V(T)) a_v$ defined recursively on subtrees $T_v$ with ordered children $u_1, dots, u_k$ by
$ A(T_v) = a_v plus.o A(T_(u_1)) plus.o dots.c plus.o A(T_(u_k)) $
(when $plus.o$ is noncommutative, the local child ordering fixes this linear sequence, and associativity only re-parenthesizes contiguous blocks).

#theorem("Broadcast and convergecast on a rooted tree")[
  Let $T$ be a finite rooted tree of height $h$ with reliable synchronous channels. Broadcast of a root value to every vertex takes $h$ rounds and sends $n - 1$ directed messages. Associative convergecast of one value per vertex takes $h$ rounds and sends $n - 1$ directed messages. In CONGEST, both $h$-round bounds hold whenever the broadcast value (for broadcast) or *every aggregate sent by a non-root vertex* $A(T_v)$ (for convergecast)---not merely each initial vertex input $a_v$---fits in one $O(log n)$-bit message. If this protocol needs to send a larger value in CONGEST, it must use multiple packets (for instance, concatenating $1$-bit inputs along a path can produce non-root aggregates of size $Theta(n)$ bits).
] <dm-da-thm-tree-comms>

*Proof strategy.* Induct on depth from the root for downward broadcast and on subtree height from the leaves for upward convergecast; each of the $n - 1$ tree edges is traversed exactly once.

#proof[
  For $n = 1$, $h = 0$ and both tasks finish in $0$ rounds and $0$ messages. Assume $n >= 2$. In *broadcast*, the root sends its value to all children in round $1$, and each vertex forwards the received value to its children in the next round. Induction on depth $j >= 0$ shows every vertex at depth $j$ receives the value in round $j$. Since maximum depth is $h$ and a depth-$h$ vertex sits $h$ edges away from $r$, exactly $h$ rounds suffice and are necessary. Each of the $n - 1$ tree edges carries one downward message.

  In *convergecast*, leaves send their values to their parents in round $1$; an internal vertex $v$ waits until all children $u_1, dots, u_k$ have reported, computes $A(T_v)$ by folding $a_v$ with its children's aggregates $A(T_(u_1)), dots, A(T_(u_k))$ in its fixed local child order, and sends $A(T_v)$ upward. By induction on the height $q$ of the subtree $T_v$ rooted at $v$, every non-root vertex $v$ sends its aggregate in round $q + 1$: leaves ($q = 0$) send in round $1$, and all children have height at most $q - 1$ and at least one has height exactly $q - 1$, so the last child report arrives in round $q$ and $v$ sends in round $q + 1$. Thus the root $r$ (height $h$) receives all child aggregates by the end of round $h$ and computes $A(T_r)$. Associativity ensures that grouping each child subtree's contribution into $A(T_(u_i))$ produces the exact preorder product (only changing parenthesization, and becoming completely independent of tree shape and child order when $plus.o$ is also commutative); each of the $n - 1$ non-root vertices sends one upward message.
]

#example("Sum on a path")[
  Root a path of four vertices $v_0 - v_1 - v_2 - v_3$ at $v_0$ ($h = 3$). Broadcast reaches $v_3$ at the end of round $3$ with $3$ messages. For convergecast (summing local numbers), $v_3$ sends to $v_2$ in round $1$, $v_2$ adds its value and sends to $v_1$ in round $2$, and $v_1$ sends to $v_0$ in round $3$, delivering the total in $3$ rounds and $3$ messages.
] <dm-da-ex-convergecast>

Returning to the opening contrast with Chapter 2, distributed networks reverse the centralized cost model: instead of sequential $O(|V| + |E|)$ time, flooding builds a BFS tree in parallel in $e(r)$ rounds ($2 m$ messages), and tree broadcast/convergecast take $h$ rounds ($n - 1$ messages)---provided a root is already given! When *no* root or asymmetry is supplied in advance, processors must first break symmetry locally, the central challenge of @dm-sb-chapter.

#key-idea[
  In synchronous message-passing networks, locality bounds how far information travels ($t$ hops in $t$ rounds), while model assumptions (LOCAL vs CONGEST, IDs vs anonymous, known $n$ vs unknown $n$) dictate bandwidth and termination. Flooding constructs a rooted BFS tree in $e(r)$ rounds and at most $2 m$ messages without IDs, supporting $h$-round broadcast and associative convergecast on $n - 1$ tree messages.
]

#reference-note[
  The computational models and basic protocols follow J. Hirvonen and J. Suomela, *Distributed Algorithms* (2020), Chapters 3--5, and M. Ghaffari, MIT 6.5250/18.437 *Distributed Algorithms* (Fall 2025), Lecture 2: #link("https://people.csail.mit.edu/ghaffari/DA25/")[course page and lecture materials]. Message complexity here counts each directed transmission separately. Flooding, broadcast, and convergecast are proved in full under the stated synchronous and root assumptions; general exploration and termination detection without global size bounds lie outside this chapter's scope.
]

== Exercises <dm-da-sec-exercises>

#exercise("Information radius")[
  Prove formally that after $t$ synchronous rounds the state of a vertex can depend only on initial inputs at distance at most $t$. Which assumptions about message delivery and state transitions are used? Explain why message size does not affect this round lower bound.
] <dm-da-exer-radius>

#exercise("Flooding on a path")[
  Run flooding from an endpoint of the path $P_n$. Give each vertex's first informed round, parent, and the exact number of messages. State what changes if the root is in the middle of the path.
] <dm-da-exer-flood-path>

#exercise("Simultaneous arrivals")[
  In a graph where two shortest paths from the root reach a vertex in the same round, show that either first sender is a valid BFS parent. Does the conclusion require IDs? If deterministic tie-breaking is desired, name one available input that could support it.
] <dm-da-exer-tie>

#exercise("Message-size caveat")[
  A rooted tree has height $h$. Broadcast a $b$-bit string in LOCAL and in CONGEST. Give the LOCAL round and message counts. In CONGEST, give an upper bound in rounds and total bits by splitting the string into $O(log n)$-bit chunks; state how your answer changes if $b = O(log n)$.
] <dm-da-exer-congest>

#exercise("What does exploration mean?")[
  Give an example of a connected graph on which a root's BFS tree omits an edge. Explain why the flooding theorem does not assert that an algorithm can output a complete edge-by-edge tour in the same number of rounds, or detect completion without any size or stopping convention.
] <dm-da-exer-exploration>
