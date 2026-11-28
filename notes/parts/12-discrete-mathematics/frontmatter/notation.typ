#import "/notes/common/template.typ": part-opening, remark
#import "/notes/common/tables.typ": guide-table

#part-opening([Notation]) <dm-sec-notation>

The chapters use their own standard notation, but share a convention about
finiteness: a counting or min--max theorem states the finite hypotheses it needs;
reachability, components, homomorphisms and the basic minor relation also make
sense for infinite graphs where explicitly noted.

#heading(level: 2, numbering: none, outlined: false)[Counting]

#guide-table((
  ([$[n]$], [the set ${1, dots, n}$, with $[0] = emptyset$]),
  ([$n!$, $binom(n,k)$], [factorial and binomial coefficient]),
  ([$(n)_k$], [falling factorial $n (n - 1) dots.c (n - k + 1)$]),
  ([$n! slash (k_1! dots.c k_m!)$], [multinomial coefficient for block sizes $k_1, dots, k_m$]),
  ([$[x^n] A (x)$], [coefficient of $x^n$ in a formal power series]),
  ([$A (x)$, $hat(A) (x)$], [ordinary and exponential generating functions]),
  ([$d_n$, $F_n$], [the number of derangements of an $n$-set, and the Fibonacci numbers]),
  ([$"Fix"(g)$, $X^g$], [the set of points fixed by a group element $g$]),
  ([$X slash G$, $|X slash G|$], [the set of orbits of a group action, and its cardinality]),
),
  columns: (1.15fr, 2.6fr),
  header: ([*Symbol*], [*Meaning*]),
  size: 9.5pt,
)

#heading(level: 2, numbering: none, outlined: false)[Graphs]

#guide-table((
  ([$G = (V, E)$], [a simple undirected graph; $V(G)$ and $E(G)$ are its vertices and edges]),
  ([$d(v)$, $N(v)$], [degree and open neighborhood of a vertex]),
  ([$delta(G)$, $Delta(G)$], [minimum and maximum degree]),
  ([$G[U]$, $G - U$, $G - e$], [induced subgraph, vertex deletion and edge deletion]),
  ([$G slash e$, $G \/ e$], [edge contraction and quotient or identification]),
  ([$H <= G$, $H prec.curly.eq G$], [subgraph and graph-minor relations]),
  ([$G tilde.equiv H$, $G -> H$], [graph isomorphism and graph homomorphism]),
  ([$kappa(G)$, $lambda(G)$], [vertex connectivity and edge connectivity]),
  ([$nu(G)$, $tau(G)$], [matching number and vertex-cover number]),
  ([$"cc"(G)$, $"tw"(G)$], [number of connected components and treewidth]),
),
  columns: (1.15fr, 2.6fr),
  header: ([*Symbol*], [*Meaning*]),
  size: 9.5pt,
)

#remark("Status of claims")[A `#proof` is a complete argument; a `#proof-sketch` names its omitted step and source; a `#reference-note` identifies a result cited rather than proved. Lean blocks display marked regions of the compiled sources in `lean/DiscreteMathematics/`. A displayed Lean declaration verifies only its encoded statement and hypotheses, not every surrounding combinatorial argument.]