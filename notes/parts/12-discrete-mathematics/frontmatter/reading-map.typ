#import "/notes/common/template.typ": part-opening, remark
#import "/notes/common/tables.typ": guide-table

#part-opening([Reading Map]) <dm-sec-reading-map>

Chapters 1 and 2 establish finite counting and graph-theoretic foundations.
Chapters 3--6 build asymptotic, extremal, and probabilistic combinatorics on
Chapter 1, culminating in random-graph thresholds using Chapter 2's graph
language. Chapters 7--9 extend Chapter 2 to coloring, planarity, spectral
expansion, and treewidth duality. Chapters 10--12 apply graph structure and
randomized symmetry breaking to synchronous distributed graph algorithms.

#guide-table((
  ([1. Combinatorics],
    [Keller--Trotter, *Applied Combinatorics* (2017): Chs. 2, 4, 7--9, 15],
    [Counting, double counting, inclusion--exclusion, generating functions, recurrences, Burnside and P#("\u{00F3}")lya]),
  ([2. Graph Theory],
    [Diestel, *Graph Theory*, 6th ed. (2025): Chs. 1--3, 6, 12],
    [Walks, trees, matchings, Menger, flows, introductory treewidth]),
  ([3. Asymptotic Enumeration],
    [Keller--Trotter #("\u{00A7}")#("\u{00A7}")4.2--4.4; Flajolet--Sedgewick, *Analytic Combinatorics*, Chs. I--VII; Hardy--Ramanujan (1918)],
    [Stirling, coefficient growth, singularity analysis, Catalan and partition asymptotics]),
  ([4. Extremal Combinatorics],
    [Jukna, *Extremal Combinatorics*, 2nd ed. (2011); Diestel, Ch. 7],
    [LYM and Sperner, Mantel and Tur#("\u{00E1}")n, stability, supersaturation, Ramsey theory]),
  ([5. Probabilistic Combinatorics],
    [Alon--Spencer, *The Probabilistic Method*, 4th ed. (2016), Chs. 1--5],
    [First and second moments, Lov#("\u{00E1}")sz Local Lemma]),
  ([6. Random Graphs],
    [Bollob#("\u{00E1}")s, *Random Graphs*, 2nd ed. (2001), Chs. 2, 4--6; Janson--#("\u{0141}")uczak--Ruci#("\u{0144}")ski (2000)],
    [$G(n,p)$, subgraph thresholds, isolated vertices, connectivity and giant component]),
  ([7. Coloring, Planarity, Connectivity],
    [Diestel, Chs. 3--5; West, *Introduction to Graph Theory*, 2nd ed., Chs. 5--6],
    [Degeneracy, Brooks, Euler's formula, planar edge bounds, 5-coloring, blocks]),
  ([8. Spectral Graph Theory and Expanders],
    [Chung, *Spectral Graph Theory* (1997); Hoory--Linial--Wigderson (2006)],
    [Laplacian spectrum, edge expansion, Cheeger bounds, random walks]),
  ([9. Advanced Treewidth and Decompositions],
    [Diestel #("\u{00A7}")#("\u{00A7}")12.3--12.4; Bodlaender, "A Tourist Guide through Treewidth" (1993)],
    [Balanced separators, elimination, chordal completion, brambles, bag-based dynamic programming]),
   ([10. Models and Fundamental Algorithms],
     [Hirvonen--Suomela, *Distributed Algorithms* (2020), Chs. 3--5; Ghaffari, MIT DA25, Lecture 2],
     [Synchronous rounds, LOCAL and CONGEST, flooding, BFS, broadcast and convergecast]),
   ([11. Symmetry Breaking],
     [Hirvonen--Suomela, *Distributed Algorithms*, Chs. 1, 4, 6; Ghaffari, DGA notes #("\u{00A7}")#("\u{00A7}")1.2.1, 1.4, 1.6],
     [Leader election, distributed coloring, MIS, Luby's randomized algorithm]),
   ([12. Locality and Complexity Lower Bounds],
     [Hirvonen--Suomela, *Distributed Algorithms*, Chs. 8, 11; Ghaffari, DGA notes #("\u{00A7}")#("\u{00A7}")1.2.2, 1.3.1],
     [Radius-t locality, Linial's lower bound, congestion, distributed MST]),
),
  columns: (0.95fr, 2.1fr, 1.45fr),
  header: ([*Chapter*], [*Reading pointers*], [*Developed here*]),
)

#heading(level: 2, numbering: none, outlined: false)[Connections between the chapters]

@dm-c-chapter introduces bijective counting, double counting, binomial identities,
and formal generating functions. @dm-a-chapter turns those generating functions
into coefficient asymptotics via Stirling's formula and dominant singularities,
and @dm-e-chapter applies double counting, binomial estimates, and a
first-moment random coloring to antichains, Tur#("\u{00E1}")n bounds, and Ramsey numbers.
@dm-p-chapter isolates first-moment, second-moment, and Lov#("\u{00E1}")sz Local Lemma
arguments, which @dm-rg-chapter applies to subgraph, giant-component, and
connectivity thresholds in $G(n,p)$.

@dm-g-chapter defines walks, trees, homomorphisms, bipartite matchings (Hall and
K#("\u{00F6}")nig), Menger connectivity, flows, and treewidth.
@dm-cp-chapter combines the handshake lemma, coloring-as-homomorphism, and Menger
connectivity to establish planar edge bounds, 5-colorability, and block-cut
trees. @dm-s-chapter quantifies connectivity through Laplacian eigenvalues, Cheeger
edge expansion, and lazy random walks, and @dm-tw-chapter develops balanced
separators, elimination orderings, and bramble duality for treewidth. Chapters
10--12 treat graphs as synchronous communication networks. @dm-da-chapter defines
LOCAL and CONGEST with flooding BFS and tree communication, while @dm-sb-chapter
separates anonymous cycle impossibility from deterministic ID coloring and Luby's
randomized MIS. Finally, @dm-lb-chapter proves radius-$t$ locality lower bounds
(anonymous coloring, Linial's bound, exact MST) and separates them from CONGEST
cut-bandwidth bottlenecks.

#heading(level: 2, numbering: none, outlined: false)[Reference and proof conventions]

The Part XII source record is
[`textbook/part12/SOURCES.md`](../../../textbook/part12/SOURCES.md).
It absorbs the legacy Mathematical Toolbox provenance and license record.
References
identify reading pointers and the scope used (the proof-status labels `#proof`,
`#proof-sketch`, and `#reference-note` are defined in the Notation section below).
Checked Lean snippets for Chapters 1 and 2 live in
`lean/DiscreteMathematics/Combinatorics.lean` and
`lean/DiscreteMathematics/GraphTheory.lean`; the finite first-moment snippet in
Chapter 5 lives in `lean/DiscreteMathematics/ProbabilisticCombinatorics.lean`.

#remark("Reading routes")[
  For counting, read Chapters 1 and 3, then return to the extremal chapter's
  set-system section. For probabilistic combinatorics, read Chapters 4--6 in
  order; Chapter 5 gives the methods and Chapter 6 the random-graph applications.
  For structural graph theory, read Chapters 2, 7, 8 and 9, with Chapter 2's
  Menger and introductory treewidth sections as prerequisites. Readers interested
  in probability and expansion can read Chapters 5, 6 and 8 together. For distributed
graph algorithms, read Chapters 2 and 10--12 in order.
]

For asynchronous fault tolerance, continue from the distributed-model
prerequisites to @p12-note-async-bft-topology. That route separates asynchronous
impossibility from the hypotheses under which protocols can make progress.