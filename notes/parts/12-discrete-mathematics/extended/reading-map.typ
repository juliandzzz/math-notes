#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table

#part-opening([Reading Map])

The four Extended Notes lift Part XII's enumeration, probabilistic, graph-theoretic, and distributed-algorithm Core chapters to categorical combinatorics, additive Fourier methods, dense graph limits, and asynchronous fault-tolerant distributed topology.

#guide-table((
  ([1], [Combinatorial Species and Matroids], [Species operations, cycle indices, matroid axioms, duality, and Tutte polynomials]),
  ([2], [Additive Combinatorics and Fourier Analysis on Finite Abelian Groups], [Sumset inequalities, Pl#("\u{00FC}")nnecke--Ruzsa, Roth's theorem, and discrete Fourier uniformity]),
  ([3], [Szemer#("\u{00E9}")di Regularity, Quasirandomness, and Graph Limits], [Regularity lemma, counting and removal lemmas, graphons, and cut-norm convergence]),
  ([4], [Asynchronous Fault-Tolerant Distributed Computing and Distributed Topology], [Wait-free consensus, Byzantine quorums, and chromatic task complexes]),
),
  columns: (0.45fr, 2.0fr, 2.55fr),
  header: ([*Note*], [*Topic*], [*Developed here*]),
  size: 9pt,
  ragged: true,
)
