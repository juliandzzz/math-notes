#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/references.typ": note-ref

#part-opening([Reading Map])

The ten Extended Notes carry Part XVI from the Core complexity, cryptography, and quantum chapters to the graduate mathematical TCS frontier using the book's algebra, analysis, probability, combinatorics, number theory, and optimization machinery.

#guide-table((
  ([1], [Analysis of Boolean Functions], [Fourier--Walsh expansion, Parseval, hypercontractivity, KKL, and Arrow's theorem]),
  ([2], [Error-Correcting Codes and Shannon Channel Coding], [Singleton/Hamming/GV bounds, Reed--Solomon, list decoding, expander codes, and BSC capacity]),
  ([3], [Communication and Query Complexity], [Fooling sets, rank and discrepancy lower bounds, decision trees, and Huang's sensitivity proof]),
  ([4], [Computational Learning Theory], [PAC learning, VC dimension, Sauer--Shelah, Rademacher complexity, AdaBoost, and SQ lower bounds]),
  ([5], [Circuit Lower Bounds, Complexity Barriers, and Algebraic/Proof Complexity], [Relativization, Natural Proofs, H#("\u{00E5}")stad switching, #note-ref(<p16-bl-sec-alg-proof>, [$"VP"$ vs. $"VNP"$ and Resolution])]),
  ([6], [Algorithmic Game Theory and Total Search (TFNP / PPAD)], [Nash equilibria, potential games, Price of Anarchy, $"TFNP"$/$"PPAD"$, and VCG mechanisms]),
  ([7], [Lattice-Based Cryptography and the Geometry of Numbers], [Minkowski/Banaszczyk transference, LLL/BKZ, Babai, discrete Gaussians, SIS/LWE reductions, cyclotomic NTT, ML-KEM/ML-DSA, and GSW FHE]),
  ([8], [Quantum Information Theory, Quantum Error Correction, and Quantum Complexity], [Quantum channels, entropy and coding, fault tolerance, and Hamiltonian complexity]),
  ([9], [Modern Cryptography: SNARKs, STARKs, Multiparty Computation, and Pairings], [Pairings, polynomial commitments, FRI, and secure computation]),
  ([10], [Fine-Grained Complexity, Electrical Flows, and Online Learning], [Fine-grained reductions, electrical flows, regret, and approachability]),
),
  columns: (0.45fr, 2.0fr, 2.55fr),
  header: ([*Note*], [*Topic*], [*Developed here*]),
  size: 9pt,
  ragged: true,
)

#heading(level: 2, numbering: none, outlined: false)[Routes through the notes]

Notes 1--7 form the mathematical-TCS core beyond the Core chapters: harmonic analysis of Boolean functions (Note 1), coding theory (Note 2), communication and query complexity (Note 3), computational learning theory (Note 4), circuit lower bounds and complexity barriers (Note 5), algorithmic game theory and $"TFNP"$/$"PPAD"$ (Note 6), and lattice-based cryptography (Note 7). Three further notes branch from that foundation: @p16-note-quantum-info-comp (Note 8) builds on quantum circuits and coding, @p16-note-modern-crypto (Note 9) uses algebra and coding for succinct proof systems and secure computation, and @p16-note-fine-grained-online (Note 10) uses reductions, graph algorithms, and convex optimization to study fine-grained running times, electrical flows, and regret.
