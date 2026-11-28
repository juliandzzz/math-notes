#import "/notes/common/template.typ": division, part-opening
#import "/notes/common/tables.typ": data-table

#division([Preface]) <book-preface>

This book is a self-contained mathematics curriculum in sixteen numbered Parts,
written to be read independently as a textbook rather than merely as a checklist
of theorems alongside external references. Its aim is to build modern
mathematics from the ground up with complete logical transparency while keeping
the pacing humane: familiar computations are never belabored, and genuinely
new conceptual shifts are unpacked slowly through concrete examples before
abstraction takes over.

#part-opening([Two Layers of Context: Informal Intuition and Formal Proof])

A recurring trap in comprehensive mathematics texts is conflating what a reader
has *encountered informally* with what the book has *constructed formally*. This
book separates the two explicitly:

- *Informal baseline (assumed intuition).* You are assumed to have seen
  undergraduate single- and multivariable calculus, basic matrix algebra, and
  elementary programming or informal mathematical reasoning. We draw freely on
  this background to motivate why a definition is needed, to warn where naive
  intuition breaks down, and to anchor abstract ideas in familiar examples.
- *Formal Core (constructed from zero).* No theorem in the Core sequence relies
  on unproved results from that informal background. Every mathematical object
  used in a Core proof is built inside earlier Core chapters (or explicitly
  flagged as a cited external result). Where a chapter formalizes an idea you
  already know intuitively---such as sets, functions, or single-variable
  differentiation---definitions and proofs remain complete, while prose focuses on
  the subtle boundaries where intuition misleads rather than repeating routine
  drills. Where a chapter introduces a genuinely new framework---such as universal
  properties, Galois theory, homology, measure theory, sheaves and schemes, or
  backward error analysis---no prior mental model of that subject is assumed.

#part-opening([How the Book Is Organized])

Each Part consists of three layers:

- *Core chapters* carry the authoritative dependency chain of the book. Later
  Core chapters may rely only on earlier Core chapters, never silently on
  material deferred to the back of the book. Each Core Part is followed
  immediately by a numbered *Selected Solutions* chapter answering the exercises
  marked with a filled diamond (`*`).
- *Extended Notes* appear after Part XVI and develop deeper applications,
  alternative constructions, and specialized topics without weighing down the
  main learning path.
- *Lean 4 + mathlib companions* appear inside selected chapters as verbatim
  excerpts read directly from the compiled repository under `lean/`. Lean
  remains the machine-checked source of truth for formalized statements while
  the prose develops the mathematical ideas.

#part-opening([Signposts and Proof Status])

To keep cognitive load manageable across sixteen Parts, chapters use explicit
markers for context and proof completeness:

- *Prerequisites* at the opening of a chapter list the exact earlier Core
  interfaces required, separating them from informal intuition.
- *Recall* blocks inside the text briefly restate an earlier Core definition
  when it is invoked after a long gap across Parts, saving repeated flipping.
- *Key idea* boxes distill the conceptual takeaway after an argument has been
  worked through, rather than front-loading unexplained jargon.
- *Proof status* is always explicit: a *Proof* is complete under its stated
  hypotheses; a *Proof sketch* outlines the main steps and names what is
  omitted; a *Reference* block points to an external source when a theorem is
  stated without proof.

#part-opening([Curriculum Dependency Map])

The Core Parts are arranged in topological dependency order, so reading from
Part I to Part XVI never encounters an unbuilt formal prerequisite. Readers who
wish to branch into a specific subject may follow the primary Core dependencies
below.

#v(0.4em)

#data-table(
  (
    ([I], [Foundations of Mathematics], [None (informal baseline only)]),
    ([II], [Category Theory and Universal Constructions], [Part I]),
    ([III], [Logic, Computability and Type Theory], [Part I]),
    ([IV], [Algebra and Representation Theory], [Parts I--II]),
    ([V], [Topology and Homological Algebra], [Parts I--II, IV]),
    ([VI], [Real Analysis, Measure Theory, and Functional Analysis], [Parts I, IV, V (metric spaces)]),
    ([VII], [Complex and Harmonic Analysis], [Part VI]),
    ([VIII], [Differential Equations and Dynamics], [Parts IV, VI, VII (Fourier)]),
    ([IX], [Geometry and Lie Theory], [Parts IV, V, VI, VIII (ODE flows)]),
    ([X], [Number Theory and Arithmetic Geometry], [Parts II, IV, V (topology)]),
    ([XI], [Probability and Statistics], [Part VI (measure and integration)]),
    ([XII], [Discrete Mathematics], [Parts I, IV, XI (probabilistic methods)]),
    ([XIII], [Numerical Analysis and Scientific Computing], [Parts IV, VI, VIII]),
    ([XIV], [Optimization and Optimal Control], [Parts IV, VI, VIII; XI (stochastic sections), XII (network flows)]),
    ([XV], [Asymptotic Methods and Perturbation Theory], [Parts VI, VII, VIII]),
    ([XVI], [Theoretical Computer Science], [Parts I, III, IV, XI, XII, XIV]),
  ),
  columns: (0.45fr, 2.2fr, 1.85fr),
  header: ([Part], [Subject], [Primary Core Prerequisites]),
  breakable: true,
)