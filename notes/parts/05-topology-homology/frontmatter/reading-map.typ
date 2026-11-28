#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": part-opening
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/template.typ": remark

#part-opening([Reading Map]) <p5-sec-reading-map>

Each Core chapter follows one primary source, with a topic-by-topic breakdown in its
opening reading guide. Section numbers and titles match the PDFs listed in
#box[`textbook/part05/SOURCES.md`].

Because Part V spans metric topology, algebraic topology and homological algebra,
the middle column names the source together with its sections rather than fixing
one book per column. "Hatcher #("\u{00A7}")1.2" means Allen Hatcher, #emph[Algebraic
Topology]; "Stacks #("\u{00A7}")13" means the Stacks Project chapter #emph[Homological
Algebra]; "18.102 #("\u{00A7}")1.4" means Kehle's MIT lecture notes.

#reading-guide((
  ([Metric and topological spaces],
    [18.102 #("\u{00A7}")1.4 Metric spaces; #("\u{00A7}")1.5 Baire category theorem],
    [@co3-unit-topology]),
  ([Structural synthesis],
    [Part II, Chapters 1--4; the constructions compared here are developed in Part IV Chapters 1--5 and Part V Chapter 1],
    [#part-ref(<co3-unit-synthesis>, [Part V's Structural Synthesis])]),
  ([Topological invariants and the fundamental group],
    [Hatcher #("\u{00A7}")0 Some Underlying Geometric Notions; #("\u{00A7}")1.1 Basic Constructions; #("\u{00A7}")1.2 Van Kampen's Theorem; #("\u{00A7}")1.3 Covering Spaces],
    [@co4-unit-topology]),
  ([Homology and cohomology],
    [Hatcher #("\u{00A7}")2.1 Simplicial and Singular Homology; #("\u{00A7}")2.2 Computations and Applications; #("\u{00A7}")2.3 The Formal Viewpoint; #("\u{00A7}")3.1 Cohomology Groups],
    [@co4-unit-homology]),
  ([Homological algebra and exactness],
    [Stacks #("\u{00A7}")2 Basic notions; #("\u{00A7}")3 Preadditive and additive categories; #("\u{00A7}")5 Abelian categories; #("\u{00A7}")13 Complexes; #("\u{00A7}")14 Homotopy and the shift functor; #("\u{00A7}")27 Injectives; #("\u{00A7}")28 Projectives],
    [#part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter])]),
))

The five chapters depend sequentially on one another. Chapter 2 compares the metric
and topological constructions of Chapter 1 against the algebraic categories of Part IV,
while Chapter 3 uses Chapter 1's quotient, connectedness, and separation properties to
construct the fundamental group and covering spaces. Chapter 4 then passes from loops
to chain complexes to eliminate basepoint dependence and separate higher spheres where
the fundamental group vanishes. Finally, Chapter 5 isolates the abelian-category
hypotheses behind the exact sequences and chain homotopies of Chapter 4. Functional analysis,
representation theory, and Lie theory reside in Parts VI, IV, and IX respectively and
are cross-referenced rather than repeated here.

#remark("What is deliberately out of scope")[
  Hatcher's Chapters 3--4 and additional topics are only sampled, the Stacks Project's
  derived-category theory is summarized rather than developed in full, and higher
  homotopy groups, fibrations, universal coefficients, and Poincar#("\u{00E9}") duality are
  deferred to the Extended Notes.
]