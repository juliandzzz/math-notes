#import "/notes/common/template.typ": part-opening
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide

#part-opening([Reading Map])

None of the Extended Notes is a prerequisite for the Core chapters. Where a note
synthesizes earlier chapters rather than following an external textbook, the middle
column cites those Core chapters.

#reading-guide((
  ([1. Higher homotopy, cohomology and further homology],
    [Hatcher #("\u{00A7}")3.1 Cohomology Groups; #("\u{00A7}")3.2 Cup Product; #("\u{00A7}")4.1 Homotopy Groups; #("\u{00A7}")4.2 Elementary Methods of Calculation],
    [@p5-note-higher-homotopy]),
  ([2. The hierarchy in Lean and mathlib],
    [No textbook section; the declarations are from the mathlib library, and the note names the modules],
    [@ext3F]),
  ([3. Derived functors, Ext, Tor and spectral sequences],
    [Stacks #("\u{00A7}")7 Additive functors; #("\u{00A7}")12 Cohomological delta-functors; #("\u{00A7}")18 Double complexes; #("\u{00A7}")20 Spectral sequences; #("\u{00A7}")24 Spectral sequences: filtered complexes],
    [@p5-note-derived]),
  ([4. Categorical interpretations],
    [No single source section; the note compares the constructions of Part IV's Core Chapters 1--5 and Part V's Chapters 1--2 with the language of Part II],
    [#note-ref(<p5-note-categorical>, [Part V's Extended Note on categorical interpretations])]),
  ([5. Condensed mathematics and functor-of-points unification],
    [Clausen--Scholze, *Lectures on Condensed Mathematics*, Lectures I--VI; synthesizes Part II (Yoneda, limits, adjunctions), Part V (homological algebra), Part VI (Banach spaces), Part VII (distributions), Part IX (manifolds), and Part X (schemes and $ZZ_p$)],
    [#note-ref(<p5-note-condensed>, [Part V's Extended Note on condensed mathematics])]),
  ([6. Topological K-Theory, Cobordism, and Differential Cohomology],
    [Atiyah; Freed--Hopkins; Cheeger--Simons; Bott periodicity, invertible phases, and differential characters],
    [@p5-note-k-cobordism-diff]),
))

For generalized cohomology and bordism, continue from the characteristic-class and
homological-algebra tools to @p5-note-k-cobordism-diff, which connects vector
bundles to stable cohomology theories and keeps differential refinements distinct
from their underlying topological classes. General operator theory, $L^p$ duality
and weak topologies, $C^*$-algebras and Fock-space operators, and separation and
metrization belong to Part VI and appear in its Extended reading route; Lie-group
representations belong to Part IX.
