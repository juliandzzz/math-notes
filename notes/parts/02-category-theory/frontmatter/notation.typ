#import "/notes/common/template.typ": part-opening
#part-opening([Notation]) <p2-sec-notation>

The table collects the symbols used throughout the Core chapters of Part II. The conventions are all
restated here in one place, because most errors in this subject come from a
variance or a direction rather than from a difficult idea.

*Notation in Chapter 1.* The category chapter uses the same ordinary mathematical
notation as Part I: quantifiers are written $forall$, $exists$ and $exists!$, and a
type annotation such as $A:"Type"$, $a:A$ or $f:A->B$ records what an object is and
where a map starts and ends. It writes $"Hom"(A,B)$ for the collection of morphisms
from $A$ to $B$; later chapters also write $C(A,B)$ for the same collection. The
dependent product $product_(x : A) B(x)$ and sum $sum_(x : A) B(x)$ are introduced
only where the text discusses dependent type theory itself, not as the ambient
language of the chapter.

#let ntable(rows) = block(width: 100%, above: 0.8em, below: 1.1em)[
  #set text(size: 9.5pt)
  #table(
    columns: (1fr, 2.6fr),
    inset: 5pt,
    align: (left, left),
    table.header([*Symbol*], [*Meaning*]),
    ..rows.flatten(),
  )
]

#ntable((
  ([$C, D, E$], [categories]),
  ([$C^op$], [the opposite category: same objects, morphisms reversed]),
  ([$op("ob") C$], [the class of objects of $C$]),
  ([$C(A, B)$, $"Hom"_C (A, B)$], [the collection of morphisms $A -> B$; a hom-set when $C$ is locally small]),
  ([$f : A -> B$], [a morphism with domain $A$ and codomain $B$]),
  ([$1_A$, $"id"_A$], [the identity morphism on $A$]),
  ([$g compose f$], [the composite, read "first $f$, then $g$"; $g compose f : A -> C$ for $f : A -> B$, $g : B -> C$]),
  ([$F : C -> D$], [a covariant functor]),
  ([$F : C^op -> D$], [a contravariant functor on $C$]),
  ([$F f$], [the action of $F$ on the morphism $f$]),
  ([$alpha : F => G$], [a natural transformation from $F$ to $G$]),
  ([$alpha_A$], [the component of $alpha$ at the object $A$]),
  ([$A tilde.eq B$], [an isomorphism (of objects, functors, or categories)]),
  ([$C tilde.equiv D$], [an equivalence of categories]),
  ([$A times B$], [a product, defined by its universal property]),
  ([$A + B$], [a coproduct]),
  ([$1$], [a terminal object; also the unit of a monoidal structure]),
  ([$0$], [an initial object]),
  ([$"Hom"(A, -)$], [the covariant represented functor $C -> op("Set")$ for locally small $C$]),
  ([$"Hom"(-, B)$], [the contravariant represented functor $C^op -> op("Set")$ for locally small $C$]),
  ([$y$], [a generic object or morphism; the Yoneda embedding is written $y$ in Chapter 3 after it is introduced]),
  ([$F tack.l G$], [$F$ is left adjoint to $G$]),
  ([$eta, epsilon$], [the unit and counit of an adjunction]),
  ([$"Nat"(F, G)$], [the collection of natural transformations $F => G$; a set if the source is small and the target is locally small]),
  ([$[C, D]$], [the functor category, also written $D^C$]),
  ([$Delta$], [the diagonal functor $C -> [J, C]$]),
  ([$"lim", "colim"$], [limit and colimit of a diagram]),
  ([$x <= y$, $x < y$], [non-strict and strict order comparisons]),
))

*Isomorphisms and equivalences.* Throughout Part II, $A tilde.eq B$ means an
isomorphism (of objects, functors, or categories), and $C tilde.equiv D$ means an
equivalence of categories. Homotopy equivalence also uses $tilde.equiv$, distinguished
by the objects involved.

*Size.* A category is *locally small* when every hom-collection is a set, and
*small* when its objects also form a set. The prose says explicitly whenever a
statement needs one of these hypotheses; they are not assumed silently.

*Universe conventions in Lean.* `Type u` is a universe of types, and
`TypeCat` is the corresponding category. A category is a `Type u` carrying a
`Category` instance rather than a structure bundled with its object type, so
"smallness" appears in Lean as a universe parameter rather than as a
set-theoretic condition.
