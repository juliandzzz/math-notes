#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/common/lean.typ": lean-snippet

= The Hierarchy in Lean and Mathlib <ext3F>

Mathlib implements the forgetful functors of Part IV and Part V Chapter 2 through *type classes*
and *instance inference* rather than explicit conversion maps: each algebraic or topological
structure is a type class, and each passage from a stronger structure to a weaker one is an
inferred instance. Consequently, a theorem quantified over `[Monoid M]` applies directly to a
group `G`, an `Ideal R` elaborates as a `Submodule R R` by definitional abbreviation, and
"every vector space has a basis" appears as a choice-dependent instance of `Module.Free K V`
over a division ring rather than an axiom on a separate `VectorSpace` class.

Every snippet below is extracted from the compiled module `lean/TopologyAndHomology/StructuralSynthesis.lean`;
each section separates the exact type-level statement Lean checks from stronger mathematical
claims --- canonical bases, left adjoints, or categorical equivalences --- that the instance chain
does not establish.

== Structures as type classes <ext3F-sec-classes>

In Part I, a structure was a type of records: a term of the structure carries
its fields, and a theorem about the structure takes such a term as an argument.
Mathlib uses the same idea with one addition: the class is registered for
*instance inference*, so that a declaration can ask for a structure by writing a
square-bracket argument, `[Group G]`, instead of passing it explicitly. Lean then
searches the instances declared for the type `G` and inserts the one it finds.

Bundling data and axioms into inferred classes has two immediate consequences for objects and morphisms:

+ The data and axioms live in the *same* object. An instance of `Group G` carries
   the operations (including multiplication, identity and inverse) and the proofs
   of their laws. The group axioms refer to those operations, not to the bare
   type `G`.
+ A structure-preserving map is a structure in the same sense: `G ->* H` is a
  type of homomorphisms, carrying a function together with the proofs that it
  preserves the operations. It is not a function with a property attached, and
  that is why a homomorphism can be an object of a category in the formalization
  as well as in the prose.

#remark("Inferred and explicit hypotheses")[
  A class is a structure registered for instance inference; its type may carry data, as with `Group G`,
  or be a proposition, as with `Module.Free K V` or `N.Normal`. `Continuous f` is an example of a
  proposition not registered as a class. Thus a theorem typically takes continuity as an explicit
  hypothesis `(hf : Continuous f)` and a group structure as an instance `[Group G]`.
] <ext3F-rem-classes>

== The group ladder <ext3F-sec-groups>

The ladder magma--semigroup--monoid--group of Part IV Chapter 1 appears in the library as a
chain of class extensions. `Group` extends `DivInvMonoid`, which extends
`Monoid`; `Monoid` extends `Semigroup`; and `CommGroup` extends `Group`. Each
extension adds fields, and each forgetful step is an instance that forgets them.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-chain")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-chain")

The proofs in this snippet are all `inferInstance`, which is the formal content
of the claim that a group *is* a monoid: the instance is found by search, and no
conversion of data is performed. In categorical language, the forgetful functor
$op("Grp") -> op("Mon")$ is implemented by the instance chain, and the
functor is invisible in a statement --- a theorem stated for `[Monoid M]` applies
to a group `G` because the instance search supplies `Monoid G` from `Group G`.

This does not establish that the forgetful functor has a left adjoint: the
left adjoint to $op("Grp") -> op("Mon")$ is the universal group of a monoid.
The free group on a set instead gives the left adjoint to $op("Grp") -> op("Set")$.
Adjunctions are not inferred; they are proved.

== Kernels and subobjects <ext3F-sec-kernels>

In Part IV, the kernel of a group homomorphism is a normal subgroup while the kernel of a unital
ring homomorphism is a two-sided ideal. The return types are `Subgroup G` and `Ideal R`; for
a noncommutative ring, the latter means a left ideal (`Submodule R R`). A separate property
records closure under right multiplication.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-maps")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-maps")

The snippet separates two kinds of identification in mathlib:

+ `Subgroup.toSubmonoid` is a forgetful projection on bundled subobjects, not an inferred class instance.
   The same pattern gives `Submonoid.toSubsemigroup`; neither projection requires a proof from the caller.
+ The coercion `(I : Ideal R) : Submodule R R` elaborates because `Ideal R` is an
  `abbrev` for `Submodule R R` in which the scalar action is left multiplication.
  The module quotient, span, and lattice operations on ideals are inherited directly from
  submodules of the ring over itself. Quotient multiplication is additional structure on that
  quotient type: for a noncommutative ring, its construction requires `[I.IsTwoSided]`.

#remark("What definitional equality buys")[
  Because `Ideal R` is an abbreviation, a lemma about `Submodule R R` applies to
  an ideal without restating it, and no transport along an isomorphism is needed.
  This is stronger than an equivalence of categories: it is the same type.
  Definitional equality, instance synthesis, and proved equivalence behave
  differently under rewriting --- abbreviations apply without transport, instances
  invoke type-class search, and proved equivalences require explicit rewriting.
] <ext3F-rem-defeq>

== Quotients and the isomorphism theorems <ext3F-sec-quotients>

A quotient needs a normal subgroup, and in the library normality is a class
argument on the subgroup, `[N.Normal]`, not a property of a homomorphism. This
matches the mathematics: normality is a condition on the subgroup, and the first
isomorphism theorem is a statement about the quotient by a kernel, which is
automatically normal.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-quotient")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-quotient")

The first declaration is Noether's first isomorphism theorem. Its type is
`G \u{29F8} phi.ker ~=* phi.range`: an isomorphism of *groups*, not a bijection of underlying
types. Writing `~=*` rather than bare type equivalence `~=` enforces preservation of
multiplication; a statement with `~=` would assert only equal cardinality of the underlying sets.

The second declaration supplies the induced group structure on the quotient:
given a normal subgroup, the quotient type carries a `Group` instance.
Without `[N.Normal]`, the coset type still exists, but multiplication
induced by that of `G` need not be well defined and this instance is unavailable.

== Modules, and what happened to vector spaces <ext3F-sec-modules>

Part IV Chapter 3 insists that a vector space *is* a module over a field, not a separate
notion. The library agrees to the point of not having a `VectorSpace` class at
all: the same `Module` class is used for both, and the field hypothesis appears
as `[Field K]` rather than as a different structure.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-modules")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-modules")

`Module.Free K V` asserts that $V$ has a basis; over a division ring it is
registered as an *instance*, providing a basis for every vector space without an
extra hypothesis. Two limitations govern this instance: it relies on the axiom of
choice and yields no canonical basis, and freeness is not automatic over a general ring: over $ZZ$, the module
$ZZ slash 2 ZZ$ is not free because $2 dot 1 = 0$ with $1 != 0$.

The third and fourth declarations record that a field is a commutative ring and
that its units form a group. These are hierarchy facts, not theorems of field
theory: they say where the structure sits, and they are what makes a statement
about commutative rings usable at a field.

== Spaces and forgetful instances <ext3F-sec-spaces>

The topological hierarchy is a chain of instances in the same style: a metric
space is a uniform space, and a uniform space is a topological space. Neither
implication is an extra hypothesis; both are instances derived from the metric.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-spaces")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-spaces")

#recall("Metric, uniform, and topological distinctions (Chapter 1)")[
  By @co3-ex-same-topology-different-uniform and @co3-prop-met-not-top, the forgetful functor $op("Met")_"cont" -> op("Top")$ is not an equivalence, and a topology determines neither its metric nor even its uniformity (two metrics can induce the same topology while having different Cauchy sequences).
]

This instance chain is the formal counterpart of Chapter 1's separation between metric, uniform, and topological structure. In the bundled categories of Chapter 1, the forgetful functor $op("Met")_"cont" -> op("Top")$ sends $(X, d)$ to $(X, tau_d)$ and is the identity only on the *underlying carrier set* and *underlying functions*, not on structured objects: two distinct metric spaces on the same carrier, such as $(X, d)$ and $(X, 2 d)$ (or $(RR, d)$ and $(RR, d')$ in @co3-ex-same-topology-different-uniform), carry different metric data while inducing the same topological space $(X, tau_d)$. In Mathlib, by contrast, structures are unbundled type classes indexed by a carrier type `X`: given one metric instance `[MetricSpace X]`, type-class search extracts the induced `UniformSpace X` and `TopologicalSpace X` instances on that same carrier `X` (while a second metric $2 d$ on `X` corresponds to a different `MetricSpace X` term producing the same open sets). Thus the chain `MetricSpace` through `UniformSpace` to `TopologicalSpace` records precisely the one-way dependency: a metric canonically induces a uniformity and hence a topology, whereas neither can be recovered by type-class search from `[TopologicalSpace X]` alone.

The last declaration, that continuity is preserved by composition, is stated for
topological spaces only, without a `MetricSpace` argument, reflecting that
continuity depends only on open sets.

== What a checked hierarchy establishes <ext3F-sec-limits>

Four scope boundaries separate what the type-checked hierarchy certifies from broader mathematical claims:

+ Each declaration is a theorem about the types named in its statement. It
  certifies that the instance exists and that the stated identification
  elaborates; it does not certify any mathematical claim that was not written
  down. The first isomorphism theorem is checked as an isomorphism of the
  quotient group with the range, and a mis-transcription of the range would
  produce a true theorem about the wrong object.
+ Definitional identifications (`Ideal R` with `Submodule R R`) are stronger than
  proved ones and are invisible in theorem statements. They are a design choice
  of the library, not a mathematical theorem, and a different library could
  express the same mathematics with a proved equivalence instead.
+ Instances are not canonical in general. `Module.Free K V` yields *a* basis,
  and a metric space provides *a* metric for its topology; the mathematics is
  invariant under the choice, but the formal development is not.
+ Nothing in these notes establishes a categorical equivalence between the
  categories of the prose. The instances implement forgetful functors; the
  existence of a left adjoint (free group, free module, free ring) is a separate
  theorem in each case, and Part V Chapter 2 is careful to say which free constructions
  exist.

#remark("Why the formal hierarchy is worth reading")[
  The type-class graph encodes the forgetful dependencies of Part V Chapter 2 in
  machine-checked form: `Ideal R` sits inside `Module` via `Submodule R R`,
  `MetricSpace` factors through `UniformSpace` into `TopologicalSpace`, and
  `Group` sits atop the `Semigroup`--`Monoid`--`DivInvMonoid` chain.
] <ext3F-rem-hierarchy>

== Exercises

#exercise("Forgetting is inference")[
  Explain why a theorem stated for `[Monoid M]` applies to a group `G` with no
  conversion, in terms of instance search. Contrast this with constructing a left
  adjoint to the forgetful functor $op("Grp") -> op("Mon")$: what universal
  property would such an adjoint have to satisfy?
] <ext3F-exer-forget>

#exercise("Kernels and their types")[
  Write down the type of the kernel of a group homomorphism and of a ring
  homomorphism in Lean, using the names of the snippet. Explain in one sentence
  why the second is an ideal rather than a subgroup, and what the abbreviation
  `Ideal R := Submodule R R` has to do with the answer.
] <ext3F-exer-kernels>

#exercise("What `Module.Free` does not say (foundational)")[
  `Module.Free K V` is an instance for a field `K`. State precisely what the
  proposition asserts, why it is not a statement about a canonical basis, and why
  the $ZZ$-module $ZZ slash 2 ZZ$ is not free (in contrast to the submodule
  $2 ZZ subset.eq ZZ$, which is free of rank one over $ZZ$ though not a direct
  summand).
] <ext3F-exer-free>

#exercise("The instance chain for spaces")[
  A metric space is a uniform space and a uniform space is a topological space.
  Explain what this says about the forgetful functor $op("Met")_"cont" -> op("Top")$
  (distinguishing the underlying carrier and functions from the structured pairs
  $(X, d)$ and $(X, tau_d)$), and use the examples of Part V Chapter 1 to identify
  two metric or uniform properties that cannot be recovered from the forgotten
  topology $(X, tau_d)$ alone.
] <ext3F-exer-spaces>
