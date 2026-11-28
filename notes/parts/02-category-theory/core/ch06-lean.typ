#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Category Theory in Lean <co2-unit-lean>

Chapters 1--5 developed categories, functors, natural transformations, Yoneda, limits, and adjunctions in mathematical prose, freely sliding between "a function $f$" and "a morphism in $op("Set")$", between "a limit exists" and "write $op("lim") D$," and between "this diagram commutes" and checking equations along paths. In a dependent type theory such as Lean 4, none of those transitions is automatic: a single mismatched universe parameter, an unwrapped function coercion, or asking for a type-class instance where a proposition is expected causes elaboration to reject a proof---while conversely, Lean happily certifies a theorem whose formal statement accidentally reverses an arrow.

How does mathlib design categorical interfaces in Lean 4 so that the constructions and proofs of Chapters 1--5 compile, compose cleanly, and stay faithful to the mathematics? This chapter examines the machine-checked implementation in `lean/Categories/CategoryTheoryInLean.lean`, where every displayed listing is verified directly by `lake build`.

#prerequisites[
  - *Formal Part II Core:* Categories and isomorphisms (@co2-def-category, @co2-def-iso); functors, natural transformations, and natural isomorphisms (@co2-def-functor, @co2-def-natural-transformation, @co2-def-natural-isomorphism, @co2-def-functor-category); the Yoneda lemma (@co2-thm-yoneda-lemma, @co2-cor-yoneda-contravariant); limits and pullbacks (@co2-def-limit, @co2-def-pullbacks); and adjunctions and the triangle identities (@co2-def-adjunction, @co2-def-unit-counit, @co2-def-triangle).
  - *Formal Part I & Part III Core:* Inductive types and bundled structures (#part-ref(<co5-sec-lean>, [Part I Chapter 5]), #part-ref(<co6>, [Part I Chapter 6])), and dependent type theory, universes (`Type u`, `Prop`), and statement fidelity in #part-ref(<ch09>, [Part III's Lean chapter]).
  - *Informal intuition (for motivation only):* Programming interfaces, wrapper types, and type-class resolution motivate mathlib's design choices.
]

#reading-guide((
  ([The category type class: data and axioms],
    [#("\u{00A7}")1.1], [@co2-sec-lean-category]),
  ([Concrete categories: `Type`, `GrpCat`, `MonCat`],
    [#("\u{00A7}")1.1], [@co2-sec-lean-concrete]),
  ([Functors as a structure with `map` and `map_comp`],
    [#("\u{00A7}")1.3], [@co2-sec-lean-functor]),
  ([Natural transformations and `~=` for natural isomorphisms],
    [#("\u{00A7}")1.4], [@co2-sec-lean-nat]),
  ([Limits via `IsLimit` and `HasLimit`],
    [#("\u{00A7}")3.1--3.2], [@co2-sec-lean-limits]),
  ([Adjunctions and the triangle identities],
    [#("\u{00A7}")4.1--4.2], [@co2-sec-lean-adjunction]),
  ([The Yoneda lemma as an equivalence in mathlib],
    [#("\u{00A7}")2.1--2.3], [@co2-sec-lean-yoneda]),
  ([What a checked declaration does and does not establish],
    [---], [@co2-sec-lean-limits-of-formalization]),
))

== The category interface <co2-sec-lean-category>

#recall("Categories, composition order, and universes")[
  By @co2-def-category, a category specifies objects, hom-collections, identities, and associative composition. In Part II's prose, $g compose f$ applies $f$ first; Lean reverses the order of writing to `f >> g`.
]

A category in Lean is a *type class*, split into two layers. The data layer is
`CategoryStruct`: a field `Hom : C -> C -> Type v` of morphisms, an identity
`id : Hom X X`, and a composition `comp : Hom X Y -> Hom Y Z -> Hom X Z`. The proof
layer is `Category`, which extends `CategoryStruct` with the three axioms.
Writing `[Category C]` in a declaration asks Lean's type-class synthesis to supply such a structure; the
notation `X --> Y` is the Hom type, `CategoryStruct.id X` the identity, and `f >> g` the composite.

#definition("The axioms as Lean states them")[
  For a category $C$ and morphisms of the indicated types, the fields of the class
  `Category` are the three statements

  + `Category.id_comp f : CategoryStruct.id X >> f = f`,
  + `Category.comp_id f : f >> CategoryStruct.id Y = f`,
  + `Category.assoc f g h : (f >> g) >> h = f >> (g >> h)`.

  They are *fields of the structure*, not extra hypotheses: an instance of `Category C`
  is precisely the data of `CategoryStruct C` together with these three proofs.
] <co2-def-lean-category-axioms>

Because the axioms are fields, the basic facts about composition are not reproved; they
are projected. The next snippet checks them in the category `Type u` of types and
functions, where they specialize to facts about functions.

#lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-category")
#lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-category")

In this version of mathlib the morphisms of `Type u` are *wrapped*: a morphism is a term
of a one-field structure `TypeCat.Hom`, whose field wraps an
ordinary function. Wrapping prevents the coercion from morphism to function from
colliding with other coercions during type-class search. Consequently, an anonymous function must be promoted to
a morphism via `\u{21BE}f` (or `TypeCat.ofHom f`) before appearing on either side of `>>`; the snippet above avoids
`\u{21BE}` because its statements quantify over abstract morphisms `f : X --> Y`, whereas concrete functions
appear as `\u{21BE}fun x => ...`.

Isomorphisms are not a new primitive either. `Iso X Y` is a structure with fields
`hom : X --> Y`, `inv : Y --> X`, `hom_inv_id : hom >> inv = CategoryStruct.id X` and
`inv_hom_id : inv >> hom = CategoryStruct.id Y`, and the notation `X ~= Y` abbreviates `Iso X Y`. The
last two lines of the snippet project exactly those two fields.

#example("Composition order and wrapping in Type u")[
  Take `X = Y = Z = Nat` in `Type 0`, with concrete functions $f(n) = n + 1$ and $g(n) = 2 n$. In prose, $(g compose f)(n) = g(f(n)) = 2(n + 1) = 2 n + 2$. In mathlib, these functions become morphisms `\u{21BE}(fun n : Nat => n + 1)` and `\u{21BE}(fun n : Nat => 2 * n)`, and their composite `(\u{21BE}f) >> (\u{21BE}g)` evaluates on `n` to `2 * (n + 1)`---matching `g o f`, *not* `f o g`. Meanwhile, `e.hom_inv_id` expresses `e.hom >> e.inv = 1 X`, matching $e^(-1) compose e = 1_X$ in @co2-def-iso.
] <co2-ex-lean-typecat>

== Concrete categories: `Type`, `GrpCat`, `MonCat` <co2-sec-lean-concrete>

The category `Type u` has types in universe `u` as objects and wrapped functions as morphisms,
with categorical equations reducing to function-composition identities. Every
construction below is tested in `Type u`, where those identities stay transparent while
still exercising the full mathlib interfaces.

Two more concrete categories recur in algebraic applications, and their Lean
names are easy to get wrong:

+ the category of groups is #strong[`GrpCat`], not `Grp`; its objects are bundled groups and
  its morphisms are group homomorphisms;
+ the category of monoids is #strong[`MonCat`], not `Mon`, with the same convention.

Both are *bundled* categories: an object carries its carrier set as a field inside a structure alongside the type-class instance, so the projection "the underlying type of $G$" is a definitional projection rather than a separate type-class search. Notice the contrast with Part I's algebraic definitions (`[Monoid M]`, `[Group G]` on a fixed type `M`), where the carrier type comes first as a parameter and the algebraic operations live in a type class.

#remark("Where the names live")[
  The declarations for groups are in `Mathlib.Algebra.Category.Grp.Basic` and those for
  monoids in `Mathlib.Algebra.Category.MonCat.Basic`. The older names `Grp` and `Mon`
  do not name these categories and fail to typecheck in categorical statements.
] <co2-rem-lean-grpcat>

== Functors <co2-sec-lean-functor>

#recall("Covariant functors")[
  By @co2-def-functor, a covariant functor $F : C -> D$ maps objects to objects and morphisms $A -> B$ to morphisms $F A -> F B$ while strictly preserving identities and composition.
]

In Lean, a functor is a structure `Functor C D` (also written `C => D`) with four fields: `obj : C -> D`,
`map : (X --> Y) -> (F.obj X --> F.obj Y)`, and the two laws
`map_id : F.map (CategoryStruct.id X) = CategoryStruct.id (F.obj X)` and
`map_comp : F.map (f >> g) = F.map f >> F.map g`. In mathlib both laws have *default values* proved by the
`cat_disch` tactic, so a functor can often be defined by giving only `obj` and `map` when the
laws follow from definitional equalities or simp lemmas; the fields are nevertheless always present,
and a proof about an arbitrary functor uses them directly.

#definition("Functor laws, in the form Lean packages them")[
  For $F : C harpoons.rtrb D$ the structure provides, for all objects and morphisms,

  + `F.map_id X : F.map (CategoryStruct.id X) = CategoryStruct.id (F.obj X)`,
  + `F.map_comp f g : F.map (f >> g) = F.map f >> F.map g`.

  Both are equalities of morphisms in $D$; there is no separate predicate of
  "functoriality" beyond these two fields.
] <co2-def-lean-functor-laws>

The example functor below is built from mathlib's `uliftFunctor`, the functor
`Functor (Type u) (Type u)` sending a type to a universe lift of it, composed with itself;
it demonstrates that the two functor laws are projected directly from the structure as
theorems about a named functor.

#lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-functor")
#lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-functor")

The first theorem is the object map, computed by `rfl`: the object map of a composite
functor is the composite of the object maps, definitionally. The other two are the
structure fields themselves, so their proofs are the one-line projections `liftTwice.map_id` and
`liftTwice.map_comp`---this is what "the laws are part of the structure" means
operationally.

#remark("What this example does and does not show")[
  `liftTwice` composes an existing mathlib functor with itself: it demonstrates naming a
  functor and projecting its laws as theorems, not a new mathematical construction.
] <co2-rem-lean-liftTwice>

#example("Projecting versus unfolding a functor law")[
  Because `liftTwice` has type `Functor (Type u) (Type u)`, both `liftTwice.map_comp f g` (dot-notation projection of the field) and `Functor.map_comp liftTwice f g` (lemma application) prove `liftTwice.map (f >> g) = liftTwice.map f >> liftTwice.map g` without unfolding `uliftFunctor`. Unfolding `liftTwice` would expose `uliftFunctor.comp uliftFunctor`, forcing a proof to reduce both `uliftFunctor` layers manually---helpful only when inspecting the concrete underlying function, and redundant when proving general statements.
] <co2-ex-lean-functor-projection>

== Natural transformations and natural isomorphisms <co2-sec-lean-nat>

#recall("Naturality and pointwise isomorphisms")[
  By @co2-def-natural-transformation and @co2-prop-natural-iso-components, a natural transformation $alpha : F => G$ has components $alpha_A : F A -> G A$ satisfying $G f compose alpha_A = alpha_B compose F f$, and $alpha$ is a natural isomorphism iff every component $alpha_A$ is invertible.
]

A natural transformation is again a structure, `NatTrans F G`, with a field
`app : (X : C) -> F.obj X --> G.obj X` and a field `naturality`. The naturality field is
the commuting square, *written as an equality of morphisms*:

#definition("The naturality field")[
  For $F, G : C harpoons.rtrb D$ and $alpha : F arrow.r.long G$, the field is

  `alpha.naturality f : F.map f >> alpha.app Y = alpha.app X >> G.map f`

  for every `f : X --> Y`. The notation `F --> G` here is the Hom type of the functor
  category, so a natural transformation is literally a morphism in `Functor C D`.
] <co2-def-lean-naturality>

In diagrammatic form, this equality is the commuting square:

#dgm-img("part2-core-unit06-lean-176")

Reading the square as "$alpha_Y compose F f = G f compose alpha_X$" gives exactly
`alpha.naturality f` above, with composition written in diagrammatic order.
Naturality states the equality directly. Mathlib can also package commutativity
as a proposition `CommSq`, whose field is the equality of the two composites.

A *natural isomorphism* is simply an isomorphism
in the functor category, so its type is `F ~= G` (`Iso F G`); there is *no type* `NatIso`.
`NatIso` is only a namespace: it collects constructors and lemmas, of which
`NatIso.ofComponents` builds a natural isomorphism from a family of componentwise isomorphisms
`(X : C) -> F.obj X ~= G.obj X` together with the naturality proof.

#lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-nat")
#lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-nat")

The first declaration reads a natural transformation off mathlib's natural isomorphism
`uliftFunctorTrivial : uliftFunctor ~= Functor.id (Type u)`: a natural isomorphism is an
isomorphism in the functor category, and an isomorphism has a `.hom` field, which *is* a natural transformation. So
`uliftFunctorTrivial.hom` has type `uliftFunctor --> Functor.id (Type u)` and the second
declaration is its naturality square. The third declaration states the isomorphism
itself, at type `F ~= G`.

#remark("Why the mistake is so common")[
  In older versions of the library there was a structure whose name made it look like a
  separate notion, and many informal descriptions of Lean still say "a `NatIso` is a
  natural isomorphism". In the current library the correct statement is: a natural
  isomorphism is an isomorphism in a functor category; `NatIso` is a namespace of
  constructors such as `NatIso.ofComponents`. A statement that mentions a type `NatIso`
  does not typecheck.
] <co2-rem-lean-no-natiso>

== Limits and universal properties <co2-sec-lean-limits>

#recall("Limits and pullbacks")[
  By @co2-def-limit and @co2-def-pullbacks, a limit of $D : J -> C$ is a terminal cone $(L, pi)$ over $D$, and a pullback of $f : A -> C$ and $g : B -> C$ is a limit of the cospan $A -> C <- B$.
]

A cone over a functor and its universal property are separated into cone data, universal-property data, and mere existence. A limit is not
an object with a property but a *cone* equipped with a universal property: `Limits.Cone F` packages the
vertex and the projections, `Limits.IsLimit c` equips the cone `c` with its mediating lifts and uniqueness proofs, and `Limits.LimitCone F` bundles a cone `c` together with a term of `Limits.IsLimit c`.

The distinction between "there exists a limit" and "this cone is a limit"---and what data each gives you when writing a morphism---is carried by two
kinds of declaration:

+ `Limits.HasLimit F` is a *`Prop`-valued class* (`Nonempty (LimitCone F)`): it asserts only that *some* limit cone for `F` exists. By itself a proposition yields no concrete cone or morphism without classical choice, which is why mathlib uses choice noncomputably to provide `Limits.limit F`, `Limits.limit.cone F`, `Limits.limit.lift`, and `Limits.limit.isLimit F`;
+ `Limits.IsLimit c` is a *`Type`-valued structure*: given `h : Limits.IsLimit c` and any competing cone `s : Limits.Cone F`, the field `h.lift s : s.pt --> c.pt` directly extracts the mediating morphism together with its commutativity (`h.fac`) and uniqueness (`h.uniq`) fields. Even though `h.lift` is extractable data, uniqueness forces `Limits.IsLimit c` to be a subsingleton---any two witnesses `h_1, h_2 : Limits.IsLimit c` are equal---so no ambiguity is introduced.

`Limits.HasLimits C` is the class saying that every functor into `C` from a small
category has a limit; `Type u` satisfies `HasLimits` (matching @co2-cor-set-limits). Special shapes have their own names:
`Limits.HasPullback f g` for the pullback of a cospan, with the projections
`Limits.pullback.fst f g`, `Limits.pullback.snd f g` and the commutativity
`Limits.pullback.condition`, and `Limits.pullbackIsPullback` the proof that the
canonical cone is a limit cone. Terminal and initial objects are the shape-level cases:
`Limits.IsTerminal X` and `Limits.IsInitial X`.

The next snippet states the universal property of the pullback for a concrete pair of
morphisms in `Type u`.

#lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-limit")
#lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-limit")

The first declaration is `Limits.pullbackIsPullback`: the cone built from the
two projections out of the chosen pullback is a limit cone, i.e., the square

#dgm-img("part2-core-unit06-lean-250")

is a pullback square. The second declaration proves commutativity of that square
by `Limits.pullback.condition`. The first uses this same equation to build the
cone with `PullbackCone.mk`, then certifies that it has the universal property.

In `Mathlib.CategoryTheory.Limits.Types.Limits`, `Limits.Types.isLimitEquivSections`
gives an equivalence between the apex of a limiting cone over a functor into
`Type u` and the type of compatible sections of the diagram, matching the
concrete limit construction in @co2-cor-set-limits.

#remark("Cones, IsLimit data, and HasLimit existence")[
  The pattern is uniform: `Cone` stores the vertex and projections, `IsLimit` is a `Type`-valued subsingleton structure supplying `h.lift s` together with factorization and uniqueness for that cone, and `HasLimit` is a `Prop`-valued class asserting that a limit cone exists. This is why having `h : IsLimit c` lets you write down a mediating morphism `h.lift s` directly, whereas `Limits.HasPullback` only states existence and `Limits.pullbackIsPullback` certifies the canonically chosen pullback cone.
] <co2-rem-lean-limit-data>

#example("Choosing Limits.pullback versus certifying a fiber product")[
  In practice, when working in an abstract `[Category C]` with `[Limits.HasPullback f g]`, one uses `Limits.pullback f g` and `Limits.pullbackIsPullback f g` without caring how the pullback is built. When working concretely in `Type u` with the explicit fiber product $P = {(a, b) : f(a) = g(b)}$ of @co2-ex-set-pullback, one instead builds `c := Limits.PullbackCone.mk pi_1 pi_2 hcomm` and proves `Limits.IsLimit c`---and by uniqueness of limits (@co2-thm-uniqueness), `Limits.IsLimit.conePointUniqueUpToIso` then identifies $P$ canonically with `Limits.pullback f g`.
] <co2-ex-lean-pullback-choice>

== Adjunctions <co2-sec-lean-adjunction>

#recall("Adjunctions and triangle identities")[
  By @co2-thm-hom-to-unitcounit and @co2-thm-unitcounit-to-hom, an adjunction $F tack.l G$ is equivalently a natural bijection $D(F A, B) tilde.eq C(A, G B)$ or a unit--counit pair $(eta, epsilon)$ satisfying both triangle identities (@co2-def-triangle).
]

An adjunction in Lean is a structure `Adjunction F G` (also written `F \u{22A3} G`) whose primary fields match the unit--counit presentation: a natural transformation `unit : \u{1D7ED} C --> F \u{22D9} G`, a natural
transformation `counit : G \u{22D9} F --> \u{1D7ED} D`, and the two triangle identities, as fields
`left_triangle_components` and `right_triangle_components`. The hom-set bijection
is derived, not stored: `adj.homEquiv X Y` has type
`Equiv (F.obj X --> Y) (X --> G.obj Y)`.

Two constructors build an `Adjunction F G` from the two standard presentations:

+ `Adjunction.mkOfHomEquiv` builds an adjunction from a family of equivalences of Hom
  sets together with naturality;
+ `Adjunction.mkOfUnitCounit` builds it from a unit, a counit, and the triangle
  identities.

The identity adjunction `Adjunction.id : Functor.id C \u{22A3} Functor.id C` is the smallest instance of this interface, and the next snippet inspects it.

#lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-adjunction")
#lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-adjunction")

The two declarations assert that `Functor.id (Type u)` is left adjoint to itself and display its left triangle
identity. Note the shape of the second statement: the triangle is an *equality of
morphisms*, `F.map (unit.app X) >> counit.app (F.obj X) = CategoryStruct.id (F.obj X)`, matching $epsilon_(F X) compose F eta_X = 1_(F X)$ in diagrammatic order.
In these examples each commuting square or triangle states one equality of
paths; larger diagrams can impose several such equalities.

#remark("What the identity adjunction does not show")[
  Both declarations apply only to the identity adjunction on `Type u`: they verify that
  the adjunction structure is inhabited and that `left_triangle_components` has the
  stated shape, without constructing a nontrivial adjunction.
] <co2-rem-lean-id-adjunction>

#example("Currying adjunction via homEquiv")[
  The currying adjunction from @co2-ex-adjoint-examples and @co2-ex-currying-worked is assembled in Lean
  with `Adjunction.mkOfHomEquiv`. The component `homEquiv X Y` has this type:

  $ (X times A -> Y) tilde.eq (X -> (A -> Y)). $

  On an input `f`, the component `homEquiv X Y` acts by

  $ f mapsto (x |-> (a |-> f(x, a))). $

  The constructor supplies the unit, counit, and triangle proofs automatically from this equivalence and its
  naturality laws; the resulting `adj.homEquiv X Y` has the same action.
] <co2-ex-lean-currying-adjunction>

== Yoneda <co2-sec-lean-yoneda>

#recall("The contravariant Yoneda lemma")[
  By @co2-cor-yoneda-contravariant, for a presheaf $F : C^op -> op("Set")$, natural transformations $"Hom"(-, X) => F$ correspond bijectively to elements $x in F(X)$ via $alpha |-> alpha_X (1_X)$, with inverse $x |-> (f |-> F(f)(x))$.
]

The Yoneda lemma in Lean is an equivalence, `yonedaEquiv`. For a category `C`, the
functor `yoneda : C => (Cop => Type v)` sends an object `X` to the representable presheaf
`C(-, X)`, and for `F : Cop => Type v` the declaration

`yonedaEquiv : Equiv (yoneda.obj X --> F) (F.obj (op X))`

is the bijection of @co2-cor-yoneda-contravariant. The two computation rules are also named, which is what
makes the equivalence usable in calculations:

+ `yonedaEquiv_apply f : yonedaEquiv f = f.app (op X) (CategoryStruct.id X)`;
+ `yonedaEquiv_symm_app_apply x Y f : (yonedaEquiv.symm x).app Y f = F.map f.op x`.

#lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-yoneda")
#lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-yoneda")

The first declaration computes the forward direction of the equivalence in `Type u`,
which is `yonedaEquiv_apply`; the second uses the two directions as
mutual inverses (`Equiv.apply_symm_apply`). Both are stated for `F = yoneda.obj X` itself, which keeps the
example compact: the general statement applies to an arbitrary `F : Cop => Type v`, and these declarations
specialize to the case in which `F` is representable.

#example("Tracing yonedaEquiv on a presheaf element")[
  Given an element `x : F.obj (op X)` and a morphism `f : Y --> X` in `C`, the inverse equivalence `yonedaEquiv.symm x` is a natural transformation `yoneda.obj X --> F` whose component at `op Y` sends `f` to `F.map f.op x`---literally the formula $alpha^x_Y (f) = F(f)(x)$ of @co2-lem-yoneda-naturality (written in `Cop`, so `f.op : op X --> op Y`). Checking `yonedaEquiv (yonedaEquiv.symm x) = x` then evaluates `F.map (1 X).op x = F.map (1 (op X)) x = x`, matching the proof of @co2-thm-yoneda-lemma step for step.
] <co2-ex-lean-yoneda-trace>

== What the snippets establish, and what they do not <co2-sec-lean-limits-of-formalization>

+ Each declaration above is a theorem about the objects named in its statement: the
  category `Type u`, mathlib's `uliftFunctor`, the identity adjunction, the canonical
  pullback cone, and `yoneda.obj X`. None of them is a theorem about "all
  categories" unless its statement quantifies over `[Category C]`.
+ The proofs are complete in the sense that they are terms Lean accepts with no
  unfinished steps; several are one-line projections because the general theory was proved once in
  mathlib. That is not a gap: it is the same discipline as citing a proved lemma.
+ What is certified is the *statement as written*. The naturality square is checked as
  the equality `F.map f >> alpha.app Y = alpha.app X >> G.map f`, and a mistake in
  transcribing the informal square into that equality would produce a true theorem
  about the wrong square---the same lesson on statement fidelity developed in
  #part-ref(<ch09>, [Part III's Lean chapter]).
+ `Nonempty (IsLimit c)` is equivalent to the explicit universal property
  quantified over competing cones for this particular cone `c`. In contrast,
  `HasLimit F` asserts that some cone over `F` is limiting. It does not certify
  a particular `c`.

Returning to the opening question, mathlib bridges the gap between mathematical prose and dependent type theory by turning categorical laws into structure fields (`Category`, `Functor`, `NatTrans`), wrapping `Type u` functions cleanly, separating cone/isomorphism data (`Cone`, `Iso`) from `Type`-valued universal-property structures (`IsLimit`, carrying extractable `h.lift s` and uniqueness as a subsingleton) and `Prop`-valued type-class existence (`HasLimit`), and equipping equivalences such as `yonedaEquiv` and `Adjunction` with explicit computation rules (`yonedaEquiv_apply`, `homEquiv`). With Part II's Core categorical toolkit and its Lean counterpart complete, later Parts build freely on categories, universal properties, limits, directed colimits, and adjunctions across logic, algebra, topology, and geometry.

#key-idea[
  In Lean 4 and mathlib, categorical definitions are packaged as type classes and structures whose axioms are fields (`Category.assoc`, `Functor.map_comp`, `NatTrans.naturality`), diagram commutativity becomes morphism equality in diagrammatic order (`f >> g`), and universal constructions cleanly separate base *data* (`Cone`, `Iso`), *universal-property structures* (`IsLimit`, a subsingleton `Type` providing `h.lift s` and uniqueness), and *`Prop`-valued existence* (`HasLimit`).
]

== Exercises

#exercise("Closing a goal with the axioms (foundational)")[
  Let `C` be a category and `f : X --> Y` a morphism. Prove `f >> CategoryStruct.id Y = f` in one line,
  naming the field of the structure you use. Then prove `CategoryStruct.id X >> f >> CategoryStruct.id Y = f`, and say
  which two fields are needed.
] <co2-exer-lean-axioms>

#exercise("A functor law from the structure")[
  For `liftTwice` of the text, state and prove
  `liftTwice.map (f >> g) = liftTwice.map f >> liftTwice.map g`. Your proof should be a
  projection from the functor structure, not an unfolding of the definition of
  `liftTwice`. Explain in one sentence why the proof can be that short.
] <co2-exer-lean-functor-law>

#exercise("Reading a statement off Lean")[
  Using only the names in this chapter, write down the type of
  `Adjunction.left_triangle_components` and of `Adjunction.homEquiv`. For each, say
  whether it is a field of a structure or a derived definition, and what its arguments
  are.
] <co2-exer-lean-check>

#exercise("A commuting square as an equality")[
  Let `alpha : F --> G` be a natural transformation of functors `Functor C D` and let
  `f : X --> Y`. Write the naturality square of `alpha` at `f` as a single equality of
  morphisms, and explain which composite is on each side. Then do the same for the
  pullback square of the text.
] <co2-exer-lean-square>

#exercise("Why `NatIso` is not a type")[
  A classmate writes: "let `eta : NatIso F G` be a natural isomorphism". Explain why
  this does not typecheck in current mathlib, write the correct type ascription, and
  name the namespace constructor that builds such a term from a family of component
  isomorphisms.
] <co2-exer-lean-natiso>
