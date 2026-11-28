#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, recall, key-idea, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Advanced Limits and Colimits <extB-limits>

@co2-unit-limits defined limits of fixed diagrams and the preservation property
used in @co2-unit-adjunctions. Developing limits functorially requires promoting
$op("lim")$ to a functor $[J, C] -> C$, separating preservation from reflection
and creation, characterizing $C(X, op("lim") D)$ as cones with apex $X$,
reducing completeness to small products and equalizers, and identifying which
limits commute with colimits.

#reading-guide((
  ([The limit as a functor], [#("\u{00A7}")3.3], [#("\u{00A7}")1]),
  ([Preservation, reflection, creation], [#("\u{00A7}")3.4], [#("\u{00A7}")2]),
  ([Limits as representable functors], [#("\u{00A7}")3.5], [#("\u{00A7}")3]),
  ([Complete categories from products and equalizers], [#("\u{00A7}")3.6], [#("\u{00A7}")4]),
  ([Size, and what completeness quantifies over], [#("\u{00A7}")3.7], [#("\u{00A7}")5]),
  ([Interactions between limits and colimits], [#("\u{00A7}")3.8], [#("\u{00A7}")6]),
  ([The Lean formulation], [#("\u{00A7}")3.4], [#("\u{00A7}")7]),
))

== Functoriality of Limits <extB-sec-functoriality>

Let $J$ be small and let $C$ have limits of shape $J$. Composing a natural
transformation $alpha : D => D'$ with the limiting cone of $D$ produces a cone
over $D'$, inducing a unique mediating map:

$
  op("lim") alpha : op("lim") D -> op("lim") D'
$

#theorem("The limit is a functor")[
  Let $alpha : D => D'$ between $D, D' : J -> C$, with projections

  $
    pi_j : op("lim") D -> D j, quad pi'_j : op("lim") D' -> D' j
  $

  There is a unique map

  $
    op("lim") alpha : op("lim") D -> op("lim") D'
  $

  with

  $
    pi'_j compose op("lim") alpha = alpha_j compose pi_j
  $

  for every $j$. These maps on morphisms make the limit construction a functor.
] <extB-thm-lim-functor>

#proof[
  The family $alpha_j compose pi_j$ is a cone over $D'$: for $f : j -> k$,
  $
    D' f compose (alpha_j compose pi_j) \
    &= (D' f compose alpha_j) compose pi_j \
    &= (alpha_k compose D f) compose pi_j \
    &= alpha_k compose pi_k,
  $
  by naturality of $alpha$ and the cone condition for the $pi_j$. As the $pi'_j$
  form a limit cone, this cone factors uniquely through it, and that factorization
  is $op("lim") alpha$. Functoriality is the same uniqueness again:
  $op("lim")("id"_D)$ and the identity of $op("lim") D$ have the same projections,
  and $op("lim")(beta compose alpha)$ and $op("lim") beta compose op("lim") alpha$
  are both characterized by the projections $beta_j compose alpha_j compose pi_j$.
]

== Preservation, Reflection, Creation <extB-sec-preservation>

Throughout this section let $G : C -> D$ be a functor and $J$ a small category.
Extending @co2-def-preserves, three distinct conditions govern how $G$ interacts
with limits of shape $J$.

#recall("Preservation of limits")[
  By @co2-def-preserves, $G : C -> D$ _preserves_ limits of shape $J$ when for
  every diagram $K : J -> C$ and every limit cone $c$ over $K$, the image cone
  $G c$ over $G compose K$ is a limit cone.
] <extB-def-preserves>

#definition("Reflection")[
  $G$ _reflects_ limits of shape $J$ if for every cone $c$ over $K : J -> C$, the
  cone $G c$ being a limit cone over $G compose K$ implies that $c$ is a limit cone
  over $K$.
] <extB-def-reflects>

#definition("Creation")[
  $G$ _creates_ limits of shape $J$ if for every diagram $K : J -> C$ and every limit
  cone $t$ over $G compose K$:
  + there exists a cone $c$ over $K$ admitting a cone isomorphism $G c tilde.equiv t$; and
  + *every* cone $c'$ over $K$ admitting a cone isomorphism $G c' tilde.equiv t$ is a
    limit cone over $K$ (equivalently, $c$ is a limit cone and *any* cone $c'$ over $K$
    with $G c' tilde.equiv t$---not assumed in advance to be a limit---admits a unique
    cone isomorphism $c' tilde.equiv c$ compatible with the maps to $t$).
] <extB-def-creates>

Clause (ii) cannot be weakened to uniqueness among *limit* cones lifting $t$. Indeed,
for the empty diagram $J = emptyset$ and the functor $G : op("Set") -> 1$, the terminal
object $star$ in $1$ lifts to the singleton limit cone ${star}$ (and any two limit
lifts are uniquely isomorphic), yet the two-element set ${0, 1}$ also maps to $star$
while failing to be terminal in $op("Set")$; hence $G$ does not reflect empty limits.
Equivalently, $G$ creates limits of shape $J$ precisely when $G$ reflects limits of
shape $J$ and every limit cone over $G compose K$ lifts along $G$ up to cone
isomorphism. Creation is the hypothesis of the monadicity theorem (Extended Note 4).

#proposition("Creation implies preservation and reflection")[
  If $G$ creates limits of shape $J$ and both $C$ and $D$ have them, then $G$
  preserves and reflects limits of shape $J$.
] <extB-prop-creation>

#proof-sketch[
  *Reflection* requires no existence assumption on $C$ or $D$: if $c$ is any cone over
  $K$ whose image $t := G c$ is a limit cone over $G compose K$, then applying clause (ii)
  of @extB-def-creates to $c' = c$ with the identity isomorphism $G c tilde.equiv t$
  immediately shows that $c$ is a limit cone over $K$. For *preservation*, let $c$ be a
  limit cone over $K$. Because $D$ has limits of shape $J$, there is a limit cone $t$
  over $G compose K$; creation supplies a cone $c'$ over $K$ with $G c' tilde.equiv t$,
  which is a limit cone by clause (ii). Since any two limit cones over $K$ are
  isomorphic, $c tilde.equiv c'$, whence $G c tilde.equiv G c' tilde.equiv t$, so $G c$
  is a limit cone.
]

#dgm-img("part2-extended-extB-limits-93") Preservation is the forward implication on
cones: if the left-hand cone over $K$ is a limit cone, then its image on the right
over $G compose K$ is a limit cone. Nothing restricts non-limit cones, whose images may
still be limits; ruling that out is the converse implication---reflection---namely that
whenever the right-hand image cone is a limit, the left-hand cone was already a limit.

#example("Preserves but does not reflect")[
  Let $G : C -> 1$ be the unique functor to the terminal category. Every cone over
  every diagram in $1$ is a limit cone, since between two cones there is exactly one
  morphism of cones, the identity, so $G$ preserves limits of every shape. With
  $C = op("Set")$, the cone with apex a one-element set over the diagram of shape
  $1$ selecting a two-element set is not a limit cone, while its image in $1$ is one.
] <extB-ex-preserves-not-reflect>

#example("Reflects but does not preserve")[
  Let $G : 1 -> op("Set")$ send the unique object to the empty set. The unique cone
  over the empty diagram in $1$ is a limit cone; its image is $emptyset$, which is
  not the limit of the empty diagram in $op("Set")$, the empty product being a
  terminal object while there is no map from a one-element set to $emptyset$. So
  $G$ does not preserve limits of the empty shape; it reflects them vacuously,
  since its only cone over that diagram is a limit cone.
] <extB-ex-reflects-not-preserve>

While @extB-ex-reflects-not-preserve uses the empty diagram, a non-degenerate
separation requires a limit cone whose image fails to be a limit, while every cone
mapping to a limit cone is already a limit. Full subcategory inclusions give easy
examples on nonempty diagrams: let $D$ be the four-element poset ${a, b, c, d}$ with
$a < c$, $c < b$, and $c < d$ ($b$ and $d$ incomparable), and let $G : C arrow.hook D$
be the inclusion of the full subcategory $C = {a, b, d}$. In $C$, the binary product
$b times d$ is $a$, whereas in $D$ it is $c$, so $G$ does not preserve binary products.
Yet reflection is automatic for *fully faithful* functors (merely faithful functors
such as $op("Top") -> op("Set")$ do not reflect limits): when $G$ is fully faithful,
a factorization through $c$ is equivalent to one through $G c$, so $G$ reflects all
limits and colimits while preserving them stays a question about existence.

#dgm-img("part2-extended-extB-limits-134") Reflection reads the dashed arrow off the hypothesis: if $G c$ is a limit cone
then every cone over $K$ factors uniquely through $c$, so $c$ is one too.

== Limits as Representable Functors <extB-sec-representable>

Expressing the universal property of $op("lim") D$ as a natural bijection on
hom-sets allows limits to be compared via the Yoneda lemma, as in
@extB-thm-limits-commute below.

#recall("Limits represent cones")[
  By @co2-prop-limit-formulations, if $D : J -> C$ has a limit $(op("lim") D, pi)$,
  then for every object $X$ of $C$ composing with $pi_j$ gives a bijection between
  $C(X, op("lim") D)$ and the set of cones $(x_j)_(j in J)$ over $D$ with apex $X$
  ($x_j in C(X, D j)$ and $D f compose x_j = x_k$ for all $f : j -> k$ in $J$).
  Because precomposing with $v : X' -> X$ commutes with $pi_j compose -$ by
  associativity, this bijection is natural in $X$.
] <extB-thm-representable-limit>

#dgm-img("part2-extended-extB-limits-166") The horizontal bijection is natural in $X$.

== Complete and Cocomplete Categories <extB-sec-complete>

#definition("Complete and cocomplete")[
  $C$ is _complete_ if it has limits of every small shape, _cocomplete_ if it has
  colimits of every small shape, and _finitely complete_ (respectively
  _finitely cocomplete_) if it has them for every finite shape.
] <extB-def-complete>

Although completeness quantifies over every small indexing category $J$, products
and equalizers suffice to construct every small limit.

#recall("Products and equalizers give all limits")[
  By @co2-thm-complete-from-prod-eq, if $C$ has all small products and all
  equalizers then $C$ is complete: for $D : J -> C$, the limit is the equalizer
  of the parallel maps
  $ s, t : product_(j in J) D j arrows.rr product_(f in op("Mor") J) D (op("cod") f) $
  whose $f$-component at $f : j -> k$ is $D f compose pi_j$ for $s$ and
  $pi_k$ for $t$. (As in Riehl #("\u{00A7}")3.6, naturality of this bijection in the apex
  shows that the limit functor is right adjoint to the diagonal.)
] <extB-thm-complete>

Dually, small coproducts and coequalizers give all colimits. These two criteria
show that $op("Set")$, $op("Grp")$, module categories, and $op("Top")$ are complete
and cocomplete, using the products, equalizers, coproducts and coequalizers in each category.

== Matters of Size <extB-sec-size>

Here completeness means existence of limits for small indexing categories $J$.
For a fixed apex in a locally small category, the cones over a small diagram
form a set; the apex itself can range over a proper class. Some large diagrams
still have limits: the constant singleton diagram in $op("Set")$ has a singleton
limit even over a large discrete category. Other large diagrams do not have
limits in the chosen universe, for example a large discrete family of two-element
sets whose product would have to be a larger set. For small $J$, the category
 $[J, op("Set")]$ is complete and cocomplete, and computes small limits and
colimits objectwise.

== Interactions Between Limits and Colimits <extB-sec-interactions>

Because a limit represents the functor of cones (@extB-sec-representable),
iterated limits over $J$ and $K$ represent the same double families of compatible
morphisms and therefore commute.

#theorem("Limits commute with limits")[
  Let $J, K$ be small and $D : J times K -> C$ such that the three limits below
  exist. Then the canonical comparison maps
  $
    op("lim")_j op("lim")_k D(j, k) \
    &-> op("lim")_((j, k)) D(j, k) \
    &<- op("lim")_k op("lim")_j D(j, k)
  $
  are isomorphisms, naturally in $D$.
] <extB-thm-limits-commute>

#proof-sketch[
  By @extB-thm-representable-limit twice, each object represents the functor sending
  $X$ to the families $(x_(j,k))$ with $D(f, k) compose x_(j, k) = x_(j', k)$ and
  $D(j, g) compose x_(j, k) = x_(j, k')$. Such a family is the same as a family over
  $J$ of compatible families over $K$, and as one over $K$ of compatible families
  over $J$, so Yoneda's lemma gives the isomorphism. Riehl #("\u{00A7}")3.8 does it elementwise.
]

Dually, colimits commute with colimits, and the colimit functor is a left adjoint, so
it preserves them. A limit and a colimit need not commute.

#example("An infinite product does not commute with a filtered colimit")[
  In $op("Set")$, let $K$ be the filtered category of finite subsets $S subset.eq NN$
  ordered by inclusion, and let $S$ map to $S^NN$ with the evident inclusions. The
  colimit is the set of functions $NN -> NN$ with finite image, while
  $op("colim")_S S = NN$ and the product of the colimits is $NN^NN$. The comparison
  map sends the class of $g : NN -> S$ to $g$; it is injective, and not surjective,
  because the identity function does not have finite image.
] <extB-ex-product-not-commute>

What is true confines both shapes: in $op("Set")$ and in any category of models of a
finitary algebraic theory, _filtered colimits commute with finite limits_. Both
hypotheses are used --- the example has a filtered colimit and an infinite product,
and the argument breaks exactly there.

#key-idea[
  Interchanging limits and colimits gives a comparison map, not an identity.
  Like limits commute with like limits, and like colimits with like colimits.
  In sets, finite limits also commute with filtered colimits. In other cases,
  the comparison requires a separate argument.
]

== The Lean Formulation <extB-sec-lean>

Mathlib states all of this with typeclasses and universes.

#lean-source("/lean/Categories/LimitPreservation.lean", "extB-preservation")
#lean-snippet("/lean/Categories/LimitPreservation.lean", "extB-preservation")

`Limits.HasLimits C` abbreviates `Limits.HasLimitsOfSize.{v, v} C`,
so completeness in Lean is completeness for shapes no larger than the hom-sets, as
@extB-sec-size insisted. `Limits.PreservesLimitsOfShape J F` is a `Prop`-valued
class whose field returns `Nonempty (IsLimit (F.mapCone c))` rather than
`IsLimit (F.mapCone c)`. The `Nonempty` wrapper lets a statement about a structure
be a proposition. Consequently, `Limits.isLimitOfPreserves` is noncomputable, and
`isLimit_mapCone_of_preservesLimitsOfShape` is a `def` rather than a `theorem` --- the
type-theoretic shadow of #("\u{00A7}")2, where `IsLimit` is data and preservation is a property
of it. `preservesLimitIso` re-exports `CategoryTheory.preservesLimitIso` (in the
`CategoryTheory` namespace although its file is
`Mathlib.CategoryTheory.Limits.Preserves.Limits`), and
`leftAdjoint_preserves_all_colimits` records
`Adjunction.leftAdjoint_preservesColimits` for small colimits. Mathlib also has
`Limits.ReflectsLimitsOfShape`; reflection and creation are not formalized
further in this module.

== Exercises <extB-sec-exercises>

#exercise("The limit functor, concretely (foundational)")[
  Let $J$ be the arrow shape and $C = op("Set")$, so $op("lim") D$ is the domain of
  the arrow $D$. Describe $op("lim") alpha$ explicitly for $alpha : D => D'$ and
  verify that $op("lim")$ is a functor. Do the same for the parallel pair, where the
  limit is the equalizer, and say which step uses the universal property.
] <extB-exer-lim-functor>

#exercise("Preservation without reflection")[
  Show that $C -> 1$ preserves limits of every shape, and that it reflects limits of
  shape $J$ if and only if every cone over every $J$-shaped diagram in $C$ is already
  a limit cone. Then show that $1 -> op("Set")$ selecting a singleton preserves
  and reflects all small limits but is not an equivalence of categories.
] <extB-exer-preserve-reflect>

#exercise("Where the interchange fails")[
  Show that the comparison map of @extB-ex-product-not-commute is injective by
  exhibiting an inverse on its image, and check that the identity function is not in
  it. Then replace the finite subsets by all subsets of $NN$. Both indexing
  categories are filtered; identify the new terminal object and its effect.
] <extB-exer-interchange>
