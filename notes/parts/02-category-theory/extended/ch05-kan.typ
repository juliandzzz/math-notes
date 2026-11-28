#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Kan Extensions <extE-kan>

Given functors $F : C -> E$ and $K : C -> D$, a *left Kan extension* of $F$ along $K$ is a
functor $G : D -> E$ with a natural transformation $eta : F -> G compose K$ through which
every $alpha : F -> H compose K$ factors by a unique natural transformation $beta : G -> H$.
A *right Kan extension* reverses the direction of these transformations. Limits and colimits
are Kan extensions along the functor $C -> 1$, adjoints are Kan extensions of identity
functors along their partner, and the density theorem expresses the identity on
$[C^op, "Set"]$ as the left Kan extension of the Yoneda embedding along itself.

These notes state the definitions and the main theorems of Riehl Chapter 6 with their
hypotheses and gives the proof ideas; the full development occupies Riehl #("\u{00A7}")6.1--#("\u{00A7}")6.5, and the
homological algebra of derived functors is out of scope (see @extE-sec-all-concepts).

== Reading Guide

#reading-guide((
  ([Kan extensions, universal property, notation], [#("\u{00A7}")6.1], [@extE-sec-universal]),
  ([The formula and pointwise extensions], [#("\u{00A7}")6.2; #("\u{00A7}")6.3], [@extE-sec-formula]),
  ([Absolute Kan extensions], [#("\u{00A7}")6.3], [@extE-sec-formula]),
  ([Derived functors as Kan extensions], [#("\u{00A7}")6.4], [@extE-sec-all-concepts]),
  ([Limits, adjunctions, Yoneda as Kan extensions], [#("\u{00A7}")6.5], [@extE-sec-all-concepts]),
))

== Kan Extensions and Their Universal Property <extE-sec-universal>

Fix functors $F : C -> E$ and $K : C -> D$. A strict extension satisfying $G compose K = F$
rarely exists; weakening equality to a universal natural transformation $F -> G compose K$
determines $G$ up to unique natural isomorphism.

#definition("Left Kan extension")[
  A *left Kan extension of $F$ along $K$* is a pair $(G, eta)$ consisting of a functor
  $G : D -> E$ and a natural transformation $eta : F -> G compose K$ such that, for every
  functor $H : D -> E$ and every natural transformation $alpha : F -> H compose K$, there is
  a unique natural transformation $beta : G -> H$ with
  $ (beta gt.triple K) compose eta = alpha . $
  One writes $G = op("Lan")_K F$ and calls $eta$ the *unit* of the extension.
] <extE-def-left-kan>

#dgm-img("part2-extended-extE-kan-45")

The triangle does not commute: $eta : F -> G compose K$ is a 2-cell rather than an equality.
Organizing pairs $(H, alpha)$ into a category turns the universal property of
@extE-def-left-kan into initiality.

#definition("The category of Kan data; initiality")[
  Let $op("Kan") (K, F)$ have objects the pairs $(H, alpha)$ with $H : D -> E$ and
  $alpha : F -> H compose K$, and morphisms $(H, alpha) -> (H', alpha')$ the natural
  transformations $beta : H -> H'$ with $(beta gt.triple K) compose alpha = alpha'$. A left Kan
  extension of $F$ along $K$ is exactly an initial object of $op("Kan") (K, F)$, and the two
  formulations agree because an initial object is characterized by its universal property.
] <extE-def-kan-comma>

#dgm-img("part2-extended-extE-kan-65")

The right Kan extension is the dual notion, obtained by reversing the direction of the
comparisons.

#definition("Right Kan extension")[
  A *right Kan extension of $F$ along $K$* is a pair $(G, epsilon)$ with $G : D -> E$ and
  $epsilon : G compose K -> F$ such that for every $H : D -> E$ and every
  $alpha : H compose K -> F$ there is a unique $beta : H -> G$ with
  $ epsilon compose (beta gt.triple K) = alpha . $
  One writes $G = op("Ran")_K F$, and $(op("Ran")_K F, epsilon)$ is a terminal object of the
  category of right Kan data, whose objects are pairs $(H, alpha : H compose K -> F)$ and
  whose morphisms $(H, alpha) -> (H', alpha')$ are natural transformations $beta : H -> H'$
  with $alpha' compose (beta gt.triple K) = alpha$.
] <extE-def-right-kan>

#dgm-img("part2-extended-extE-kan-82")

Kan extensions need not exist. If a comma-category limit or colimit required by
the formula of @extE-sec-formula does not exist, the corresponding *pointwise*
extension cannot exist, though a nonpointwise extension may still exist.

#example("Failure of existence")[
  Let $C$ be empty and $D = 1$, with $K : C -> D$ and $F : C -> E$ the empty functors. The comma
  categories $(K arrow.b *)$ and $(* arrow.b K)$ are empty, so their pointwise formulas are the
  colimit and limit of the empty diagram: an initial and a terminal object of $E$, respectively.
  Since a functor $1 -> E$ is just an object of $E$, the universal properties show that
  $op("Lan")_K F$ exists exactly when $E$ has an initial object, and $op("Ran")_K F$ exists
  exactly when $E$ has a terminal object.
] <extE-ex-existence-failure>

== The Formula, and Pointwise Extensions <extE-sec-formula>

When the relevant colimits exist, the left Kan extension is a colimit indexed by a comma
category. For $d : D$, the objects of $(K arrow.b d)$ are pairs $(c, phi)$ with $phi : K c -> d$, and a
morphism $(c, phi) -> (c', phi')$ is an $f : c -> c'$ of $C$ with $phi' compose K f = phi$.
The projection $(c, phi) mapsto c$ carries the diagram of $F$.

#theorem("Formula for left Kan extensions")[
  Let $F : C -> E$, $K : C -> D$, and assume that $C$ is small, $D$ is locally small,
  and $E$ has all small colimits. Then $op("Lan")_K F$ exists, and for every $d : D$ there is an isomorphism
  $ (op("Lan")_K F) (d) tilde.eq op("colim")_((c, phi) in (K arrow.b d)) F (c) , $
  natural in $d$. Dually, if $E$ has all small limits then $op("Ran")_K F$ exists and
  $
    (op("Ran")_K F) (d) tilde.eq op("lim")_((c, psi) in (d arrow.b K)) F (c),
  $
  where the objects of $(d arrow.b K)$ are pairs $(c, psi)$ with $psi : d -> K c$ and morphisms are
  the evident triangles.
] <extE-thm-formula>

#dgm-img("part2-extended-extE-kan-116")

The legs are the inclusions of $F c$ and $F c'$ into the colimit; the universal property of
the colimit produces the unique comparison making the extension functorial in $d$. The coend
form is

$
  op("Lan")_K F (d) = integral^c op("Hom")_D (K c, d) dot F (c)
$

which the comma-category formula above unwinds; Riehl #("\u{00A7}")6.2 derives each from the other.

For small $C$, locally small $D$, and complete $E$, the dual end formula is

$
  (op("Ran")_K F)(d) tilde.eq \
    op("end")_(c in C) (F(c))^(D(d, K(c))).
$

Here $(-)^S$ denotes the $S$-indexed power; this is the end-form dual of the
coend formula above.

#definition("Pointwise Kan extension, absolute Kan extension")[
  A left Kan extension $(G, eta)$ of $F$ along $K$ is *pointwise* if for every $d : D$ the
  canonical map $op("colim")_((K arrow.b d)) F compose op("proj") -> G (d)$ induced by $eta$ is an
  isomorphism. It is *absolute* if for every functor $H$ with domain $E$, the pair
  $(H compose G, H eta)$ is again a left Kan extension of $H compose F$ along $K$.
  The dual definitions apply to right Kan extensions.
] <extE-def-pointwise>

#theorem("Pointwise and absolute Kan extensions")[
  For locally small $E$ and small relevant comma categories, a right Kan
  extension into $E$ is pointwise iff it is preserved by the Yoneda embedding
  $y_E : E -> [E^op, "Set"]$. Dually, a left Kan extension into $E$ is
  pointwise iff it is preserved by the co-Yoneda embedding $E -> [E, "Set"]^op$ that sends
  $e$ to $E(e, -)$. Thus every absolute Kan extension is pointwise, since it is preserved by
  every functor out of $E$. The converse is false. For example, let $C = {a, b}$ be discrete,
  let $K : C -> 1$ be the unique functor, and let $F : C -> "Set"$ be constantly the singleton
  $1$. Then $op("Lan")_! F(*) = 1 union.sq 1 = 2$, and this extension is pointwise. But
  $H : "Set" -> "Set"$, $H(X) = X times X$, does not preserve it: $H(2) = 4$, whereas
  $H(1) union.sq H(1) = 2$.
] <extE-thm-pointwise-absolute>

#proof-sketch[
  The Yoneda embedding preserves limits, so it preserves pointwise right Kan
  extensions. Conversely, suppose it preserves a right Kan extension $(G, epsilon)$.
  The formula applies in the presheaf category, where the comma-category
  limits exist and are computed objectwise. Evaluating the limiting cone at
  any test object $x$ says that morphisms $x -> G(d)$ correspond to cones with
  apex $x$ over the comma diagram in $E$. Thus $G(d)$ is its limit, even
  without assuming beforehand that the limit exists in $E$. Dually, the
  co-Yoneda embedding gives the corresponding criterion for left Kan extensions.
  In the example, $(K arrow.b *)$ is discrete with objects $a, b$, so the pointwise colimit is $1 union.sq 1$;
  applying $H$ gives a four-element set, while the coproduct of the two images has two elements.
  See Riehl #("\u{00A7}")6.3 for the representable formulation.
] <extE-proof-pointwise-absolute>

== All Concepts Are Kan Extensions <extE-sec-all-concepts>

Limits, colimits, adjunctions, and the Yoneda density theorem each arise as a special case
of @extE-def-left-kan or @extE-def-right-kan (Riehl #("\u{00A7}")6.5). Write $1$ for the terminal
category, so a functor $1 -> E$ is an object of $E$, and $! : C -> 1$ for the unique functor.

#proposition("Limits and colimits as Kan extensions")[
  Let $F : C -> E$ and let $! : C -> 1$ be the unique functor. Then $op("Lan")_! F$ is the
  colimit of $F$ and $op("Ran")_! F$ is the limit of $F$ (@co2-def-limit), in the sense that
  the universal property of @extE-def-left-kan specifies exactly a colimiting cocone under $F$,
  and that of @extE-def-right-kan specifies a limiting cone over $F$.
] <extE-prop-limits-kan>

#proof-sketch[
  At the unique object $*$ of $1$ the index category $(! arrow.b *)$ has one object over each $c$
  and is isomorphic to $C$, so the diagram of @extE-thm-formula is $F$ itself; a functor
  $1 -> E$ is an object of $E$, so a comparison $F -> H compose !$ is a cocone under $F$, and
  the universal property of the left Kan extension is that of the colimit. Dually
  $(* arrow.b !) tilde.eq C$ gives the limit, and existence for all small-source
  diagrams $F$ is (co)completeness.
] <extE-proof-limits-kan>

#proposition("Adjunctions as Kan extensions")[
  Let $F : C -> D$ and $G : D -> C$ be functors with $F tack.l G$ (@co2-def-adjunction), unit
  $eta : 1_C -> G compose F$, and counit $epsilon : F compose G -> 1_D$. Then $(G, eta)$ is
  a left Kan extension of $1_C$ along $F$, and $(F, epsilon)$ is a right Kan extension of $1_D$
  along $G$.
] <extE-prop-adjunction-kan>

#proof-sketch[
  For the left Kan extension, a pair $(H, alpha)$ has $H : D -> C$ and
  $alpha : 1_C -> H compose F$. Its universal comparison $beta : G -> H$ is the adjoint
  transpose, with components $beta_d = H(epsilon_d) compose alpha_(G d)$. Naturality and
  $epsilon_(F c) compose F(eta_c) = 1_(F c)$ give $beta_F compose eta = alpha$; the other
  triangle identity gives uniqueness. Dually, for $H : C -> D$ and
  $alpha : H compose G -> 1_D$, the comparison $gamma : H -> F$ has components
  $gamma_c = alpha_(F c) compose H(eta_c)$, and the triangle identities give
  $epsilon compose (gamma_G) = alpha$ and uniqueness.
] <extE-proof-adjunction-kan>

#proposition("The Yoneda embedding as a Kan extension")[
  Let $C$ be locally small and $y : C -> [C^op, "Set"]$ the Yoneda embedding. Then the
  identity functor of $[C^op, "Set"]$ is the left Kan extension of $y$ along $y$; equivalently,
  every presheaf $P$ is the colimit of the diagram of representables indexed by $(y arrow.b P)$:
  $ P tilde.eq op("colim")_((c, theta) in (y arrow.b P)) y (c) . $
  This is the density theorem, and it is the form in which the Yoneda lemma underlies the
  free-cocompletion property of presheaf categories.
] <extE-prop-yoneda-kan>

#proof-sketch[
  For a representable $P = y(c')$, Yoneda identifies $(y arrow.b y(c'))$ with the slice
  $C slash c'$: a map $y(c) -> y(c')$ corresponds to an arrow $c -> c'$. The object
  $(c', id_(c'))$ is terminal in this slice, and whenever an indexing category $J$ has a
  terminal object $t$, the evaluation $D(t)$ with legs $D(!_j) : D(j) -> D(t)$ is the
  colimit of any diagram $D : J -> E$ (every cocone $(Q, psi)$ factors uniquely through
  $D(t)$ via $psi_t$). Hence the colimit of $y$ over $(y arrow.b y(c'))$ is immediately
  $y(c')$.

  For a general presheaf $P$, cocompleteness of $[C^op, "Set"]$ and @extE-thm-formula
  (when $C$ is small) show that $op("Lan")_y y$ exists and is given by
  $op("colim")_((c, theta) in (y arrow.b P)) y(c)$, but they do not by themselves
  identify that colimit with $P$. Instead, by the Yoneda lemma (@co2-cor-yoneda-contravariant),
  $(y arrow.b P)$ is isomorphic to the category of elements $integral P$ of
  @extA-def-elements (each $theta : y(c) => P$ is classified by $x = theta_c (1_c) in P(c)$),
  so @extA-thm-presheaf-colimit identifies $P$ as the colimit:
  $
    op("colim")_((c, theta) in (y arrow.b P)) y(c) tilde.eq P.
  $
  Concretely, given any cocone $(psi_((c, theta)) : y(c) => Q)$ over $(y arrow.b P)$,
  evaluating at $1_c$ defines the unique mediating natural transformation $alpha : P => Q$
  by $alpha_c (x) := (psi_((c, theta^x)))_c (1_c)$, where $theta^x : y(c) => P$ is the
  Yoneda transformation classified by $x in P(c)$. Finally, for any endofunctor $H$ on
  $[C^op, "Set"]$ and natural transformation $gamma : y => H compose y$, the composites
  $H(theta) compose gamma_c : y(c) => H(P)$ form a cocone over $(y arrow.b P)$ with apex
  $H(P)$, so the colimit universal property of $P$ produces a unique natural
  transformation $beta : 1 => H$ satisfying $beta gt.triple y = gamma$; thus
  $(1_([C^op, "Set"]), id_y)$ is $op("Lan")_y y$ (Riehl #("\u{00A7}")6.5).
] <extE-proof-yoneda-kan>

In homological algebra (Riehl #("\u{00A7}")6.4), total derived functors can also be
described by Kan extensions. For an additive functor on abelian categories, pass
to the induced functor on homotopy categories of complexes and compose with
localization of the target at quasi-isomorphisms. The total left (respectively
right) derived functor, when it exists in this formulation, is a right
(respectively left) Kan extension along localization of the source. Projective
and injective resolutions compute these extensions under suitable hypotheses.

== The Lean Formalization: Indexing Data Only <extE-sec-lean>

Mathlib provides a general Kan extension API in
`Mathlib.CategoryTheory.Functor.KanExtension.*`: left and right extensions with their universal
properties, pointwise extensions via comma-category limits and colimits, and connections with
adjunctions. The helper module `lean/Categories/KanExtensions.lean` formalizes the
*indexing data* of @extE-thm-formula. For a functor `K : C => D` and an object `d : D`, the comma
category $(K arrow.b d)$ is `CostructuredArrow K d`, definitionally `Comma K (Functor.fromPUnit d)`,
and $(d arrow.b K)$ is `StructuredArrow d K`, definitionally `Comma (Functor.fromPUnit d) K`. The
module records these index categories, the diagrams obtained by composing their projections with
$F$, the (co)cone used by the universal property, and the existence statements of the formula as
propositions; it does not construct a Kan extension.

#lean-source("/lean/Categories/KanExtensions.lean", "extE-kan")
#lean-snippet("/lean/Categories/KanExtensions.lean", "extE-kan")

== Exercises <extE-sec-exercises>

#exercise("Identity and the terminal category")[
  (a) Show that $(1_C arrow.b c)$ has a terminal object and $(c arrow.b 1_C)$ has an initial object, and deduce,
  for every $F : C -> E$:

  $
    op("Lan")_(1_C) F tilde.eq F tilde.eq op("Ran")_(1_C) F.
  $
  (b) Write out the universal property of @extE-def-left-kan for $K = 1_C$ without the formula.
] <extE-exer-identity>

#exercise("Limits and colimits as Kan extensions")[
  Let $! : C -> 1$ be the unique functor. Using @extE-prop-limits-kan, check that the universal
  property of $op("Lan")_! F$ is that of the colimit of $F$. Deduce that a category is
  cocomplete precisely when every left Kan extension along a functor from a small
  category to $1$ exists, and state the dual criterion for completeness.
] <extE-exer-limits>

#exercise("The adjunction instance")[
  Let $F : C -> D$ and $G : D -> C$ with $F tack.l G$ and unit $eta : 1_C -> G compose F$. Prove
  that $(G, eta)$ is a left Kan extension of $1_C$ along $F$ by verifying initiality among
  pairs $(H, alpha : 1_C -> H compose F)$: construct $beta : G -> H$ as the transpose of
  $alpha$, and check $(beta gt.triple F) compose eta = alpha$ and uniqueness via the triangular
  identities.
] <extE-exer-adjunction>

With Kan extensions these notes close. The natural next step is Part IV, on the material
these tools are for: sheaves and toposes, homological algebra, and categorical semantics of
type theory.
