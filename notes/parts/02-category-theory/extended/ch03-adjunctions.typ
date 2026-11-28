#import "/notes/common/template.typ": definition, theorem, proposition, lemma, example, exercise, remark, recall, key-idea, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Advanced Adjunctions <extC-adjunctions>

Building on @co2-unit-adjunctions, these notes cover Riehl #("\u{00A7}")4.3--4.7: composition and
uniqueness of adjunctions, multivariable and locally cartesian closed adjunctions, limits
as adjoints to diagonal functors, and the general and special adjoint functor theorems.
The existence theorems are stated with full hypotheses and proof skeletons, with the
size-theoretic verifications cited to Riehl.

== Reading Guide

#reading-guide((
  ([The calculus of adjunctions], [#("\u{00A7}")4.3 (Props. 4.3.1, 4.3.3, 4.3.7, 4.3.8)],
    [@extC-sec-calculus]),
  ([Contravariant and multivariable adjunctions],
    [#("\u{00A7}")4.4 (Props. 4.4.4, 4.4.6; Defs. 4.4.7, 4.4.10)], [@extC-sec-multivariable]),
  ([Adjunctions, limits, and colimits], [#("\u{00A7}")4.5 (Prop. 4.5.1; Thm. 4.5.2; Prop. 4.5.14)],
    [@extC-sec-limits]),
  ([Locally cartesian closed categories], [#("\u{00A7}")4.6 (Def. 4.6.2; Prop. 4.6.6; Ex. 4.6.7)],
    [@extC-sec-lccc]),
  ([Existence of adjoint functors], [#("\u{00A7}")4.7 (Lemmas 4.7.1, 4.7.2, 4.7.5; Thms. 4.7.3, 4.7.10)],
    [@extC-sec-existence]),
))

== The calculus of adjunctions <extC-sec-calculus>

#theorem("Adjunctions compose")[
  Let $F tack.l G$ with $F : C -> D$ and $F' tack.l G'$ with $F' : D -> E$. Then $F' F : C -> E$ is
  left adjoint to $G G' : E -> C$, with unit and counit
  $ eta_(F' F) = (G eta' F) compose eta, quad epsilon_(F' F) = epsilon' compose (F' epsilon G'). $
] <extC-thm-composition>

#proof[
  The transpositions compose to natural bijections
  $ E(F' F c, e) tilde.eq D(F c, G' e) tilde.eq C(c, G G' e) , $
  so $F' F tack.l G G'$ in hom-set form;
  the unit and counit are the images of the identities, and the triangle identities follow
  from the two given pairs. Riehl, Proposition 4.3.3.
]

#dgm-img("part2-extended-extC-adjunctions-44")

The ladder is the two adjunctions, the objects drawn twice to separate the left adjoints on
top from their right adjoints below; the composite runs along the top row and back along the
bottom.

#recall("Adjoints are unique up to natural isomorphism")[
  By @co2-thm-adjoint-unique and duality, if $F tack.l G$ and $F' tack.l G$,
  then there is a natural isomorphism $F tilde.eq F'$, unique among those
  compatible with the units and counits; explicitly, it is the composite
  $F -> F G F' -> F'$ built from the unit of $F' tack.l G$ and the counit of
  $F tack.l G$ (Riehl, Proposition 4.3.1).
] <extC-thm-adjoint-unique>

Post- and precomposition with an adjunction $F tack.l G$ are again adjunctions,
$F_* tack.l G_*$ and $G^* tack.l F^*$ (Riehl, Proposition 4.3.7). Given two adjunctions
$F tack.l G$ ($F : C -> D$, $G : D -> C$) and $F' tack.l G'$ ($F' : C' -> D'$,
$G' : D' -> C'$) together with functors $K : C -> C'$ and $H : D -> D'$, the
*mates bijection* of Proposition 4.3.8 identifies natural transformations $F' K => H F$
with natural transformations $K G => G' H$.

The Lean declarations below state the composition theorem as $F gt.triple H tack.l I gt.triple G$, with the unit
and counit formulas recorded by `comp_adjunction_unit` and `comp_adjunction_counit`;
`leftAdjoint_preservesColimits'` is the preservation half of @extC-thm-preservation-ref.

#block(breakable: false)[
  #lean-source("/lean/Categories/AdjointFunctorTheorems.lean", "extC-existence")
  #lean-snippet("/lean/Categories/AdjointFunctorTheorems.lean", "extC-existence")
]

== Contravariant and multivariable adjunctions <extC-sec-multivariable>

A contravariant adjunction is an adjunction involving an opposite category. Constructing a
functorial adjoint from pointwise hom-set bijections---used below to assemble two-variable
adjunctions---relies on the representability criterion.

#recall("Representability criterion")[
  By duality from @co2-prop-universal-arrows (since a representation
  $B(F -, b) tilde.eq A(-, G_0 b)$ is a universal arrow from $b$ to $F^op$),
  if $F : A -> B$ admits for every $b in B$ an object $G_0 b$ of $A$ with an
  isomorphism $B(F a, b) tilde.eq A(a, G_0 b)$ natural in $a$, then
  $b |-> G_0 b$ extends uniquely to a functor $G : B -> A$ making the
  isomorphisms natural in $b$ as well, and $F tack.l G$ (Riehl, Proposition 4.4.4).
] <extC-prop-representability-criterion>

#definition("Two-variable adjunction")[
  A *two-variable adjunction* is a triple of bifunctors
  $times.o : A times B -> C$, $"Hom"_r : A^op times C -> B$, $"Hom"_l : B^op times C -> A$
  with natural isomorphisms
  $ C(a times.o b, c) tilde.eq B(b, "Hom"_r (a, c)) tilde.eq A(a, "Hom"_l (b, c)) $
  in all three variables. When $times.o$ is a monoidal product, $"Hom"_l$ and $"Hom"_r$ are its
  left and right *closures*; $times.o$ is *biclosed* when both exist.
] <extC-def-two-variable>

#dgm-img("part2-extended-extC-adjunctions-109")

Fixing either input of the tensor gives a one-variable adjunction; the two-variable
formulation also requires naturality in that input.

#proposition("Pointwise adjoints assemble")[
  Suppose that for each $a in A$ the functor $a times.o - : B -> C$ has a chosen right
  adjoint $R_a : C -> B$ with adjunction isomorphisms
  $C(a times.o b, c) tilde.eq B(b, R_a c)$ natural in $b$ and $c$. Then $(a, c) |-> R_a c$
  extends uniquely to a bifunctor $"Hom"_r : A^op times C -> B$ making these
  isomorphisms natural in all three variables. Without fixed pointwise choices---assuming
  only that each $a times.o -$ admits a right adjoint---such a bifunctor exists and is
  unique up to unique compatible natural isomorphism; dually for the second variable.
] <extC-prop-pointwise>

The proof applies @extC-prop-representability-criterion in $(b, c)$ to obtain each
functor $R_a$, and then uses Yoneda uniqueness (@co2-thm-yoneda-embedding) on
$ B(-, R_a c) tilde.eq C(a times.o -, c) => C(a' times.o -, c) tilde.eq B(-, R_(a') c) $
to lift each $f : a' -> a$ uniquely to $"Hom"_r (f, c) : R_a c -> R_(a') c$ compatible
with the chosen bijections (Riehl, Proposition 4.4.6).

#example("Tensor and hom")[
  For rings $R, S, T$ the tensor product $times.o_S : T"Mod"_S times S"Mod"_R -> T"Mod"_R$ is
  biclosed, with closures the hom bimodules:
  $
    T"Mod"_R (M times.o_S N, P)
    &tilde.eq S"Mod"_R (N, "Hom"_T (M, P)) \
    &tilde.eq T"Mod"_S (M, "Hom"_R (N, P)),
  $
  natural in all three variables (Riehl, Example 4.4.8); the vector-space case is the
  instance of @co2-ex-tensor-product.
] <extC-ex-tensor-hom>

#definition("Cartesian closed category")[
  A category $C$ with finite products is *cartesian closed* when each $- times B$ has a
  right adjoint $(-)^B$, whose counit is the evaluation $A^B times B -> A$.
] <extC-def-cartesian-closed>

In $op("Set")$ the bijection $op("Set")(X times Y, Z) tilde.eq op("Set")(X, Z^Y)$ is
currying (Riehl, Example 4.4.9).

== Adjunctions, limits, and colimits <extC-sec-limits>

#theorem("Limits as an adjunction")[
  Let $J$ be small and $Delta : C -> C^J$ the constant-diagram functor. Then $C$ has all
  $J$-shaped limits iff $Delta$ has a right adjoint, and all $J$-shaped colimits iff $Delta$
  has a left adjoint; the adjoints are the limit and colimit functors.
] <extC-thm-limits-adjunction>

#proof[
  A right adjoint assigns to $D : J -> C$ an object $lim D$ with
  $C^J (Delta c, D) tilde.eq C(c, lim D)$ natural in $c$; the left side is the set of cones
  over $D$ with apex $c$, the limit's universal property. The colimit case is dual. Riehl,
  Proposition 4.5.1.
]

#theorem("Preservation")[
  Right adjoints preserve limits and left adjoints preserve colimits.
] <extC-thm-preservation-ref>

The limit half is proved in full in @co2-thm-right-adjoint-limits, the colimit half in
@co2-cor-left-adjoint-colimits; preservation does not generally upgrade to creation.

#definition("Reflective subcategory")[
  A full subcategory $D subset.eq C$ is *reflective* when the inclusion $D -> C$ has a left
  adjoint $L$, the *reflector*; the counit $L i -> 1$ is then an isomorphism.
] <extC-def-reflective>

#proposition("Limits and colimits in a reflective subcategory")[
  If $D subset.eq C$ is reflective, the inclusion creates all limits that exist in $C$, and
  $D$ has all colimits that $C$ admits, formed by applying the reflector to the colimit in $C$.
] <extC-prop-reflective>

The inclusion preserves limits and reflects isomorphisms, and the reflector carries
colimit cones in $C$ to colimit cones in $D$ (Riehl, Proposition 4.5.14).

== Locally cartesian closed categories <extC-sec-lccc>

#definition("Locally cartesian closed category")[
  A category $C$ is *locally cartesian closed* when every slice $C\/c$ is cartesian closed.
] <extC-def-lccc>

Such a category has pullbacks (a cospan's pullback over $c$ is a product in $C\/c$) and,
with a terminal object, is finitely complete (Riehl, Lemma 4.6.4). The statement below is
Riehl's alternate characterization, the categorical form of dependent type theory.

#theorem("Adjoint triple along a morphism")[
  For a category $C$ the following are equivalent: (i) $C$ is locally cartesian closed;
  (ii) for every $f : X -> Y$ the composition functor $Sigma_f : C\/X -> C\/Y$ and the
  pullback functor $f^* : C\/Y -> C\/X$ extend to an adjoint triple
  $ Sigma_f tack.l f^* tack.l Pi_f , $
  with $Pi_f : C\/X -> C\/Y$.
] <extC-thm-slice-triple>

#proof-sketch[
  Whenever pullbacks exist, a morphism $A -> B$ over $Y$ from $f compose (A -> X)$
  to $(B -> Y)$ corresponds uniquely to a morphism $A -> X times_Y B$ over $X$.
  Under (i), to construct $Pi_f(A -> X)$ in $C/Y$, take the fiber of $A^X -> X^X$
  over the point corresponding to $id_X$, where both exponentials are in $C/Y$.
  The resulting object represents morphisms over $X$ from pullbacks along $f$.
  The converse is Riehl, Proposition 4.6.6.
]

#example("Sets")[
  In $op("Set")$ the triple $Sigma_f tack.l f^* tack.l Pi_f$ for $f : X -> Y$ acts on
  $p : A -> X$ (with fibers $A_x := p^(-1)(x)$) and $q : B -> Y$ (with fibers
  $B_y := q^(-1)(y)$) as dependent sum, substitution, and dependent product:
  - $Sigma_f (p : A -> X)$ is the composite $f compose p : A -> Y$, whose fiber over
    $y in Y$ is the disjoint union $union.sq.big_(x in f^(-1)(y)) A_x$---*not* the
    set-theoretic image $(f compose p)(A) subset.eq Y$ (for instance, when
    $X = Y = {star}$ and $|A| = 2$, $Sigma_f (A)$ still has two elements, whereas the
    image has only one);
  - $f^* (q : B -> Y)$ is the pullback $X times_Y B -> X$, with fiber $B_(f(x))$ over
    $x in X$;
  - $Pi_f (p : A -> X)$ is the dependent product over $Y$ whose fiber over $y in Y$
    is the set of sections $product_(x in f^(-1)(y)) A_x$ of $A -> X$ over $f^(-1)(y)$
    (Riehl, Example 4.6.7).
  So dependent type theory's operations are adjoints in a slice.
] <extC-ex-set-lccc>

== Existence of adjoint functors <extC-sec-existence>

By @co2-prop-universal-arrows, constructing a left adjoint to $G : A -> S$ reduces to
finding a universal arrow from each $s in S$ to $G$, equivalently an initial object in
the comma category below.

#recall("Comma-category criterion")[
  For $G : A -> S$ and $s in S$, the *comma category* $(s arrow.l G)$ has
  objects $(a, u : s -> G a)$ and morphisms $h : a -> a'$ satisfying
  $G h compose u = u'$ (the category of elements of $S(s, G -)$). An initial
  object of $(s arrow.l G)$ is precisely a universal arrow from $s$ to $G$
  (@co2-def-universal-arrow), so by @co2-prop-universal-arrows $G$ admits a
  left adjoint if and only if each $(s arrow.l G)$ has an initial object
  (Riehl, Lemma 4.7.1).
] <extC-lem-comma-initial>

#dgm-img("part2-extended-extC-adjunctions-231")

The triangle is a morphism of the comma category; the unit component $u$ is an initial
object of it.

#lemma("The comma category is complete")[
  For $G : A -> S$ and $s in S$, the forgetful functor $(s arrow.l G) -> A$ strictly creates
  the limit of any diagram whose limit exists in $A$ and is preserved by $G$. Hence if $A$
  is complete and $G$ is continuous, $(s arrow.l G)$ is complete.
] <extC-lem-comma-complete>

#lemma("Weakly initial sets give initial objects")[
  If $C$ is complete and locally small and has a set $P$ of objects that is jointly weakly
  initial --- every $c in C$ receives a morphism from some $p in P$ --- then $C$ has an initial
  object.
] <extC-lem-weakly-initial>

#proof-sketch[
  The limit of the inclusion of the full subcategory on $P$ is weakly initial; equalizing
  two parallel morphisms out of it and using the cone structure shows it is initial. Riehl,
  Lemma 4.7.5.
]

#definition("Solution set condition")[
  $G : A -> S$ satisfies the *solution set condition* if for every $s in S$ there is a set
  ${u_i : s -> G a_i}_(i in I)$ such that every $h : s -> G x$ factors as
  $h = G g compose u_i$ for some $i$ and some $g : a_i -> x$.
] <extC-def-solution-set>

The family ${(a_i, u_i)}$ is then a set of jointly weakly initial objects of
$(s arrow.l G)$, which is complete and locally small by @extC-lem-comma-complete --- all the
hypotheses of @extC-lem-weakly-initial.

#theorem("General Adjoint Functor Theorem")[
  Let $G : A -> S$ be a continuous functor whose domain is locally small and complete,
  satisfying the solution set condition of @extC-def-solution-set. Then $G$ admits a left
  adjoint.
] <extC-thm-gatc>

#proof-sketch[
  For each $s$, @extC-lem-comma-complete makes $(s arrow.l G)$ complete and locally small,
  and the solution set condition gives a jointly weakly initial set; by
  @extC-lem-weakly-initial the comma category has an initial object, so by
  @extC-lem-comma-initial $G$ has a left adjoint. The skeleton is complete; the technical
  work sits in the two lemmas and the size conditions, verified in Riehl, Theorem 4.7.3.
]

The hypotheses cannot simply be weakened: continuity and completeness bound only *small*
limits, while the limit that would give an initial object in $(s arrow.l G)$ is indexed by
the objects of that category, which need not be small. The solution set condition replaces
this large limit by one over a set. As Riehl notes after Lemma 4.7.2, without such a
condition the naive argument would prove that every continuous functor with a complete
domain has a left adjoint, which is false.

#theorem("Special Adjoint Functor Theorem")[
  Let $G : A -> S$ be a continuous functor between locally small categories. If $A$ is
  complete, has a small coseparating set, and every collection of subobjects of a fixed
  object of $A$ admits an intersection, then $G$ admits a left adjoint.
] <extC-thm-saft>

#proof-sketch[
  Again each $(s arrow.l G)$ is complete and locally small. It inherits intersections of
  subobjects from $A$. If $Q$ runs through a coseparating set for $A$, the comma objects
  $(Q, u)$ for all maps $u : s -> G Q$ form a coseparating set of the comma category,
  small by local smallness of $S$. Riehl, Lemma 4.7.11, constructs an initial object
  by intersecting all subobjects of the product of this set. In a well-powered $A$,
  collections of subobjects are set-indexed up to isomorphism, so completeness supplies
  the required intersections.
]

#remark("Dual forms and effectiveness")[
  Dually, cocontinuous functors with the dual hypotheses admit right adjoints.
  Freyd's representability theorem (Riehl, Theorem 4.7.15) applies the solution set
  argument to continuous functors into $op("Set")$. In applications, finding a
  suitable solution set or coseparating set can be the hard part.
]

The Lean declarations below restate the two theorems with their hypotheses explicit; they
are thin wrappers around mathlib's theorems, so the solution set condition appears as a
hypothesis, not a conclusion.

#block(breakable: false)[
  #lean-source("/lean/Categories/AdjointFunctorTheorems.lean", "extC-aft")
  #lean-snippet("/lean/Categories/AdjointFunctorTheorems.lean", "extC-aft")
]

== Exercises

#exercise("Slices of a locally cartesian closed category")[
  Let $C$ be locally cartesian closed and $f : X -> Y$. (a) Show that $f^*$ has a left
  adjoint $Sigma_f$ given by composition with $f$. (b) Compute the triple in $op("Set")$ for
  $f$ with a two-element fiber and explain why $Pi_f$ is not composition. (c) Say what fails
  in @extC-ex-set-lccc if $C$ is only cartesian closed.
] <extC-exer-slice>

#exercise("Hypotheses of the existence theorems")[
  (a) Show that a left adjoint implies the solution set condition. (b) Where does the proof
  of @extC-thm-gatc fail without it? (c) Check @extC-thm-saft for $op("CHaus") -> op("Top")$.
] <extC-exer-hypotheses>
