#import "/notes/common/template.typ": definition, theorem, proposition, lemma, example, exercise, remark, recall, key-idea, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Further Categorical Foundations <extA-further-foundations>

Three constructions extend the core framework: diagram chases in abelian
categories via generalized elements, vertical and horizontal composition of
natural transformations satisfying the interchange law, and the category of
elements $integral F$, over which every presheaf is a colimit of representables.

#reading-guide((
  ([Diagram chases and generalized elements], [#("\u{00A7}")1.6], [#("\u{00A7}")1]),
  ([The 2-category of categories], [#("\u{00A7}")1.7], [#("\u{00A7}")2]),
  ([The category of elements], [#("\u{00A7}")2.4], [#("\u{00A7}")3]),
  ([The Lean formulation], [#("\u{00A7}")2.4], [#("\u{00A7}")4]),
))

== Diagram Chases <extA-sec-chase>

A diagram chase follows an element around a commutative diagram. It is often
written as though it were guesswork, but every step instantiates one of three
hypotheses: the commutativity of a square, the exactness of a row, or the
injectivity or surjectivity of a named map. The technique is performed
elementwise, in a category such as abelian groups or modules, where objects have
underlying sets.

#key-idea[
  A chase is a proof, not a heuristic. Each element displayed is either given or
  produced by an existential hypothesis, and each equality is either given or
  deduced from injectivity, from commutativity, or from linearity. No step uses
  anything else, which is why the same chase runs in any abelian category once the
  idiom of generalized elements is available.
]

For an object $R$ of $upright("C")$, a morphism $r : R -> M$ is a *generalized element* of $M$. If $R$ is a projective generator, the hom-functor $upright("C")(R, -)$ is faithful and sends epimorphisms to surjections; it also detects monomorphisms and epimorphisms. For a module category one can take the free module of rank one and recover ordinary elements. An arbitrary abelian category need not have a projective generator. Instead, allow the testing object to vary: for an epimorphism $M -> N$ and a generalized element $R -> N$, the pullback $R times_N M -> R$ is an epimorphism and supplies a lift after precomposition. Equalities detected after such a precomposition hold before it by epicity. This is the generalized-element version of lifting used in diagram chases. Below we work with ordinary elements of abelian groups.

#recall("The five lemma")[
  By #part-ref(<co4-u3-thm-five>, [Part V's five lemma]), in any abelian category
  (in particular, abelian groups), for a commutative ladder with exact rows
  $ A_1 ->^(alpha_1) A_2 ->^(alpha_2) A_3 ->^(alpha_3) A_4 ->^(alpha_4) A_5 , $
  $ B_1 ->^(beta_1) B_2 ->^(beta_2) B_3 ->^(beta_3) B_4 ->^(beta_4) B_5 , $
  and vertical maps $f_i : A_i -> B_i$ satisfying $beta_i compose f_i = f_(i+1) compose alpha_i$
  ($i = 1, dots, 4$), if $f_1, f_2, f_4$ and $f_5$ are isomorphisms, then so is $f_3$
  (moreover, $f_3$ is monic when $f_1$ is epic and $f_2, f_4$ are monic, and epic
  when $f_5$ is monic and $f_2, f_4$ are epic).
] <extA-lem-five>

Whereas #part-ref(<co4-u3-thm-five>, [Part V's proof sketch]) writes out the
injectivity chase in $R"-Mod"$ and leaves surjectivity to duality, we carry
out the surjectivity chase explicitly in abelian groups to illustrate the
diagram-chase method; the injectivity chase is left to @extA-exer-five-injective.

#proof[
  The idea is to lift a given $b_3 in B_3$ by chasing its image to the right across
  the diagram to obtain a first approximation $a_3 in A_3$, and then correcting the
  error $b_3 - f_3(a_3)$ from the left.

  *$f_3$ is surjective.* Let $b_3 in B_3$.
  + By exactness of the second row at $B_4$, $beta_4(beta_3(b_3)) = 0$. Since $f_4$
    is surjective, choose $a_4$ with $f_4(a_4) = beta_3(b_3)$.
  + Then, by commutativity,

    $
      f_5(alpha_4(a_4)) &= beta_4(f_4(a_4)) \
      &= beta_4(beta_3(b_3)) \
      &= 0
    $

    so $alpha_4(a_4) = 0$ because $f_5$ is injective.
  + Exactness at $A_4$ gives $a_4 = alpha_3(a_3)$ for some $a_3 in A_3$.
  + Now

    $
      beta_3(b_3 - f_3(a_3)) &= f_4(a_4) - f_4(alpha_3(a_3)) \
      &= 0,
    $

    so by exactness at $B_3$ there is $b_2$ with $b_3 - f_3(a_3) = beta_2(b_2)$.
  + Since $f_2$ is surjective, $b_2 = f_2(a_2)$ for some $a_2 in A_2$.
  + Finally, by commutativity,

    $
      f_3(a_3 + alpha_2(a_2)) &= f_3(a_3) + beta_2(f_2(a_2)) \
      &= b_3,
    $

    so $b_3$ lies in $"im"(f_3)$.

  Thus $f_3$ is surjective, and the argument used only exactness, commutativity and the
  stated bijectivities. The injectivity of $f_3$ is the dual chase, obtained by
  reversing every arrow; with it, $f_3$ is an isomorphism.
]


== The 2-Category of Categories <extA-sec-2cat>

Categories, functors, and natural transformations form 0-cells, 1-cells, and
2-cells (@co2-unit-functors). Natural transformations admit both vertical
composition (between parallel functors) and horizontal composition (along
composable functors).

#dgm-img("part2-extended-extA-foundations-85") The 2-cells $alpha : F => G$ and $beta : G => H$ fill the regions between
parallel functors, and their vertical composite $beta compose alpha : F => H$ fills
the region between $F$ and $H$.

#recall("Vertical composition")[
  Vertical composition of natural transformations $alpha : F => G$ and $beta : G => H$
  between functors $upright("C") -> upright("D")$, with components
  $(beta compose alpha)_X = beta_X compose alpha_X$, is the composition of morphisms
  in the functor category of @co2-def-functor-category (introduced in @co2-sec-functor-category).
]

#definition("Horizontal composition")[
  For $alpha : F => F'$ between $F, F' : upright("C") -> upright("D")$ and
  $beta : G => G'$ between $G, G' : upright("D") -> upright("E")$, the
  _horizontal composite_ $beta ast alpha : G compose F => G' compose F'$ has
  components
  $ (beta ast alpha)_X = beta_(F' X) compose G(alpha_X) = G'(alpha_X) compose beta_(F X), $
  the equality being the naturality of $beta$ at $alpha_X$.
] <extA-def-vh-comp>

Well-definedness of the horizontal composite is thus a naturality square, and
that square is what makes the two compositions compatible:

#dgm-img("part2-extended-extA-foundations-110")

#theorem("Interchange law")[
  For $alpha : F => F'$, $alpha' : F' => F''$, $beta : G => G'$ and $beta' : G' => G''$,
  $ (beta' compose beta) ast (alpha' compose alpha) = (beta' ast alpha') compose (beta ast alpha) . $
] <extA-thm-interchange>

#proof[
  At an object $X$, the left side is
  $ beta'_(F'' X) compose beta_(F'' X) compose G(alpha'_X) compose G(alpha_X) , $
  and the right side is
  $ (beta'_(F'' X) compose G'(alpha'_X)) compose (beta_(F' X) compose G(alpha_X)) . $
  They differ only in the middle factor: the left has
  $beta_(F'' X) compose G(alpha'_X)$ and the right has
  $G'(alpha'_X) compose beta_(F' X)$, and these are equal by naturality of $beta$ at
  $alpha'_X$. Comparing components at every $X$ gives the law.
]

The vertical and horizontal data form a *2-category*: 0-cells, 1-cells, 2-cells,
the two compositions, and the interchange law, subject to the same axioms one
dimension up. Weakening the associativity and unit equations to coherent
isomorphisms gives a *bicategory*; for the 2-category of categories the strict
version is available, which is why the interchange law above is a theorem rather
than data (Riehl #("\u{00A7}")1.7).

== The Category of Elements <extA-sec-elements>

Fix a presheaf $F : upright("C")^"op" -> upright("Set")$, so that a morphism
$f : c -> c'$ induces $F(f) : F(c') -> F(c)$. This variance is fixed for the whole
section, since it is the case that pairs with the Yoneda lemma of
@co2-unit-yoneda; a covariant functor $upright("C") -> upright("Set")$ is handled by
replacing $upright("C")$ with $upright("C")^"op"$.

#definition("Category of elements")[
  The _category of elements_ $integral F$ has as objects the pairs $(c, x)$ with
  $c$ an object of $upright("C")$ and $x in F(c)$, and as morphisms
  $(c, x) -> (c', x')$ the morphisms $f : c -> c'$ with $F(f)(x') = x$. Composition
  and identities are those of $upright("C")$. The _projection_ is the functor

  $
    pi : integral F -> upright("C")
  $

  that sends $(c, x)$ to $c$ and a morphism to its underlying morphism.
] <extA-def-elements>

#dgm-img("part2-extended-extA-foundations-160") The projection forgets the element, so both vertical arrows are the same $f$;
the condition $F(f)(x') = x$ is exactly what makes the left-hand pair a morphism of
$integral F$. The projection is faithful, since a morphism of $integral F$ is
determined by its underlying morphism of $upright("C")$.

By Yoneda (@co2-unit-yoneda), natural transformations $upright("C")(-, c) => F$
correspond to elements $x in F(c)$; hence the objects of $integral F$ are the ways a
representable maps into $F$. The category of elements is, in this sense, the
category of representatives of $F$.

#theorem("A presheaf is a colimit of representables")[
  Let $upright("C")$ be locally small, $F : upright("C")^"op" -> upright("Set")$ a presheaf, and $U$ the Yoneda embedding. Then $F$ is the colimit of the composite
  $
    integral F ->^pi upright("C") \
    &->^U [upright("C")^"op", upright("Set")], quad (c, x) |-> upright("C")(-, c),
  $
  the component at $(c, x)$ being the Yoneda transformation classified by $x$.
] <extA-thm-presheaf-colimit>

#proof-sketch[
  A morphism in the category of elements from $(c, x)$ to $(c', x')$ is $f : c -> c'$ with
  $F(f)(x') = x$, and the Yoneda square of the two classified maps commutes, so the
  components form a cocone. For universality, given a cocone with apex $G$,
  evaluating its $(c, x)$-component on $"id"_c$ produces the element of $G(c)$ that
  the mediating map $F => G$ must assign to $x$, and the cocone condition makes
  this assignment natural; Yoneda's lemma then shows that the resulting
  transformation $F => G$ is the unique morphism of cocones. Riehl #("\u{00A7}")2.4 verifies
  both directions.
]

Because every presheaf $F$ is a colimit of representables indexed by $integral F$
(density of representables), any colimit-preserving functor out of the presheaf
category is determined up to unique isomorphism by its restriction to
representables.

== The Lean Formulation <extA-sec-lean>

Mathlib states the construction covariantly: `Functor.Elements` takes a covariant functor
`F : C => Type v`, its objects are pairs `<X, x>` with `x : F.obj X`, a
morphism `<X, x> --> <Y, y>` is `f : X --> Y` with `F.map f x = y`, and its projection
`Functor.Elements.pi F : F.Elements => C` forgets the element.

Care is needed when passing a presheaf `F : Cop => Type v` to `Functor.Elements`: taking
`Cop` as the source category *reverses* the direction of morphisms compared with #("\u{00A7}")3.
Indeed, a morphism `<op c', x'> --> <op c, x>` in `F.Elements` consists of an arrow
`op c' --> op c` in `Cop`---corresponding to $f : c -> c'$ in $C$---satisfying
`F.map f.op x' = x` (i.e., $F(f)(x') = x$), and `Functor.Elements.pi F` lands in `Cop`
rather than `C`. On the walking arrow $[1] = (0 -> 1)$ with the constant singleton
presheaf $F(0) = F(1) = {star}$, @extA-def-elements has the single non-identity arrow
$(0, star) -> (1, star)$ projecting to $0 -> 1$ in $[1]$, whereas `F.Elements` has the
opposite arrow `<op 1, \u{2605}> --> <op 0, \u{2605}>` projecting to `op 1 --> op 0` in $[1]^op$.
Recovering @extA-def-elements and its projection $pi : integral F -> C$ therefore
requires taking the opposite category `(F.Elements)op` together with the opposite
projection `(Functor.Elements.pi F).op : (F.Elements)op => (Cop)op` (identifying
`(Cop)op` with `C`).

#lean-source("/lean/Categories/CategoricalFoundations.lean", "extA-elements")
#lean-snippet("/lean/Categories/CategoricalFoundations.lean", "extA-elements")

The snippet records the covariant objects and morphisms, the computation rule of the
projection $pi$ on objects, and the faithfulness of $pi$. It does not prove
@extA-thm-presheaf-colimit: mathlib has the construction and the functoriality
`NatTrans.mapElements`, while the colimit statement is not formalized in this
module.

== Exercises <extA-sec-exercises>

#exercise("The other half of the five lemma")[
  Complete the abelian-group chase for @extA-lem-five by showing that $f_3$ is injective, assuming $f_1, f_2,
  f_4$ are isomorphisms and both rows are exact. At each step record whether you use
  commutativity, exactness, or bijectivity of one of the $f_i$, and check that the
  argument is the one in the text with every arrow reversed.
] <extA-exer-five-injective>

#exercise("Whiskering is natural")[
  For $alpha : F => F'$ between $F, F' : upright("C") -> upright("D")$ and a functor
  $G : upright("D") -> upright("E")$, show that the components $G(alpha_X)$ define a
  natural transformation $G alpha : G compose F => G compose F'$, and identify it as
  the horizontal composite of $alpha$ with the identity of $G$. For a functor
  $K : upright("B") -> upright("C")$, do the dual construction by precomposing $alpha$
  with $K$, and check that both agree with @extA-def-vh-comp.
] <extA-exer-whiskering>

#exercise("The elements of a representable presheaf")[
  For $F = upright("C")(-, c)$, show that its category of elements is isomorphic
  to the slice category $upright("C") slash c$: its objects are the pairs $(d, y)$ with
  $y : d -> c$, and its morphisms are the maps $f : d -> d'$ with $y' compose f = y$.
  Identify the projection with the domain functor $upright("C") slash c -> upright("C")$.
] <extA-exer-representable-elements>
