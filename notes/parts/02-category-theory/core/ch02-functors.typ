#import "/notes/common/references.typ": part-ref, note-ref
#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, remark, key-idea, prerequisites, recall, proof, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Functors and Natural Transformations <co2-unit-functors>

Chapter 1 established how objects and morphisms behave *inside* a single category. Yet mathematics constantly moves *between* different categories---sending a group to its underlying set, a set to its power set, or a finite-dimensional vector space $V$ to its double dual $V^(ast ast)$. Once we try to compare such constructions, two sharp questions arise that Chapter 1 cannot answer.

First, a finite-dimensional vector space $V$ is isomorphic to both its dual $V^*$ and its double dual $V^(ast ast)$, so inside the category of vector spaces both look like mere isomorphisms $V tilde.eq V^*$ and $V tilde.eq V^(ast ast)$. A basis gives an isomorphism with the dual, whereas evaluation gives an isomorphism with the double dual ($v |-> (phi |-> phi(v))$) without choosing a basis. What formal condition distinguishes their compatibility with linear maps? Second, the category of all finite sets and the skeleton whose objects are ${0, dots, n - 1}$ encode the same mathematics. Yet an isomorphism of categories would have to biject their objects in a way that preserves and reflects isomorphism of objects, which cannot match distinct isomorphic finite sets to the single representative of their size in the skeleton. How do we relax strict isomorphism to capture this notion of sameness?

#prerequisites[
  - *Formal Part II Core:* Categories, local smallness, and standard categories $upright("Set")$, preorders, monoids, and $upright("Grp")$ (@co2-def-category, @co2-ex-set, @co2-ex-poset, @co2-ex-monoid, @co2-ex-grp); commutative diagrams (@co2-def-commutative-diagram); isomorphisms (@co2-def-iso, @co2-prop-inverse-unique); and opposite categories (@co2-def-opposite).
  - *Formal Part I Core:* Functions, images, preimages, and bijections (#part-ref(<co4-def-image>, [Part I Chapter 4])); groups and homomorphisms (#part-ref(<co6-def-group>, [Part I Chapter 6])).
  - *Informal intuition (for motivation only):* Vector spaces, linear maps, dual spaces, determinants over commutative rings, and finite lists are used in worked examples to motivate naturality; proofs of general theorems rely only on the categorical axioms.
]

== Reading Guide <co2-sec-reading-guide>

#reading-guide((
  ([Functors and their laws], [#("\u{00A7}")1.3], [here, @co2-sec-functors]),
  ([Contravariance, hom functors, powerset], [#("\u{00A7}")1.3], [here, @co2-ex-hom-functors]),
  ([Full, faithful, essentially surjective], [#("\u{00A7}")1.3; #("\u{00A7}")1.5], [here, @co2-sec-ffes]),
  ([Natural transformations, naturality], [#("\u{00A7}")1.4], [here, @co2-sec-naturality]),
  ([Natural isomorphisms, functor categories], [#("\u{00A7}")1.4], [here, @co2-sec-functor-category]),
  ([Equivalence of categories], [#("\u{00A7}")1.5], [here, @co2-sec-equivalence]),
  ([Skeletons and strictness], [#("\u{00A7}")1.5], [here, @co2-ex-skeleton-equivalence]),
  ([The $2$-category outlook], [#("\u{00A7}")1.7], [@co2-sec-outlook]),
))

Riehl develops functors, naturality, and equivalence in #("\u{00A7}")#("\u{00A7}")1.3--1.5; the $2$-categorical language of the last row is #("\u{00A7}")1.7, treated as an outlook here.

== Functors and their laws <co2-sec-functors>

#recall("Categories and isomorphisms")[
  A category $C$ (@co2-def-category) supplies objects, morphisms $f : A -> B$, identities $1_A$, and associative composition $g compose f$ ("first $f$, then $g$"). An isomorphism $f : A -> B$ (@co2-def-iso) has a two-sided inverse $f^(-1) : B -> A$.
]

Because a category generalizes a monoid to multiple objects, a structure-preserving map between categories requires a map on objects together with compatible maps on every hom-collection.

#definition("Covariant functor")[
  Let $C$ and $D$ be categories. A (covariant) *functor* $F : C -> D$ assigns
  + to each object $A$ of $C$ an object $F A$ of $D$,
  + to each morphism $f : A -> B$ of $C$ a morphism $F f : F A -> F B$ of $D$,

  subject to the *identity* and *composition laws*:
  $
    &forall X in op("ob") C, quad F (1_X) = 1_(F X), \
    &forall X, Y, Z in op("ob") C, forall f : X -> Y, forall g : Y -> Z, \
    &quad F (g compose f) = (F g) compose (F f).
  $
] <co2-def-functor>

Both functor laws are strict equations of morphisms in $D$. Together they ensure that $F$ preserves every commutative diagram: if two paths from $A$ to $B$ in $C$ have equal composites, the identity law matches empty paths and the composition law equates the images of longer paths, so the image diagram commutes in $D$.

Why require a morphism action satisfying both laws rather than merely an assignment on objects? Assigning each group $G$ to its center $Z(G)$, for example, does *not* extend to a functor $"Grp" -> "Grp"$ by restriction: the inclusion $i : C_2 arrow.hook S_3$ sending the generator of the two-element group to a transposition $(1 thin 2)$ fails to send $Z(C_2) = C_2$ into $Z(S_3) = {e}$. Likewise, taking the dual vector space $V |-> V^*$ sends $T : V -> W$ to $T^* : W^* -> V^*$ in the *opposite* direction, violating the covariant typing $F f : F A -> F B$.

One immediate payoff of the functor laws is that every functor automatically preserves invertibility.

#proposition("Functors preserve isomorphisms")[
  Let $F : C -> D$ be a functor and $f : A -> B$ an isomorphism of $C$. Then $F f$ is an
  isomorphism of $D$, with inverse $F (f^(-1))$.
] <co2-prop-functor-preserves-iso>

#proof[
  Compute in $D$, using the functor laws and the isomorphism axioms of $f$:
  $ (F f) compose F (f^(-1)) = F (f compose f^(-1)) = F (1_B) = 1_(F B), $
  and symmetrically $F (f^(-1)) compose F f = F (1_A) = 1_(F A)$. Hence $F (f^(-1))$ is
  the inverse of $F f$.
] <co2-proof-functor-preserves-iso>

The converse fails: a functor may collapse information and turn non-isomorphisms into isomorphisms (as the trivial functor $C -> 1$ does to every arrow). Fullness and faithfulness together reflect isomorphisms (@co2-prop-ff-reflects-iso); faithfulness alone does not.

#example("Forgetful functors")[
  Write $"Grp"$ for the category of groups and group homomorphisms and $"Mon"$ for the
  category of monoids and monoid homomorphisms. Both have forgetful functors to $"Set"$,
  $U : "Grp" -> "Set"$ and $U : "Mon" -> "Set"$, sending a group or monoid to its
  underlying set and a homomorphism to its underlying function. The functor laws are the
  statements that the identity homomorphism has the identity underlying function and that the
  underlying function of $g compose f$ is the composite of the underlying functions, which
  holds by the definition of the concrete category structures.
] <co2-ex-forgetful>

#example("Hom functors")[
  Let $C$ be a locally small category, so that each $op("Hom")_C (A, B)$ is a set. Fixing
  $A$, the *covariant hom functor*
  $ op("Hom")_C (A, -) : C -> "Set", quad B mapsto op("Hom")_C (A, B), quad (f : B -> C) mapsto (f compose -) $
  sends $f$ to the post-composition function $g mapsto f compose g$. Fixing $B$ instead
  gives the *contravariant hom functor*
  $ op("Hom")_C (-, B) : C^op -> "Set", quad A mapsto op("Hom")_C (A, B), quad (f : A -> C) mapsto (- compose f), $
  sending $f$ to pre-composition. Both satisfy the functor laws since composition is
  associative and unital; the contravariant one *reverses* $f$, which is recorded by
  writing its domain as $C^op$.
] <co2-ex-hom-functors>

#example("Powerset functors")[
  On $"Set"$, the assignment $P (X) = cal(P) (X)$ extends to a covariant functor
  $P : "Set" -> "Set"$ by direct image, $P (f) (S) = {f (x) | x in S}$, and to a contravariant
  functor $P^op : "Set"^op -> "Set"$ by inverse image, $P^op (f) (T) = f^(-1) (T)$.
  Direct image commutes with identities and composition, and inverse image satisfies
  $(g compose f)^(-1) (U) = f^(-1) (g^(-1) (U))$, giving a contravariant functor.
  @co2-exer-hom-powerset shows that $P^op$ is representable and proves that the covariant
  powerset functor is not represented by $op("Hom")_"Set" (2, -)$.
] <co2-ex-powerset-functors>

The contravariant hom and powerset functors motivate formalizing arrow-reversing functors via the opposite category of @co2-def-opposite.

#definition("Contravariant functor; variance")[
  A *contravariant functor* $F : C -> D$ is by definition a functor $C^op -> D$, equivalently
  a covariant functor $C -> D^op$. Concretely, $F$ sends each object $X$ of $C$ to $F X$ in $D$
  and each morphism $f : X -> Y$ to $F f : F Y -> F X$, satisfying
  $
    &forall X in op("ob") C, quad F (1_X) = 1_(F X), \
    &forall X, Y, Z in op("ob") C, forall f : X -> Y, forall g : Y -> Z, \
    &quad F (g compose f) = (F f) compose (F g).
  $

  *Convention.* In these notes "functor" means covariant functor unless the word
  "contravariant" is used, and the variance of a functor is stated every time it matters,
  since the direction of the arrow is part of the data.
] <co2-def-contravariant-functor>

Composition of two contravariant functors is covariant, since reversing arrows twice restores the original direction; this is just the composition rule below read in $C^op$, and it is why one writes $C^op$ rather than inventing separate laws for "reverse functors."

#definition("Composition of functors")[
  Given functors $F : C -> D$ and $G : D -> E$, the *composite* $G compose F : C -> E$
  sends an object $A$ to $G (F A)$ and a morphism $f$ to $G (F f)$. The identity functor
  $1_C : C -> C$ sends every object and morphism to itself. The functor laws for the
  composite follow from the functor laws of the factors by substitution:
  $ (G compose F) (1_A) = G (1_(F A)) = 1_(G (F A)) $
  and
  $ (G compose F) (g compose f) = G ((F g) compose (F f)) = (G (F g)) compose (G (F f)) . $
] <co2-def-functor-composition>

Composition of functors is associative and unital *definitionally*: $(H compose G) compose F$ and
$H compose (G compose F)$ agree on objects and morphisms by definition, and likewise
$F compose 1_C = F = 1_D compose F$. Hence categories and functors form a category $"Cat"$
(at a fixed universe level, since a category may have a proper class of objects).
Natural transformations add morphisms between parallel functors, making $"Cat"$ a
$2$-category (@co2-sec-outlook).

== Full, faithful and essentially surjective functors <co2-sec-ffes>

The functor laws constrain how $F$ acts on identities and composites, not whether each map
$op("Hom")_C (A, B) -> op("Hom")_D (F A, F B)$ is injective or surjective, nor which objects
of $D$ lie in its essential image. The properties below isolate those conditions and
characterize equivalences of categories in @co2-thm-equivalence-characterization.

#definition("Faithful, full, essentially surjective")[
  Let $F : C -> D$ be a functor.
  - $F$ is *faithful* if for all objects $A, B$ of $C$ the hom-map
    $op("Hom")_C (A, B) -> op("Hom")_D (F A, F B)$, $f mapsto F f$, is injective;
    *full* if each such map is surjective; and *fully faithful* if it is both
    full and faithful (each hom-map is bijective):
    $
      F "is faithful" &<=> forall A, B in op("ob") C, forall f, g : A -> B, \
        &quad (F f = F g ==> f = g), \
      F "is full" &<=> forall A, B in op("ob") C, forall h : F A -> F B, \
        &quad exists f : A -> B, (F f = h), \
      F "is fully faithful" &<=> forall A, B in op("ob") C, forall h : F A -> F B, \
        &quad exists! f : A -> B, (F f = h).
    $
  - $F$ is *essentially surjective* if every object $X$ of $D$ is isomorphic to $F A$ for
    some object $A$ of $C$:
    $
      &F "is essentially surjective" \
      &quad <=> forall X in op("ob") D, exists A in op("ob") C, (F A tilde.eq X).
    $
] <co2-def-ffes>

Be careful not to confuse *faithful* with "injective on objects": a faithful functor can send two distinct objects to the same object (or to isomorphic objects), as long as it never collapses two distinct morphisms sharing the same domain and codomain.

#example("Faithful but not full; full but not essentially surjective; why fullness matters")[
  - *Faithful, neither full nor essentially surjective:* The forgetful functor $U : "Grp" -> "Set"$ of @co2-ex-forgetful is faithful: a group homomorphism is determined by its underlying function, so equal images under $U$ are equal homomorphisms. It is not full: the function $n mapsto n + 1$ on $ZZ$ does not preserve the identity, so it is not in the image of $U$. It is not essentially surjective either, since the empty set cannot carry a group.
  - *Fully faithful, not essentially surjective:* The inclusion of the full subcategory of sets of cardinality $<= 1$ into $"Set"$ has bijective hom-functions, since its hom-sets are the hom-sets of $"Set"$, yet no two-element set is isomorphic to an object of the subcategory.
  - *Faithfulness alone does not reflect isomorphisms:* Let $B NN$ and $B ZZ$ be the one-object categories of the additive monoids $(NN, +, 0)$ and $(ZZ, +, 0)$ (@co2-ex-monoid). The inclusion $I : B NN -> B ZZ$ is faithful because $NN subset.eq ZZ$, yet $I(1) = 1$ is invertible in $B ZZ$ (with inverse $-1$) even though $1$ has no inverse in $B NN$.
] <co2-ex-ffes-example>

When a functor is *both* full and faithful, however, any inverse in $D$ pulls back uniquely to an inverse in $C$.

#proposition("Fully faithful functors reflect isomorphisms")[
  Let $F : C -> D$ be fully faithful and let $f : A -> B$ be a morphism of $C$ such that
  $F f$ is an isomorphism. Then $f$ is an isomorphism.
] <co2-prop-ff-reflects-iso>

#proof[
  Let $g : F B -> F A$ be an inverse of $F f$. Since $F$ is full, $g = F h$ for some
  $h : B -> A$. Then the inverse equations are

  $
    F (h compose f) &= (F h) compose (F f) \
    &= 1_(F A) = F (1_A), \
    F (f compose h) &= 1_(F B) \
    &= F (1_B).
  $

  Since $F$ is faithful, $h compose f = 1_A$ and
  $f compose h = 1_B$, so $f$ is an isomorphism with inverse $h$.
] <co2-proof-ff-reflects-iso>

== Natural transformations <co2-sec-naturality>

Returning to the opening question about double duals, how do we capture when a family of morphisms $eta_A : F A -> G A$ indexed by the objects of $C$ is *coherent*---compatible with every morphism in $C$ rather than merely defined at each object? Requiring the naturality square below to commute for every $f : A -> B$ forces the components to interlock with the functorial actions of $F$ and $G$.

#definition("Natural transformation, component, naturality square")[
  Let $F, G : C -> D$ be functors. A *natural transformation* $eta : F -> G$ assigns to
  each object $A$ of $C$ a morphism $eta_A : F A -> G A$ of $D$, its *component* at $A$,
  such that the *naturality square* commutes for every morphism in $C$:
  $
    forall A, B in op("ob") C, forall f : A -> B, quad G f compose eta_A = eta_B compose F f.
  $
  When this holds, $eta$ is said to be *natural* in $A$. The identity natural
  transformation $1_F : F -> F$ has components $1_(F A)$.
] <co2-def-natural-transformation>

#dgm-img("part2-core-unit02-functors-209")

Because $G f compose eta_A = eta_B compose F f$ must hold for every morphism $f : A -> B$
of $C$, naturality is a condition per morphism of $C$, not per object. For a commutative
square in $C$,

#dgm-img("part2-core-unit02-functors-223")

applying $F$ to this square gives the square in $D$ with vertices $F A, F B, F C, F D$ and
edges $F f, F g, F h, F k$, which commutes whenever the original does; a natural
transformation $eta : F -> G$ then links the $F$-square and the $G$-square componentwise.

#example("The determinant is a natural transformation")[
  Let $"CRing"$ be the category of commutative unital rings and unital ring homomorphisms, and
  $"Grp"$ the category of groups. For $n >= 1$ write
  $ "GL"_n : "CRing" -> "Grp", quad R mapsto "GL"_n (R) $
  for the functor sending a ring to the group of invertible $n times n$ matrices over it and
  a homomorphism $phi : R -> S$ to entrywise application, and
  $ (-)^(times) : "CRing" -> "Grp", quad R mapsto R^(times) $
  for the functor sending a
  ring to its group of units. The determinant is a family of group homomorphisms
  $det_R : "GL"_n (R) -> R^(times)$. Naturality is exactly the identity
  $det (phi (A)) = phi (det A)$ for $A in "GL"_n (R)$: a ring homomorphism commutes with
  the determinant. This is not an accident of the formula: $det$ is a polynomial with
  integer coefficients in the matrix entries, so it is transported by every homomorphism,
  whereas a non-polynomial construction, such as choosing an eigenvalue, would not even be
  defined inside a general ring $R$ let alone natural.
] <co2-ex-determinant>

#example("List reversal")[
  On $"Set"$, let $L (X)$ be the set of finite lists of elements of $X$, and let
  $L (f) : L (X) -> L (Y)$ map a list entrywise, $L (f) ([x_1, dots, x_n]) = [f (x_1), dots,
  f (x_n)]$. This is a functor. Reversal $op("rev")_X : L (X) -> L (X)$ is natural, because
  $ op("rev") (L (f) (ell)) = op("rev") [f (x_1), dots, f (x_n)] = [f (x_n), dots, f (x_1)]
  = L (f) (op("rev") (ell)). $
  Thus $op("rev") : L -> L$ is a natural transformation from the list functor to itself. By
  contrast there is no natural transformation $L -> 1_("Set")$ (a choice of "first element"
  for every list) because the empty list has no element: the component at $emptyset$ would
  have to be a function $L (emptyset) -> emptyset$ defined at $[]$, which does not exist.
] <co2-ex-list-reverse>

Even when every component $eta_A : F A -> G A$ exists and is an isomorphism, naturality can still fail if those isomorphisms depend on arbitrary choices---precisely answering our opening puzzle about $V tilde.eq V^*$ versus $V tilde.eq V^(ast ast)$.

#example("Basis choices fail naturality; double-dual evaluation passes")[
  Restrict to the groupoid $"FinVect"^(op("iso"))_RR$ of finite-dimensional real vector spaces and linear *isomorphisms* (so the contravariant dual $V |-> V^*$ becomes covariant via $T |-> (T^*)^(-1)$). Pick a basis isomorphism $beta_V : V -> V^*$ for each space $V$; on $V = RR^2$ with standard basis $e_1, e_2$, take $beta_(RR^2)(x_1 e_1 + x_2 e_2) = x_1 e_1^* + x_2 e_2^*$. Test naturality at the shear map $T(e_1) = e_1, T(e_2) = e_1 + e_2$, whose matrix in the standard basis is $mat(1, 1; 0, 1)$. In the dual basis, $(T^*)^(-1)$ has inverse-transpose matrix $mat(1, 0; -1, 1)$, so
  $ ((T^*)^(-1) compose beta_(RR^2))(e_2) = e_2^* != e_1^* + e_2^* = (beta_(RR^2) compose T)(e_2). $
  Naturality fails! By contrast, for $op("ev")_V : V -> V^(ast ast)$ defined by $op("ev")_V (v)(phi) = phi(v)$, every linear map $T : V -> W$ satisfies $(T^(ast ast)(op("ev")_V (v)))(phi) = phi(T v) = op("ev")_W (T v)(phi)$ without choosing any basis.
] <co2-ex-naturality-counterexample>

Components of a natural transformation need not be invertible; when they are, the transformation is an isomorphism in the category of functors.

#definition("Natural isomorphism")[
  A natural transformation $eta : F -> G$ is a *natural isomorphism*, written
  $eta : F tilde.eq G$ (or $F tilde.eq G$), if every component $eta_A$ is an isomorphism in $D$
  (equivalently, $eta$ is an isomorphism in the functor category $[C, D]$ of
  @co2-sec-functor-category):
  $
    eta "is a natural isomorphism" quad <=> quad forall A in op("ob") C, (eta_A "is an isomorphism in" D).
  $
] <co2-def-natural-isomorphism>

It is a small miracle that inverting each component separately automatically yields a *natural* inverse family, so being a natural isomorphism requires no extra coherence hypothesis on $(eta_A^(-1))_A$.

#proposition("Natural isomorphisms are the pointwise isomorphisms")[
  A natural transformation $eta : F -> G$ is a natural isomorphism if and only if every
  component $eta_A$ is an isomorphism. Moreover, if every $eta_A$ is invertible then the
  inverse family $(eta_A^(-1))_A$ is automatically natural, hence the inverse of $eta$ in
  the functor category.
] <co2-prop-natural-iso-components>

#proof[
  The first assertion is the definition. For the second, fix $f : A -> B$ in $C$. From
  $G f compose eta_A = eta_B compose F f$ compose with $eta_A^(-1)$ on the right and
  $eta_B^(-1)$ on the left, using the isomorphism axioms:
  $ eta_B^(-1) compose G f = F f compose eta_A^(-1). $
  This is the naturality square for $eta^(-1) : G -> F$ at $f$.
] <co2-proof-natural-iso-components>

#example("The double dual")[
  Let $k$ be a field and $"Vect"_k$ the category of $k$-vector spaces. The assignment

  $
    V mapsto V^(ast ast) = op("Hom")_k (op("Hom")_k (V, k), k)
  $

  with $T mapsto T^(ast ast)$,
  is a functor; evaluation $v mapsto (phi mapsto phi (v))$ is a natural transformation from
  the identity functor to it. Naturality at $T : V -> W$ is the identity
  $T^(ast ast) (op("ev")_V (v)) = op("ev")_W (T v)$, which holds because both sides send
  $phi in W^(ast)$ to $phi (T v)$. In finite dimension the components are invertible, so this
  is a natural isomorphism $1 tilde.eq (-)^(ast ast)$; in infinite dimension evaluation is
  injective but not surjective, so the transformation is natural without being an
  isomorphism. Thus naturality of a transformation does not imply invertibility of its
  components.
] <co2-ex-double-dual>

The Lean module checks these definitions in a concrete case on `Type u`, where a
morphism is a wrapped function: it builds the functor $X mapsto X times "Bool"$, verifies
the identity laws for functor composition, checks that $x mapsto (x, "true")$ is natural
both as an equation of morphisms and at the level of elements, and verifies that composing it
with the projection $X times "Bool" -> X$ yields the identity transformation.

#lean-source("/lean/Categories/Functors.lean", "co2-functors")
#lean-snippet("/lean/Categories/Functors.lean", "co2-functors")

The statement "$F tilde.eq G$" of @co2-ex-double-dual corresponds in Lean to an `Iso` of the
functor category, written `F ~= G`; mathlib has no separate type of natural isomorphisms.

== Natural isomorphisms and the functor category <co2-sec-functor-category>

Natural transformations between $F, G : C -> D$ can themselves be composed vertically: given
$eta : F -> G$ and $theta : G -> H$, the composite $theta compose eta$ has components
$theta_A compose eta_A$, and it is natural because pasting the two naturality squares for $eta$ and $theta$ at $f : A -> B$ gives
$ H f compose theta_A compose eta_A = theta_B compose G f compose eta_A = theta_B compose eta_B compose F f. $
With this composition and the identity transformations $1_F$, functors $C -> D$ and natural transformations between them form a category.

#definition("Functor category")[
  For categories $C$ and $D$, the *functor category* $[C, D]$ has as objects the functors
  $C -> D$, as morphisms the natural transformations between them, composition given
  componentwise, and identities the identity natural transformations. The axioms follow from
  those of $D$, applied at each object of $C$. These data form a category in a universe
  large enough to contain the collections of objects and arrows of $C$ and $D$. If $C$ is
  small and $D$ is locally small, then $[C, D]$ is locally small at the same level:
  its hom-collections are subsets of small products of the component hom-sets. In general
  $[C, D]$ need not be locally small at that level.
] <co2-def-functor-category>

Viewing mathematical structures as functors out of a small indexing category turns "equivariant maps" or "commutative squares" into morphisms in $[C, D]$.

#example("Group actions and arrow categories as functor categories")[
  - Let $B M$ be the one-object category of a monoid $M$ (@co2-ex-monoid). A functor $F : B M -> "Set"$ picks a set $X = F(star)$ together with a map $F(m) : X -> X$ for each $m in M$ satisfying $F(e) = 1_X$ and $F(m n) = F(m) compose F(n)$---precisely a left $M$-action on $X$. A natural transformation $eta : F -> F'$ is a map $eta_star : X -> X'$ satisfying $eta_star (m dot x) = m dot eta_star (x)$ for all $m in M$, i.e., an equivariant map. For a group $G$, $[B G, "Set"]$ is the category of $G$-sets.
  - Let $I$ be the arrow category with two objects $0, 1$ and one non-identity arrow $u : 0 -> 1$. An object $T : I -> D$ of $[I, D]$ is determined by the morphism $T(u) : T(0) -> T(1)$ in $D$, and a morphism in $[I, D]$ is a commutative square in $D$.
] <co2-ex-functor-categories>

== Equivalence of categories <co2-sec-equivalence>

Composition of functors is strict, so an isomorphism of categories would be a pair of
functors whose composites are *equal* to the identities. As noted in the opening problem,
the passage from finite sets to their cardinalities cannot be inverted strictly, yet it
loses no categorical structure. *Equivalence* replaces strict equality of composites with
natural isomorphism.

#definition("Equivalence of categories")[
  An *equivalence of categories* is a functor $F : C -> D$ for which there exist a
  *quasi-inverse* functor $G : D -> C$ and natural isomorphisms $eta$ (the *unit*) and
  $epsilon$ (the *counit*) relating the composites to the identity functors:
  $
    exists G : D -> C, exists eta : 1_C tilde.eq G compose F, exists epsilon : F compose G tilde.eq 1_D.
  $
  One then says that $C$ and $D$ are *equivalent*, written $C tilde.equiv D$.
] <co2-def-equivalence>

#dgm-img("part2-core-unit02-functors-355")

The vertical arrows at $C$ compare $1_C$ with $G compose F$ via $eta$, and those at $D$
compare $F compose G$ with $1_D$ via $epsilon$.

Guessing a quasi-inverse $G$ and checking natural isomorphisms $eta$ and $epsilon$ directly can be cumbersome. The characterization below reduces equivalence to three properties of $F$ alone. Notice its reverse implication picks a representative $G X$ and an isomorphism $F (G X) tilde.eq X$ for every object $X$ of $D$: when $C$ and $D$ are small, the axiom of choice provides these choices; if either has a proper class of objects, a corresponding class-choice principle is used.

#theorem("Characterization of equivalences")[
  A functor $F : C -> D$ is an equivalence of categories if and only if it is fully
  faithful and essentially surjective.
] <co2-thm-equivalence-characterization>

*Proof strategy.* In the forward direction, the isomorphism components $epsilon_X$ supply essential surjectivity immediately, naturality of $eta$ proves faithfulness by cancellation, and for fullness the naive lift $f_0 = eta_B^(-1) compose G(h) compose eta_A$ evaluates under $F$ to the conjugate $u_B^(-1) compose h compose u_A$ with $u_A = epsilon_(F A) compose F(eta_A)$, so replacing $h$ by $u_B compose h compose u_A^(-1)$ cancels the conjugation. Conversely, essential surjectivity chooses object preimages $G X$ and isomorphisms $epsilon_X : F(G X) tilde.eq X$, full faithfulness lifts morphisms across $F$ to define $G$ and builds $eta_A$ from $epsilon_(F A)^(-1)$, and faithfulness turns every $F$-checked diagram into a strict identity in $C$.

#proof[
  ($arrow.r.double$) Let $G : D -> C$ be a quasi-inverse with natural isomorphisms
  $eta : 1_C tilde.eq G compose F$ and $epsilon : F compose G tilde.eq 1_D$.

  *Essentially surjective.* For every object $X$ of $D$, the component
  $epsilon_X : F (G X) -> X$ is an isomorphism, so $X tilde.eq F (G X)$.

  *Faithful.* Suppose $f, g : A -> B$ in $C$ satisfy $F f = F g$. Applying $G$ gives
  $G (F f) = G (F g)$. Naturality of $eta$ at $f$ and $g$ yields
  $ eta_B compose f = G (F f) compose eta_A = G (F g) compose eta_A = eta_B compose g. $
  Composing on the left with $eta_B^(-1)$ cancels $eta_B$ and leaves $f = g$.

  *Full.* Given $h : F A -> F B$, try the natural candidate lift
  $ f_0 = eta_B^(-1) compose G(h) compose eta_A : A -> B. $
  For each object $X$ of $C$, set $u_X := epsilon_(F X) compose F(eta_X) : F X -> F X$; since $F$ preserves isomorphisms (@co2-prop-functor-preserves-iso), $u_X$ is a composite of two isomorphisms and hence invertible, with $u_X^(-1) = F(eta_X^(-1)) compose epsilon_(F X)^(-1)$. For any morphism $k : F A -> F B$, naturality of $epsilon$ at $k$ gives $epsilon_(F B) compose F(G(k)) = k compose epsilon_(F A)$, so $F(G(k)) = epsilon_(F B)^(-1) compose k compose epsilon_(F A)$, and applying $F$ yields
  $
    F(eta_B^(-1) compose G(k) compose eta_A)
      &= F(eta_B^(-1)) compose F(G(k)) compose F(eta_A) \
      &= F(eta_B^(-1)) compose epsilon_(F B)^(-1) compose k compose epsilon_(F A) compose F(eta_A) = u_B^(-1) compose k compose u_A.
  $
  At $k = h$, our first attempt therefore gives $F(f_0) = u_B^(-1) compose h compose u_A$, which need not equal $h$, since @co2-def-equivalence does not assume the triangle identity $epsilon_(F X) compose F(eta_X) = 1_(F X)$. However, because $u_A$ and $u_B$ are invertible, we can pre-compensate by setting $tilde(h) := u_B compose h compose u_A^(-1) : F A -> F B$ and
  $ f := eta_B^(-1) compose G(tilde(h)) compose eta_A : A -> B. $
  Applying the exact same computation at $k = tilde(h)$ cancels the outer conjugations:
  $
    F(f) &= u_B^(-1) compose tilde(h) compose u_A \
      &= u_B^(-1) compose (u_B compose h compose u_A^(-1)) compose u_A = h.
  $

  ($arrow.l.double$) Assume $F$ is fully faithful and essentially surjective. By the choice
  principle noted above, choose for each $X$ of $D$ an object $G X$ of $C$ and an
  isomorphism $epsilon_X : F (G X) -> X$.

  *Action of $G$ on morphisms and functoriality.* For each $g : X -> Y$ in $D$, the map
  $op("Hom")_C (G X, G Y) -> op("Hom")_D (F (G X), F (G Y))$ is bijective, so there is a
  unique morphism $G g : G X -> G Y$ in $C$ satisfying
  $ F (G g) = epsilon_Y^(-1) compose g compose epsilon_X, $
  or equivalently $epsilon_Y compose F (G g) = g compose epsilon_X$. Because
  $F (G 1_X) = epsilon_X^(-1) compose 1_X compose epsilon_X = 1_(F (G X)) = F (1_(G X))$,
  faithfulness of $F$ gives $G 1_X = 1_(G X)$. Similarly, for $g : X -> Y$ and $h : Y -> Z$,
  $
    F (G (h compose g)) &= epsilon_Z^(-1) compose h compose g compose epsilon_X \
    &= (epsilon_Z^(-1) compose h compose epsilon_Y) compose (epsilon_Y^(-1) compose g compose epsilon_X) \
    &= F (G h) compose F (G g) = F (G h compose G g),
  $
  so faithfulness gives $G (h compose g) = G h compose G g$. Thus $G : D -> C$ is a functor,
  and the defining relation $epsilon_Y compose F (G g) = g compose epsilon_X$ states precisely
  that $epsilon : F compose G tilde.eq 1_D$ is a natural isomorphism.

  *Construction and naturality of $eta$.* For each $A$ in $C$,
  $epsilon_(F A)^(-1) : F A -> F (G (F A))$ is an isomorphism in $D$. By full faithfulness
  there is a unique morphism $eta_A : A -> G (F A)$ in $C$ with $F (eta_A) = epsilon_(F A)^(-1)$,
  and by @co2-prop-ff-reflects-iso every $eta_A$ is an isomorphism. To verify naturality of
  $eta$ at $f : A -> B$ in $C$, apply $F$ to both composites:
  $
    F (G (F f) compose eta_A) &= F (G (F f)) compose F (eta_A) \
    &= (epsilon_(F B)^(-1) compose F f compose epsilon_(F A)) compose epsilon_(F A)^(-1) \
    &= epsilon_(F B)^(-1) compose F f = F (eta_B) compose F f = F (eta_B compose f).
  $
  Because $F$ is faithful, $G (F f) compose eta_A = eta_B compose f$. Hence $eta : 1_C tilde.eq G compose F$
  is a natural isomorphism, completing the equivalence (compare Riehl #("\u{00A7}")1.5).
] <co2-proof-equivalence-characterization>

#remark("Equivalence versus isomorphism")[
  Every isomorphism of categories is an equivalence, witnessed by identity natural
  transformations for $eta$ and $epsilon$. The converse fails because an isomorphism of
  categories requires a bijection on objects, whereas an equivalence only needs to hit
  every isomorphism class of objects.
]

#example("The skeleton of finite sets: an equivalence that is not an isomorphism")[
  Let $"FinSet"$ be the category of finite sets and all functions between them, and let
  $"Sk"$ be the category whose objects are the natural numbers and whose morphisms
  $n -> m$ are the functions $op("Fin") (n) -> op("Fin") (m)$, where $op("Fin") (n)$ is the
  $n$-element set ${0, dots, n - 1}$ and $op("Fin") (0) = emptyset$; composition is
  composition of functions. Define
  $ I : "Sk" -> "FinSet", quad I (n) = op("Fin") (n), quad I (f) = f . $

  *$I$ is fully faithful.* Its action on hom-sets is the map

  $
    op("Hom")_"Sk" (n, m) -> op("Hom")_"FinSet" (op("Fin") n, op("Fin") m),
  $

  which is the identity on the underlying set of functions, hence bijective.

  *$I$ is essentially surjective.* Every finite set $X$ is in bijection with
  $op("Fin") (n)$, where $n$ is its cardinality, and that bijection is an isomorphism in
  $"FinSet"$ because all functions are morphisms. Hence $X tilde.eq I (n)$.

  *$I$ is an equivalence.* By @co2-thm-equivalence-characterization.

  *$I$ is not an isomorphism of categories.* Suppose there were a functor
  $J : "FinSet" -> "Sk"$ with $I compose J = 1_"FinSet"$. Then for every finite set $X$ one
  would have $I (J X) = X$, that is, $op("Fin") (J X) = X$ strictly. Taking any $2$-element
  set $X = {a, b}$ distinct from ${0, 1}$ (such as the type `Bool` with inhabitants `true` and
  `false`) contradicts this: every object in the image of $I$ is of the form
  $op("Fin") (n) = {0, dots, n - 1}$, so $I$ fails to be surjective on objects---it hits only
  one set of each cardinality---and no such $J$ can exist. Hence $I$ is an equivalence that
  is not an isomorphism.
] <co2-ex-skeleton-equivalence>

#proposition("Equivalences that are bijective on objects are isomorphisms")[
  Let $F : C -> D$ be an equivalence which is bijective on objects (every object of $D$ is
  $F A$ for a unique object $A$ of $C$). Then $F$ is an isomorphism of categories.
] <co2-prop-equivalence-bijective>

#proof[
  Define $G : D -> C$ on objects as the inverse of $F$ on objects, so that $G (F A) = A$ and
  $F (G X) = X$ hold strictly. By @co2-thm-equivalence-characterization, $F$ is fully faithful,
  so each function $op("Hom")_C (G X, G Y) -> op("Hom")_D (X, Y)$, $f |-> F f$, is a bijection.
  Define $G$ on morphisms as its inverse, so $F (G g) = g$ for every $g : X -> Y$ in $D$.
  Then $F (G 1_X) = 1_X = F (1_(G X))$, and for composable $g : X -> Y$ and $h : Y -> Z$,
  $
    F (G (h compose g)) &= h compose g \
    &= F (G h) compose F (G g) = F (G h compose G g),
  $
  so faithfulness of $F$ yields the functor laws for $G$. On objects $G (F A) = A$ and
  $F (G X) = X$; on morphisms $F (G (F f)) = F f$ gives $G (F f) = f$ by faithfulness, and
  $F (G g) = g$ holds by definition. Thus $G compose F = 1_C$ and $F compose G = 1_D$ strictly
  (Riehl #("\u{00A7}")1.5).
] <co2-proof-equivalence-bijective>

== Outlook: representable functors <co2-sec-outlook>

The contravariant powerset functor of @co2-ex-powerset-functors is naturally isomorphic to
$op("Hom")_"Set" (-, 2)$: for a set $X$, a function $X -> 2$ is the same thing as a subset of
$X$. This is a concrete instance of the Yoneda lemma. By contrast, the covariant direct-image
powerset functor is not represented by $op("Hom")_"Set" (2, -)$, as @co2-exer-hom-powerset shows.
The Yoneda lemma characterizes natural transformations out of any hom functor: for a locally
small category $C$, an object $A$, and a functor $F : C -> "Set"$, the natural transformations
$op("Hom")_C (A, -) -> F$ are in bijection with the elements of $F A$, so the behavior of a
represented functor is controlled by a single universal element (@co2-unit-yoneda). Likewise,
the unit and counit of @co2-def-equivalence generalize in @co2-unit-adjunctions to an adjunction,
where $eta$ and $epsilon$ are no longer required to be invertible. Readers seeking optional
material beyond the Core on universe sizes, diagram chases, and the $2$-category of categories
may consult #note-ref(<extA-further-foundations>, [Extended Note A]).

Both opening questions are now resolved: naturality tests the compatibility of a family of maps with every morphism of the domain category, and equivalence relaxes strict object bijection to full faithfulness plus essential surjectivity---precisely the interface exported to the Yoneda lemma in @co2-unit-yoneda.

#key-idea[
  *Functors* translate objects and morphisms across categories while preserving identities and composition; *natural transformations* compare parallel functors coherently via commuting squares at every morphism; and an *equivalence of categories*---characterized intrinsically as a fully faithful and essentially surjective functor---identifies categories up to isomorphism of objects rather than strict equality.
]

== Exercises <co2-sec-exercises-functors>

#exercise("Functor laws and preservation (foundational)")[
  (a) Verify that $U : "Mon" -> "Set"$ satisfies both functor laws.
  (b) Show that the covariant and contravariant powerset functors of
  @co2-ex-powerset-functors satisfy the corresponding functor laws.
  (c) Show that a functor preserves retractions: if $r compose s = 1$ then $F r compose F s = 1$.
  (d) Give a functor that is not faithful and one that is not full.
] <co2-exer-functor-laws>

#exercise("Hom functors and the powerset")[
  Regard $2 = {0, 1}$ as an object of $"Set"$.
  (a) Show that the covariant powerset functor is not naturally isomorphic to
  $op("Hom")_"Set" (2, -)$ by comparing their values at the empty set.
  (b) Show that $op("Hom")_"Set" (X, 2) tilde.eq cal(P) (X)$ naturally in $X$, so the
  contravariant powerset functor is naturally isomorphic to $op("Hom")_"Set" (-, 2)$.
  (c) Explain why (b) is an instance of the phenomenon behind the Yoneda lemma
  (@co2-sec-outlook), and why the variance in (a) matters.
] <co2-exer-hom-powerset>

#exercise("Naturality of list operations")[
  Let $L : "Set" -> "Set"$ be the list functor of @co2-ex-list-reverse.
  (a) Show that $op("rev") : L -> L$ is natural.
  (b) Define $op("length")_X : L (X) -> NN$ and show that it is natural, as a transformation $L -> Delta_NN$.
  (c) Show that "first element" is not natural as a transformation $L -> 1_"Set"$: there is
  no component at the empty set.
  (d) Show that $op("head") : L -> "Option"$, sending $[]$ to $op("none")$ and $[x, dots]$ to
  $op("some") (x)$, is natural for the evident functor structure on $"Option"$, and explain why the
  failure in (c) disappears.
] <co2-exer-list-naturality>

#exercise("The characterization of equivalences")[
  (a) Show that $"Grp" -> "Set"$ is faithful, not full, and not essentially surjective.
  (b) Show that $"Sk" -> "FinSet"$ (@co2-ex-skeleton-equivalence) is fully faithful and
  essentially surjective, hence an equivalence.
  (c) Give a faithful functor that is not full.
] <co2-exer-equivalence>

#exercise("Equivalence, isomorphism and strictness")[
  (a) Show that an isomorphism of categories is an equivalence. (b) Prove
  @co2-prop-equivalence-bijective. (c) Is $"FinSet"$ isomorphic to its skeleton $"Sk"$?
] <co2-exer-strictness>
