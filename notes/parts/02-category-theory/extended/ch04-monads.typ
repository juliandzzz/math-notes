#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Monads and Their Algebras <extD-monads>

A monad is what a category remembers about an adjunction once the other
category is forgotten: the composite functor $T = G F$, the unit, and the
multiplication built from the counit. Monads encode algebraic structures
(monoids, groups, modules, algebras for a theory),
computational effects (state, exceptions, nondeterminism) and closure
operators. Conversely, a monad can be resolved into an adjunction in two
canonical ways --- the Kleisli category, which is initial among resolutions, and
the Eilenberg--Moore category of algebras, which is terminal.

These notes summarize Riehl Chapter 5 with full hypotheses, proving directly
that every adjunction induces a monad and giving proof sketches for the
remaining results.

== Reading Guide

#reading-guide((
  ([Monads and their axioms], [#("\u{00A7}")5.1], [@extD-sec-monads]),
  ([Monads induced by adjunctions], [#("\u{00A7}")5.1], [@extD-sec-monads]),
  ([Eilenberg--Moore algebras and the Kleisli category], [#("\u{00A7}")5.2], [@extD-sec-algebras]),
  ([Monadic functors and the monadicity theorem], [#("\u{00A7}")5.3], [@extD-sec-monadic]),
  ([Canonical presentations; recognizing categories of algebras],
    [#("\u{00A7}")5.4; #("\u{00A7}")5.5], [@extD-sec-recognition]),
  ([Limits and colimits of algebras], [#("\u{00A7}")5.6], [@extD-sec-limits]),
))

== Monads and the Monads Induced by Adjunctions <extD-sec-monads>

#definition("Monad")[
  A _monad_ on a category $C$ is a functor $T : C -> C$ together with natural
  transformations $eta : id_C -> T$ (the _unit_) and $mu : T compose T -> T$
  (the _multiplication_), subject to the three axioms
  $
    mu compose T eta &= id_T, &quad mu compose eta T &= id_T, &quad
    mu compose T mu &= mu compose mu T,
  $
  where $T eta$, $eta T$, $T mu$ and $mu T$ denote the whiskerings of $eta$
  and $mu$ by $T$. The first two are the _unit axioms_ and the third is the
  _associativity axiom_.
] <extD-def-monad>

In the endofunctor category $[C, C]$ with composition as product, these three
equations exhibit $(T, mu, eta)$ as a monoid object:

#dgm-img("part2-extended-extD-monads-54")

#dgm-img("part2-extended-extD-monads-63")

#proposition("The monad of an adjunction")[
  Let $F : C -> D$ be left adjoint to $G : D -> C$, with unit
  $eta : id_C -> G F$ and counit $epsilon : F G -> id_D$. Set $T = G F$,
  $mu = G epsilon F : T compose T -> T$. Then $(T, eta, mu)$ is a monad on $C$.
] <extD-prop-induced-monad>

#proof[
  We check naturality by whiskering, deduce both unit laws from the triangle
  identities, and derive associativity from the naturality of $epsilon$.

  Naturality of $mu$ is inherited from naturality of $epsilon$: it is the
  whiskering of a natural transformation by the functors $G$ and $F$, and
  whiskering preserves naturality.

  _Unit axioms._ At an object $X$ of $C$,
  $(mu compose T eta)_X = G epsilon_(F X) compose G F (eta_X)
  = G (epsilon_(F X) compose F eta_X) = G (id_(F X)) = id_(G F X)$, using the
  triangle identity $epsilon F compose F eta = id_F$. For the other unit, the component is

  $
    (mu compose eta T)_X = G epsilon_(F X) compose eta_(G F X)
  $

  which is the
  other triangle identity $G epsilon compose eta G = id_G$ evaluated at $F X$;
  hence it is the identity too.

  _Associativity._ Both composites are computed at $X$ and compared:
  $(mu compose T mu)_X = G epsilon_(F X) compose G (F G (epsilon_(F X)))
  = G (epsilon_(F X) compose F G (epsilon_(F X)))$, and naturality of
  $epsilon$ at the morphism $epsilon_(F X) : F G F X -> F X$ rewrites the
  argument of $G$ as $epsilon_(F X) compose epsilon_(F G F X)$. On the other
  hand, the composite has component

  $
    (mu compose mu T)_X = G epsilon_(F X) compose G epsilon_(F G F X)
  $

  which is $G (epsilon_(F X) compose epsilon_(F G F X))$. The two composites
  agree, so multiplication is associative.
]

#dgm-img("part2-extended-extD-monads-101")

== Algebras, Eilenberg--Moore, and Kleisli <extD-sec-algebras>

#definition("Eilenberg\u{2013}Moore algebra")[
  An _algebra_ for a monad $T$ on $C$ is an object $A$ with a morphism
  $a : T A -> A$ such that
  $ a compose eta_A = id_A quad "and" quad a compose mu_A = a compose T a . $
  A _morphism of algebras_ $f : (A, a) -> (B, b)$ is a morphism $f : A -> B$
  with $b compose T f = f compose a$. Algebras and their morphisms form the
  _Eilenberg--Moore category_ $C^T$, and the forgetful functor
  $U^T : C^T -> C$ sends $(A, a)$ to $A$.
] <extD-def-em-algebra>

The unit axiom makes $a : T A -> A$ a retraction of $eta_A$, and the
associativity axiom ensures that $a$ itself is an algebra morphism
$(T A, mu_A) -> (A, a)$, supplying the counit in @extD-thm-free-forgetful below.

#theorem("Free algebras and the free\u{2013}forgetful adjunction")[
  For an object $X$ of $C$, the pair $(T X, mu_X)$ is a $T$-algebra, the _free
  algebra_ on $X$, and the assignment $X |-> (T X, mu_X)$ is a functor
  $F^T : C -> C^T$ left adjoint to $U^T$. The unit of the adjunction is $eta$;
  the counit at an algebra $(A, a)$ is $a : (T A, mu_A) -> (A, a)$. The monad
  induced by $F^T tack.l U^T$ is $T$ again.
] <extD-thm-free-forgetful>

#proof-sketch[
  The unit axiom of the algebra $(T X, mu_X)$ is the unit law of the monad, and
  its associativity axiom is the associativity law of the monad; the naturality
  square for $X |-> (T X, mu_X)$ is naturality of $mu$. The triangle identities
  follow from $mu_X compose T eta_X = id_(T X)$ and $a compose eta_A = id_A$,
  respectively. The counit $a$ is an algebra morphism by the second algebra axiom.
  The induced monad has functor $U^T F^T = T$, unit $eta$, and multiplication
  $U^T epsilon F^T = mu$ since the free algebra on $X$ has structure map $mu_X$.
]

#definition("Kleisli category")[
  The _Kleisli category_ $C_T$ of a monad $T$ has the objects of $C$; a morphism
  $X -> Y$ in $C_T$ is a morphism $X -> T Y$ in $C$. The identity on $X$ is
  $eta_X$, and the composite of $f : X -> T Y$ and $g : Y -> T Z$ is
  $ mu_Z compose T g compose f : X -> T Z . $
] <extD-def-kleisli>

#theorem("Universal properties of the two resolutions")[
  The Kleisli category has a resolution $F_T : C -> C_T$, $G_T : C_T -> C$ with
  $G_T compose F_T = T$. For any adjunction $F : C -> D$, $G : D -> C$ whose
  induced monad is $T$, there is a unique functor $K : C_T -> D$ with
  $K compose F_T = F$ and $G compose K = G_T$; and there is a unique functor
  $L : D -> C^T$ with $L compose F = F^T$ and $U^T compose L = G$. Thus the
  Kleisli resolution is initial and the Eilenberg--Moore resolution is terminal
  among resolutions of $T$.
] <extD-thm-resolutions>

#proof-sketch[
  For $K$, send $f : X -> T Y$ to $epsilon_(F Y) compose F f : F X -> F Y$.
  This is the adjunct of $f$; the adjunction identifies Kleisli identities and
  composites with those between free objects. For $L$, send $Y$ to the algebra
  $(G Y, G epsilon_Y)$. These are the comparison functors of Riehl #("\u{00A7}")5.2.
  The action of $K$ is forced: on maps out of $F X$, the adjunct is determined
  by the image under $G$. The map $L(epsilon_Y)$ must be an algebra morphism
  from the free algebra on $G Y$ with underlying map $G epsilon_Y$, which
  forces the structure map of $L(Y)$ by the free-algebra universal property
  and the triangle identity $G epsilon_Y compose eta_(G Y) = id_(G Y)$.
  The underlying map also determines each algebra morphism.
]

#dgm-img("part2-extended-extD-monads-169")

== Monadic Functors <extD-sec-monadic>

#definition("Monadic functor")[
  A functor $U : D -> C$ is _monadic_ if it has a left adjoint $F : C -> D$ and
  the comparison functor $L : D -> C^T$ of @extD-thm-resolutions is an
  equivalence of categories, where $T = U F$ is the induced monad.
] <extD-def-monadic>

The monadicity theorem recognizes monadic functors by a creation condition,
which needs the following notion of a pair that is split after applying $U$. A
_parallel pair_ $f, g : A -> B$ is _U-split_ if the pair $(U f, U g)$ is part
of a split fork in $C$: there are an object $Z$ of $C$ and morphisms
$e : U B -> Z$, $s : U B -> U A$, and $t : Z -> U B$ with
$e compose U f = e compose U g$, $e compose t = id_Z$,
$U f compose s = id_(U B)$, and $U g compose s = t compose e$. For such pairs,
$U$ *creates coequalizers* if a coequalizer in $C$ lifts up to isomorphism to
a coequalizing fork in $D$, and every coequalizing fork in $D$ whose image is a
coequalizer is already a coequalizer. This is the dual of limit creation in
Extended Note 2.

#theorem("Monadicity theorem")[
  Let $C$ and $D$ be categories and $U : D -> C$ a functor with a left adjoint
  $F : C -> D$; let $T = U F$ be the induced monad and $L : D -> C^T$ the
  comparison functor of @extD-thm-resolutions. Then $L$ is an equivalence of
  categories --- equivalently, $U$ is monadic --- if and only if $U$ creates
  coequalizers of $U$-split pairs.
] <extD-thm-monadicity>

#proof-sketch[
  Let $(A, a)$ be a $T$-algebra. In $D$, take the parallel pair
  $epsilon_(F(A)), F(a) : F(T(A)) -> F(A)$. Because $U F = T$ and $mu_A = U(epsilon_(F(A)))$,
  its image under $U$ is the ordered pair $(mu_A, T(a)) : T^2(A) -> T(A)$, which is
  coequalized by $a : T(A) -> A$. Taking $Z := A$, $e := a : T(A) -> A$, and the two
  sections $s := eta_(T(A)) : T(A) -> T^2(A)$ and $t := eta_A : A -> T(A)$, the monad
  and algebra laws verify the split-fork equations in exact order:
  $a compose mu_A = a compose T(a)$ (algebra associativity), $a compose eta_A = id_A$
  (algebra unit), $mu_A compose eta_(T(A)) = id_(T(A))$ (monad unit), and
  $T(a) compose eta_(T(A)) = eta_A compose a$ (naturality of $eta$ at $a$). Because a
  split fork is always a coequalizer in $C$, $(epsilon_(F(A)), F(a))$ is a $U$-split
  pair whose coequalizer lifts to $D$ by hypothesis. Its diagram is

  $ F(T(A)) arrows.rr F(A) arrow.r.long d_A. $

  Write $q_A : F(A) -> d_A$ for its final arrow. Its $U$-image is the split
  coequalizer $a$, so $L(d_A)$ is
  canonically isomorphic to $(A, a)$. For an algebra morphism
  $h : (A, a) -> (A', a')$, the composite $q_(A') compose F(h)$
  coequalizes the pair for $(A, a)$, so it factors uniquely through $q_A$ and
  gives a morphism $d_A -> d_(A')$. These factors define the inverse
  comparison on morphisms, and the coequalizer universal properties show that
  it is inverse to $L$.

  Conversely, if $L$ is an equivalence, then $U = U^T compose L$, where $U^T$
  is the Eilenberg--Moore forgetful functor. It creates coequalizers of
  $U^T$-split pairs; transporting this property across $L$ shows that $U$
  creates coequalizers of $U$-split pairs.
]

== Canonical Presentations and Recognizing Algebras <extD-sec-recognition>

Every algebra has a presentation by free algebras: the structure map
$a : T A -> A$ is the coequalizer, in $C^T$, of the pair of algebra morphisms
$T a, mu_A : T^2 A -> T A$. This is the _canonical presentation_ of $(A, a)$,
and it shows that every algebra is a coequalizer of a pair of free algebras.

#remark("Recognizing categories of algebras")[
  The creation condition of @extD-thm-monadicity makes monadicity
  checkable in practice. Riehl #("\u{00A7}")5.5 develops the refined form of Beck's
  theorem: given a left adjoint, it suffices that $U$ reflect isomorphisms and
  that coequalizers of $U$-split pairs exist in $D$ and be preserved by $U$.
  This recognizes categories such as groups, rings and modules as monadic over
  $op("Set")$. A functor that is monadic is determined up to equivalence by its
  induced monad, because the Eilenberg--Moore category depends only on the
  monad.
]

#example("Monoids are algebras for the list monad")[
  On $op("Set")$, let $T X$ be the set of finite words on $X$, with $eta_X (x)$
  the one-letter word and $mu_X$ concatenation of words. A $T$-algebra is a set
  $A$ with a map $a : T A -> A$ such that $a ([x]) = x$ and
  $a (u v) = a (a (u) a (v))$; writing $x dot y = a ([x, y])$ and $e = a (())$,
  these are exactly the axioms of a monoid. Hence the category of monoids is
  equivalent to $op("Set")^T$, and the forgetful functor from monoids to sets is
  monadic. Riehl #("\u{00A7}")5.5 treats this example and the examples of groups and
  $R$-modules, all of which are monadic over $op("Set")$.
] <extD-ex-monoids>

== Limits and Colimits of Algebras <extD-sec-limits>

#theorem("Limits in categories of algebras")[
  The forgetful functor $U^T : C^T -> C$ creates all limits that exist in $C$:
  a limit cone of a diagram of algebras is obtained by applying the limit in
  $C$ to the carriers, and the algebra structures are the unique ones making
  the legs algebra morphisms. Consequently $C^T$ is complete whenever $C$ is.
] <extD-thm-algebra-limits>

#proof-sketch[
  A cone over a diagram of algebras is a family of algebra morphisms whose
  composites with the structure maps agree, so its image in $C$ is a cone over
  the underlying diagram; the limiting cone in $C$ receives a unique algebra
  structure by the universal property, and uniqueness of the resulting algebra
  morphisms follows from uniqueness in $C$. Riehl #("\u{00A7}")5.6 gives the details.
]

Colimits behave less simply: $U^T$ need not create them. For example, the disjoint
union of the carriers of two trivial monoids is not the carrier of their coproduct
in monoids. When $C$ is cocomplete and $T$
preserves reflexive coequalizers, $C^T$ is cocomplete, and the colimits are
computed as coequalizers built from the colimits of the carriers; in
$op("Set")$-based examples this amounts to taking quotients. Riehl #("\u{00A7}")5.6 states
the precise hypotheses.

== Monads in Lean <extD-sec-lean>

Mathlib defines a monad as a monoid in the category of endofunctors: a functor
with the two natural transformations and the three axioms of
@extD-def-monad. Algebras for `T : Monad C` are `Monad.Algebra T`; a morphism is
`Monad.Algebra.Hom X Y`, with an underlying morphism and a proof of
compatibility with the structure maps. Bundling these gives the
Eilenberg--Moore category, with forgetful functor `T.forget` and free algebra
functor `T.free`, and the free--forgetful adjunction of
@extD-thm-free-forgetful is `Monad.adj : T.free \u{22A3} T.forget`.

#lean-source("/lean/Categories/Monads.lean", "extD-monads")
#lean-snippet("/lean/Categories/Monads.lean", "extD-monads")

The region records the algebra structure and its morphisms, the free and
forgetful functors, and proves the compatibility lemma used above: for a
morphism of algebras $f$, the unit of the monad followed by the structure map
recovers the underlying morphism. The proof is the unit axiom read through
naturality of $eta$.

== Exercises <extD-sec-exercises>

#exercise("The monad axioms for an induced monad")[
  Let $F tack.l G$ be an adjunction with unit $eta$ and counit $epsilon$, and
  let $T = G F$ with $mu = G epsilon F$ as in @extD-prop-induced-monad. Derive
  each unit axiom for $(T, eta, mu)$ from the appropriate triangle identity,
  specifying where the identity is evaluated and whether $G$ must be applied.
] <extD-exer-induced>

#exercise("Kleisli composition is associative")[
  Show that the composition law of @extD-def-kleisli is associative and has
  $eta$ as a two-sided identity, using the monad axioms of @extD-def-monad and
  naturality. Deduce that the Kleisli category is a category.
] <extD-exer-kleisli>

#exercise("Algebras for the list monad are monoids")[
  Verify the claim of @extD-ex-monoids in both directions: from a $T$-algebra
  construct a monoid structure on the carrier, and from a monoid construct a
  $T$-algebra; check that the constructions are inverse on objects and that
  they respect morphisms.
] <extD-exer-list>
