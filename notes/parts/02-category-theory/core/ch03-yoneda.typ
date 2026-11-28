#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, reference-note, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Universal Properties and Yoneda <co2-unit-yoneda>

How can we characterize a mathematical object---a group, a set, or a product space---without inspecting what lies inside it? Chapter 1 showed that initial and terminal objects are determined up to unique isomorphism purely by having exactly one arrow to or from every object in the category. Yet almost every object of interest, such as the additive group $ZZ$ or a Cartesian product $A times B$, is neither initial nor terminal.

Meanwhile, Chapter 2 introduced natural transformations between set-valued functors. At first glance, specifying a natural transformation $alpha : F => G$ on a large category seems infinitely demanding: one must choose a function $alpha_X : F(X) -> G(X)$ for *every* object $X$ of $C$, compatible with every morphism $X -> Y$. Can the pattern of all arrows out of (or into) an object $A$ uniquely determine $A$---and when $F$ is built from morphisms out of $A$, can an entire natural transformation $F => G$ be compressed into a single element?

#prerequisites[
  - *Formal Part II Core:* Categories and local smallness (@co2-def-category); opposite categories (@co2-def-opposite); monoids and groups as categories (@co2-ex-monoid, @co2-ex-grp); covariant and contravariant hom functors (@co2-ex-hom-functors, @co2-def-contravariant-functor); full and faithful functors (@co2-def-ffes); and natural transformations, natural isomorphisms, and functor categories (@co2-def-natural-transformation, @co2-def-natural-isomorphism, @co2-def-functor-category).
  - *Formal Part I Core:* Sets and Cartesian products (#part-ref(<co2-def-product>, [Part I Chapter 2])); functions and characteristic maps (#part-ref(<co4-def-function>, [Part I Chapter 4])); and monoids, groups, and homomorphisms (#part-ref(<co6-def-monoid>, [Part I Chapter 6])).
  - *Informal intuition (for motivation only):* Vector spaces and bilinear maps appear in @co2-ex-tensor-product to illustrate universal properties; all theorems and proofs depend only on the categorical axioms and Part I sets and functions.
]

#reading-guide((
  ([Hom functors and representable functors],
    [#("\u{00A7}")2.1 (Defs. 2.1.3, 2.1.4; Exs. 2.1.5, 2.1.6)],
    [@co2-sec-representable]),
  ([Universal elements],
    [#("\u{00A7}")2.3 (Def. 2.3.3; Exs. 2.3.4, 2.3.6)],
    [@co2-sec-universal-elements]),
  ([Universal properties and products],
    [#("\u{00A7}")2.3; #("\u{00A7}")3.1 for products as limits],
    [@co2-sec-universal-properties]),
  ([The Yoneda embedding],
    [#("\u{00A7}")2.2 (Ex. 2.2.2; Cor. 2.2.8)],
    [@co2-sec-yoneda-embedding]),
  ([The Yoneda lemma],
    [#("\u{00A7}")2.2 (Thm. 2.2.4; Rem. 2.2.7)],
    [@co2-sec-yoneda-lemma]),
  ([Uniqueness of representing objects],
    [#("\u{00A7}")2.3 (Prop. 2.3.1; Cor. 2.3.2)],
    [@co2-sec-yoneda-uniqueness]),
))

Two conventions from the notation table are used throughout: $C(A, B)$ and $"Hom"_C (A, B)$ denote the same hom-set, and $g compose f$ applies $f$ first. Riehl writes $C(A, -)$ for what is written $"Hom"(A, -)$ here.

== Hom Functors and Representable Functors <co2-sec-representable>

#recall("Hom functors and local smallness")[
  By @co2-ex-hom-functors, when $C$ is locally small, every hom-collection $C(A, B)$ is a set. Fixing $A$ gives the covariant functor $"Hom"(A, -) : C -> op("Set")$ acting by post-composition, and fixing $B$ gives the contravariant functor $"Hom"(-, B) : C^op -> op("Set")$ acting by pre-composition.
]

Every locally small category carries these two families of hom functors built directly from its hom-sets and composition; universal properties will be expressed as natural isomorphisms with them.

#definition("The Hom functors")[
  Let $C$ be a locally small category and let $A, B in op("ob") C$.

  (i) The *covariant Hom functor* $"Hom"(A, -) : C -> op("Set")$ sends an object $X$ to the
  set $C(A, X)$, and a morphism $f : X -> Y$ to the function
  $C(A, f) : C(A, X) -> C(A, Y)$ defined by $g |-> f compose g$.

  (ii) The *contravariant Hom functor* $"Hom"(-, B) : C^op -> op("Set")$ sends an object $X$
  to the set $C(X, B)$, and a morphism $f : X -> Y$ of $C$, which is a morphism
  $f : Y -> X$ of $C^op$, to the function $C(f, B) : C(Y, B) -> C(X, B)$ defined by $g |-> g compose f$.
] <co2-def-hom-functor>

Both assignments are functors, and the verification is the same in each case: identities act as identities because $f compose 1_X = f$ and $1_Y compose f = f$, and composition is preserved because composition in $C$ is associative. Local smallness is the exact hypothesis guaranteeing that every value $C(A, X)$ is a set, so these functors land in $op("Set")$.

When an arbitrary set-valued functor $F$ happens to be naturally isomorphic to a hom functor, the object indexing that hom functor encodes all of $F$ inside $C$.

#definition("Representation and representable functor")[
  Let $C$ be a locally small category and let $F : C -> op("Set")$ be a functor. A
  *representation* of $F$ is an object $A$ of $C$ together with a natural isomorphism
  $rho : "Hom"(A, -) tilde.eq F$. The functor $F$ is *representable* if a representation
  exists, and then $A$ *represents* $F$.

  For a functor $F : C^op -> op("Set")$, a representation is an object $A$ together with a
  natural isomorphism $rho : "Hom"(-, A) tilde.eq F$:
  $
    F : C -> op("Set") "is representable" &<=> exists A in op("ob") C, ("Hom"(A, -) tilde.eq F), \
    F : C^op -> op("Set") "is representable" &<=> exists A in op("ob") C, ("Hom"(-, A) tilde.eq F).
  $
] <co2-def-representable>

The variance records the direction of the universal property (Riehl #("\u{00A7}")2.1): a covariant
representation characterizes the morphisms *out of* $A$, whereas a contravariant representation
characterizes the morphisms *into* $A$. @co2-ex-groups-represented illustrates the covariant case (morphisms
out of $ZZ$) and @co2-ex-powerset-represented the contravariant case (morphisms into
$Omega$).

#example("The forgetful functor from groups")[
  Let $U : op("Grp") -> op("Set")$ be the forgetful functor, so $U(G)$ is the underlying set
  of a group $G$. Then $U$ is represented by the additive group $ZZ$: for each group $G$,
  $Phi_G : "Hom"(ZZ, G) -> U(G)$, $phi |-> phi(1)$, is a bijection, with inverse
  $g |-> (n |-> g^n)$, using that $ZZ$ is free on the single generator $1$. For a
  homomorphism $f : G -> H$ the square
  $ U(f)(Phi_G (phi)) = f(phi(1)) = (f compose phi)(1) = Phi_H ("Hom"(ZZ, f)(phi)) $
  commutes, so the bijections are natural. This is Riehl, Example 2.1.5(iii).
] <co2-ex-groups-represented>

#example("The contravariant power-set functor")[
  Let $cal(P) : op("Set")^op -> op("Set")$ send a set $X$ to its power set, and a function
  $f : X -> Y$ to $cal(P)(f) : cal(P)(Y) -> cal(P)(X)$, $T |-> f^(-1)(T)$. Then $cal(P)$ is
  represented by the two-element set $Omega = {0, 1}$: for each $X$ the map
  $Phi_X : "Hom"(X, Omega) -> cal(P)(X)$, $chi |-> chi^(-1)({1})$, is a bijection, with
  inverse the characteristic function $S |-> chi_S$. Naturality is the identity
  $chi_(f^(-1)(T)) = chi_T compose f$, which says that pulling back a subset is composing
  its classifying function. This is Riehl, Example 2.1.6(i).
] <co2-ex-powerset-represented>

#example("A non-representable functor: covariant powerset")[
  By contrast, the *covariant* direct-image powerset functor $P : op("Set") -> op("Set")$ of @co2-ex-powerset-functors is *not* representable. Suppose toward a contradiction that $rho : "Hom"(A, -) tilde.eq P$ were a natural isomorphism for some set $A$. Evaluating at $X = emptyset$ gives $|"Hom"(A, emptyset)| = |P(emptyset)| = |{emptyset}| = 1$. Since there is a function $A -> emptyset$ only when $A = emptyset$, this forces $A = emptyset$. Yet evaluating at $X = {0, 1}$ then yields $|"Hom"(emptyset, {0, 1})| = 1 != 4 = |P({0, 1})|$, a contradiction. Representability is thus a nontrivial structural property.
] <co2-ex-nonrepresentable>

#remark("The represented functor of a group")[
  Let $G$ be a group and let $B G$ be the category with one object $dot$ whose endomorphisms
  are the elements of $G$. A functor $B G -> op("Set")$ is a left $G$-set, and
  $"Hom"_(B G)(dot, dot) = G$, so the represented functor is $G$ itself with the action by
  left multiplication; viewed contravariantly, the same set carries the right action. By the
  Yoneda lemma, a left $G$-set is representable exactly when it is non-empty, free, and
  transitive (Riehl, Example 2.3.7), so the lemma computes the universal objects of the
  category of $G$-sets.
]

== Universal Elements <co2-sec-universal-elements>

Look back at @co2-ex-groups-represented and @co2-ex-powerset-represented: in the first, the bijection sends a homomorphism $phi : ZZ -> G$ to $phi(1) = U(phi)(1)$, where $1 in U(ZZ)$; in the second, it sends $chi : X -> Omega$ to $chi^(-1)({1})$, which is pulling back the subset ${1} in cal(P)(Omega)$. Work in the domain category of $F$ (so in $op("Set")^op$ for the powerset example), and take Hom in that category. In both cases, the entire natural isomorphism $rho : "Hom"(A, -) tilde.eq F$ is driven by a single element $x = rho_A (1_A) in F(A)$, because naturality forces $rho_B (f) = F(f)(x)$ for every $f : A -> B$.

#definition("Element and universal element")[
  Let $F : C -> op("Set")$ be a functor. An *element* of $F$ is a pair $(A, x)$ with
  $A in op("ob") C$ and $x in F(A)$. Such an element is *universal* if every element
  of $F$ arises from $x$ along a unique morphism:
  $
    &(A, x) "is universal" \
    &quad <=> forall B in op("ob") C, forall y in F(B), exists! f : A -> B, (F(f)(x) = y).
  $
] <co2-def-universal-element>

#dgm-img("part2-core-unit03-yoneda-141")

The upper row lies in $C$ and the lower row in $F(A)$ and $F(B)$: the dashed arrow
$f : A -> B$ is the unique morphism satisfying $F(f)(x) = y$. In @co2-prop-universal-element
below, existence of $f$ yields surjectivity of $rho_B : C(A, B) -> F(B)$ and uniqueness of
$f$ yields injectivity.

#proposition("Representations are universal elements")[
  Let $C$ be locally small, let $F : C -> op("Set")$, and let $A in op("ob") C$. There is a
  bijection between representations $rho : "Hom"(A, -) tilde.eq F$ and universal elements
  $x in F(A)$.
] <co2-prop-universal-element>

*Proof strategy.* Extract an element $x = rho_A (1_A)$ from a representation $rho$ by evaluating at the identity, and rebuild a transformation $rho_B (f) = F(f)(x)$ from a universal element $x$. Naturality of $rho$ identifies $rho_B (f)$ with $F(f)(x)$, turning bijectivity of $rho_B$ directly into existence and uniqueness of the mediating arrow $f$.

#proof[
  (Representation $arrow.r$ element.) Given $rho$, put $x = rho_A (1_A) in F(A)$. To see that
  $x$ is universal, let $y in F(B)$; since $rho_B : C(A, B) -> F(B)$ is a bijection there is
  a morphism $f : A -> B$ with $rho_B (f) = y$, and naturality of $rho$ at $f$ gives
  $
    F(f)(x) &= F(f)(rho_A (1_A)) = rho_B ("Hom"(A, f)(1_A)) \
    &= rho_B (f compose 1_A) = rho_B (f) = y.
  $
  If also $F(f')(x) = y$, then $rho_B (f') = F(f')(rho_A (1_A)) = y = rho_B (f)$, so $f' = f$
  by injectivity of $rho_B$. Hence $f$ is unique.

  (Element $arrow.r$ representation.) Given a universal $x in F(A)$, define
  $rho_B : C(A, B) -> F(B)$ by $rho_B (f) = F(f)(x)$. This is surjective because every
  $y in F(B)$ is $F(f)(x)$ for some $f$, and injective because such an $f$ is unique.
  Naturality is the identity
  $
    F(h)(rho_B (f)) &= F(h)(F(f)(x)) = F(h compose f)(x) \
    &= rho_(B')(h compose f) = rho_(B')("Hom"(A, h)(f))
  $
  for every $h : B -> B'$, which holds by functoriality of $F$ and the definition of
  $"Hom"(A, h)$.

  The two constructions are mutually inverse: the element extracted from $rho$ is
  $rho_A (1_A)$, and the representation rebuilt from it is
  $f |-> F(f)(rho_A (1_A)) = rho_B (f)$ by naturality of $rho$. Starting with $x$,
  the extracted element of the resulting representation is $rho_A (1_A) = F(1_A)(x) = x$.
]

#reference-note[
  Riehl, Definition 2.3.3 defines a universal element by applying the Yoneda lemma instead:
  $x in F(A)$ is universal when the natural transformation it defines is a natural
  isomorphism. @co2-prop-universal-element shows that the two definitions agree, so the
  intrinsic form above may be used freely. Riehl, Proposition 2.4.8 records the same fact as
  the statement that $(A, x)$ is initial in the category of elements of $F$.
]

== Universal Properties <co2-sec-universal-properties>

A covariant universal property of $A$ is a natural bijection $C(A, X) tilde.eq F(X)$ for a
functor $F : C -> op("Set")$, or equivalently (by @co2-prop-universal-element) a universal
element $x in F(A)$. Dually, a contravariant universal property is a natural bijection
$C(X, A) tilde.eq F(X)$ for $F : C^op -> op("Set")$, characterizing morphisms into $A$.
Initial and terminal objects arise when $F$ is the constant functor at a singleton
(Riehl, Definition 2.1.3).

#example("Initial and terminal objects as representations")[
  Let $1 : C -> op("Set")$ be the constant functor with value a fixed singleton set $S$. An
  object $A$ is initial exactly when $"Hom"(A, -) tilde.eq 1$. Indeed, for every $X$ there
  is exactly one function $C(A, X) -> S$, even if $C(A, X)$ is empty. These functions form
  a natural transformation, since both composites in any naturality square have the same
  source and land in the singleton. It is a natural isomorphism exactly when each $C(A, X)$
  is a singleton, which is the definition of initiality. Dually, $A$ is terminal exactly when
  $"Hom"(-, A)$ represents the singleton-valued constant functor on $C^op$, the
  contravariant form of @co2-def-representable. So initiality and terminality are the two
  simplest representability statements, as in Riehl, Definition 2.1.3.
] <co2-ex-initial-terminal-repr>

Next, we cast Cartesian products in any category into this same universal-property template.

#definition("Product")[
  Let $A, B in op("ob") C$. A *product* of $A$ and $B$ is an object $P$ with morphisms
  $pi_1 : P -> A$ and $pi_2 : P -> B$ such that every pair of morphisms into $A$ and $B$
  from a common object factors uniquely through $P$:
  $
    &forall X in op("ob") C, forall f : X -> A, forall g : X -> B, \
    &quad exists! h : X -> P, (pi_1 compose h = f and pi_2 compose h = g).
  $
] <co2-def-categorical-product>

#dgm-img("part2-core-unit03-yoneda-219")

Existence of the dashed arrow $h : X -> P$ with $pi_1 compose h = f$ and $pi_2 compose h = g$
makes $h |-> (pi_1 compose h, pi_2 compose h)$ surjective, while uniqueness of $h$ makes it
injective and determines $(P, pi_1, pi_2)$ up to unique isomorphism commuting with the
projections (@co2-thm-representing-unique). Before reading the formal proof, notice how this works on finite sets.

#example("A product and its universal element in Set")[
  Let $A = {1, 2}$ and $B = {x, y}$. Their Cartesian product $P = A times B = {(1, x), (1, y), (2, x), (2, y)}$ carries the coordinate projections $pi_1 (a, b) = a$ and $pi_2 (a, b) = b$. Given any set $X = {u, v}$ and maps $f : X -> A$, $g : X -> B$ with $f(u) = 1, f(v) = 2$ and $g(u) = y, g(v) = x$, the unique map $h : X -> P$ satisfying $pi_1 compose h = f$ and $pi_2 compose h = g$ is $h(u) = (1, y)$, $h(v) = (2, x)$. The pair $(pi_1, pi_2)$ is the universal element of $X |-> op("Set")(X, A) times op("Set")(X, B)$ at $X = P$.
] <co2-ex-product-set-universal>

#proposition("Products are representations")[
  Let $C$ be locally small and let $(A times B, pi_1, pi_2)$ be a product of $A$ and $B$.
  Then for every $X$ the map
  $ eta_X : C(X, A times B) -> C(X, A) times C(X, B), quad h |-> (pi_1 compose h, pi_2 compose h), $
  is a bijection, and it is natural in $X$: for every $u : X' -> X$ the square
  $ eta_(X') compose C(u, A times B) = (C(u, A) times C(u, B)) compose eta_X $
  commutes. Moreover $(pi_1, pi_2)$ is a universal element of the functor
  $X |-> C(X, A) times C(X, B)$ on $C^op$, so this functor is represented by $A times B$.
] <co2-prop-product-representable>

*Proof strategy.* Read existence and uniqueness in @co2-def-categorical-product directly as surjectivity and injectivity of $eta_X$, deduce naturality from associativity of precomposition, invert $eta_X$ via @co2-prop-natural-iso-components, and evaluate $eta_(A times B)$ at $1_(A times B)$ to exhibit $(pi_1, pi_2)$ as the universal element.

#proof[
  *Bijection.* $eta_X$ is surjective by the existence part of @co2-def-categorical-product and
  injective by the uniqueness part: if $pi_1 compose h = pi_1 compose h'$ and
  $pi_2 compose h = pi_2 compose h'$, then both $h$ and $h'$ are the unique morphism
  mediating this pair of equations, so $h = h'$.

  *Naturality.* Let $u : X' -> X$ and $h : X -> A times B$. Both composites send $h$ to
  $(pi_1 compose h compose u, pi_2 compose h compose u)$: on the left, we precompose $h$
  with $u$ and then apply the projections; on the right, we apply the projections first and
  then precompose each resulting arrow with $u$. Associativity gives the equality.

  *Naturality of the inverse.* Let $theta_X = eta_X^(-1)$ send $(f, g)$ to the unique
  mediating morphism. For $u : X' -> X$ we verify:

  $
    theta_(X')(f compose u, g compose u) = theta_X (f, g) compose u.
  $

  The map $eta_(X')$ is
  injective, and applying it to both sides, using the naturality just proved, turns the left
  side into $(f compose u, g compose u)$ and the right side into
  $(pi_1 compose theta_X (f, g) compose u, pi_2 compose theta_X (f, g) compose u)
  = (f compose u, g compose u)$, because $eta_X (theta_X (f, g)) = (f, g)$. Hence the
  inverse family is natural too, and $eta$ is a natural isomorphism.

  *Universal element.* Under $eta$, the identity $1_(A times B) in C(A times B, A times B)$
  corresponds to the pair $(pi_1, pi_2)$; by @co2-prop-universal-element this pair is
  therefore a universal element of $X |-> C(X, A) times C(X, B)$ at the object $A times B$.
]

#example("Products in a poset")[
  Let $(P, <= )$ be a poset, regarded as a category whose morphisms $x -> y$ are the
  inequalities $x <= y$. A product of $a$ and $b$ is then a greatest lower bound $a and b$:
  a morphism $x -> a$ is an inequality $x <= a$, so the universal property of
  @co2-def-categorical-product says exactly that $x <= a and b$ if and only if $x <= a$ and $x <= b$,
  where the two projections are the inequalities $a and b <= a$ and $a and b <= b$. The
  bijection of @co2-prop-product-representable is pointwise in $x$: either both sides
  of the bijection are singletons or both are empty. Equivalently, the principal down-set of
  $a and b$ is the intersection of the principal down-sets of $a$ and $b$. The meet $a and b$
  represents the functor $x |-> C(x, a) times C(x, b)$, with the pair of projections as its
  universal element.
] <co2-ex-product-poset>

#example("The tensor product as a representation")[
  Fix a field $k$ and vector spaces $V, W$. Let
  $op("Bilin")(V, W; -) : op("Vect")_k -> op("Set")$ send a vector space $U$ to the set of
  bilinear maps $V times W -> U$. The tensor product $V times.o W$ represents this functor: there is
  a natural isomorphism $"Hom"(V times.o W, U) tilde.eq op("Bilin")(V, W; U)$, and the universal
  element is the bilinear map $times.o : V times W -> V times.o W$. The universal property is therefore
  the statement that every bilinear map factors uniquely through $times.o$, and by
  @co2-prop-universal-element it characterizes $V times.o W$ without any construction. Riehl, #("\u{00A7}")2.3
  (Example 2.3.8) develops this example, including how the universal property determines the
  elements of $V times.o W$; the construction itself is not needed here.
] <co2-ex-tensor-product>

#remark("Free constructions")[
  The adjective *free* belongs to covariant representability: the forgetful functor
  $op("Mon") -> op("Set")$ is represented by the additive monoid $NN$ of natural numbers, and
  the forgetful functor $op("Grp") -> op("Set")$ by $ZZ$, as in
  @co2-ex-groups-represented. In each case the representing object is the free object on one
  generator, and the universal element is the generator: $1 in NN$, or $1 in ZZ$. This is the
  general form of the examples in Riehl, Example 2.1.5.
]

== The Yoneda Embedding <co2-sec-yoneda-embedding>

Now we answer the first half of the opening question: if we map each object $A$ to its entire contravariant hom functor $"Hom"(-, A)$ in the presheaf category $[C^op, op("Set")]$, do we lose any information about morphisms $A -> A'$?

#definition("The Yoneda embedding")[
  Let $C$ be a locally small category. The *Yoneda embedding* is the functor
  $y : C -> [C^op, op("Set")]$ sending an object $A$ to the presheaf $"Hom"(-, A)$, and a
  morphism $f : A -> A'$ to the natural transformation $y f : "Hom"(-, A) => "Hom"(-, A')$
  whose component at $X$ is $C(X, f) : C(X, A) -> C(X, A')$, $g |-> f compose g$.

  The *contravariant Yoneda embedding* is the functor $C^op -> [C, op("Set")]$ sending $A$
  to the covariant functor $"Hom"(A, -)$. An arrow $f : A -> A'$ in $C$ induces the natural
  transformation $"Hom"(A', -) => "Hom"(A, -)$ given by precomposition with $f$.
] <co2-def-yoneda-embedding>

The naturality of $y f$ is associativity of composition: for $u : X' -> X$ and $g : X -> A$,
$ (y f)_(X') (g compose u) = f compose (g compose u) = (f compose g) compose u = (y f)_X (g) compose u . $
When
$C$ is small, the functor category $[C^op, op("Set")]$ is locally small (Riehl,
Remark 1.7.3), which is the setting in which the presheaf category is usually considered.

#dgm-img("part2-core-unit03-yoneda-323")

The triangle says that the representable presheaf is recovered from the embedding by
evaluation: the composite $"ev"_A compose y$ is the covariant functor $"Hom"(A, -)$, where
$"ev"_A : [C^op, op("Set")] -> op("Set")$ evaluates a presheaf at $A$.

#theorem("The Yoneda embedding is full and faithful")[
  Let $C$ be a locally small category and let $A, A' in op("ob") C$. The map
  $ C(A, A') -> "Nat"("Hom"(-, A), "Hom"(-, A')), quad f |-> y f, $
  where $(y f)_X (g) = f compose g$, is a bijection. Hence $y$ is full and faithful.
] <co2-thm-yoneda-embedding>

*Proof strategy.* To recover $f$ from $y f$, evaluate at $1_A$. Conversely, given any natural transformation $alpha : "Hom"(-, A) => "Hom"(-, A')$, define $f = alpha_A (1_A)$ and apply the naturality square of $alpha$ at an arbitrary $g : X -> A$ to force $alpha_X (g) = f compose g = (y f)_X (g)$.

#proof[
  *Injectivity.* Suppose $y f = y g$. Evaluating the equality at the object $A$ on the
  identity gives $f compose 1_A = g compose 1_A$, that is, $f = g$.

  *Surjectivity.* Let $alpha : "Hom"(-, A) => "Hom"(-, A')$ be a natural transformation, and
  put $f = alpha_A (1_A) : A -> A'$. For any $X$ and any $g : X -> A$, naturality of $alpha$
  at $g$ gives
  $ alpha_X (C(g, A)(1_A)) = C(g, A')(alpha_A (1_A)) = f compose g, $
  and $C(g, A)(1_A) = 1_A compose g = g$, so $alpha_X (g) = f compose g = (y f)_X (g)$. Hence
  $ alpha = y f . $

  Both directions are computed with the single element $1_A$, and the argument uses no
  property of $C$ beyond local smallness. Riehl states the result as Corollary 2.2.8.
]

Evaluating @co2-thm-yoneda-embedding on a one-object group category turns abstract naturality directly into Cayley's theorem from group theory.

#example("Cayley's theorem by hand via the Yoneda embedding")[
  Let $G$ be a group and form its one-object category $B G$ with object $star$ and $"Hom"_(B G)(star, star) = G$ (@co2-ex-monoid). The presheaf $y(star) = "Hom"_(B G)(-, star) : B G^op -> op("Set")$ assigns the set $G$ to $star$ and sends each $g in G$ to right multiplication $R_g : h |-> h g$. A natural transformation $alpha : y(star) => y(star)$ is a single function $alpha_star : G -> G$ commuting with every right multiplication:
  $ alpha_star (h g) = alpha_star (h) g quad (forall h, g in G). $
  Setting $h = e$ forces $alpha_star (g) = alpha_star (e) g$---left multiplication by $a := alpha_star (e)$---which is precisely what @co2-thm-yoneda-embedding predicts via $y(a)_star (g) = a compose g = a g$.

  Concretely, take the cyclic group $C_3 = {e, r, r^2}$ of order $3$. Choosing $alpha_star (e) = r$ determines the entire natural transformation $alpha_star (e) = r$, $alpha_star (r) = r^2$, $alpha_star (r^2) = e$ (a $3$-cycle permutation of $C_3$). Because $y$ is fully faithful and preserves composition and inverses, $g |-> (h |-> g h)$ embeds $G$ isomorphically into the group of permutations of the set $G$.
] <co2-ex-cayley-yoneda>

#remark("Yoneda as a generalized Cayley theorem")[
  @co2-thm-yoneda-embedding generalizes @co2-ex-cayley-yoneda to every locally small category: sending $A$ to its represented presheaf $y A$ loses zero morphisms, and since fully faithful functors reflect isomorphisms (@co2-prop-ff-reflects-iso), two objects $A$ and $A'$ are isomorphic in $C$ if and only if their presheaves $"Hom"(-, A)$ and $"Hom"(-, A')$ are naturally isomorphic. Compare Riehl, Example 2.2.9 and Corollary 2.2.11.
]

== The Yoneda Lemma <co2-sec-yoneda-lemma>

The embedding theorem is the special case of the Yoneda lemma in which the target functor is itself representable. Remarkably, the same single-element calculation works for *any* set-valued functor $F : C -> op("Set")$. Before proving the general theorem, let us watch this compression happen by hand on a tiny two-object category.

#example("Computing the Yoneda bijection by hand")[
  Let $C$ be the category with two objects $0, 1$ and one non-identity arrow $u : 0 -> 1$. Define $F : C -> op("Set")$ by
  $ F(0) = {a, b}, quad F(1) = {p, q, r}, quad F(u)(a) = p, quad F(u)(b) = q. $
  Consider the covariant hom functor $"Hom"(0, -)$, which has $"Hom"(0, 0) = {1_0}$ and $"Hom"(0, 1) = {u}$. A natural transformation $alpha : "Hom"(0, -) => F$ consists of functions $alpha_0 : {1_0} -> {a, b}$ and $alpha_1 : {u} -> {p, q, r}$ making the naturality square at $u$ commute:
  $ alpha_1 ("Hom"(0, u)(1_0)) = alpha_1 (u compose 1_0) = alpha_1 (u) = F(u)(alpha_0 (1_0)). $
  Therefore, choosing $x := alpha_0 (1_0) in {a, b}$ leaves *no freedom* at $1$: $x = a$ forces $alpha_1 (u) = p$, and $x = b$ forces $alpha_1 (u) = q$ (no natural transformation can send $u$ to $r$). Hence $"Nat"("Hom"(0, -), F)$ has exactly $2$ elements, matching $F(0) = {a, b}$ via $alpha |-> alpha_0 (1_0)$. Similarly, at object $1$ we have $"Hom"(1, 0) = emptyset$ and $"Hom"(1, 1) = {1_1}$; $alpha_0 : emptyset -> {a, b}$ is unique and naturality holds vacuously, so $alpha_1 (1_1)$ ranges freely over ${p, q, r}$, giving $3 = |F(1)|$ natural transformations.
] <co2-ex-yoneda-by-hand>

#theorem("Yoneda lemma")[
  Let $C$ be a locally small category, let $F : C -> op("Set")$ be a functor, and let
  $A in op("ob") C$. The function
  $ Phi_A : "Nat"("Hom"(A, -), F) -> F(A), quad alpha |-> alpha_A (1_A), $
  is a bijection. Moreover, these bijections are natural in $A$ and in $F$.
] <co2-thm-yoneda-lemma>

To invert $Phi_A$, observe that if $alpha : "Hom"(A, -) => F$ satisfies $alpha_A (1_A) = x$,
then naturality of $alpha$ at $f : A -> B$ forces

$
  alpha_B (f) &= alpha_B (f compose 1_A) \
  &= F(f)(alpha_A (1_A)) \
  &= F(f)(x).
$

@co2-lem-yoneda-naturality verifies first that this formula defines a valid natural transformation for every $x in F(A)$.

#lemma("Naturality of the transformation built from an element")[
  Let $C$ be locally small, let $F : C -> op("Set")$, let $A in op("ob") C$, and let $x in F(A)$. Define
  $alpha^x : "Hom"(A, -) => F$ by $alpha^x_B (f) = F(f)(x)$ for $f : A -> B$. Then $alpha^x$
  is a natural transformation: for every $h : B -> B'$ the square
  $ F(h) compose alpha^x_B = alpha^x_(B') compose "Hom"(A, h) $
  commutes.
] <co2-lem-yoneda-naturality>

#dgm-img("part2-core-unit03-yoneda-393")

The square is the whole content of Yoneda naturality: the horizontal maps are the components
of the transformation built from $x$, the vertical maps are post-composition with $h$ on the
left and $F(h)$ on the right, and commutation is functoriality of $F$.

#proof[
  Let $f in C(A, B)$. Evaluating the two composites at $f$,
  $ F(h)(alpha^x_B (f)) = F(h)(F(f)(x)) = F(h compose f)(x), $
  using functoriality of $F$, while
  $ alpha^x_(B')("Hom"(A, h)(f)) = alpha^x_(B')(h compose f) = F(h compose f)(x). $
  The two values agree for every $f$, so the naturality square commutes. The proof uses
  exactly the compatibility of $F$ with composition; no other property of $F$ is involved.
]

*Proof strategy (Yoneda lemma bijection).* Use @co2-lem-yoneda-naturality to define the inverse map $Psi_A (x) = alpha^x$, then check both composites: $Phi_A compose Psi_A = 1$ comes from $F(1_A) = 1_(F A)$, and $Psi_A compose Phi_A = 1$ comes from naturality of $alpha$ at an arbitrary $f : A -> B$, evaluated on $1_A$.

#proof[
  We prove that $Phi_A$ is a bijection by exhibiting the inverse
  $Psi_A : F(A) -> "Nat"("Hom"(A, -), F)$, $x |-> alpha^x$, with $alpha^x$ as in
  @co2-lem-yoneda-naturality.

  *$Phi_A compose Psi_A = 1$.* For $x in F(A)$,
  $Phi_A (alpha^x) = alpha^x_A (1_A) = F(1_A)(x) = x$, since a functor preserves identities.

  *$Psi_A compose Phi_A = 1$.* For $alpha : "Hom"(A, -) => F$ and $f : A -> B$, naturality of
  $alpha$ at $f$ gives
  $ alpha^(alpha_A (1_A))_B (f) = F(f)(alpha_A (1_A)) = alpha_B ("Hom"(A, f)(1_A)) = alpha_B (f compose 1_A) = alpha_B (f). $
  Hence $alpha^(alpha_A (1_A)) = alpha$, and $Phi_A$ is a bijection with inverse $Psi_A$.
]

#remark("A point about size")[
  Since $C$ is locally small but need not be small, natural transformations
  $"Hom"(A, -) => F$ can be families indexed by a large collection of objects. The bijection
  of @co2-thm-yoneda-lemma identifies their hom-collection canonically with the small
  set $F(A)$, which can serve as its small representative even if the families themselves
  are formed in a larger universe.
  Riehl makes this observation after Theorem 2.2.4.
]

#proposition("Naturality of the Yoneda bijection")[
  Let $C$ be locally small, let $f : A' -> A$ be a morphism of $C$ and let $F : C -> op("Set")$. For every natural
  transformation $alpha : "Hom"(A', -) => F$,
  $ Phi_A (alpha compose "Hom"(f, -)) = F(f)(Phi_(A') (alpha)), $
  where $"Hom"(f, -) : "Hom"(A, -) => "Hom"(A', -)$ is the natural transformation induced by
  precomposition with $f$. In other words, the bijection of @co2-thm-yoneda-lemma is natural
  in $A$.
] <co2-prop-yoneda-natural>

#proof[
  Evaluating both sides at $alpha$: the left side is
  $(alpha compose "Hom"(f, -))_A (1_A) = alpha_A ("Hom"(f, -)_A (1_A)) = alpha_A (f)$,
  because $"Hom"(f, -)_A (1_A) = 1_A compose f = f$; the right side
  is, by naturality of $alpha$ at $f : A' -> A$,

  $
    F(f)(alpha_(A') (1_(A'))) &= alpha_A (f compose 1_(A')) \
    &= alpha_A (f).
  $

  The two values are equal for every $alpha$.

  Naturality in $F$ is immediate from the definitions: for $alpha : "Hom"(A, -) => F$ and $tau : F => G$ the composite
  $alpha gt.double tau$ is a natural transformation $"Hom"(A, -) => G$, and
  $Phi_A (alpha gt.double tau) = tau_A (alpha_A (1_A))$. Riehl, Theorem 2.2.4 states both
  naturalities; naturality in $A$ uses the naturality of $alpha$, whereas naturality in $F$
  follows directly from componentwise composition.
]

#corollary("Contravariant Yoneda lemma")[
  Let $C$ be locally small, let $F : C^op -> op("Set")$ be a functor, and let
  $A in op("ob") C$. The function
  $ "Nat"("Hom"(-, A), F) -> F(A), quad alpha |-> alpha_A (1_A), $
  is a bijection, natural in $A$ and in $F$.
] <co2-cor-yoneda-contravariant>

#proof[
  A functor $C^op -> op("Set")$ is a covariant functor on the category $C^op$, and the
  covariant hom functor represented by $A$ in $C^op$ is $"Hom"_C (-, A)$, because
  $"Hom"_(C^op) (A, X) = "Hom"_C (X, A)$. Applying @co2-thm-yoneda-lemma with $C$ replaced by
  $C^op$ therefore gives the stated bijection. Both forms exist because duality replaces the
  category $C$ by $C^op$ but leaves $op("Set")$ alone: there is no useful statement about
  $op("Set")^op$, and a contravariant functor into sets is just a functor from the opposite
  category into sets. Riehl leaves the dual statement as Exercise 2.2.i.
]

#remark("The lemma for representable functors")[
  Taking $F = "Hom"(-, A')$ in @co2-cor-yoneda-contravariant gives the bijection
  $"Nat"("Hom"(-, A), "Hom"(-, A')) tilde.eq C(A, A')$, $alpha |-> alpha_A (1_A)$, whose inverse
  is $f |-> "Hom"(-, f)$. This is precisely the full faithfulness of the Yoneda embedding
  proved in @co2-thm-yoneda-embedding, and it is why the two results are often both called
  "the Yoneda lemma".
]

#remark("Generalized elements")[
  A morphism $x : A -> X$ is often called a *generalized element* of $X$ at the stage $A$:
  in $op("Set")$ it is an element of $X$ indexed by $A$, and in an arbitrary category it is
  the only kind of element available. Read this way, @co2-thm-yoneda-lemma says that a
  natural transformation $"Hom"(A, -) => F$ *is* an element of $F(A)$, and that every such
  transformation is determined by the single generalized element $1_A$; the element
  $F(f)(x)$ is the image of $x$ under the map that $F$ induces at $B$. When $F$ is represented
  by $A$, the representation identifies elements of $F(B)$ with morphisms out of $A$ in the
  covariant case, and into $A$ in the contravariant case. This viewpoint is used in algebraic
  geometry and in the theory of sheaves.
]

The Lean declarations below formalize the inverse direction of the lemma. Mathlib states the
presheaf form of @co2-cor-yoneda-contravariant, so the functors are $F : C^op harpoons.rtrb op("Type")$
and the equivalence is $(y A arrow.r.long F) tilde.eq F(A)$; the definition `yonedaOfElement` builds
$alpha^x$, and its `naturality` field is the formal counterpart of
@co2-lem-yoneda-naturality.

// The source caption and the listing travel together: a caption stranded at the
// foot of one page and its listing at the head of the next is unreadable.
#block(breakable: false)[
  #lean-source("/lean/Categories/Yoneda.lean", "co2-yoneda")
  #lean-snippet("/lean/Categories/Yoneda.lean", "co2-yoneda")
]

The first theorem is the computation $Phi compose Psi = 1$ in the notation of this chapter; the
second records that the identity element of the represented functor is the identity morphism;
the third is the element form of the naturality square, obtained by applying the naturality of
$alpha$ at $f$ to the identity. The file also proves the converse composite
$Psi compose Phi = 1$, with the same argument as the proof above.

== Uniqueness of Universal Objects <co2-sec-yoneda-uniqueness>

Representability does not construct a representing object from scratch, but @co2-cor-yoneda-contravariant
forces any two representations of the same functor $F$ to admit a unique isomorphism
commuting with the representations.

#theorem("Representing objects are unique up to unique isomorphism")[
  Let $C$ be locally small and let $F : C^op -> op("Set")$ be a functor with representations
  $rho : "Hom"(-, A) tilde.eq F$ and $rho' : "Hom"(-, A') tilde.eq F$. Then there is a unique
  isomorphism $phi : A -> A'$ such that the composite
  $"Hom"(-, A) --> "Hom"(-, A') --> F$ is $rho$, where the first map is $"Hom"(-, phi)$ and the
  second is $rho'$:
  $
    exists! phi : A -> A', \
    quad (phi "is an isomorphism" and rho' compose "Hom"(-, phi) = rho).
  $
  The covariant statement is dual.
] <co2-thm-representing-unique>

*Proof strategy.* Compose the two representations into a natural isomorphism $sigma = (rho')^(-1) compose rho : "Hom"(-, A) tilde.eq "Hom"(-, A')$, extract candidate inverses $f : A -> A'$ and $g : A' -> A$ by evaluating $sigma$ and $sigma^(-1)$ on the identities $1_A$ and $1_(A')$, and verify both inverse equations and uniqueness via naturality and the injectivity of the Yoneda embedding.

#proof[
  Define the natural isomorphism by

  $
    sigma = (rho')^(-1) compose rho : "Hom"(-, A) tilde.eq "Hom"(-, A').
  $

  Since $sigma$ is a natural isomorphism, its components are bijections. Thus we can define
  $f := sigma_A (1_A) : A -> A'$ and $g := sigma_(A')^(-1)(1_(A')) : A' -> A$.

  *$f compose g = 1_(A')$.* Naturality of $sigma$ at the morphism $g : A' -> A$ is the
  commutative square
  $ sigma_(A')(C(g, A)(1_A)) = C(g, A')(sigma_A (1_A)), $
  whose left side evaluates as

  $
    sigma_(A')(1_A compose g) &= sigma_(A')(g) \
    &= 1_(A'),
  $

  and whose right side is $f compose g$.

  *$g compose f = 1_A$.* Naturality of $sigma^(-1)$ at the morphism $f : A -> A'$ is the
  commutative square
  $ sigma_(A')^(-1)(C(f, A')(1_(A'))) = C(f, A)(sigma_(A')^(-1)(1_(A'))), $
  whose left side evaluates as

  $
    sigma_(A')^(-1)(1_(A') compose f) &= sigma_(A')^(-1)(f) \
    &= 1_A,
  $

  and whose right side is $g compose f$.

  Hence $f$ is an isomorphism. By @co2-cor-yoneda-contravariant,
  $"Hom"(-, f) = sigma$, so $rho' compose "Hom"(-, f) = rho$. For uniqueness, let
  $psi : A -> A'$ be an isomorphism with
  $rho' compose "Hom"(-, psi) = rho$. Then $"Hom"(-, psi) = sigma$, so by the injectivity part
  of @co2-thm-yoneda-embedding (equivalently of @co2-cor-yoneda-contravariant),
  $ psi = sigma_A (1_A) = f . $
]

#example("Comparing two product constructions via Yoneda uniqueness")[
  In $op("Set")$, fix sets $A$ and $B$. One construction of their product uses left-first pairs $P = A times B = {(a, b) : a in A, b in B}$ with projections $(pi_1, pi_2)$; another uses right-first pairs $P' = B times A = {(b, a) : b in B, a in A}$ with flipped projections $pi'_1(b, a) = a$, $pi'_2(b, a) = b$. Both represent $X |-> op("Set")(X, A) times op("Set")(X, B)$ (@co2-prop-product-representable), with representations $rho$ and $rho'$. Evaluating the recipe $phi = (rho')^(-1)_P (rho_P (1_P))$ of @co2-thm-representing-unique sends $1_P$ to $(pi_1, pi_2)$, then to the unique map $P -> P'$ compatible with projections: $phi(a, b) = (b, a)$, the unique canonical swap isomorphism.
] <co2-ex-product-uniqueness>

#remark("Consequences for the vocabulary")[
  This theorem justifies the definite article. A product of $A$ and $B$, a tensor
  product of $V$ and $W$, and a free group on a set are each determined up to a unique
  isomorphism commuting with the respective universal element, so their definitions may be
  stated purely as universal properties and the constructions may be chosen for convenience.
  Riehl, Corollary 2.3.2 is this statement; Riehl, Proposition 2.3.1 is the special case in
  which the two representations are hom functors, which is how it is usually proved.
]

Both opening questions are now answered: every natural transformation out of a hom functor $"Hom"(A, -)$ is uniquely pinned down by the single element $alpha_A (1_A) in F(A)$, and the Yoneda embedding $y : C -> [C^op, op("Set")]$ preserves all morphism and isomorphism structure without loss, guaranteeing that any universal object is unique up to unique isomorphism. @co2-unit-limits unifies products, equalizers, pullbacks, and directed colimits under one general diagram-cone universal property.

#key-idea[
  The *Yoneda lemma* identifies natural transformations $"Hom"(A, -) => F$ bijectively with elements of $F(A)$ via evaluation at $1_A$. As a consequence, universal properties correspond to universal elements, the *Yoneda embedding* $y : C -> [C^op, op("Set")]$ is fully faithful, and any two objects representing the same functor are canonically isomorphic.
]

== Exercises

#exercise("Representability of the forgetful functor from monoids (foundational)")[
  Let $U : op("Mon") -> op("Set")$ be the forgetful functor from monoids, with $U(M)$ the
  underlying set. (a) Show that $U$ is represented by $(NN, +, 0)$, by writing down the
  bijection $"Hom"(NN, M) tilde.eq U(M)$ and its inverse. (b) Verify naturality on a monoid
  homomorphism $h : M -> N$, identifying which side of the square is which. (c) Say what the
  universal element is, and check it against @co2-def-universal-element.
] <co2-exer-monoid-representable>

#exercise("The Yoneda inverse, by hand")[
  Let $C$ be locally small, $A in op("ob") C$, and $F = "Hom"(A, -) : C -> op("Set")$.
  (a) For $x = 1_A in F(A)$, compute $alpha^x_B (f)$ for $f : A -> B$ and identify the
  resulting natural transformation. (b) For $x in F(A)$ arbitrary, write out $alpha^x$ and
  verify the square of @co2-lem-yoneda-naturality at a morphism $h : B -> B'$ without quoting
  the lemma. (c) Show that $Phi_A (alpha^x) = x$ and $Psi_A (Phi_A (alpha)) = alpha$ for $alpha$
  arbitrary, where $Phi_A$ and $Psi_A$ are the maps of @co2-thm-yoneda-lemma.
] <co2-exer-yoneda-inverse>

#exercise("Computing a naturality square")[
  Let $cal(P) : op("Set")^op -> op("Set")$ be the power-set functor of
  @co2-ex-powerset-represented, and let $f : X -> Y$ be a function. (a) Draw the naturality
  square for the isomorphism $cal(P) tilde.eq "Hom"(-, Omega)$ at $f$, and compute the common
  value of the two composites at a subset $T subset.eq Y$. (b) Apply
  @co2-lem-yoneda-naturality with domain category $op("Set")^op$, $A = Omega$,
  $F = cal(P)$ and $x = {1}$. Compute both paths on the characteristic function $chi_T$
  and compare their common value with the subset classified by the answer to (a).
] <co2-exer-naturality-square>

#exercise("Uniqueness from Yoneda")[
  Let $F : C^op -> op("Set")$ be represented both by $A$ and by $A'$, with representations
  $rho$ and $rho'$. (a) Define $f = (rho')^(-1)_A (rho_A (1_A))$ and show directly, using the
  naturality of $(rho')^(-1) compose rho$, that $f$ is an isomorphism. (b) Show that $f$ is the
  only isomorphism $phi$ with $rho' compose "Hom"(-, phi) = rho$. (c) Explain in two sentences
  why the argument does not construct $A$ from $F$.
] <co2-exer-uniqueness-yoneda>

#exercise("Initial objects as representations")[
  Let $C$ be a locally small category and let $1$ denote the constant functor $C -> op("Set")$
  with value the singleton set ${dot}$. (a) Show that the pair $(A, dot)$ is a universal
  element of $1$ at $A$ exactly when there is precisely one morphism $A -> B$ for every
  object $B$, and deduce that $A$ is initial if and only if $1$ is representable at $A$.
  (b) State and prove the dual statement for terminal objects and contravariant
  representability. (c) Compare the two proofs of the criterion --- the one through universal
  elements and the one through @co2-ex-initial-terminal-repr --- and say which hypothesis each uses.
] <co2-exer-initial-representable>

#exercise("Reading the Lean declarations")[
  Consider the region `co2-yoneda` of `lean/Categories/Yoneda.lean`. (a) Explain, in
  terms of @co2-lem-yoneda-naturality, what the `naturality` field of `yonedaOfElement`
  proves. (b) Explain why `yonedaEquiv_yonedaOfElement` uses that $F$ maps the identity of `op X` to the identity of `F.obj (op X)`.
  (c) State which of the two composites of the bijection the file does *not* prove inside the
  displayed region, and where it is proved.
] <co2-exer-lean>
