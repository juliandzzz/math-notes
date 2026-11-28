#import "/notes/common/references.typ": part-ref, note-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, lean-source
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Adjunctions <co2-unit-adjunctions>

In Chapter 2, two categories were declared equivalent when functors $F : C -> D$ and $G : D -> C$ satisfy $G compose F tilde.eq 1_C$ and $F compose G tilde.eq 1_D$---each object recovers itself up to isomorphism after a round trip. Almost every natural pair of forward-and-backward constructions fails that rigid requirement. Sending a set $X$ to the free monoid $X^*$ of finite words and forgetting a monoid $M$ to its underlying set $|M|$ does not give mutually inverse functors: the canonical map $X -> |X^*|$ reaches only singleton words and misses the empty word, while the evaluation map $(|M|)^* -> M$ sends both the empty word and the one-letter word $[1_M]$ to $1_M$. Likewise, rounding a real number up via the ceiling map $ceil(-) : RR -> ZZ$ and embedding $iota : ZZ arrow.hook RR$ are not inverses ($ceil(2.3) = 3 != 2.3$).

Yet in both pairs, *morphisms* match up seamlessly: a monoid homomorphism $X^* -> M$ carries the exact same information as a function $X -> |M|$, and an integer inequality $ceil(x) <= n$ holds precisely when $x <= iota(n)$. What weaker, directional relationship links $F$ and $G$ by matching morphisms rather than objects---and why does this single relationship force every right adjoint to preserve limits and every left adjoint to preserve colimits?

#prerequisites[
  - *Formal Part II Core:* Categories and thin categories (@co2-def-category, @co2-ex-poset); opposite categories and duality (@co2-def-opposite, @co2-thm-duality); functors, natural transformations, and natural isomorphisms (@co2-def-functor, @co2-def-natural-transformation, @co2-def-natural-isomorphism); representable functors, Yoneda lemma, and uniqueness of representing objects (@co2-def-representable, @co2-thm-yoneda-lemma, @co2-thm-representing-unique); and limits, colimits, and preservation (@co2-def-limit, @co2-def-preserves).
  - *Formal Part I Core:* Preorders (#part-ref(<co3-def-preorder>, [Part I Chapter 3])); function spaces and currying (#part-ref(<co4-def-function-space>, [Part I Chapter 4]), #part-ref(<co4-prop-currying-naturality>, [currying naturality])); and monoids, groups, homomorphisms, and free monoids (#part-ref(<co6-def-monoid>, [Part I Chapter 6]), #part-ref(<co6-thm-free-monoid>, [free monoid])).
  - *Informal intuition (for motivation only):* Real numbers with ceiling rounding, free groups on sets of generators, and abelianization of groups appear in concrete examples; all general theorems and proofs rely strictly on category theory and Part I sets, preorders, and monoids.
]

== Reading Guide

#reading-guide((
  ("Adjoint functors, hom-set form", [#("\u{00A7}")4.1], [@co2-sec-adjoint-functors]),
  ("Naturality in both variables", [#("\u{00A7}")4.1], [@co2-sec-adjoint-functors]),
  ("Unit, counit, triangle identities", [#("\u{00A7}")4.2], [@co2-sec-unit-counit]),
  ("Hom-set data equals unit\u{2013}counit data", [#("\u{00A7}")4.1--#("\u{00A7}")4.2], [@co2-sec-correspondence]),
  ("Universal arrows", [#("\u{00A7}")4.2], [@co2-sec-universal-arrows]),
  ("Free monoids and forgetful functors", [#("\u{00A7}")4.1], [@co2-sec-free-forgetful]),
  ("Uniqueness of adjoints", [#("\u{00A7}")4.1], [@co2-thm-adjoint-unique]),
  ("Right adjoints preserve limits", [#("\u{00A7}")4.5], [@co2-sec-right-adjoint-limits]),
))

Two entries are assembled from more than one section: the equivalence of the two
presentations (Riehl #("\u{00A7}")4.1 for the hom-set definition, #("\u{00A7}")4.2 for the unit--counit
definition) is proved here in both directions, because Riehl writes out only one,
and the elementwise verification for $op("Free") tack.l U$ in @co2-sec-free-forgetful is
written out in full for this chapter.

== Adjoint Functors <co2-sec-adjoint-functors>

#recall("Representable functors and uniqueness")[
  By @co2-def-representable and @co2-thm-representing-unique, an object $G B$ represents a contravariant functor $C(-, G B) tilde.eq H(-)$ when natural bijections identify morphisms into $G B$ with elements of $H(A)$, and any two representing objects of $H$ admit a unique isomorphism commuting with the representations.
]

The forgetful functor $U : op("Mon") -> op("Set")$ discards the multiplication;
its partner $op("Free") : op("Set") -> op("Mon")$ sends a set $X$ to the monoid of words in
the letters of $X$, so monoid homomorphisms out of $op("Free") X$ correspond to functions out
of $X$. Similarly, in $op("Set")$, the functor $X |-> X^A$ *internalizes* the hom-set so that
functions $X times A -> Y$ correspond to functions $X -> Y^A$. Both situations are instances
of a *natural bijection of hom-sets* relating arrows out of $F A$ to arrows into $G B$.

#definition("Adjunction")[
  Let $F : C -> D$ and $G : D -> C$ be functors. An _adjunction from $F$ to $G$_
  is a family of bijections
  $
    phi_(A, B) : D(F A, B) -> C(A, G B), quad A in C, B in D,
  $
  natural in *both* variables. Naturality in $A$ means that for every
  $f : A' -> A$ and $h : F A -> B$,
  $
    phi_(A', B) (h compose F f) = phi_(A, B)(h) compose f,
  $
  and naturality in $B$ means that for every $g : B -> B'$ and $h : F A -> B$,
  $
    phi_(A, B')(g compose h) = G g compose phi_(A, B)(h).
  $
  The morphism $phi_(A, B)(h) : A -> G B$ is the _transpose_ of $h$.
] <co2-def-adjunction>

Composing on the right of $h : F A -> B$ by a morphism $F f$ transposes to
composing on the right by $f$ inside $C$, and composing on the left of $h$ by $g : B -> B'$
transposes to composing on the left by $G g$. The asymmetry between "$F f$ before $h$"
and "$G g$ after $h$" is the heart of the definition, reflecting that $F$ sits in the
domain of $D(F A, B)$ while $G$ sits in the codomain of $C(A, G B)$.

#remark("Naturality in two variables is one condition")[
  For locally small $C$ and $D$ (or in a large enough common universe for their
  hom-types), the two equations express naturality of one isomorphism
  $phi : op("Hom")_D (F -, -) => op("Hom")_C (-, G -)$ between functors
  $C^op times D -> op("Set")$, since naturality in two variables is naturality in
  each variable separately. Bijectivity of every component makes transposing reversible.
]

#definition("Left and right adjoint")[
  If there is an adjunction from $F$ to $G$, we write $F tack.l G$ and say that $F$
  is a _left adjoint_ of $G$ and that $G$ is a _right adjoint_ of $F$. A functor
  is a left adjoint if it is a left adjoint of some functor, and a right adjoint
  if it is a right adjoint of some functor.
] <co2-def-left-right>

Before proving general theorems, let us compute two concrete adjunctions by hand---one in preorders and one in $op("Set")$---to see exactly what $phi_(A, B)$ and its asymmetry look like.

#example("A Galois connection by hand: ceiling and inclusion")[
  View the posets $(RR, <=)$ and $(ZZ, <=)$ as thin categories (@co2-ex-poset). Let $iota : ZZ -> RR$ be the inclusion $n |-> n$, and let $ceil(-) : RR -> ZZ$ be the ceiling function sending $x in RR$ to the least integer $n >= x$. Both are monotone, hence functors. Because each hom-set in a poset has size $1$ if $<=$ holds and $0$ otherwise, a bijection $ZZ(ceil(x), n) tilde.eq RR(x, iota(n))$ is simply the equivalence
  $ ceil(x) <= n <==> x <= iota(n) quad (forall x in RR, forall n in ZZ). $
  For instance, $ceil(2.3) = 3 <= 3$ matches $2.3 <= 3$, while $ceil(2.3) = 3 <= 2$ fails just as $2.3 <= 2$ fails. Naturality holds automatically because parallel arrows in a poset are unique. Notice that $ceil(-) tack.l iota$, but only one composite is the identity: $x <= iota(ceil(x))$ can be strict ($2.3 < 3$), while $ceil(iota(n)) = n$ for every $n in ZZ$. (Dually, the floor function satisfies $iota tack.l floor(-)$, since $n <= floor(x) <==> iota(n) <= x$.)
] <co2-ex-galois-ceil>

#example("Product\u{2013}hom currying in Set by hand")[
  Fix a set $A = {0, 1}$ and consider the functors $F = (-) times A : op("Set") -> op("Set")$ ($X |-> X times A$, $f |-> f times 1_A$) and $G = (-)^A : op("Set") -> op("Set")$ ($Y |-> op("Set")(A, Y)$, $g |-> (g compose -)$). Define the currying map
  $ phi_(X, Y) : op("Set")(X times A, Y) -> op("Set")(X, Y^A), quad phi_(X, Y)(h)(x)(a) := h(x, a), $
  with inverse uncurrying $phi^(-1)_(X, Y)(k)(x, a) := k(x)(a)$. Concretely, for $X = {u, v}$ and $Y = {p, q}$, the function $h : X times A -> Y$ given by $h(u, 0) = p, h(u, 1) = q, h(v, 0) = q, h(v, 1) = q$ transposes to $k = phi_(X, Y)(h) : X -> Y^A$ sending $u$ to the map $(0 |-> p, 1 |-> q)$ and $v$ to the constant map $(0 |-> q, 1 |-> q)$.

  Naturality in $X$ along $f : X' -> X$ holds because
  $
    (phi_(X', Y)(h compose (f times 1_A)))(x')(a)
    &= h(f(x'), a) \
    &= (phi_(X, Y)(h) compose f)(x')(a),
  $
  and naturality in $Y$ along $g : Y -> Y'$ holds because
  $
    (phi_(X, Y')(g compose h))(x)(a)
    &= g(h(x, a)) \
    &= (G g compose phi_(X, Y)(h))(x)(a).
  $
  Hence $(-) times A tack.l (-)^A$.
] <co2-ex-currying-worked>

#example("The standard adjunctions")[
  - $op("Free") tack.l U$ between $op("Set")$ and $op("Mon")$: free monoids, built
    from words (@co2-thm-free-forgetful); the same pattern gives free groups,
    rings and modules.
  - $(-) times A tack.l (-)^A$ in $op("Set")$ (@co2-ex-currying-worked): currying.
  - For a category with binary products, the diagonal $Delta : C -> C times C$
    ($A |-> (A, A)$) is left adjoint to the product functor $((X, Y) |-> X times Y)$, because pairs $(f : A -> X, g : A -> Y)$ correspond bijectively to maps $A -> X times Y$; with coproducts, $Delta$ is right adjoint to the coproduct functor.
  - Between preorders, adjunctions are Galois connections: monotone maps
    $f : P -> Q$, $g : Q -> P$ with $f a <= b <==> a <= g b$ (@co2-ex-galois-ceil).
  - The abelianization $G |-> G^op("ab") = G slash [G, G]$ is left adjoint to the inclusion of
    abelian groups into groups (@co2-ex-free-groups).
] <co2-ex-adjoint-examples>

#key-idea[
  An adjunction relates two functors by a natural bijection of hom-sets
  $D(F A, B) tilde.eq C(A, G B)$, not by an isomorphism of objects $G F A tilde.eq A$
  or $F G B tilde.eq B$. Proofs proceed by transposing morphisms along $phi_(A, B)$,
  applying naturality in $A$ or $B$, and transposing back.
]

Whether a functor $F$ has a right adjoint is a property of $F$ alone, because any two right adjoints to $F$ are canonically isomorphic.

#theorem("Adjoints are unique up to unique isomorphism")[
  Let $F : C -> D$ and suppose $F tack.l G$ and $F tack.l G'$. Then there is a unique
  natural isomorphism $theta : G tilde.eq G'$ compatible with the two adjunctions:
  $
    &exists! theta : G tilde.eq G', forall A in op("ob") C, forall B in op("ob") D, \
    &quad forall h : F A -> B, quad phi'_(A, B)(h) = theta_B compose phi_(A, B)(h).
  $
] <co2-thm-adjoint-unique>

*Proof strategy.* Fix $B in D$: the adjunction bijections make both $G B$ and $G' B$ representations of the presheaf $A |-> D(F A, B)$, so Yoneda uniqueness (@co2-thm-representing-unique) supplies a unique compatible isomorphism $theta_B : G B -> G' B$ at each object $B$. Naturality of $theta$ across $g : B -> B'$ then follows by applying the inverse representation $(phi')^(-1)$ and naturality of both adjunctions in $B$.

#proof[
  Let $phi_(A, B) : D(F A, B) -> C(A, G B)$ and $phi'_(A, B) : D(F A, B) -> C(A, G' B)$ be the
  two adjunction bijections. For each fixed $B in D$, naturality in $A$ makes
  $rho_B := phi^(-1)_(-, B) : C(-, G B) tilde.eq D(F -, B)$ and
  $rho'_B := (phi')^(-1)_(-, B) : C(-, G' B) tilde.eq D(F -, B)$ two representations of the
  presheaf $D(F -, B) : C^op -> op("Set")$. Here the set universe is chosen large
  enough to contain the hom-types of $C$ and $D$.
  @co2-thm-representing-unique, for each $B in D$ there is a unique isomorphism
  $theta_B : G B -> G' B$ satisfying $rho'_B compose C(-, theta_B) = rho_B$---equivalently,
  $phi'_(A, B)(h) = theta_B compose phi_(A, B)(h)$ for all $A in C$ and $h : F A -> B$. Explicitly,
  evaluating at $A = G B$ and $1_(G B)$ gives $theta_B = phi'_(G B, B)(phi^(-1)_(G B, B)(1_(G B)))$.

  To prove that $theta : G => G'$ is natural, let $g : B -> B'$ in $D$. Since
  $(rho'_(B'))_(G B) = (phi')^(-1)_(G B, B')$ is a bijection, it suffices to show that
  $theta_(B') compose G g$ and $G' g compose theta_B$ have the same image under $(phi')^(-1)_(G B, B')$.
  Using compatibility $rho'_(B') compose C(-, theta_(B')) = rho_(B')$ and naturality of $phi$ in $B$,
  $
    (phi')^(-1)_(G B, B')(theta_(B') compose G g)
      &= (rho'_(B'))_(G B)(theta_(B') compose G g) \
      &= (rho_(B'))_(G B)(G g compose 1_(G B)) \
      &= phi^(-1)_(G B, B')(G g compose 1_(G B)) \
      &= g compose phi^(-1)_(G B, B)(1_(G B)).
  $
  On the other hand, by naturality of $phi'$ in $B$ and compatibility at $B$,
  $
    (phi')^(-1)_(G B, B')(G' g compose theta_B)
      &= g compose (phi')^(-1)_(G B, B)(theta_B compose 1_(G B)) \
      &= g compose (rho'_B)_(G B)(theta_B) \
      &= g compose (rho_B)_(G B)(1_(G B)) \
      &= g compose phi^(-1)_(G B, B)(1_(G B)).
  $
  The two images agree, so $theta_(B') compose G g = G' g compose theta_B$. Since every
  component $theta_B$ is an isomorphism, $theta : G tilde.eq G'$ is a natural isomorphism
  (@co2-prop-natural-iso-components), and uniqueness at each component $B$ forces uniqueness
  as a natural transformation (compare Riehl #("\u{00A7}")4.1).
]

== Units, Counits, and the Triangle Identities <co2-sec-unit-counit>

The hom-set definition (@co2-def-adjunction) quantifies over all pairs $(A, B)$ and all morphisms between them. Just as the Yoneda lemma compressed an entire natural transformation into the image of $1_A$, an adjunction is completely encoded by two special families of morphisms obtained by transposing the identities $1_(F A)$ and $1_(G B)$.

#definition("Unit and counit")[
  Let $F tack.l G$ with bijections $phi$. The _unit_ is the natural transformation
  $eta : 1_C => G compose F$ with components
  $
    eta_A := phi_(A, F A)(1_(F A)) : A -> G F A,
  $
  and the _counit_ is the natural transformation
  $epsilon : F compose G => 1_D$ with components
  $
    epsilon_B := phi^(-1)_(G B, B)(1_(G B)) : F G B -> B.
  $
  Naturality of $eta$ and $epsilon$ is proved from @co2-def-adjunction in
  @co2-thm-hom-to-unitcounit, so that the notation is legitimate.
] <co2-def-unit-counit>

Once $eta$ and $epsilon$ are defined, every transpose $phi_(A, B)(h)$ and inverse transpose $phi^(-1)_(A, B)(k)$ is computed by a one-line formula from $eta_A$ and $epsilon_B$ (proved in @co2-thm-hom-to-unitcounit).

#proposition("Transposition formulas")[
  Let $F tack.l G$ with unit $eta$ and counit $epsilon$ as above. Then for every
  $h : F A -> B$ and $k : A -> G B$,
  $
    phi_(A, B)(h) = G h compose eta_A, quad
    phi^(-1)_(A, B)(k) = epsilon_B compose F k.
  $
] <co2-prop-transposition-formulas>

The two natural transformations are drawn on the pair of categories:

#dgm-img("part2-core-unit05-adjunctions-181")

The loops are the endofunctors: $eta$ is a 2-cell $1_C => G compose F$ at $C$
and $epsilon$ is a 2-cell $F compose G => 1_D$ at $D$. The unit goes *into*
$G compose F$ and the counit *out of* $F compose G$; reversing either would give
a different and generally non-existent structure.

Not every pair of natural transformations $eta : 1_C => G F$ and $epsilon : F G => 1_D$ defines an adjunction: to guarantee that the transposition formulas above are mutually inverse, $eta$ and $epsilon$ must cancel via the two *triangle identities*.

#definition("Triangle identities")[
  The unit and counit satisfy, for every $A in C$ and $B in D$, the
  componentwise identities
  $
    epsilon_(F A) compose F eta_A = 1_(F A), quad ("left triangle"),
  $
  $
    G epsilon_B compose eta_(G B) = 1_(G B), quad ("right triangle"),
  $
  and, equivalently, the identities of natural transformations
  $epsilon F compose F eta = 1_F$ and $G epsilon compose eta G = 1_G$, where
  $F eta : F => F compose G compose F$ and
  $epsilon F : F compose G compose F => F$ are the whiskerings of $eta$ and
  $epsilon$ by the functor $F$.
] <co2-def-triangle>

The componentwise forms are commuting triangles in $D$ and in $C$:

#dgm-img("part2-core-unit05-adjunctions-212")

Both triangles say that applying the unit followed by the counit along $F$ is the identity on $F$, and along $G$ is the identity on $G$. Let us see these objects and equations concretely in the currying adjunction---and see why *both* triangles are genuinely needed.

#example("Unit, counit, and triangle identities for currying in Set")[
  Return to $(-) times A tack.l (-)^A$ in $op("Set")$ (@co2-ex-currying-worked), with $A = {0, 1}$.
  - *Unit:* $eta_X = phi_(X, X times A)(1_(X times A)) : X -> (X times A)^A$ sends each $x in X$ to the pairing function $a |-> (x, a)$. Because $A$ is nonempty, $eta_X$ is injective, yet when $X = {u, v}$ it has size $2$ while $(X times A)^A$ has size $4^2 = 16$, so $eta_X$ is far from surjective.
  - *Counit:* $epsilon_Y = phi^(-1)_(Y^A, Y)(1_(Y^A)) : Y^A times A -> Y$ is the *evaluation map* $epsilon_Y (g, a) = g(a)$. When $Y = {p, q}$, $epsilon_Y$ is surjective (evaluate constant functions) yet maps both $(a |-> p, 0)$ and $(g_1, 0)$---where $g_1 (0) = p$ and $g_1 (1) = q$---to the same output $p$, so it is not injective.
  - *Left triangle:* For $(x, a) in X times A$,
    $ (epsilon_(X times A) compose (eta_X times 1_A))(x, a) = epsilon_(X times A)(eta_X (x), a) = eta_X (x)(a) = (x, a). $
  - *Right triangle:* For $g in Y^A$ and $a in A$,
    $ ((epsilon_Y)^A compose eta_(Y^A))(g)(a) = epsilon_Y (eta_(Y^A)(g)(a)) = epsilon_Y (g, a) = g(a). $
  Both triangle identities hold identically, recovering the exact transposition formulas $phi_(X, Y)(h)(x)(a) = (G h compose eta_X)(x)(a) = h(x, a)$ and $phi^(-1)_(X, Y)(k)(x, a) = (epsilon_Y compose F k)(x, a) = k(x)(a)$.
] <co2-ex-currying-triangles>

#example("A pair satisfying the right triangle while failing the left")[
  Take $C = D = op("Set")$, $F(X) = X times {0, 1}$, and $G = 1_(op("Set"))$. Define natural transformations $eta_X : X -> X times {0, 1}$ by $eta_X (x) = (x, 0)$ and $epsilon_Y : Y times {0, 1} -> Y$ by the first projection $epsilon_Y (y, b) = y$. Then the *right* triangle identity holds at every set $Y$:
  $ (G epsilon_Y compose eta_(G Y))(y) = epsilon_Y (y, 0) = y = 1_Y (y). $
  Yet the *left* triangle identity fails at every nonempty set $X$: for any $x in X$,
  $ (epsilon_(F X) compose F eta_X)(x, 1) = epsilon_(X times {0, 1})((x, 0), 1) = (x, 0) != (x, 1). $
  Indeed $F$ is *not* left adjoint to $1_(op("Set"))$: for $X = {u}$ and $Y = {0, 1}$, $|op("Set")(X times {0, 1}, Y)| = 4 != 2 = |op("Set")(X, Y)|$. Passing to the opposite categories, with $G^op$ on the left and $F^op$ on the right, interchanges the unit with the counit and the two triangles. Thus neither triangle identity implies the other.
] <co2-ex-one-triangle-fails>

== The Two Presentations Are Equivalent <co2-sec-correspondence>

#theorem("From a hom-set bijection to a unit and counit")[
  Let $F tack.l G$ with bijections $phi$, and let $eta$, $epsilon$ be defined as in
  @co2-def-unit-counit. Then:
  - $eta$ and $epsilon$ are natural transformations;
  - they satisfy both triangle identities of @co2-def-triangle;
  - every transpose is given by the formulas of
    @co2-prop-transposition-formulas.
] <co2-thm-hom-to-unitcounit>

*Proof strategy.* Derive the transposition formulas by applying naturality of $phi$ and $phi^(-1)$ to the identities $1_(F A)$ and $1_(G B)$, deduce both triangle identities by evaluating these formulas at $epsilon_B$ and $eta_A$, and establish naturality of $eta$ and $epsilon$ directly from naturality of $phi$ and injectivity of $phi_(G B, B')$.

#proof[
  *(1) The transposition formulas.* Let $h : F A -> B$. By naturality in $B$
  with $g := h$ and $h := 1_(F A)$,
  $
    phi_(A, B)(h) = phi_(A, B)(h compose 1_(F A))
      = G h compose phi_(A, F A)(1_(F A)) = G h compose eta_A.
  $
  Transposing the naturality equation in $A$ gives, for $f : A' -> A$ and
  $k : A -> G B$, the identity
  $
    phi^(-1)_(A', B)(k compose f) = phi^(-1)_(A, B)(k) compose F f.
  $
  Apply this with $A' := A$, with $A$ replaced by $G B$, with $f := k$ and $k := 1_(G B)$: the left
  side becomes $phi^(-1)_(A, B)(1_(G B) compose k) = phi^(-1)_(A, B)(k)$
  and the right side becomes $epsilon_B compose F k$. This is the second formula.

  *(2) The triangle identities.* By the first formula with $A := G B$ and
  $h := epsilon_B$,
  $
    G epsilon_B compose eta_(G B) = phi_(G B, B)(epsilon_B)
      = phi_(G B, B)(phi^(-1)_(G B, B)(1_(G B))) = 1_(G B),
  $
  which is the right triangle. By the second formula with $B := F A$ and
  $k := eta_A$,
  $
    epsilon_(F A) compose F eta_A = phi^(-1)_(A, F A)(eta_A)
      = phi^(-1)_(A, F A)(phi_(A, F A)(1_(F A))) = 1_(F A),
  $
  which is the left triangle.

  *(3) Naturality of $eta$ and $epsilon$.* Let $f : A' -> A$. By naturality in
  $A$, then in $B$ with $g := F f$ and $h := 1_(F A')$,
  $
    eta_A compose f = phi_(A, F A)(1_(F A)) compose f
      = phi_(A', F A)(F f) = G F f compose eta_(A'),
  $
  which is naturality of $eta$. For $epsilon$ let $g : B -> B'$. The morphisms
  $epsilon_(B') compose F G g$ and $g compose epsilon_B$ both live in
  $D(F G B, B')$ and $phi_(G B, B')$ is injective, so it suffices to compare
  their transposes. By the first formula, naturality of $eta$ at $G g$, and the
  right triangle identity at $B'$,
  $
    phi(epsilon_(B') compose F G g)
      = G epsilon_(B') compose G F G g compose eta_(G B)
      = (G epsilon_(B') compose eta_(G B')) compose G g = G g,
  $
  while by the first formula and the right triangle identity at $B$,
  $ phi(g compose epsilon_B) = G g compose G epsilon_B compose eta_(G B) = G g. $
  The transposes agree, hence $epsilon_(B') compose F G g = g compose epsilon_B$.
]

The converse needs no representable functors and no limits: given natural
transformations satisfying both triangles, the two formulas of
@co2-prop-transposition-formulas are literally mutual inverses.

#theorem("From a unit, a counit and the triangles to a hom-set bijection")[
  Let $F : C -> D$ and $G : D -> C$ be functors and let
  $eta : 1_C => G compose F$, $epsilon : F compose G => 1_D$ be natural
  transformations satisfying both triangle identities of @co2-def-triangle. For
  $A in C$, $B in D$ define
  $
    phi_(A, B) : D(F A, B) -> C(A, G B), quad phi_(A, B)(h) := G h compose eta_A,
  $
  $
    psi_(A, B) : C(A, G B) -> D(F A, B), quad psi_(A, B)(k) := epsilon_B compose F k.
  $
  Then $psi_(A, B)$ is inverse to $phi_(A, B)$ and $phi$ is natural in both
  variables.
] <co2-thm-unitcounit-to-hom>

*Proof strategy.* Show that $psi compose phi = 1$ and $phi compose psi = 1$ by using naturality of $epsilon$ and $eta$ to slide $h$ and $k$ past the counit and unit until the triangle identities collapse the middle composite, then verify naturality of $phi$ in both variables from functoriality of $G$ and naturality of $eta$.

#proof[
  *(1) $psi compose phi$ is the identity.* Let $h : F A -> B$. Then
  $
    psi(phi(h)) = epsilon_B compose F (G h compose eta_A)
      = epsilon_B compose F G h compose F eta_A,
  $
  and regrouping, using naturality of $epsilon$ at $h$ in the form
  $epsilon_B compose F G h = h compose epsilon_(F A)$, gives
  $
    psi(phi(h)) = (h compose epsilon_(F A)) compose F eta_A
      = h compose (epsilon_(F A) compose F eta_A) = h
  $
  by the left triangle identity at $A$.

  *(2) $phi compose psi$ is the identity.* Let $k : A -> G B$. Then
  naturality of $eta$ at $k$ rewrites $G F k compose eta_A = eta_(G B) compose k$,
  so
  $
    phi(psi(k)) = G (epsilon_B compose F k) compose eta_A
      = G epsilon_B compose (G F k compose eta_A)
      = (G epsilon_B compose eta_(G B)) compose k = k
  $
  by the right triangle identity at $B$.

  *(3) Naturality in both variables.* For $g : B -> B'$ and $h : F A -> B$,
  $ phi_(A, B')(g compose h) = G g compose (G h compose eta_A) = G g compose phi_(A, B)(h). $
  For $f : A' -> A$ and $h : F A -> B$, naturality of $eta$ at $f$ in the form
  $G F f compose eta_(A') = eta_A compose f$ gives
  $ phi_(A', B)(h compose F f) = G h compose (G F f compose eta_(A')) = (G h compose eta_A) compose f = phi_(A, B)(h) compose f. $
  Hence $phi$ is a natural family of bijections, that is, an adjunction from
  $F$ to $G$.
]

#remark("The two constructions are inverse to each other")[
  Formula (1) of @co2-thm-hom-to-unitcounit recovers $phi$ from $(eta, epsilon)$,
  and @co2-thm-unitcounit-to-hom builds a bijection whose associated unit and
  counit are the given ones. Hence on a fixed pair of functors, adjunction
  structures correspond bijectively to pairs $(eta, epsilon)$ of natural
  transformations satisfying the triangles. Lean formalizes the two directions as
  `Adjunction.mkOfHomEquiv` and `Adjunction.mkOfUnitCounit`.
]

#block(breakable: false)[
  #lean-source("/lean/Categories/Adjunctions.lean", "co2-adjunctions")
  #lean-snippet("/lean/Categories/Adjunctions.lean", "co2-adjunctions")
]

The lemma `homEquiv_comp_counit` is the inverse-then-forward calculation in
part (2) of the proof of @co2-thm-unitcounit-to-hom. Naturality of $eta$ moves
the unit past $g$ and the right triangle collapses the composite.

== Universal Arrows <co2-sec-universal-arrows>

Every morphism $v : A -> G B$ factors through $eta_A : A -> G F A$ as
$v = G g compose eta_A$ for a unique $g : F A -> B$. Formulating this universal
factorization one object $A$ at a time lets us build a left adjoint functor from
scratch without guessing $F$ on morphisms first.

#definition("Universal arrow from an object to a functor")[
  Let $G : D -> C$ be a functor and $A in C$. A _universal arrow from $A$ to
  $G$_ is a pair $(B, u)$ with $B in D$ and $u : A -> G B$ through which every
  arrow $v : A -> G B'$ factors uniquely:
  $
    &(B, u) "is universal from" A "to" G \
    &quad <=> forall B' in op("ob") D, forall v : A -> G B', exists! g : B -> B', (v = G g compose u).
  $
] <co2-def-universal-arrow>

#dgm-img("part2-core-unit05-adjunctions-377")

For locally small $C$ and $D$ (or in a large enough common universe for their
hom-types), a universal arrow is the same thing as a representation of the
functor $C(A, G -) : D -> op("Set")$: a representing object $B$ together with
the universal element $u in C(A, G B)$. This is why the language of universal
properties of @co2-unit-yoneda and the language of adjunctions coincide.

#proposition("Adjunctions are families of universal arrows")[
  Let $G : D -> C$ be a functor.
  - If $F tack.l G$, then for every $A in C$ the pair $(F A, eta_A)$ is a universal
    arrow from $A$ to $G$.
  - Conversely, suppose a universal arrow $(F_0 A, eta_A)$ from $A$ to $G$ is
    chosen for every $A in C$. Then $F_0$ extends to a functor $F : C -> D$ left
    adjoint to $G$, with unit $eta$.
] <co2-prop-universal-arrows>

*Proof strategy.* For the forward claim, transposition along $phi_(A, B)$ turns $v = G g compose eta_A$ directly into $g = phi^(-1)_(A, B)(v)$. For the converse, use the universal property of $(F_0 A', eta_(A'))$ to lift $eta_A compose f$ to $F f$, forcing functoriality and naturality of $eta$ by uniqueness; apply universality at $1_(G B)$ to define $epsilon_B$ and get the right triangle by construction; and deduce naturality of $epsilon$ and the left triangle by uniqueness cancellation against universal arrows.

#proof[
  *(1) Forward direction.* Assume $F tack.l G$. Let $A in C$ and $v : A -> G B$, and put
  $g := phi^(-1)_(A, B)(v) : F A -> B$. By @co2-prop-transposition-formulas,
  $v = phi_(A, B)(g) = G g compose eta_A$, so $g$ exists. If $g' : F A -> B$ also
  satisfies $G g' compose eta_A = v$, then $phi_(A, B)(g') = v$, and
  $phi_(A, B)$ is injective, so $g' = g$. Hence $(F A, eta_A)$ is universal from
  $A$ to $G$.

  *(2) Converse direction.* Suppose $(F_0 A, eta_A)$ is universal from $A$ to $G$ for each $A in C$.
  Uniqueness of factoring through $(F_0 A, eta_A)$ implies the *cancellation rule*:
  $
    "if" u, v : F_0 A -> B "satisfy" G u compose eta_A = G v compose eta_A, "then" u = v,
  $
  because both $u$ and $v$ factor the same morphism $G u compose eta_A : A -> G B$ through $(F_0 A, eta_A)$.
  By analogy with the free monoid $X^*$ of finite words (#part-ref(<co6-thm-free-monoid>, [Part I Chapter 6]), developed categorically in @co2-sec-free-forgetful below), two word homomorphisms $X^* -> M$ agree as soon as they agree on every singleton generator $[x]$; the general rule $G u compose eta_A = G v compose eta_A ==> u = v$ plays the same role, comparing maps out of $F_0 A$ by testing them on the universal arrow $eta_A$.

  _Functoriality of $F$ and naturality of $eta$._ Put $F A := F_0 A$ on objects. Given
  $f : A' -> A$ in $C$, applying universality of $(F A', eta_(A'))$ to
  $eta_A compose f : A' -> G F A$ yields a unique morphism $F f : F A' -> F A$ with
  $G (F f) compose eta_(A') = eta_A compose f$. Since $G (1_(F A)) compose eta_A = eta_A = eta_A compose 1_A$,
  cancellation at $(F A, eta_A)$ applied to $F (1_A)$ and $1_(F A)$ forces $F (1_A) = 1_(F A)$.
  For $f' : A'' -> A'$ and $f : A' -> A$,
  $
    G (F f compose F f') compose eta_(A'') &= G (F f) compose G (F f') compose eta_(A'') \
    &= G (F f) compose eta_(A') compose f' = eta_A compose f compose f',
  $
  so cancellation at $(F A'', eta_(A''))$ applied to $F (f compose f')$ and $F f compose F f'$ forces $F (f compose f') = F f compose F f'$. Hence $F : C -> D$ is a functor,
  and the defining equation $G (F f) compose eta_(A') = eta_A compose f$ is precisely naturality
  of $eta : 1_C => G compose F$.

  _Counit and right triangle._ For each $B in D$, applying universality of
  $(F G B, eta_(G B))$ to $1_(G B) : G B -> G B$ yields a unique morphism
  $epsilon_B : F G B -> B$ satisfying $G epsilon_B compose eta_(G B) = 1_(G B)$, which is the
  right triangle identity.

  _Naturality of $epsilon$._ For $g : B -> B'$, compare $g compose epsilon_B$ and
  $epsilon_(B') compose F G g : F G B -> B'$ by applying $G$ and precomposing with $eta_(G B)$:
  $
    G (g compose epsilon_B) compose eta_(G B) &= G g compose (G epsilon_B compose eta_(G B)) = G g, \
    G (epsilon_(B') compose F G g) compose eta_(G B) &= G epsilon_(B') compose (G F G g compose eta_(G B)) \
    &= (G epsilon_(B') compose eta_(G B')) compose G g = G g,
  $
  where the third equality uses naturality of $eta$ at $G g$. Applying the cancellation rule at
  $(F G B, eta_(G B))$ to the two morphisms $g compose epsilon_B, epsilon_(B') compose F G g : F G B -> B'$ gives $g compose epsilon_B = epsilon_(B') compose F G g$, so $epsilon : F compose G => 1_D$ is natural.

  _Left triangle._ For $A in C$, compare the two morphisms $epsilon_(F A) compose F eta_A$ and $1_(F A) : F A -> F A$ via $(F A, eta_A)$:
  $
    G (epsilon_(F A) compose F eta_A) compose eta_A &= G epsilon_(F A) compose (G F eta_A compose eta_A) \
    &= (G epsilon_(F A) compose eta_(G F A)) compose eta_A = eta_A = G (1_(F A)) compose eta_A,
  $
  using naturality of $eta$ at $eta_A$ and the right triangle at $F A$. Applying cancellation at $(F A, eta_A)$ to $epsilon_(F A) compose F eta_A$ and $1_(F A)$ gives
  $epsilon_(F A) compose F eta_A = 1_(F A)$. By @co2-thm-unitcounit-to-hom, $F tack.l G$ (Riehl #("\u{00A7}")4.2).
]

This is the construction used in practice: to build a left adjoint to $G$ one
does not guess a functor and then a bijection, but solves a universal problem at
each object $A$ separately, and functoriality is forced.

== The Free--Forgetful Adjunction <co2-sec-free-forgetful>

Between $op("Set")$ and $op("Mon")$, the bijection of @co2-def-adjunction
expresses the fact that every function from a set of generators $X$ into the
underlying set of a monoid $M$ extends uniquely to a monoid homomorphism out of
the free monoid $X^*$.

#definition("Free monoid on a set")[
  Let $X$ be a set. A _word_ on $X$ is a finite sequence $x_1 x_2 dots x_n$ of
  elements of $X$, including the _empty word_ $epsilon$ for $n = 0$. The set
  $X^*$ of words is a monoid under concatenation, with unit $epsilon$; it is the
  _free monoid_ on $X$. Mapping a word letterwise along $f : X -> Y$ gives a
  monoid homomorphism $op("Free") f : X^* -> Y^*$, and this is functorial:
  $op("Free") : op("Set") -> op("Mon")$ is a functor.
] <co2-def-free-monoid>

Why must the empty word $epsilon$ be included in $X^*$? Without $epsilon$, $X^*$ would lack an identity element; even with a separate unit adjoined, any homomorphism $X^* -> M$ must send the empty word to $1_M$ so that it respects products of length zero.

#theorem("Free monoids are left adjoint to the forgetful functor")[
  Let $U : op("Mon") -> op("Set")$ be the forgetful functor. Then
  $op("Free") tack.l U$: for every set $X$ and monoid $M$ there is a natural bijection
  $
    op("Mon")(op("Free") X, M) tilde.eq op("Set")(X, U M).
  $
  The unit at $X$ is $eta_X : x |-> [x]$, the singleton word; the counit at $M$
  is the evaluation $epsilon_M$ sending $m_1 m_2 dots m_n$ to the product
  $m_1 m_2 dots m_n$ and $epsilon$ to $1_M$.
] <co2-thm-free-forgetful>

*Proof strategy.* Restrict homomorphisms $op("Free") X -> M$ to length-one words $[x]$ to pass from $op("Mon")(op("Free") X, M)$ to $op("Set")(X, U M)$, extend functions $X -> U M$ multiplicatively across finite words for the inverse, and verify naturality in $X$ and $M$ directly from evaluation on letters.

#proof[
  *The two maps.* Given a monoid homomorphism $phi : op("Free") X -> M$, let
  $Psi(phi) := U phi compose eta_X$, so $Psi(phi)(x) = phi([x])$. Given
  $f : X -> U M$, let $Phi(f) : op("Free") X -> M$ be
  $
    Phi(f)(x_1 x_2 dots x_n) := f(x_1) f(x_2) dots f(x_n), quad
    Phi(f)(epsilon) := 1_M.
  $
  This is a monoid homomorphism: it preserves $epsilon$ by definition, and
  $Phi(f)(u v) = Phi(f)(u) Phi(f)(v)$ because concatenating words concatenates
  the products.

  *The composites are identities.* On generators
  $Psi(Phi(f))(x) = Phi(f)([x]) = f(x)$, so $Psi compose Phi = 1$. For a monoid
  homomorphism $phi$ and a word $x_1 x_2 dots x_n$,
  $
    Phi(Psi(phi))(x_1 x_2 dots x_n)
      &= phi([x_1]) phi([x_2]) dots phi([x_n]) \
      &= phi([x_1] [x_2] dots [x_n]) \
      &= phi(x_1 x_2 dots x_n),
  $
  because $phi$ preserves multiplication and
  $[x_1] [x_2] dots [x_n] = x_1 x_2 dots x_n$; for $n = 0$ both sides are
  $1_M$. Hence $Phi compose Psi = 1$.

  *Naturality.* For $sigma : X -> Y$ and a homomorphism
  $phi : op("Free") Y -> M$, the transpose of $phi compose op("Free") sigma$ is
  $x |-> phi([sigma x]) = Psi(phi) compose sigma$, which is naturality in the
  first variable; for $rho : M -> N$ the transpose of $rho compose phi$ is
  $x |-> rho(phi([x])) = U rho compose Psi(phi)$, which is naturality in the
  second.

  *Unit and counit.* $eta_X = Psi(1_(op("Free") X))$ is $x |-> [x]$, and
  $epsilon_M = Phi(1_(U M))$ is $m_1 m_2 dots m_n |-> m_1 m_2 dots m_n$.
]

In the diagram below, the unit $eta_X : X -> U (op("Free") X)$ is a universal
arrow in the sense of @co2-def-universal-arrow: for each $f : X -> U M$,
$Phi(f) : op("Free") X -> M$ is the unique monoid homomorphism satisfying
$U (Phi(f)) compose eta_X = f$.

#dgm-img("part2-core-unit05-adjunctions-492")

#example("Transposing on elements")[
  Take $X = {a}$, so that $op("Free") X$ is isomorphic to $(NN, +)$ under
  $[a]^n |-> n$, and $M = (NN, +)$. For $f : X -> U M$ with $a |-> 3$ the
  homomorphism $Phi(f)$ is $n |-> 3 n$, and $Psi(Phi(f))(a) = Phi(f)(1) = 3$.
  Conversely for $phi : n |-> 7 n$ the transpose is $a |-> 7$ and $Phi$ of it is
  again $phi$, as @co2-thm-free-forgetful asserts.
] <co2-ex-free-monoid-elements>

#example("Free monoids on two generators, free groups, and abelianization")[
  - *Non-abelian target in $op("Set") <-> op("Mon")$:* Take $X = {a, b}$ and let $M$ be the symmetric group $S_3$ (viewed as a monoid). The function $f : X -> U(S_3)$ sending $a |-> (1 thin 2)$ and $b |-> (1 thin 2 thin 3)$ extends uniquely to $Phi(f) : {a, b}^* -> S_3$, evaluating for example at $a b a$ to $(1 thin 2)(1 thin 2 thin 3)(1 thin 2) = (1 thin 3 thin 2)$ while sending $epsilon |-> e$.
  - *Free groups ($op("Set") <-> op("Grp")$):* Replacing words on $X$ by *reduced words* on $X union.sq X^(-1)$ (words with adjacent $x x^(-1)$ and $x^(-1) x$ cancelled) produces the free group $F(X)$ on $X$. Any function $f : X -> U(G)$ into a group extends uniquely to a group homomorphism $F(X) -> G$ sending $x^(-1) |-> f(x)^(-1)$, giving $F tack.l U : op("Grp") -> op("Set")$.
  - *Abelianization ($op("Grp") <-> op("Ab")$):* For a group $G$, quotienting by the commutator subgroup $[G, G]$ generated by $x y x^(-1) y^(-1)$ yields an abelian group $G^op("ab") = G slash [G, G]$ and a quotient map $eta_G : G -> G^op("ab")$. Every homomorphism $h : G -> A$ into an abelian group $A$ kills every commutator ($h(x y x^(-1) y^(-1)) = h(x) h(y) h(x)^(-1) h(y)^(-1) = e_A$), so $h$ factors uniquely through $eta_G$. Hence abelianization is left adjoint to the inclusion $op("Ab") arrow.hook op("Grp")$.
] <co2-ex-free-groups>

#remark("What the unit and counit are, concretely")[
  For $op("Free") tack.l U$ the unit $eta_X$ is injective and not surjective once $X$
  is nonempty (since $[x]^2$ and $epsilon$ are not singleton words), and the counit $epsilon_M$
  is surjective but far from injective, since words of different lengths may have the same product.
  Neither is an isomorphism and neither needs to be: the adjunction is a bijection of
  *hom-sets*, not of objects. The composite $U epsilon_M compose eta_(U M)$ is the
  right triangle identity here.
]

== Right Adjoints Preserve Limits <co2-sec-right-adjoint-limits>

#recall("Limit cones and preservation")[
  By @co2-def-limit and @co2-def-preserves, a functor $G : D -> C$ *preserves* the limit $(L, pi)$ of $K : J -> D$ when $(G L, G pi)$ is a limit cone over $G compose K : J -> C$---meaning every cone over $G compose K$ in $C$ factors uniquely through $(G L, G pi)$.
]

Limits are universal properties of cones, and a natural bijection of hom-sets
transports a universal property from one category to the other. This is why
adjunctions are the main tool for computing with limits: a right adjoint
automatically preserves every limit, so limit preservation follows by
exhibiting an adjunction instead of checking cones shape by shape.

#theorem("Right adjoints preserve limits")[
  Let $F : C -> D$ with $F tack.l G$, let $J$ be a category, let $K : J -> D$ be
  a diagram, and let $(L, pi)$ be a limit cone over $K$, with legs
  $pi_j : L -> K j$. Then $(G L, G pi)$ is a limit cone over the composite
  diagram $G compose K : J -> C$, with legs $G pi_j : G L -> G K j$.
] <co2-thm-right-adjoint-limits>

*Proof strategy.* Transpose any cone $(A, d)$ over $G compose K$ leg-by-leg along $phi^(-1)$ to obtain a cone $(F A, t)$ over $K$ in $D$, lift $(F A, t)$ uniquely through $(L, pi)$ to $u : F A -> L$, transpose $u$ back to $v = phi(u) : A -> G L$, and check uniqueness by transposing any competing cone map $w : A -> G L$ back into $D$.

#proof[
  *(Cones transpose.)* Let $d$ be a cone over $G compose K$ with apex $A in C$
  and legs $d_j : A -> G K j$, so that $G (K alpha) compose d_j = d_(j')$ for
  every $alpha : j -> j'$ in $J$. Put $t_j := phi^(-1)_(A, K j)(d_j)$. Then by
  the inverse form of naturality in $B$ and the cone condition on $d$,
  $
    K alpha compose t_j = phi^(-1)(G (K alpha) compose d_j)
      = phi^(-1)(d_(j')) = t_(j'),
  $
  so $t$ is a cone over $K$ with apex $F A$.

  *(The mediating arrow.)* Since $(L, pi)$ is a limit cone, there is a unique
  $u : F A -> L$ with $pi_j compose u = t_j$ for every $j$. Put
  $v := G u compose eta_A : A -> G L$, the transpose of $u$. For each $j$, by
  naturality of $eta$ and the transposition formula
  $G t_j compose eta_A = phi(t_j) = d_j$,
  $
    G pi_j compose v = G pi_j compose G u compose eta_A
      = G (pi_j compose u) compose eta_A = G t_j compose eta_A = d_j,
  $
  so $v$ is a morphism of cones from $(A, d)$ to $(G L, G pi)$.

  *(Uniqueness.)* Let $w : A -> G L$ satisfy $G pi_j compose w = d_j$ for every
  $j$, and put $s := phi^(-1)_(A, L)(w)$. Transposing the cone condition back,
  $
    pi_j compose s = phi^(-1)(G pi_j compose w) = phi^(-1)(d_j) = t_j
  $
  for every $j$, so $s$ is a morphism of cones from $(F A, t)$ to $(L, pi)$. By
  uniqueness of the mediating arrow into a limit cone, $s = u$, hence
  $w = phi_(A, L)(u) = v$. Therefore $(G L, G pi)$ is a limit cone.
]

#corollary("Left adjoints preserve colimits")[
  Let $F tack.l G$. If $(L, iota)$ is a colimit cocone over a diagram $K : J -> C$,
  then $(F L, F iota)$ is a colimit cocone over $F compose K$.
] <co2-cor-left-adjoint-colimits>

#proof[
  An adjunction $F tack.l G$ gives $G^op tack.l F^op$ between $D^op$ and $C^op$.
  Its hom-set bijections $C^"op" (G^"op" B, A) tilde.eq D^"op" (B, F^"op" A)$ are the
  inverses of the original bijections, with arrows read in the opposite categories.
  The cocone $(L, iota)$ is a limit cone of $K^op : J^op -> C^op$. Applying
  @co2-thm-right-adjoint-limits to the right adjoint $F^op$ makes its image a
  limit cone of $F^op compose K^op$. Reading back in $D$ gives the required colimit.
]

#example("Using adjunctions to compute limits and detect non-adjoints")[
  - *Underlying sets of limits in $op("Mon")$ and $op("Grp")$:* Because $U : op("Mon") -> op("Set")$ and $U : op("Grp") -> op("Set")$ are right adjoints, @co2-thm-right-adjoint-limits guarantees without separate checks that the underlying set of any product, equalizer, or pullback of monoids or groups is the product, equalizer, or fiber product of their underlying sets.
  - *Coproducts of free monoids:* Because $op("Free") : op("Set") -> op("Mon")$ is a left adjoint, @co2-cor-left-adjoint-colimits forces $op("Free")(X union.sq Y) tilde.eq op("Free")(X) * op("Free")(Y)$, and $op("Free")(emptyset)$ is the initial (trivial) monoid.
  - *Detecting missing adjoints:* Conversely, $op("Free")$ sends the terminal set ${star}$ to the infinite monoid $(NN, +)$, which is *not* terminal in $op("Mon")$; hence $op("Free")$ does not preserve limits and can have *no left adjoint*. Likewise, $U : op("Grp") -> op("Set")$ fails to preserve binary coproducts (@co2-ex-preservation) and therefore has *no right adjoint*.
] <co2-ex-preservation-via-adjoints>

#key-idea[
  Right adjoints preserve limits and left adjoints preserve colimits. Hence
  forgetful functors, usually right adjoints, automatically preserve limits, and
  free constructions, left adjoints, preserve colimits while usually failing to
  preserve limits: $op("Free") 1$ is infinite, so $op("Free")$ does not preserve
  the terminal object.
]

#remark("The same proof in representable form")[
  Assuming the limits involved exist, the chain of natural isomorphisms
  $
    C(A, G "lim" K) &tilde.eq D(F A, "lim" K) \
      &tilde.eq lim_j D(F A, K j) \
      &tilde.eq lim_j C(A, G K j) \
      &tilde.eq C(A, "lim" (G compose K))
  $
  is natural in $A$, so by the Yoneda lemma of @co2-unit-yoneda it is induced by
  a single isomorphism $G "lim" K tilde.eq "lim" (G compose K)$, which
  identifies the image cone with the limit cone. This is the argument above in
  the language of representable functors: a right adjoint is a functor whose homs
  are represented by homs of its left adjoint.
]

The formalized statement is short, because mathlib already contains the general
theorem; the region below restates it and specializes it to a single diagram.

#block(breakable: false)[
  #lean-source("/lean/Categories/Adjunctions.lean", "co2-adjunctions-limits")
  #lean-snippet("/lean/Categories/Adjunctions.lean", "co2-adjunctions-limits")
]

This is how the result is used in practice: a functor equipped with a left
adjoint acquires limit preservation by type-class instance resolution. Readers seeking
optional extensions beyond the Core---on composing adjunctions, adjoint functor theorems,
and monads---may consult #note-ref(<extC-adjunctions>, [Extended Note C]) and
#note-ref(<extD-monads>, [Extended Note D]).

Returning to the opening question, an adjunction $F tack.l G$ replaces object-level inversion by a natural bijection $D(F A, B) tilde.eq C(A, G B)$---equivalently a unit $eta$, a counit $epsilon$ satisfying both triangle identities, or universal arrows $(F A, eta_A)$ at every object---capturing currying, Galois connections, and free/forgetful constructions in one theorem and forcing right adjoints to preserve limits and left adjoints to preserve colimits. @co2-unit-lean completes the Core curriculum by inspecting how categories, functors, naturality, limits, adjunctions, and Yoneda are typed and proved inside Lean 4 and mathlib.

== Exercises <co2-sec-adj-exercises>

#exercise("The transposition for free monoids, on elements (foundational)")[
  Let $X = {a}$ and $M = (NN, +)$.
  (a) Write out $Phi$, $Psi$ of @co2-thm-free-forgetful for this data and verify
  $Psi compose Phi = 1$ and $Phi compose Psi = 1$ on $n |-> 2 n$ and $n |-> 0$.
  (b) Why is a monoid homomorphism out of a free monoid determined by its values
  on the generators, and which half of the bijection is that statement?
  (c) Why do nonempty words alone not give a free monoid? If we instead use
  semigroup homomorphisms from nonempty words into the underlying semigroup of
  $M$, which of the homomorphisms in (a), if any, cease to correspond to a
  function $X -> U M$?
] <co2-exer-free-bijection>

#exercise("Deriving the unit from the bijection")[
  Let $F tack.l G$ with bijections $phi$ and $eta_A := phi_(A, F A)(1_(F A))$.
  (a) Prove from @co2-def-adjunction alone, without the counit, that $eta$ is
  natural. (b) Prove $phi_(A, B)(h) = G h compose eta_A$ for $h : F A -> B$.
  (c) Compute $eta$ for $op("Free") tack.l U$ and for $(-) times A tack.l (-)^A$ in
  $op("Set")$, naming the morphism in each case.
] <co2-exer-unit-from-bijection>

#exercise("Verifying the triangle identities")[
  For $op("Free") tack.l U$ and a monoid $M$, write down
  $eta_(U M) : U M -> U (op("Free")(U M))$ and $U epsilon_M : U (op("Free")(U M)) -> U M$.
  (a) Verify the right triangle identity $U epsilon_M compose eta_(U M) = 1$ on
  elements. (b) Verify the left triangle identity
  $epsilon_(op("Free") X) compose op("Free") eta_X = 1$ on words, and say which
  words detect a mistyped counit.
] <co2-exer-triangle>

#exercise("A left adjoint from a universal property")[
  Let $G : D -> C$ and suppose a universal arrow $(F_0 A, eta_A)$ from $A$ to
  $G$ is given for every $A in C$. (a) For $f : A' -> A$ find the unique
  $F f : F_0 A' -> F_0 A$ with $G (F f) compose eta_(A') = eta_A compose f$ and
  prove this makes $F_0$ a functor. (b) Construct $epsilon_B$ for $B in D$ and
  verify both triangles. (c) Conclude $F_0 tack.l G$ from @co2-thm-unitcounit-to-hom.
] <co2-exer-universal-adjoint>

#exercise("Galois connections are adjunctions (foundational)")[
  Regard a poset $(P, <=)$ as a category whose morphisms $a -> a'$ are the proofs
  of $a <= a'$. (a) Show that a monotone $f : P -> Q$ has a right adjoint $g$ iff
  $f a <= b <==> a <= g b$ for all $a, b$, and identify the hom-set bijection.
  (b) Deduce from @co2-cor-left-adjoint-colimits that such an $f$ preserves every
  join that exists in $P$, and state the dual statement for $g$ and meets.
  (c) Give a monotone map preserving no non-trivial join and say which hypothesis
  of (b) fails.
] <co2-exer-galois>

#exercise("Lean: the transpose and the unit")[
  Work in region `co2-adjunctions` of
  `lean/Categories/Adjunctions.lean`. (a) State and prove
  `(adj.homEquiv A (F.obj A)).symm (adj.unit.app A) = CategoryStruct.id (F.obj A)`. (b) Prove that
  `homEquiv` is computed by the formula of
  @co2-prop-transposition-formulas, and say whether the proof is `rfl` and which
  unfolding it uses. (c) Explain how `left_triangle_app` follows from
  `Adjunction.left_triangle_components`.
] <co2-exer-lean-transpose>
