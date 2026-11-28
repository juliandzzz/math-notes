#import "/notes/common/references.typ": part-ref, note-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, reference-note, lean-source
#import "/notes/common/tables.typ": data-table
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Limits and Colimits <co2-unit-limits>

Chapter 1 defined initial and terminal objects by a unique arrow to or from every object, and Chapter 3 characterized binary products $A times B$ by a custom universal property. Yet mathematics abounds with other constructions that assemble new objects out of old ones: solution sets where two maps agree ($f(x) = g(x)$), fiber products over a common target, quotients by equivalence relations, gluing two spaces along an overlap, or building $QQ$ as an increasing union of subrings $ZZ[1/n!]$. Must we invent a separate universal property and a separate uniqueness proof for every single shape?

And when we take a colimit---gluing pieces together by taking a quotient---there is a further structural puzzle. Over an arbitrary diagram, forming the quotient requires generating an equivalence relation through arbitrary chains of zigzags, and algebraic operations such as addition need not even make sense between elements from separate branches. What condition on the indexing shape makes "eventual equality at a common future stage" already transitive and compatible with algebraic operations?

#prerequisites[
  - *Formal Part II Core:* Categories and thin categories (@co2-def-category, @co2-ex-poset); opposite categories and duality (@co2-def-opposite, @co2-thm-duality); initial and terminal objects and their uniqueness (@co2-def-initial-terminal, @co2-prop-initial-terminal-unique); functors (@co2-def-functor); and products and uniqueness of representing objects (@co2-def-categorical-product, @co2-thm-representing-unique).
  - *Formal Part I Core:* Cartesian products and indexed families (#part-ref(<co2-def-product>, [Part I Chapter 2]), #part-ref(<co2-def-indexed-family>, [indexed families])); equivalence relations, quotient sets, preorders, and partial orders (#part-ref(<co3-def-equivalence>, [Part I Chapter 3]), #part-ref(<co3-def-quotient>, [quotient sets]), #part-ref(<co3-thm-quotient-universal>, [quotient universal property]), #part-ref(<co3-def-preorder>, [preorders]), #part-ref(<co3-def-partial-order>, [partial orders])); and functions (#part-ref(<co4-def-function>, [Part I Chapter 4])).
  - *Informal intuition (for motivation only):* Abelian groups, commutative unital rings ($ZZ$, $QQ$, $ZZ[1/n!]$), and continuous functions on open intervals of $RR$ appear in worked examples of limits and directed colimits; the categorical constructions require only the axioms of a category and the structure-preserving homomorphisms of those concrete categories.
]

#reading-guide((
  ([Diagrams, indexing categories, small and finite shapes],
    [#("\u{00A7}")3.1], [@co2-sec-diagrams]),
  ([Cones, cocones, and limits as universal cones],
    [#("\u{00A7}")3.1], [@co2-sec-cones]),
  ([Terminal objects, products, equalizers, pullbacks as shapes],
    [#("\u{00A7}")3.1], [@co2-sec-shapes]),
  ([Limits and colimits in the category of sets],
    [#("\u{00A7}")3.2], [@co2-sec-set-limits]),
  ([All small limits from products and equalizers],
    [#("\u{00A7}")3.2], [@co2-sec-pullbacks]),
  ([Directed and filtered colimits],
    [Constructed inline; see #("\u{00A7}")3.8 for interactions], [@co2-sec-directed-colimits]),
  ([Uniqueness of limits; preservation of limits],
    [#("\u{00A7}")3.1; #("\u{00A7}")3.4], [@co2-sec-uniqueness]),
))

Riehl #("\u{00A7}")3.1 is the source for cones and for the two equivalent formulations of a limit; #("\u{00A7}")3.2 for the existence of limits in the category of sets and for building general small limits out of products and equalizers. All proofs in this chapter---including products, equalizers, coproducts, coequalizers, general small limits, and directed/filtered colimits---are written out in full.

== Diagrams and Indexing Categories <co2-sec-diagrams>

The key to unifying products, equalizers, pullbacks, and quotients is to separate the *shape* of a pattern from the *objects and morphisms* filling that pattern. A shape is simply a small indexing category $J$, and a pattern in $C$ of shape $J$ is a functor $D : J -> C$.

#definition("Diagram")[
  Let $J$ and $C$ be categories. A _diagram of shape $J$_ in $C$ is a functor
  $D : J -> C$. The category $J$ is the _indexing category_ of the diagram. The
  diagram is _small_ when the objects and morphisms of $J$ form sets, and
  _finite_ when $J$ has finitely many objects and morphisms.
] <co2-def-diagram>

Each choice of indexing category $J$ fixes a shape and therefore a distinct universal construction:

#data-table(
  (
    ([empty], [terminal object], [initial object]),
    ([discrete $I$], [product $product_(i in I) X_i$], [coproduct $union.sq.big_(i in I) X_i$]),
    ([parallel pair], [equalizer], [coequalizer]),
    ([cospan / span], [pullback], [pushout]),
  ),
  columns: (1.4fr, 2.2fr, 2.2fr),
  header: ([Indexing category], [Limit of a diagram], [Colimit of a diagram]),
)

#example("Diagrams of concrete shapes")[
  - If $J$ is the discrete category on a two-element set ${1, 2}$ (two objects and only identity arrows), a functor $D : J -> C$ simply picks out an ordered pair of objects $(X_1, X_2)$ in $C$.
  - If $J$ is the parallel pair category ($0 arrows.rr 1$, two objects and two distinct non-identity arrows $u, v : 0 -> 1$), a functor $D : J -> C$ picks two objects $X = D(0)$, $Y = D(1)$ and two parallel morphisms $f = D(u)$, $g = D(v) : X -> Y$.
  - If $J$ is the cospan category ($0 -> 2 <- 1$, three objects and two non-identity arrows into $2$), a functor $D : J -> C$ picks a pair of morphisms $f : X -> Z$ and $g : Y -> Z$ with a common target.
] <co2-ex-diagrams>

== Cones, Cocones, and Limits <co2-sec-cones>

Fix a diagram $D : J -> C$. To relate an external test object $P$ to the entire diagram $D$, we give a family of arrows $pi_j : P -> D j$ that respects every arrow inside the diagram.

#definition("Cone")[
  A _cone_ over $D$ is an object $P$ together with a morphism $pi_j : P -> D j$ for
  each $j in op("ob") J$ such that every diagram arrow commutes with the legs:
  $
    forall j, k in op("ob") J, forall f : j -> k, quad pi_k = D f compose pi_j.
  $
  The object $P$ is the _apex_ of the cone and the morphisms $pi_j$
  are its _legs_.
] <co2-def-cone>

#dgm-img("part2-core-unit04-limits-99")

A cocone is the dual notion with every leg reversed.

#definition("Cocone")[
  A _cocone_ over $D$ is an object $Q$ together with a morphism $iota_j : D j -> Q$ for
  each $j in op("ob") J$ such that every diagram arrow commutes with the legs:
  $
    forall j, k in op("ob") J, forall f : j -> k, quad iota_j = iota_k compose D f.
  $
  The object $Q$ is the _apex_ of the cocone and the $iota_j$ are its
  _legs_.
] <co2-def-cocone>

#dgm-img("part2-core-unit04-limits-120")

#example("Cones and non-cones over a cospan in Set")[
  Let $D$ be the cospan in $op("Set")$ given by $f : RR -> RR$, $f(x) = x^2$, and $g : RR -> RR$, $g(y) = y$, sharing codomain $Z = RR$. Take apex $P = RR$ with legs $sigma_0 (t) = t$, $sigma_1 (t) = t^2$, and $sigma_2 (t) = t^2$. Then $f compose sigma_0 = sigma_2$ and $g compose sigma_1 = sigma_2$, so $(P, sigma)$ is a cone over $D$. If instead we replace $sigma_1$ by $sigma'_1 (t) = t$, then $g(sigma'_1 (2)) = 2 != 4 = f(sigma_0 (2))$, so the cone triangle fails: an arbitrary triple of maps into the vertices of $D$ is not a cone unless the compatibility triangles hold.
] <co2-ex-cones-noncones>

Notice what makes $(P, sigma)$ above compatible: every leg into a target vertex equals the composite along the diagram arrow. Organizing all cones over $D$ into their own category lets us apply the terminal-object concept of @co2-def-initial-terminal directly.

#definition("Category of cones")[
  A _morphism of cones_ from $(P, pi)$ to $(P', pi')$ is a morphism
  $h : P -> P'$ satisfying $forall j in op("ob") J, quad pi'_j compose h = pi_j$. Cones over
  $D$ and their morphisms form the _category of cones_ over $D$, written
  $op("Cone") (D)$; composition and identities are inherited from $C$.
] <co2-def-cone-category>

In $op("Cone")(D)$, an arrow $(P, sigma) -> (L, pi)$ is a map $h : P -> L$ that preserves every leg of the cone. Asking for a *terminal* cone therefore asks for a cone through which every other cone factors uniquely.

#definition("Limit and colimit")[
  A _limit_ of $D$ is a terminal object of $op("Cone") (D)$:
  $
    &(L, pi) "is a limit of" D \
    &quad <=> forall (P, sigma) in op("ob") op("Cone") (D), exists! h : (P, sigma) -> (L, pi).
  $
  Dually, a _colimit_ of $D$ is an initial object of the category of cocones. One writes $op("lim") D$ for the
  apex of a limit (and $op("colim") D$ for the apex of a colimit); the notation
  suppresses the canonical isomorphism of @co2-thm-uniqueness that makes the apex
  well defined.
] <co2-def-limit>

#example("Limits and missing limits in a poset")[
  View a poset $(P, <=)$ as a thin category (@co2-ex-poset), and let $D : J -> P$ be a diagram selecting a subset $S = {D j : j in J} subset.eq P$. A cone with apex $x in P$ is simply an element $x$ satisfying $x <= D j$ for every $j in J$---that is, a *lower bound* of $S$ (cone triangles commute automatically because $P$ is thin). A limit of $D$ is a terminal cone: a lower bound $L$ of $S$ such that $x <= L$ for every lower bound $x$, which is precisely the *greatest lower bound* (infimum) $inf S$. Dually, a colimit is a *least upper bound* (supremum) $sup S$. Not every diagram has a limit: in $RR \ {0}$ under $<=$, the discrete diagram with values $1/n$ for integers $n >= 1$ has exactly the negative reals as lower bounds. They have no greatest element (if $x < 0$, then $x < x/2 < 0$), so the diagram has no limit.
] <co2-ex-poset-limit>

Unpacking terminality in $op("Cone") (D)$ yields the explicit mediating-morphism criterion used in every concrete verification.

#proposition("Two formulations of a limit")[
  A cone $(L, pi)$ over $D$ is a limit if and only if every cone $(P, sigma)$ over $D$
  factors uniquely through $(L, pi)$ in $C$:
  $
    &(L, pi) "is a limit of" D \
    &quad <=> forall (P, sigma) in op("ob") op("Cone") (D), \
    &quad quad exists! h : P -> L, forall j in op("ob") J, (pi_j compose h = sigma_j).
  $
] <co2-prop-limit-formulations>

#proof[
  By @co2-def-cone-category, a morphism of cones from $(P, sigma)$ to
  $(L, pi)$ is exactly a morphism $h : P -> L$ satisfying
  $pi_j compose h = sigma_j$ for all $j$. Hence the set of morphisms of cones
  $(P, sigma) -> (L, pi)$ is in bijection with the set of such $h$, and
  terminality of $(L, pi)$ in $op("Cone") (D)$ is the assertion that this set
  has exactly one element for every cone $(P, sigma)$.
]

== Limits of Special Shapes <co2-sec-shapes>

Varying the indexing category $J$ specializes @co2-def-limit to the standard universal constructions of mathematics. Over the empty indexing category, the cone compatibility condition is vacuous, so terminality in $op("Cone") (D)$ reduces directly to terminality in $C$.

#theorem("Limits over the empty category")[
  Let $D$ be the empty diagram (the unique functor from the empty category). An
  object $T$ is terminal if and only if the empty cone on $T$ is a limit of $D$;
  dually, $I$ is initial if and only if the empty cocone on $I$ is a colimit of $D$.
] <co2-thm-empty-limit>

#proof[
  A cone over the empty diagram consists of an apex alone: there are no legs and
  no commuting conditions to satisfy. For objects $P$ and $T$, a morphism of
  cones from the empty cone on $P$ to the empty cone on $T$ is therefore exactly
  a morphism $P -> T$, with no condition attached. A cone $(T, ())$ is a limit
  precisely when for every object $P$ there is exactly one such morphism, which
  is the definition of $T$ being terminal. The statement for initial objects is
  the dual argument applied to cocones.
]

Next, taking $J$ to be a discrete category (objects indexed by a set $I$ with only identity arrows) recovers products and coproducts.

#definition("Products and coproducts")[
  A _product_ of a family $(X_i)_(i in I)$ of objects of $C$ is a limit of the
  diagram of shape the discrete category $I$ that sends $i$ to $X_i$. In
  elementwise form: a product is an object $P$ with projections $(pi_i : P -> X_i)_(i in I)$
  such that
  $
    &forall Q in op("ob") C, forall (f_i : Q -> X_i)_(i in I), \
    &quad exists! h : Q -> P, forall i in I, (pi_i compose h = f_i).
  $
  Dually, a _coproduct_ is a colimit of $I -> C$: an object $S$ with injections
  $(iota_i : X_i -> S)_(i in I)$ such that
  $
    &forall Q in op("ob") C, forall (f_i : X_i -> Q)_(i in I), \
    &quad exists! h : S -> Q, forall i in I, (h compose iota_i = f_i).
  $
] <co2-def-products>

#example("Products and coproducts in Set, posets, and Grp")[
  - In $op("Set")$, the binary product of $A$ and $B$ is the Cartesian product $A times B$ with projections, while the binary coproduct is the *disjoint union* $A union.sq B = ({0} times A) union ({1} times B)$ with canonical injections $a |-> (0, a)$ and $b |-> (1, b)$ (using tagged pairs ensures $A$ and $B$ stay disjoint even when $A = B$).
  - In a poset $(P, <=)$, the product of $a$ and $b$ is their meet $a and b$, and the coproduct is their join $a or b$.
  - In $op("Grp")$, the product of $G$ and $H$ is the direct product $G times H$ with coordinatewise multiplication; the coproduct is generally not $G times H$ with its canonical inclusions (whose images commute elementwise), but the *free product* $G * H$ of reduced words alternating between $G$ and $H$.
] <co2-ex-products-coproducts>

When $J$ is the parallel pair $0 arrows.rr 1$, a diagram picks two parallel morphisms $f, g : X -> Y$. Its limit measures where $f$ and $g$ agree; its colimit forces $f$ and $g$ to become equal.

#definition("Equalizers and coequalizers")[
  An _equalizer_ of a parallel pair $f, g : X -> Y$ is a limit of the diagram of
  shape the parallel pair (two objects and two non-identity arrows). In
  elementwise form: an object $E$ with a morphism $e : E -> X$ satisfying $f compose e = g compose e$ and
  $
    &forall Q in op("ob") C, forall h : Q -> X, \
    &quad (f compose h = g compose h ==> exists! k : Q -> E, (e compose k = h)).
  $
  A _coequalizer_ is the dual colimit: an object $Q$ with $q : Y -> Q$ satisfying $q compose f = q compose g$ and
  $
    &forall Z in op("ob") C, forall h : Y -> Z, \
    &quad (h compose f = h compose g ==> exists! k : Q -> Z, (k compose q = h)).
  $
] <co2-def-equalizers>

#dgm-img("part2-core-unit04-limits-211")

#example("Solution sets and quotients as equalizers and coequalizers")[
  - In $op("Set")$, take $f, g : RR -> RR$ given by $f(x) = x^2$ and $g(x) = x$. Their equalizer is $E = {x in RR : x^2 = x} = {0, 1}$ with inclusion $e : {0, 1} arrow.hook RR$. In $op("Grp")$, the equalizer of a homomorphism $phi : G -> H$ and the trivial homomorphism $c_e : G -> H$ is the kernel $ker(phi) arrow.hook G$.
  - Dually, let $R subset.eq X times X$ be an equivalence relation on a set $X$, with the two projections $p_1, p_2 : R -> X$. A map $h : X -> Q$ satisfies $h compose p_1 = h compose p_2$ exactly when $x ~_R y ==> h(x) = h(y)$, so by #part-ref(<co3-thm-quotient-universal>, [Part I Chapter 3's universal property of quotients]), the coequalizer of $p_1$ and $p_2$ in $op("Set")$ is the quotient map $q : X -> X slash R$.
] <co2-ex-equalizers-coequalizers>

Finally, taking $J$ to be a cospan or a span generalizes fiber products and gluing along a common part.

#definition("Pullbacks and pushouts")[
  Let $f : X -> Z$ and $g : Y -> Z$ be morphisms with common codomain. A
  _pullback_ of the pair is a limit of the resulting cospan diagram. In
  elementwise form: an object $P$ with $p_1 : P -> X$ and $p_2 : P -> Y$ satisfying
  $f compose p_1 = g compose p_2$ and
  $
    &forall Q in op("ob") C, forall h : Q -> X, forall k : Q -> Y, \
    &quad (f compose h = g compose k \
    &quad ==> exists! u : Q -> P, (p_1 compose u = h and p_2 compose u = k)).
  $
  A _pushout_ of a span is the dual colimit.
] <co2-def-pullbacks>

#dgm-img("part2-core-unit04-limits-228")

#dgm-img("part2-core-unit04-limits-238")

In @co2-def-equalizers and @co2-def-pullbacks, the cone leg to the common
codomain ($Y$ or $Z$) is omitted from the tuple because the cone equations
determine it uniquely as $f compose e = g compose e$ or
$f compose p_1 = g compose p_2$.

#example("Preimages, intersections, and a commuting square that is not a pullback")[
  - In $op("Set")$, if $f : X -> Z$ and $i : B arrow.hook Z$ is the inclusion of a subset $B subset.eq Z$, the pullback of $f$ and $i$ is the preimage $f^(-1)(B) = {x in X : f(x) in B}$, with inclusion into $X$ and restriction $f|_((f^(-1)(B))) : f^(-1)(B) -> B$. When $f : A arrow.hook Z$ is also a subset inclusion, the pullback is the intersection $A inter B$.
  - Dually, for subsets $A, B subset.eq Z$, the pushout of the span $A <- A inter B -> B$ in $op("Set")$ is the union $A union B$ (identifying each element of $A inter B$ in $A$ with the same element in $B$).
  - *Non-example:* Commuting alone does not make a square a pullback. Take $X = Y = {0, 1}$, $Z = {star}$, with $f, g$ the unique maps to $Z$, and take $Q = {0, 1}$ with $p_1 = p_2 = 1_Q$. The square commutes, yet the pair $(0, 1) in X times Y$ is missed by $Q$, so the cone $({star}, 0, 1)$ fails to factor through $Q$.
] <co2-ex-pullbacks-pushouts>

== Limits in the Category of Sets <co2-sec-set-limits>

Products and equalizers in $op("Set")$ are verified directly below; in @co2-sec-pullbacks, they combine to prove that $op("Set")$ has all small limits (@co2-cor-set-limits). We also record coproducts and coequalizers in $op("Set")$ to prepare the general quotient formula for directed colimits.

#theorem("Products in Set")[
  Let $(X_i)_(i in I)$ be a family of sets indexed by a set $I$. The set
  $product_(i in I) X_i$ of choice functions $x$ with $x (i) in X_i$ for all
  $i$, with projections $pi_i (x) = x (i)$, is a product of the family in $op("Set")$.
] <co2-thm-set-products>

*Proof strategy.* Coordinatewise evaluation defines the candidate mediating map $h(q)(i) = f_i (q)$, and function extensionality forces any other map $h'$ with the same projections to agree with $h$ at every index $i$.

#proof[
  Let $P = product_(i in I) X_i$ and $pi_i : P -> X_i$, $pi_i (x) = x (i)$.
  First, $P$ is a cone over the discrete diagram: the discrete indexing category
  has no non-identity arrows, so there is no compatibility condition to check.

  Now let $Q$ be a set and $f_i : Q -> X_i$ a family of maps. Define
  $h : Q -> P$ by $h (q) (i) = f_i (q)$; this is well defined as an element of
  the product because $f_i (q) in X_i$ for each $i$. For every $i$ and every
  $q in Q$, $(pi_i compose h) (q) = h (q) (i) = f_i (q)$, so
  $ pi_i compose h = f_i . $

  For uniqueness, let $h' : Q -> P$ satisfy $pi_i compose h' = f_i$ for all $i$.
  For every $q in Q$ and every $i in I$,
  $h' (q) (i) = pi_i (h' (q)) = f_i (q) = h (q) (i)$; two elements of a product
  are equal when all their coordinates are equal, so $h' (q) = h (q)$ and hence
  $h' = h$. Thus $h$ is the unique map with the required property, and $(P, pi)$
  satisfies the elementwise product condition of @co2-def-products.
]

#theorem("Equalizers in Set")[
  Let $f, g : X -> Y$ be maps of sets and let
  $E = {x in X | f (x) = g (x)}$, with inclusion $e : E -> X$. Then $(E, e)$ is
  an equalizer of $f$ and $g$ in $op("Set")$.
] <co2-thm-set-equalizers>

#proof[
  For $x in E$ we have $f (x) = g (x)$ by definition of $E$, so
  $f compose e = g compose e$: the equalizing equation of @co2-def-equalizers holds.

  Let $h : Q -> X$ with $f compose h = g compose h$. For $q in Q$,
  $f (h (q)) = g (h (q))$, so $h (q) in E$. The map $k : Q -> E$,
  $k (q) = h (q)$, is therefore well defined, and $e compose k = h$ because $e$
  is the inclusion.

  For uniqueness, let $k' : Q -> E$ with $e compose k' = h$. Two elements of $E$
  are equal when their images under the inclusion are equal, and
  $e (k' (q)) = h (q) = e (k (q))$ for every $q$, so $k' = k$. Hence $(E, e)$
  has the universal property of the equalizer.
]

#example("Pullbacks in Set are fiber products")[
  Applying @co2-thm-pullback-construction below to $op("Set")$, the pullback of
  $f : X -> Z$ and $g : Y -> Z$ is the fiber product
  $P = {(x, y) in X times Y | f (x) = g (y)}$, with the two projections as legs.
  Concretely, if $X = {1, 2, 3}$, $Y = {a, b}$, $Z = {0, 1}$ with $f(1) = f(2) = 0, f(3) = 1$ and $g(a) = 0, g(b) = 1$, then $P = {(1, a), (2, a), (3, b)}$.
  Because $P$ is the equalizer of $f compose pi_1, g compose pi_2 : X times Y -> Z$
  inside $X times Y$, its universal property follows from @co2-thm-set-products,
  @co2-thm-set-equalizers, and @co2-thm-pullback-construction.
] <co2-ex-set-pullback>

Unlike limits in $op("Set")$---which are subsets of products---colimits in $op("Set")$ are quotients of disjoint unions.

#proposition("Coproducts and coequalizers in Set")[
  + For any family $(X_i)_(i in I)$ of sets indexed by a set $I$, the disjoint union
    $U = union.sq.big_(i in I) X_i = {(i, x) : i in I, x in X_i}$ with injections
    $iota_i (x) = (i, x)$ is a coproduct in $op("Set")$.
  + For any parallel pair $f, g : X -> Y$ in $op("Set")$, let $~$ be the smallest equivalence
    relation on $Y$ containing ${(f(x), g(x)) : x in X}$ (#part-ref(<co3-def-equivalence>, [Part I Chapter 3])).
    Then the quotient map $q : Y -> Y slash (~)$ is a coequalizer of $f$ and $g$ in $op("Set")$.
] <co2-prop-set-colimits>

#proof[
  For (1), given maps $psi_i : X_i -> Q$, define $psi : U -> Q$ by $psi(i, x) = psi_i (x)$. This satisfies $psi compose iota_i = psi_i$ and is unique because every element of $U$ is $(i, x) = iota_i (x)$.

  For (2), $(f(x), g(x)) in (~)$ for every $x in X$ gives $q compose f = q compose g$. If $h : Y -> Q$ satisfies $h compose f = h compose g$, then its kernel relation $R_h = {(y, y') in Y times Y : h(y) = h(y')}$ is an equivalence relation on $Y$ containing every pair $(f(x), g(x))$. By minimality of $~$, $y ~ y' ==> h(y) = h(y')$, so #part-ref(<co3-thm-quotient-universal>, [Part I Chapter 3's quotient universal property]) yields a unique map $overline(h) : Y slash (~) -> Q$ with $overline(h) compose q = h$.
]

== Pullbacks from Products and Equalizers <co2-sec-pullbacks>

A cone $(Q, h, k)$ over a cospan $X -> Z <- Y$ is a cone over the discrete pair
$(X, Y)$ satisfying the single equation $f compose h = g compose k$. The product
$X times Y$ packages $(h, k)$ into one map $lr(chevron.l h, k chevron.r) : Q -> X times Y$,
and equalizing $f compose pi_1$ with $g compose pi_2$ imposes the equation. The
same two-step reduction constructs *every* small limit.

#theorem("Pullbacks from products and equalizers")[
  Let $C$ be a category and $f : X -> Z$, $g : Y -> Z$ morphisms. Suppose $C$
  has a product $(X times Y, pi_1, pi_2)$ of $X$ and $Y$, and an equalizer
  $e : P -> X times Y$ of the parallel pair
  $f compose pi_1, g compose pi_2 : X times Y -> Z$. Then
  $(P, pi_1 compose e, pi_2 compose e)$ is a pullback of $f$ and $g$.
] <co2-thm-pullback-construction>

*Proof strategy.* Verify that the equalizer legs satisfy the cospan equation, then factor any competing cone first through the product $X times Y$ and next through the equalizer $P$, using the uniqueness clauses of both universal properties.

#proof[
  Write $u = f compose pi_1$ and $v = g compose pi_2$ for the two maps
  $X times Y -> Z$ that $e$ equalizes.

  _Compatibility._ By the equalizing property,
  $ f compose (pi_1 compose e) = (f compose pi_1) compose e = u compose e = v compose e = (g compose pi_2) compose e = g compose (pi_2 compose e) , $
  so the two legs form a cone over the cospan.

  _Existence._ Let $Q$ be an object with $h : Q -> X$ and $k : Q -> Y$ such
  that $f compose h = g compose k$. By the universal property of the product
  there is a morphism $lr(chevron.l h, k chevron.r) : Q -> X times Y$ with
  $pi_1 compose lr(chevron.l h, k chevron.r) = h$ and
  $pi_2 compose lr(chevron.l h, k chevron.r) = k$. Then
  $
    u compose lr(chevron.l h, k chevron.r)
    &= f compose pi_1 compose lr(chevron.l h, k chevron.r) = f compose h \
    &= g compose k = g compose pi_2 compose lr(chevron.l h, k chevron.r) \
    &= v compose lr(chevron.l h, k chevron.r),
  $
  so $lr(chevron.l h, k chevron.r)$ equalizes $u$ and $v$. By the universal property
  of the equalizer there is a morphism $w : Q -> P$ with
  $e compose w = lr(chevron.l h, k chevron.r)$. Composing with the two projections gives:

  $
    pi_1 compose e compose w &= pi_1 compose lr(chevron.l h, k chevron.r) = h, \
    pi_2 compose e compose w &= pi_2 compose lr(chevron.l h, k chevron.r) = k.
  $

  _Uniqueness._ Let $w' : Q -> P$ with
  $pi_1 compose e compose w' = h$ and $pi_2 compose e compose w' = k$. Then
  $pi_1 compose (e compose w') = h$ and $pi_2 compose (e compose w') = k$, so by
  the uniqueness part of the product property,
  $e compose w' = lr(chevron.l h, k chevron.r) = e compose w$. The uniqueness part
  of the equalizer property then gives $w' = w$.

  Hence $(P, pi_1 compose e, pi_2 compose e)$ satisfies the elementwise
  pullback condition of @co2-def-pullbacks.
]

Replacing the two-factor product $X times Y$ by the product over all objects of $J$ and the single cospan equation by the product over all arrows of $J$ extends this exact construction to every small diagram (Riehl #("\u{00A7}")3.2).

#theorem("All small limits from products and equalizers")[
  Let $C$ be a category that admits all small products and all equalizers. Then $C$ admits limits of all small diagrams $D : J -> C$.
] <co2-thm-complete-from-prod-eq>

*Proof strategy.* Package the object legs of a cone into a map into $P = product_(j in op("ob") J) D j$, package the cone compatibility equations $D f compose sigma_(op("dom") f) = sigma_(op("cod") f)$ across all morphisms $f$ of $J$ as two parallel maps $s, t : P -> Q$ into $Q = product_(f in op("Mor") J) D(op("cod") f)$, and take their equalizer.

#proof[
  Let $D : J -> C$ be a small diagram, so $op("ob") J$ and $op("Mor") J$ are sets. Form the small products
  $ P = product_(j in op("ob") J) D j, quad Q = product_(f in op("Mor") J) D(op("cod") f), $
  with projections $pi_j : P -> D j$ and $rho_f : Q -> D(op("cod") f)$. Define two parallel morphisms $s, t : P -> Q$ by their components at each morphism $f : j -> k$ in $J$:
  $ rho_f compose s := D f compose pi_j, quad rho_f compose t := pi_k. $
  Let $e : L -> P$ be an equalizer of $s$ and $t$, and put $lambda_j := pi_j compose e : L -> D j$ for each $j in op("ob") J$.

  _Cone property._ For every $f : j -> k$ in $J$, $s compose e = t compose e$ composed with $rho_f$ gives
  $ D f compose lambda_j = D f compose pi_j compose e = rho_f compose s compose e = rho_f compose t compose e = pi_k compose e = lambda_k, $
  so $(L, lambda)$ is a cone over $D$.

  _Universal property._ Let $(X, sigma)$ be any cone over $D$. By the universal property of $P$, there is a unique morphism $m : X -> P$ with $pi_j compose m = sigma_j$ for every $j$. For every $f : j -> k$ in $J$, the cone condition on $sigma$ gives
  $ rho_f compose s compose m = D f compose pi_j compose m = D f compose sigma_j = sigma_k = pi_k compose m = rho_f compose t compose m. $
  By the uniqueness clause of the product $Q$, $s compose m = t compose m$. Hence the equalizer $(L, e)$ yields a unique morphism $u : X -> L$ with $e compose u = m$, which satisfies $lambda_j compose u = pi_j compose e compose u = pi_j compose m = sigma_j$ for all $j$. Conversely, any $u' : X -> L$ with $lambda_j compose u' = sigma_j$ satisfies $pi_j compose (e compose u') = sigma_j$, forcing $e compose u' = m = e compose u$ and hence $u' = u$. Thus $(L, lambda)$ is a limit of $D$.
]

#corollary("Set has all small limits")[
  The category of sets has all small limits.
] <co2-cor-set-limits>

#proof[
  $op("Set")$ has all small products by @co2-thm-set-products and all equalizers by @co2-thm-set-equalizers; by @co2-thm-complete-from-prod-eq, it therefore has limits of all small diagrams. (Concretely, the limit of $D : J -> op("Set")$ is the set of compatible families $(x_j)_(j in op("ob") J) in product_(j in op("ob") J) D j$ satisfying $D f(x_j) = x_k$ for every $f : j -> k$ in $J$.)
]

#remark("Duality for colimits")[
  By @co2-thm-duality, a category with all small coproducts and all coequalizers admits all small colimits; in particular, by @co2-prop-set-colimits, $op("Set")$ has all small colimits. Readers interested in optional topics beyond the Core---such as creation and reflection of limits or the interchange of limits and colimits---may consult #note-ref(<extB-limits>, [Extended Note B]).
]

== Directed and Filtered Colimits <co2-sec-directed-colimits>

In @co2-prop-set-colimits, a general colimit in $op("Set")$ quotients a disjoint union by the equivalence relation *generated by* all transition arrows---so two elements become equivalent only after an arbitrarily long finite zigzag of forward and backward steps. Moreover, if the indexing category lacks common forward targets---whether its objects lie in disconnected components or in a connected span $X <- Z -> Y$ (whose branches are linked by a zigzag through $Z$) with no object receiving arrows from both $X$ and $Y$---we cannot add an element of $D(X)$ and an element of $D(Y)$ by pushing them forward to a common stage. When the indexing category is *directed* or *filtered*, both obstacles vanish: equivalence collapses to "eventually equal at a single future stage," and algebraic operations lift cleanly to the colimit.

#recall("Preorders, partial orders, and quotients")[
  A *partial order* $(I, <=)$ (#part-ref(<co3-def-partial-order>, [Part I Chapter 3])) is a reflexive, antisymmetric, transitive relation; viewed as a thin category (@co2-ex-poset), it has one arrow $i -> j$ whenever $i <= j$. A *quotient set* $U slash (~)$ (#part-ref(<co3-def-quotient>, [Part I Chapter 3])) identifies elements along an equivalence relation $~$, and maps out of $U slash (~)$ correspond to maps out of $U$ respecting $~$.
]

#definition("Directed poset, filtered category, and directed/filtered colimit")[
  + A *directed poset* (or *directed partially ordered set*) is a nonempty partial order $(I, <=)$ ($I != emptyset$) such that $forall i, j in I, exists k in I, (i <= k and j <= k)$. Viewed as a thin category (@co2-ex-poset), a diagram $D : I -> C$ assigns an object $D_i$ to each $i in I$ and a transition morphism $phi_(i j) : D_i -> D_j$ whenever $i <= j$, satisfying $phi_(i i) = 1_(D_i)$ and $phi_(j k) compose phi_(i j) = phi_(i k)$ for $i <= j <= k$; such a diagram is a *directed system* in $C$.
  + A category $J$ is *filtered* if:
    - $J$ is nonempty ($op("ob") J != emptyset$);
    - $forall i, j in op("ob") J, exists k in op("ob") J, exists u : i -> k, exists v : j -> k$ (upper bounds on objects);
    - $forall i, j in op("ob") J, forall f, g : i -> j, exists k in op("ob") J, exists h : j -> k, (h compose f = h compose g)$ (equalization of parallel arrows).
  + A *directed colimit* is a colimit (@co2-def-limit) of a diagram $D : I -> C$ indexed by a small directed poset $(I, <=)$, often written $op("colim")_(i in I) D_i$ (or $limits(op("lim"))_(arrow.r) D_i$). A *filtered colimit* is a colimit of a diagram $D : J -> C$ indexed by a small filtered category $J$.
] <co2-def-directed-colimit>

Every directed poset $(I, <=)$, viewed as a thin category, is automatically filtered: nonemptiness and upper bounds are the first two axioms, and the third axiom holds trivially with $h = 1_j$ because any two parallel arrows $i -> j$ in a thin category are already equal. The roles of the three filteredness axioms in the constructions below are different:
- *Dropping upper bounds breaks transitivity:* Over the V-shaped span $0 <- c -> 1$, we can have $(0, x)$ matching $(c, z)$ and $(c, z)$ matching $(1, y)$ without $0$ and $1$ having any common upper bound $k$, so naive eventual equality fails to be transitive.
- *Dropping parallel-arrow equalization leaves zigzags:* Let $J$ be the parallel pair $f, g : 0 -> 1$ with no further arrows, and take $D : J -> op("Set")$ with $D(0) = {a}$, $D(1) = {x, y}$, $D(f)(a) = x$, and $D(g)(a) = y$. In $op("colim") D$, $x$ and $y$ are identified via $(1, x) <- (0, a) -> (1, y)$, even though no object $k$ receives arrows from $1$ equating $x$ and $y$.
- *The role of nonemptiness (algebraic basepoints versus Set):* Over $J = emptyset$ in $op("Set")$, the disjoint union $U$, the relation $~$, and the quotient $U slash (~)$ in @co2-thm-filtered-colimit-set are all empty, so the quotient formula still computes the correct colimit $emptyset$ (the initial set). Nonemptiness is needed instead when lifting algebraic structure in @co2-prop-directed-colimit-algebra: in $op("Ab")$ or $op("CRing")$, the colimit of the empty diagram is the initial object (${0}$ or $ZZ$), which is nonempty and cannot be built from the empty quotient $emptyset$---choosing representatives $[i_0, 0]$ and $[i_0, 1]$ for the constants $0$ and $1$ requires at least one index $i_0 in I$.

Under the filteredness axioms, arbitrary zigzags collapse to a single pair of forward arrows into a common object $k$.

#theorem("Explicit construction of filtered and directed colimits in Set")[
  Let $J$ be a small filtered category and let $D : J -> op("Set")$ be a diagram. Form the disjoint union
  $ U = union.sq.big_(j in op("ob") J) D(j) = {(j, x) : j in op("ob") J, x in D(j)}, $
  and define a binary relation $~$ on $U$ by declaring $(i, x) ~ (j, y)$ if and only if there exist $k in op("ob") J$ and morphisms $u : i -> k$, $v : j -> k$ in $J$ such that $D(u)(x) = D(v)(y)$. (When $J = (I, <=)$ is a directed poset with transition maps $phi_(i j)$, this says $exists k >= i, j$ with $phi_(i k)(x) = phi_(j k)(y)$.) Then:
  + $~$ is an equivalence relation on $U$.
  + Let $L = U slash (~)$, write $[j, x]$ for the equivalence class of $(j, x)$, and define $iota_j : D(j) -> L$ by $iota_j (x) = [j, x]$. Then $(L, iota)$ is a colimit cocone of $D$ in $op("Set")$.
] <co2-thm-filtered-colimit-set>

*Proof strategy.* Reflexivity and symmetry of $~$ come from identity arrows and swapping $(i, x)$ with $(j, y)$. For transitivity across $(i, x) ~ (j, y) ~ (ell, z)$, filteredness first supplies a common target $k$ for the two witness stages $k_1, k_2$, and then equalizes the resulting pair of parallel paths $j -> k_1 -> k$ and $j -> k_2 -> k$ at a further stage $m$. Compatibility of the legs $iota_j$ and the universal property follow straight from the definition of $~$ and #part-ref(<co3-thm-quotient-universal>, [the universal property of quotients]).

#proof[
  *(1) Equivalence relation.* Reflexivity holds with $k = i$ and $u = v = 1_i$ (since $D(1_i)(x) = x$). Symmetry is immediate by swapping the roles of $(i, x)$ and $(j, y)$. For transitivity, suppose $(i, x) ~ (j, y)$ via $u_1 : i -> k_1$, $v_1 : j -> k_1$ with $D(u_1)(x) = D(v_1)(y)$, and $(j, y) ~ (ell, z)$ via $u_2 : j -> k_2$, $v_2 : ell -> k_2$ with $D(u_2)(y) = D(v_2)(z)$. By the second filteredness axiom on $(k_1, k_2)$, choose an object $k$ and morphisms $w_1 : k_1 -> k$, $w_2 : k_2 -> k$. Now $w_1 compose v_1$ and $w_2 compose u_2$ are parallel morphisms $j -> k$, so by the third filteredness axiom there exist an object $m$ and a morphism $h : k -> m$ with $h compose w_1 compose v_1 = h compose w_2 compose u_2$. Using functoriality of $D$,
  $
    D(h compose w_1 compose u_1)(x) &= D(h compose w_1)(D(u_1)(x)) \
    &= D(h compose w_1)(D(v_1)(y)) \
    &= D(h compose w_1 compose v_1)(y) \
    &= D(h compose w_2 compose u_2)(y) \
    &= D(h compose w_2)(D(u_2)(y)) \
    &= D(h compose w_2)(D(v_2)(z)) = D(h compose w_2 compose v_2)(z),
  $
  witnessing $(i, x) ~ (ell, z)$ at $m$. (In a directed poset, the middle equality $w_1 compose v_1 = w_2 compose u_2$ holds automatically at $k$, so $h = 1_k$ suffices.)

  *(2) Colimit universal property.* For any morphism $f : j -> k$ in $J$ and $x in D(j)$, choosing the target $k$ with $u = f : j -> k$ and $v = 1_k : k -> k$ gives $D(f)(x) = D(1_k)(D(f)(x))$, so $(j, x) ~ (k, D(f)(x))$, i.e., $iota_k (D(f)(x)) = iota_j (x)$. Thus $(L, iota)$ is a cocone over $D$.

  Now let $(Q, psi)$ be any cocone over $D$, with legs $psi_j : D(j) -> Q$. Define $tilde(psi) : U -> Q$ by $tilde(psi)(j, x) = psi_j (x)$. If $(i, x) ~ (j, y)$ via $u : i -> k$ and $v : j -> k$ with $D(u)(x) = D(v)(y)$, the cocone condition on $(Q, psi)$ yields
  $ tilde(psi)(i, x) = psi_i (x) = psi_k (D(u)(x)) = psi_k (D(v)(y)) = psi_j (y) = tilde(psi)(j, y). $
  By #part-ref(<co3-thm-quotient-universal>, [Part I Chapter 3's quotient universal property]), $tilde(psi)$ descends to a unique function $overline(psi) : L -> Q$ satisfying $overline(psi)([j, x]) = psi_j (x)$, i.e., $overline(psi) compose iota_j = psi_j$ for all $j in op("ob") J$. Any other map $theta : L -> Q$ with $theta compose iota_j = psi_j$ obeys $theta([j, x]) = psi_j (x) = overline(psi)([j, x])$, so $overline(psi)$ is unique.
]

Because every finite collection of indices in a directed poset has a common upper bound, the same underlying quotient set carries algebraic operations defined at a common upper bound, constructing directed colimits in abelian groups and commutative unital rings simultaneously.

#proposition("Directed colimits of abelian groups and commutative unital rings")[
  Let $(A_i, phi_(i j))$ be a directed system over a small directed poset $(I, <=)$, where each $A_i$ is an abelian group (respectively, a commutative unital ring) and each $phi_(i j) : A_i -> A_j$ ($i <= j$) is a group homomorphism (respectively, a unital ring homomorphism). On the set-theoretic colimit $A = (union.sq.big_(i in I) |A_i|) slash (~)$ of @co2-thm-filtered-colimit-set, fix any $i_0 in I$ (using $I != emptyset$) and define operations by choosing an upper bound $k >= i, j$:
  $
    [i, x] + [j, y] := [k, phi_(i k)(x) + phi_(j k)(y)], quad -[i, x] := [i, -x], quad 0 := [i_0, 0],
  $
  and (in the ring case)
  $
    [i, x] dot [j, y] := [k, phi_(i k)(x) phi_(j k)(y)], quad 1 := [i_0, 1].
  $
  Then these operations are well defined independent of $i_0$, $k$, and representatives, equipping $A$ with the structure of an abelian group (respectively, commutative unital ring) such that each $iota_i : A_i -> A$ is a homomorphism and $(A, iota)$ is a directed colimit in $op("Ab")$ (respectively, $op("CRing")$).
] <co2-prop-directed-colimit-algebra>

*Proof strategy.* Lift any two choices of upper bound or representative to a single common upper bound $m$, where homomorphism laws equate the results; verify every abelian group or ring axiom by lifting finitely many elements to one ring $A_m$; and check that the unique set-theoretic mediating map of @co2-thm-filtered-colimit-set preserves operations.

#proof[
  *Well-definedness.* If $k, k' >= i, j$ are two upper bounds, choose $m >= k, k'$. Since $phi_(k m)$ and $phi_(k' m)$ are homomorphisms and $phi_(k m) compose phi_(i k) = phi_(i m)$ (similarly for $j$ and $k'$),
  $ phi_(k m)(phi_(i k)(x) + phi_(j k)(y)) = phi_(i m)(x) + phi_(j m)(y) = phi_(k' m)(phi_(i k')(x) + phi_(j k')(y)), $
  so $[k, phi_(i k)(x) + phi_(j k)(y)] = [k', phi_(i k')(x) + phi_(j k')(y)]$. If $(i, x) ~ (i', x')$ via $u >= i, i'$ and $(j, y) ~ (j', y')$ via $v >= j, j'$, pick $m >= u, v$; then $phi_(i m)(x) = phi_(i' m)(x')$ and $phi_(j m)(y) = phi_(j' m)(y')$, giving $[m, phi_(i m)(x) + phi_(j m)(y)] = [m, phi_(i' m)(x') + phi_(j' m)(y')]$. Multiplication and negation work identically. For $i_0, i_1 in I$, choosing $m >= i_0, i_1$ yields $[i_0, 0] = [m, phi_(i_0 m)(0)] = [m, 0] = [i_1, 0]$ (and likewise for $1$).

  *Algebraic axioms and canonical maps.* Any identity involving finitely many elements $[i_1, x_1], dots, [i_r, x_r]$ lifts (by repeated application of directedness) to a single upper bound $m >= i_1, dots, i_r$, where each $[i_s, x_s] = [m, phi_(i_s m)(x_s)]$ and the abelian group or commutative unital ring axioms of $A_m$ hold. Taking $k = i$ shows $iota_i (x + y) = [i, x + y] = [i, x] + [i, y]$ (and $iota_i (1) = [i, 1] = 1$, etc.), so each $iota_i$ is a homomorphism.

  *Universal property.* Given a cocone $(B, psi_i)$ in $op("Ab")$ (or $op("CRing")$), @co2-thm-filtered-colimit-set yields a unique function $overline(psi) : |A| -> |B|$ with $overline(psi) compose iota_i = psi_i$, namely $overline(psi)([i, x]) = psi_i (x)$. Choosing $k >= i, j$,
  $
    overline(psi)([i, x] + [j, y]) &= psi_k (phi_(i k)(x) + phi_(j k)(y)) \
    &= psi_k (phi_(i k)(x)) + psi_k (phi_(j k)(y)) = psi_i (x) + psi_j (y) = overline(psi)([i, x]) + overline(psi)([j, y]),
  $
  and similarly $overline(psi)$ preserves multiplication, $0$, and $1$. Hence $overline(psi)$ is the unique homomorphism factoring $(B, psi_i)$ through $(A, iota)$.
]

Two concrete examples show @co2-prop-directed-colimit-algebra at work---one in arithmetic and one in analysis/geometry (where directed colimits construct stalks of sheaves).

#example("The rational numbers as a directed colimit")[
  Let $I = {n in NN : n >= 1}$ with the usual order $<=$, which is a directed poset ($k = max(i, j)$ is an upper bound). For each $n >= 1$, let $R_n = ZZ[1 / n!] = {a / (n!)^k : a in ZZ, k in NN, k >= 0} subset.eq QQ$ be the subring obtained by adjoining $1/n!$ to $ZZ$. Whenever $n <= n'$, we have $1/n! = (n'! / n!) dot (1/n'!) in R_(n')$ because $n!$ divides $n'!$. Thus $R_n subset.eq R_(n')$, giving a directed system of inclusions $phi_(n n') : R_n arrow.hook R_(n')$.

  Let $R = op("colim")_(n >= 1) R_n$ be the directed colimit in $op("CRing")$ (@co2-prop-directed-colimit-algebra). Because the inclusions $j_n : R_n arrow.hook QQ$ commute with $phi_(n n')$, the universal property produces a canonical ring homomorphism $overline(j) : R -> QQ$ sending $[n, r] |-> r$.
  - *Surjectivity:* Any rational $a / b in QQ$ ($b >= 1$) can be written as $(a dot (b - 1)!) / b! in R_b$, so $overline(j)([b, a/b]) = a/b$.
  - *Injectivity:* If $overline(j)([n, r]) = overline(j)([m, s])$, then $r = s$ inside $QQ$. Letting $k = max(n, m)$, we have $phi_(n k)(r) = r = s = phi_(m k)(s)$ in $R_k$, so $[n, r] = [m, s]$ in $R$.
  Thus $op("colim")_(n >= 1) ZZ[1 / n!] tilde.eq QQ$: the field $QQ$ is assembled as the directed union of the localizations $ZZ[1 / n!]$.
] <co2-ex-rationals-colimit>

#example("Germs of continuous functions at a point")[
  Fix a point $p in RR$. Let $I$ be the set of all open intervals $U = (p - delta, p + delta)$ ($delta > 0$) ordered by *reverse inclusion*: $U <= V <==> V subset.eq U$. Then $(I, <=)$ is a directed poset, because for $U_1 = (p - delta_1, p + delta_1)$ and $U_2 = (p - delta_2, p + delta_2)$, the smaller interval $W = U_1 inter U_2 = (p - min(delta_1, delta_2), p + min(delta_1, delta_2))$ satisfies $U_1 <= W$ and $U_2 <= W$.

  Assign to each $U in I$ the ring $C^0(U)$ of continuous real-valued functions on $U$, and for $U <= V$ (so $V subset.eq U$) let $phi_(U V) : C^0(U) -> C^0(V)$ be the restriction map $f |-> f|_V$. By @co2-prop-directed-colimit-algebra, the directed colimit $cal(O)_p = op("colim")_(U in I) C^0(U)$ is a commutative unital ring, the *ring of germs of continuous functions at $p$*. Two pairs $(U, f)$ and $(V, g)$ define the same germ $[U, f] = [V, g]$ exactly when there is a smaller interval $W subset.eq U inter V$ around $p$ on which $f|_W = g|_W$. For instance, $f(x) = |x|$ and $g(x) = x$ define the *same* germ at $p = 1$ (they agree on $(0, 2)$), yet *distinct* germs at $p = 0$ (no interval $(-delta, delta)$ makes $|x| = x$).
] <co2-ex-germs>

== Uniqueness up to Canonical Isomorphism <co2-sec-uniqueness>

Because a limit is terminal in $op("Cone") (D)$, @co2-prop-initial-terminal-unique already yields uniqueness up to unique cone isomorphism; the proof below constructs the mutually inverse cone morphisms directly from @co2-prop-limit-formulations.

#theorem("Limits are unique up to canonical isomorphism")[
  Let $(L, pi)$ and $(L', pi')$ be limits of the same diagram $D : J -> C$. Then
  there are unique morphisms of cones $h : L -> L'$ and $k : L' -> L$, and they
  are mutually inverse; hence $h$ is an isomorphism of cones, and it is the
  unique one.
] <co2-thm-uniqueness>

#proof[
  Since $(L', pi')$ is a limit and $(L, pi)$ is a cone, the elementwise form of
  @co2-prop-limit-formulations gives a unique $h : L -> L'$ with
  $pi'_j compose h = pi_j$ for all $j$. Symmetrically, since $(L, pi)$ is a
  limit and $(L', pi')$ is a cone, there is a unique $k : L' -> L$ with
  $pi_j compose k = pi'_j$ for all $j$.

  Consider $k compose h : L -> L$. For every $j$,
  $
    pi_j compose (k compose h) &= (pi_j compose k) compose h = pi'_j compose h \
    &= pi_j = pi_j compose id_L.
  $
  Both $k compose h$ and $id_L$ are morphisms $L -> L$ satisfying the characterizing property of the limit
  cone $(L, pi)$, so by uniqueness $k compose h = id_L$. Symmetrically
  $h compose k = id_(L')$. Hence $h$ is an isomorphism with inverse $k$, and the
  two morphisms are unique because each was produced by a universal property.
]

Because the isomorphism $h : L -> L'$ is the unique cone morphism compatible with
the legs $pi_j$ and $pi'_j$, no choice enters into comparing two limits of $D$ (and dually for colimits).
This justifies writing $op("lim") D$ and $op("colim") D$ in @co2-def-limit.

== Preservation of Limits <co2-sec-preservation>

Every functor maps cones over a diagram to cones over the composite diagram,
because functoriality preserves the commuting triangles of legs. *Preservation* is
the stronger requirement that it carries limiting cones to limiting cones, a
property @co2-unit-adjunctions proves for every right adjoint.

#definition("Preserves a limit")[
  Let $F : C -> E$ be a functor and $D : J -> C$ a diagram with a limit cone
  $(L, pi)$. The _image cone_ is $(F L, F pi)$, where
  $F pi_j : F L -> F (D j)$; it is a cone over $F compose D$ because $F$
  preserves composition and identities. The functor $F$ _preserves the limit_ of
  $D$ when the image cone is a limit cone of $F compose D$:
  $
    (L, pi) "is a limit of" D quad ==> quad (F L, F pi) "is a limit of" F compose D.
  $
  (Dually, $F$ preserves a colimit when it sends colimit cocones to colimit cocones.)
] <co2-def-preserves>

#dgm-img("part2-core-unit04-limits-433")

In the diagram, $h : P -> L$ is the unique morphism with $pi_j compose h = sigma_j$
for all $j$. Preservation requires that *every* cone over $F compose D$ in the
target category---not only image cones of the form $(F P, F sigma)$---factors
uniquely through $(F L, F pi)$.

#example("Functors that preserve and fail to preserve limits or colimits")[
  - *Covariant hom functors preserve all limits:* For a locally small category $C$, $A in op("ob") C$, and a limit $(L, pi)$ of $D : J -> C$, a cone over $"Hom"_C (A, D(-))$ with apex $S$ is a family of maps $sigma_j : S -> C(A, D j)$ satisfying $D f compose sigma_j (s) = sigma_k (s)$ for every $f : j -> k$ and $s in S$. For each $s in S$, $(A, (sigma_j (s))_j)$ is a cone over $D$ in $C$, which therefore factors through $(L, pi)$ via a unique arrow $h(s) : A -> L$, yielding a unique map $h : S -> C(A, L)$ with $(pi_j compose -) compose h = sigma_j$.
  - *Forgetful functor $U : op("Grp") -> op("Set")$:* $U$ preserves products and equalizers (hence all small limits), because a small direct product of groups has the Cartesian product of their underlying sets as carrier, with coordinatewise operations and the equalizer of group homomorphisms is computed on the underlying subset ${g in G : phi(g) = psi(g)}$. However, $U$ does *not* preserve binary coproducts: the coproduct of $ZZ$ and $ZZ$ in $op("Grp")$ is the nonabelian free product $ZZ * ZZ$, whose underlying set contains alternating words like $x y x^(-1) y$ not belonging to $|ZZ| union.sq |ZZ|$.
] <co2-ex-preservation>

Reflection and creation of limits are optional topics explored in #note-ref(<extB-limits>, [Extended Note B]), and preservation of limits by right adjoints is proved in full in @co2-unit-adjunctions.

== Limits in Lean <co2-sec-lean>

Mathlib's `Limits.IsLimit` is the structure that records the universal property
of a cone. Equivalently, the cone is terminal in the category of cones. The
structure carries a `lift` operation and a uniqueness condition, and a chosen
limit comes with such a structure. A terminal object is the special case of the
diagram, and `Limits.IsTerminal T` is definitionally `Limits.IsLimit` of the
empty cone on `T`. The class `Limits.HasLimit F` asserts that a limit of `F`
exists, and its projections are `Limits.limit.cone` (the cone) and
`Limits.limit.isLimit` (the proof that it is limiting).

The Lean file for this chapter states the interface and proves the two facts about
terminal objects used in the prose: hom-sets into a terminal object are
subsingletons, and any two terminal objects are canonically isomorphic.

#lean-source("/lean/Categories/Limits.lean", "co2-limits")
#lean-snippet("/lean/Categories/Limits.lean", "co2-limits")

Both lemmas are proved from the universal property rather than by appeal to a
domain-specific argument: `terminal_hom_subsingleton` applies
`IsTerminal.hom_ext`, and `terminalIsoOfIsTerminal` builds the isomorphism whose
components are the unique morphisms given by the two terminal objects. These
are the same statements as @co2-prop-limit-formulations and @co2-thm-uniqueness
in the language of mathlib.

Returning to the opening questions, a single definition---terminality in $op("Cone")(D)$ or initiality in cocones---captures terminal/initial objects, products/coproducts, equalizers/coequalizers, and pullbacks/pushouts, determines them up to canonical isomorphism, and proves all small limits in $op("Set")$ from products and equalizers alone; meanwhile, directedness and filteredness simplify arbitrary colimit zigzags to eventual equality at a common future stage, constructing $QQ$ and rings of germs directly. @co2-unit-adjunctions now uses adjunctions to explain *why* right adjoints automatically preserve limits and left adjoints preserve colimits.

#key-idea[
  A *limit* of $D : J -> C$ is a terminal cone over $D$ (dually, a *colimit* is an initial cocone), unifying products, equalizers, and pullbacks under one canonical-uniqueness theorem. Small products and equalizers generate all small limits (in particular in $op("Set")$), while *directed* and *filtered* indexing shapes reduce colimits in $op("Set")$, $op("Ab")$, and $op("CRing")$ to eventual equality at a common upper bound.
]

== Exercises <co2-sec-exercises-limits>

#exercise("Cones and cone morphisms (foundational)")[
  (a) Let $D : J -> C$ be a diagram, $(P, pi)$ a cone over $D$ and $h : Q -> P$
  a morphism. Show that $(Q, pi compose h)$, with legs
  $pi_j compose h : Q -> D j$, is a cone over $D$. (b) Show that the composite
  of two morphisms of cones is a morphism of cones, so that $op("Cone") (D)$ is
  a category. (c) Show that the empty cone on an object $T$ is a cone over the
  empty diagram, with no conditions to verify.
] <co2-exer-cone>

#exercise("A small limit in Set")[
  Let $X = {0, 1}$ and $Y = {0, 1, 2}$. Compute the product $X times Y$ and its
  projections explicitly, and verify the universal property for the test cone
  with apex $Q = {a, b}$, $f : Q -> X$ constant at $0$, and $g : Q -> Y$ given by
  $g (a) = 1$, $g (b) = 2$. Then compute the equalizer of the two maps
  $f, g : X -> X$ with $f (x) = x$ and $g (x) = 0$, and state the universal
  property for this pair.
] <co2-exer-set-limit>

#exercise("A pullback in Set")[
  Let $f : {0, 1, 2} -> {0, 1}$ send $0, 1 |-> 1$ and $2 |-> 0$, and let
  $g : {a, b} -> {0, 1}$ send $a |-> 1$, $b |-> 0$. Compute the pullback of $f$
  and $g$ in $op("Set")$ explicitly, and verify the universal property for a
  cone with apex a one-element set.
] <co2-exer-pullback-set>

#exercise("Products as pullbacks over a terminal object")[
  Let $C$ have a terminal object $1$ and let $X, Y$ be objects. Show that a
  product $X times Y$ is the same data as a pullback of the cospan
  $X -> 1 <- Y$: given a product, construct such a pullback, and given such a
  pullback, construct a product, verifying both universal properties.
] <co2-exer-product-terminal>

#exercise("Intersections and inverse images as pullbacks")[
  (a) Let $A, B subset.eq Z$ be subsets of a set $Z$, with inclusions
  $i_A : A -> Z$ and $i_B : B -> Z$. Show that the pullback of $i_A$ and $i_B$
  in $op("Set")$ is $A inter B$. (b) Let $f : X -> Z$ and $B subset.eq Z$. Show
  that the pullback of $f$ along the inclusion $B -> Z$ is the inverse image
  $f^(-1) (B)$, with its inclusion into $X$.
] <co2-exer-intersection>

#exercise("A pushout in Set")[
  Let $A, B subset.eq Z$ with inclusions into a set $Z$. Show that the pushout
  of the span $A <- A inter B -> B$ in $op("Set")$ is $A union B$, and identify
  the two structural maps. Then compute the pushout of the two maps
  ${ast.op} <- emptyset -> {ast.op}$, and explain why it is not the product
  of ${ast.op}$ with itself.
] <co2-exer-pushout>

#exercise("Directed colimits with a maximum and a non-directed counterexample")[
  (a) Let $(D_i, phi_(i j))$ be a directed system in a category $C$ over a directed poset $(I, <=)$ that possesses a greatest element $m$ ($i <= m$ for every $i in I$). Prove directly from @co2-def-limit that $(D_m, phi_(i m))$ is a colimit of $D$, so $op("colim")_(i in I) D_i tilde.eq D_m$.
  (b) On the non-directed poset $I = {0, 1}$ with no order relations $0 <= 1$ or $1 <= 0$, explain why the relation "$(i, x) ~ (j, y)$ iff $exists k >= i, j$ with $phi_(i k)(x) = phi_(j k)(y)$" in $op("Set")$ still gives the coproduct $D_0 union.sq D_1$, whereas on the V-shaped span $0 <- c -> 1$ with $D_c = {z}$, $D_0 = {x}$, $D_1 = {y}$, that relation fails transitivity.
] <co2-exer-directed-colimit>
