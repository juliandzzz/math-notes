#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, remark, key-idea, prerequisites, recall, proof, lean-source
#import "/notes/common/tables.typ": data-table
#import "/notes/parts/02-category-theory/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Categories and Morphisms <co2-unit-categories>

Part I built sets, preorders, monoids, groups, and first-order structures from elements and axioms, and proved the same pattern of structural facts over and over: composites of homomorphisms are homomorphisms, bijective homomorphisms have structure-preserving inverses, and products or quotients are determined up to isomorphism. Yet each proof had to unpack the internal elements of the particular structure---even though the reasoning used only how maps compose. Worse, familiar set-theoretic intuitions break as soon as maps carry extra structure: an injective monoid homomorphism such as the inclusion $NN arrow.hook ZZ$ can fail to be surjective while still cancelling on the right like a surjection, and in a preorder there may be at most one relation $x <= y$ with no underlying functions at all.

How can we isolate the common algebra of objects and composable maps---without inspecting internal elements---so that uniqueness of inverses, universal characterizations, and arrow-reversal symmetry are proved once and hold simultaneously for sets, preorders, monoids, groups, and $L$-structures? This chapter answers that question by defining *categories* and the basic vocabulary of morphisms inside a fixed category.

#prerequisites[
  - *Formal Part I Core:* Sets, subsets, and Cartesian products (#part-ref(<co2>, [Part I Chapter 2])); preorders, partial orders, and equivalence relations (#part-ref(<co3-def-preorder>, [Part I Chapter 3])); functions, composition, associativity, and bijections (#part-ref(<co4-def-function>, [Part I Chapter 4]), #part-ref(<co4-thm-comp-assoc>, [associativity]), #part-ref(<co4-thm-comp-id>, [identity laws])); type notation and quantifiers (#part-ref(<co5>, [Part I Chapter 5])); monoids, groups, and homomorphisms (#part-ref(<co6-def-monoid>, [Part I Chapter 6])); and $L$-structures and homomorphisms (#part-ref(<co7-def-homomorphism>, [Part I Chapter 7]), #part-ref(<co7-thm-hom-composition>, [composition theorem])).
  - *Informal intuition (for motivation only):* Elementary rings (such as $ZZ$ and $QQ$), linear maps between vector spaces, and continuous maps between spaces are mentioned in occasional motivating remarks and examples; where rings appear in an example, only unital ring homomorphisms preserving $1$ are used.
]

#reading-guide((
  ([Categories, hom-types and the axioms], [#("\u{00A7}")1.1], [@co2-sec-categories]),
  ([Standard examples and their axiom checks], [#("\u{00A7}")1.1], [@co2-sec-examples]),
  ([Commutative diagrams], [#("\u{00A7}")1.1], [@co2-sec-commutative-diagrams]),
  ([Isomorphisms and their uniqueness], [#("\u{00A7}")1.1], [@co2-sec-isomorphisms]),
  ([Opposite categories and the duality principle], [#("\u{00A7}")1.2], [@co2-sec-duality]),
  ([Initial and terminal objects], [#("\u{00A7}")1.2], [@co2-sec-initial-terminal]),
  ([Monomorphisms and epimorphisms], [#("\u{00A7}")1.1], [@co2-sec-mono-epi]),
  ([Categories and Part I's structures], [#("\u{00A7}")1.1], [@co2-sec-part1]),
  ([The Lean formulation], [---], [@co2-sec-lean-categories]),
))

== Categories <co2-sec-categories>

=== Types and hom-collections

#recall("Type annotations and quantifiers")[
  In #part-ref(<co5>, [Part I Chapter 5]), $A : "Type"$ states that $A$ is a collection, $a : A$ states that $a$ has type $A$, and $A -> B$ is the type of functions from $A$ to $B$. Quantifiers are written $forall x : A$ and $exists x : A$, with $exists!$ for unique existence.
]

Types may depend on objects: the collection $"Hom"(A, B)$ of arrows from $A$ to $B$ changes as $A$ and $B$ vary. For objects of a general category, $f : A -> B$ abbreviates $f : "Hom"(A, B)$ and need not denote a function. This notation records the source (domain) and target (codomain) of each arrow directly in its type without adding separate equations. When sizes matter, we stratify collections by universes $"Type"_u$: a type in $"Type"_u$ itself belongs to $"Type"_(u+1)$.

=== Definition of a category

Before writing the axioms abstractly, notice what we expect from ordinary functions between sets: every set $A$ has an identity function $"id"_A : A -> A$, any composable pair $f : A -> B$ and $g : B -> C$ has a composite $g compose f : A -> C$, composition is associative, and identities act neutrally. Stripping away the elements of $A$, $B$, and $C$ leaves exactly the data below.

#definition("Category")[
  A _category_ $upright("C")$ consists of:

  - an object type $"Ob" : "Type"$;
  - for each $A, B : "Ob"$, a morphism type $"Hom"(A, B) : "Type"$;
  - an identity morphism $"id"_A : "Hom"(A, A)$ for every $A$;
  - composition, for every $A, B, C : "Ob"$,

  $ compose : "Hom"(B, C) times "Hom"(A, B) -> "Hom"(A, C), quad (g, f) |-> g compose f. $

  These data satisfy, whenever $f : A -> B$, $g : B -> C$, and $h : C -> D$,

  $ h compose (g compose f) = (h compose g) compose f, $
  $ "id"_B compose f = f = f compose "id"_A. $
] <co2-def-category>

The first equation is *associativity*; the second contains the left and right *identity laws*. Composition is typed: only arrows sharing a middle object can be composed, so we never need an extra partiality guard $"cod"(f) = "dom"(g)$ once we know $f : "Hom"(A, B)$ and $g : "Hom"(B, C)$. Throughout Part II, $g compose f$ means "first $f$, then $g$." Lean's `f >> g` denotes the same composite, but lists its arrows in diagrammatic order of application.

#remark("Why the axioms are weak")[
  No axiom restricts what an object contains or requires morphisms to be functions. Because every categorical definition uses only objects, morphisms, identities, and composition, any theorem derived from @co2-def-category holds simultaneously across sets, preorders, monoids, and algebraic structures without re-checking internal representations.
]

Each clause of @co2-def-category is genuinely needed. A bare directed graph has objects (vertices) and typed arrows (edges), yet need not have identity loops or a composition law. Even a two-sided identity does not force associativity: on ${e,a,b}$ let $e$ act as a unit and set $a dot a = b$, $a dot b = a$, $b dot a = b$, and $b dot b = e$. Then $(a dot a) dot a = b != a = a dot (a dot a)$. Conversely, addition on the positive integers is associative but has no identity.

For size-sensitive work, write $"Ob" : "Type"_u$ and $"Hom"(A, B) : "Type"_v$. A category is *locally small* when each hom-collection $"Hom"(A, B)$ is a set at a chosen small universe level, and *small* when its objects also form a set at that level. The category of all small sets is locally small without being small at that same level.

== Examples <co2-sec-examples>

The four examples below separate independent features of @co2-def-category: $upright("Set")$ is locally small without being small; a preorder has at most one morphism between any two objects, so morphisms need not be functions; a monoid concentrates all structure in the endomorphisms of a single object; and $upright("Grp")$ restricts morphisms to structure-preserving functions.

#data-table(
  (
    ([$upright("Set")$], [sets], [functions], [Chapters 2, 4]),
    ([preorder], [elements of a preorder], [the order relation $x <= y$], [Chapter 3]),
    ([one-object monoid], [a single object], [elements of a monoid], [Chapter 6]),
    ([$upright("Grp")$], [groups], [group homomorphisms], [Chapters 6, 7]),
  ),
  columns: (auto, 1.5fr, 1.5fr, 0.9fr),
  header: ([Category], [Objects], [Morphisms], [Part I]),
)

#example("The category of sets")[
  In $upright("Set")$, objects are small types and morphisms are ordinary functions:

  $ "Ob" := "Type"_0, quad "Hom"(A, B) := A -> B. $

  Take $"id"_A (x) = x$ and $(g compose f)(x) = g(f(x))$. The category laws follow from #part-ref(<co4-thm-comp-assoc>, [associativity]) and #part-ref(<co4-thm-comp-id>, [identity laws]) of function composition. As a category of small types, $upright("Set")$ is locally small but not small. Here *small type* is the type-theoretic presentation of a set at a fixed universe level; it records the same category in the ambient type theory used by Lean, not a replacement definition of set or function.
] <co2-ex-set>

#recall("Preorders")[
  By #part-ref(<co3-def-preorder>, [Part I Chapter 3]), a *preorder* $(P, <=)$ is a set $P$ with a reflexive ($x <= x$) and transitive ($x <= y$ and $y <= z$ imply $x <= z$) binary relation $<=$.
]

#example("A preorder as a category")[
  Let $(P, <=)$ be a preorder. Its elements are the objects. When $x <= y$, the hom-collection $"Hom"(x, y)$ has exactly one arrow $x -> y$; when $x <= y$ fails, $"Hom"(x, y)$ is empty. Reflexivity supplies $"id"_x$, and transitivity composes $x -> y -> z$ into $x -> z$. Because there is at most one arrow between any two objects, both sides of the associativity and identity equations lie in a hom-set of size at most one and are therefore equal automatically.

  A category with at most one morphism between any two objects is called a *thin category*. Conversely, any small thin category defines a preorder on its objects by declaring $x <= y$ exactly when $"Hom"(x, y)$ is nonempty. A morphism here is simply a witness that the order relation holds, not a function.
] <co2-ex-poset>

#recall("Monoids and groups")[
  By #part-ref(<co6-def-monoid>, [Part I Chapter 6]), a *monoid* $(M, dot, e)$ has an associative binary operation $dot$ and a two-sided identity $e$; a *group* is a monoid in which every element has a two-sided inverse.
]

#example("A monoid as a one-object category")[
  Let $(M, dot, e)$ be a monoid. Take one object $star$ and set

  $ "Hom"(star, star) := M, quad "id"_star := e, quad g compose f := g dot f. $

  Associativity and the identity laws of @co2-def-category are literally the associativity and unit laws of the monoid. Conversely, the endomorphisms $"Hom"(star, star)$ of the sole object of a locally small one-object category form a monoid; if every arrow is invertible, that monoid is a group.
] <co2-ex-monoid>

#example("Groups and their homomorphisms")[
  Let $G$ and $H$ be groups, with underlying sets $|G|$ and $|H|$. A group homomorphism is a function $f : |G| -> |H|$ satisfying

  $ f(a dot_G b) = f(a) dot_H f(b) $

  for all $a, b in |G|$ (#part-ref(<co6-def-homomorphism>, [Part I Chapter 6])). The morphisms of $upright("Grp")$ are these homomorphisms:

  $ "Hom"_(upright("Grp"))(G, H) := { f : |G| -> |H| | forall a, b in |G|, f(a dot_G b) = f(a) dot_H f(b) }. $

  Identity functions preserve multiplication, and a composite of homomorphisms preserves it because

  $ g(f(a dot_G b)) = g(f(a) dot_H f(b)) = g(f(a)) dot_K g(f(b)). $

  Function composition then gives the category laws. Replacing groups and group homomorphisms by unital rings (commutative or not) with unit-preserving ring homomorphisms gives $upright("Ring")$; similarly, continuous maps between spaces give $upright("Top")$ and $k$-linear maps between vector spaces give $upright("Vect")_k$.
] <co2-ex-grp>

The categories $upright("Grp")$, $upright("Ring")$, $upright("Top")$, and $upright("Vect")_k$ are *concrete categories*: each object has an underlying set and each morphism is determined by an underlying function. Forgetting the algebraic or topological structure defines a map to $upright("Set")$ (@co2-unit-functors); that forgetful projection is extra structure, not part of @co2-def-category.

== Commutative Diagrams <co2-sec-commutative-diagrams>

Equations between composites of morphisms quickly become unreadable when written inline. A *commutative diagram* replaces chains of compositions with a directed graph in which every path between the same two vertices yields the same morphism.

#definition("Diagram and commutativity")[
  A _diagram_ in $upright("C")$ assigns an object $D_v$ to every vertex $v$ of a finite directed graph, and a morphism $D_e : "Hom"(D_u, D_v)$ to each edge $e : u -> v$. A path $p : u -> v$ gives a composite $"comp"(p) : "Hom"(D_u, D_v)$, with the empty path at $v$ corresponding to $"id"_(D_v)$. The diagram _commutes_ if every pair of directed paths between the same vertices has equal composites:

  $ forall u, v, forall p, q : u -> v, quad "comp"(p) = "comp"(q). $
] <co2-def-commutative-diagram>

For a triangle,

#dgm-img("part2-core-unit01-categories-165")

the condition is $h = g compose f$. For a square,

#dgm-img("part2-core-unit01-categories-172")

it is $h compose f = k compose g$. Both sides must belong to the same hom-collection: connecting arrows whose codomain and domain fail to match is ill-typed, not merely unequal.

#example("A commuting square and a non-commuting square in Set")[
  In $upright("Set")$, let $A = B = C = D = ZZ$ with $f(n) = n + 1$, $g(n) = 2 n$, $h(n) = 2 n$, and $k(n) = n + 2$. Then $(h compose f)(n) = 2(n + 1) = 2 n + 2 = (k compose g)(n)$, so the square commutes. Replacing $k(n)$ by $n + 1$ keeps the diagram well-typed while making $(h compose f)(0) = 2 != 1 = (k compose g)(0)$, so the modified square does not commute. By contrast, in a thin category (@co2-ex-poset), every well-typed diagram commutes automatically because any two parallel arrows are equal.
] <co2-ex-commuting-square>

== Isomorphisms <co2-sec-isomorphisms>

In $upright("Set")$, two sets have the same size when there is a bijection between them. In an arbitrary category there may be no elements to inject or surject, so "sameness" of objects is defined purely by invertible arrows.

#definition("Isomorphism")[
  A morphism $f : A -> B$ is an _isomorphism_ when an inverse $g : B -> A$ exists with $g compose f = "id"_A$ and $f compose g = "id"_B$, written $A tilde.eq B$ when such a morphism exists; a category in which every morphism is an isomorphism is a _groupoid_:

  $
    f "is an isomorphism" &<=> exists g : B -> A, (g compose f = "id"_A and f compose g = "id"_B), \
    upright("C") "is a groupoid" &<=> forall A, B : "Ob", forall f : A -> B, \
      &quad f "is an isomorphism".
  $
] <co2-def-iso>

Notice the distinction between *data* and *property*: choosing a specific inverse $g$ supplies isomorphism data, whereas asserting $exists g : B -> A$ satisfying both laws is a proposition. When needed, the set of isomorphism data can be written explicitly:

$ "Iso"(A, B) := { (f, g) | f : A -> B, g : B -> A, g compose f = "id"_A, f compose g = "id"_B }. $

#dgm-img("part2-core-unit01-categories-211")

Both equations in @co2-def-iso are essential: in $upright("Set")$, the successor map $s : NN -> NN$, $s(n) = n + 1$, has a left inverse $p(0) = 0$, $p(n + 1) = n$ ($p compose s = "id"_NN$), yet $s compose p != "id"_NN$ because $(s compose p)(0) = 1 != 0$, so $s$ is not an isomorphism. Requiring a two-sided inverse also forces that inverse to be unique.

#proposition("Inverses are unique")[
  If $g, g' : B -> A$ are both inverses of $f : A -> B$, then $g = g'$.
] <co2-prop-inverse-unique>

#proof[
  By the inverse laws, associativity, and unitality,

  $ g = g compose "id"_B = g compose (f compose g') = (g compose f) compose g' = "id"_A compose g' = g'. $
]

#example("Isomorphisms in the standard categories")[
  In $upright("Set")$, the isomorphisms are bijections (#part-ref(<co4-thm-bijection-inverse>, [Part I Chapter 4])). In $upright("Grp")$, they are bijective group homomorphisms: if $f : |G| -> |H|$ is a bijective homomorphism, its set-theoretic inverse $f^(-1)$ automatically preserves multiplication since $f(f^(-1)(x) f^(-1)(y)) = x y$.

  In a preorder viewed as a category, $x tilde.eq y$ means $x <= y$ and $y <= x$. In a partial order, antisymmetry forces $x = y$, so only the identity arrows are isomorphisms.
] <co2-ex-iso>

The groupoid condition can therefore be stated without choosing inverses in advance:

$ forall A, B : "Ob", forall f : "Hom"(A, B), exists g : "Hom"(B, A) $

with $g compose f = "id"_A$ and $f compose g = "id"_B$; by @co2-prop-inverse-unique, each such $g$ is automatically unique.

== The Opposite Category and Duality <co2-sec-duality>

Many categorical notions come in mirror-image pairs---domain and codomain, left inverse and right inverse, and shortly initial and terminal objects. Reversing every arrow of a category captures this symmetry once and for all.

#definition("Opposite category")[
  The _opposite category_ $upright("C")^"op"$ has the same objects as $upright("C")$, with arrows reversed:

  $ "Hom"_(upright("C")^"op")(A, B) := "Hom"_upright("C")(B, A). $

  Its identities are unchanged, and its composition satisfies $g compose^"op" f := f compose g$, with the right-hand side computed in $upright("C")$.
] <co2-def-opposite>

For $f : A -> B$ and $g : B -> C$ in $upright("C")^"op"$, the original category has arrows $f : B -> A$ and $g : C -> B$, so $f compose g : C -> A$ is correctly typed. The original category axioms imply the reversed ones, and $(upright("C")^"op")^"op" = upright("C")$.

#dgm-img("part2-core-unit01-categories-268")

#example("Opposite categories in action")[
  - If $(P, <=)$ is a preorder viewed as a thin category, its opposite category corresponds to the dual order $(P, >=)$ (#part-ref(<co3-def-dual-order>, [Part I Chapter 3])).
  - If $(M, dot, e)$ is a one-object monoid category, $M^"op"$ has the same elements with reversed multiplication $a dot^"op" b = b dot a$.
  - Warning: an arrow $A -> B$ in $upright("Set")^"op"$ is merely a formal reversed arrow representing a function $B -> A$ in $upright("Set")$, *not* a function from $A$ to $B$. In general, $upright("C")^"op"$ is not isomorphic to $upright("C")$.
] <co2-ex-opposite>

#theorem("Duality principle")[
  For any statement $S$ built solely from categorical objects, morphisms, identities, composition, equality, and logic, let $S^"op"$ be obtained by reversing the arrows. Then $S$ holds in $upright("C")^"op"$ exactly when $S^"op"$ holds in $upright("C")$. Hence a theorem about all categories also yields its dual.
] <co2-thm-duality>

#proof[
  Reversing an arrow replaces $"Hom"(A, B)$ by $"Hom"(B, A)$ and reverses the order of composition. The left and right identity laws exchange places, and associativity remains associativity. Translating each step of a proof in $upright("C")$ therefore yields a valid proof of the dual statement in $upright("C")^"op"$.
]

#key-idea[
  Initial/terminal, mono/epi, and later product/coproduct and limit/colimit are dual pairs: one definition is obtained from the other by reversing all arrows.
]

== Initial and Terminal Objects <co2-sec-initial-terminal>

A universal property characterizes an object not by what lies inside it, but by its morphisms to or from every other object in the category. The key logical notation is *unique existence*: $exists! f : "Hom"(A, B)$ means that the hom-collection from $A$ to $B$ has exactly one morphism.

#definition("Initial and terminal object")[
  An object $I$ is _initial_ when

  $ forall X : "Ob", quad exists! f : "Hom"(I, X). $

  An object $T$ is _terminal_ when

  $ forall X : "Ob", quad exists! f : "Hom"(X, T). $

  An object that is both initial and terminal is a _zero object_ (also called a null object).
] <co2-def-initial-terminal>

The two notions are dual: $I$ is initial in $upright("C")$ exactly when it is terminal in $upright("C")^"op"$. Uniqueness of morphisms out of $I$ is applied in @co2-prop-initial-terminal-unique to $"Hom"(I, I)$ to force $g compose f = "id"_I$.

#dgm-img("part2-core-unit01-categories-327")

#proposition("Uniqueness of initial and terminal objects")[
  If $I, I'$ are initial, there is exactly one isomorphism $I -> I'$. If $T, T'$ are terminal, there is exactly one isomorphism $T -> T'$.
] <co2-prop-initial-terminal-unique>

#proof[
  Since $I$ is initial, there is a unique morphism $f : I -> I'$. Since $I'$ is initial, there is a unique morphism $g : I' -> I$. Both $g compose f$ and $"id"_I$ are arrows $I -> I$, so initiality of $I$ forces $g compose f = "id"_I$. Symmetrically, initiality of $I'$ gives $f compose g = "id"_(I')$. Thus $f$ is an isomorphism, and it is the unique one because there is only one arrow $I -> I'$ at all. The terminal statement follows by @co2-thm-duality.
]

#example("Initial and terminal objects in the standard categories")[
  - In $upright("Set")$, the empty set $emptyset$ is initial because there is exactly one function $emptyset -> X$ (the empty graph), and every singleton ${star}$ is terminal because there is exactly one function $X -> {star}$. Hence $upright("Set")$ has no zero object: $emptyset$ is not isomorphic to ${star}$.
  - In $upright("Grp")$, every homomorphism preserves the identity element, so the trivial one-element group ${e}$ is both initial and terminal, hence a zero object.
  - In a preorder, initial objects are least elements and terminal objects are greatest elements. Thus the poset $(ZZ, <=)$ has neither an initial nor a terminal object.
  - In $upright("Ring")$ (with $1$-preserving ring homomorphisms and the zero ring allowed), $ZZ$ is initial---the unique map $ZZ -> R$ sends $n |-> n dot 1_R$---while the zero ring ${0}$ is terminal.
] <co2-ex-initial-terminal>

== Monomorphisms and Epimorphisms <co2-sec-mono-epi>

In arbitrary categories there may be no underlying elements on which to test injectivity or surjectivity. Instead, *monomorphisms* and *epimorphisms* capture left- and right-cancellation under composition.

#definition("Monomorphism, epimorphism")[
  A morphism $f : A -> B$ is a _monomorphism_ (mono) if it cancels on the left, and an _epimorphism_ (epi) if it cancels on the right:

  $
    f "is mono" &<=> forall X : "Ob", forall g, h : X -> A, \
      &quad (f compose g = f compose h ==> g = h), \
    f "is epi" &<=> forall X : "Ob", forall g, h : B -> X, \
      &quad (g compose f = h compose f ==> g = h).
  $
] <co2-def-mono-epi>

#dgm-img("part2-core-unit01-categories-381")

We can also read @co2-def-mono-epi via ordinary injectivity of functions between hom-sets. Given a test object $X$, composition with $f$ induces two functions

$ f_* : "Hom"(X, A) -> "Hom"(X, B), quad g |-> f compose g, $
$ f^* : "Hom"(B, X) -> "Hom"(A, X), quad g |-> g compose f. $

Then $f$ is mono exactly when every $f_*$ is injective, and epi exactly when every $f^*$ is injective. Beware: in a general category, $f$ need not be an injective or surjective function at all.

#example("Mono and epi in Set versus preorders and monoids")[
  - In $upright("Set")$, mono equals injective: if $f(a) = f(a')$, apply cancellation to the two maps ${star} -> A$ picking out $a$ and $a'$ to get $a = a'$; conversely an injective function cancels pointwise. Likewise, epi equals surjective: if $b in B$ lies outside the image of $f$, two functions $B -> {0, 1}$---one constant at $0$ and the other sending $b |-> 1$ and everything else to $0$---agree on $f(A)$ while differing on $B$, so $f$ is not epi.
  - Every arrow in a thin category (such as a preorder) is both mono and epi: between any two objects there is at most one arrow, so $g = h$ holds automatically in both clauses of @co2-def-mono-epi. Yet if $x < y$ in a partial order, the arrow $x -> y$ has no inverse $y -> x$. Thus mono plus epi does *not* imply isomorphism.
  - In the category of monoids $upright("Mon")$, the inclusion $i : (NN, +, 0) -> (ZZ, +, 0)$ is injective (hence mono) and also epi---any two monoid homomorphisms $u, v : ZZ -> M$ agreeing on $NN$ satisfy $u(-n) = u(n)^(-1) = v(n)^(-1) = v(-n)$ (since $u(n) dot u(-n) = u(0) = e_M = u(-n) dot u(n)$, and inverses in a monoid are unique by #part-ref(<co6-thm-inverse-unique>, [Part I Chapter 6]))---yet $i$ is not surjective and not an isomorphism.
] <co2-ex-mono-epi-thin>

#remark("Epi depends on the ambient category")[
  Because epicity quantifies over all test objects $X$ in the ambient category, changing the category can change whether a morphism is epi. As an informal ring-theoretic example, the inclusion $ZZ -> QQ$ is mono and epi in $upright("Ring")$ (since a unital homomorphism $QQ -> R$ sends $a/b$ to $u(a) u(b)^(-1)$), yet not an isomorphism. Viewing the same additive group inclusion $ZZ -> QQ$ inside $upright("Grp")$, however, it is *not* epi: the quotient map $QQ -> QQ\/ZZ$ and the trivial homomorphism $QQ -> QQ\/ZZ$ both vanish on $ZZ$ while differing on $1/2$.
]

== Categories and Part I's Structures <co2-sec-part1>

Part I Chapter 7 introduced $L$-structures and their homomorphisms for a fixed first-order signature $L$. They assemble into a category in the exact sense of @co2-def-category, and the same pattern covers groups, monoids, and posets.

=== The category Str(L) <co7-sec-category>

#recall("L-structures and homomorphisms")[
  By #part-ref(<co7-def-homomorphism>, [Part I Chapter 7]), a homomorphism $h : M -> N$ of $L$-structures is a function $|M| -> |N|$ preserving all constant, function, and relation symbols of $L$; by #part-ref(<co7-thm-hom-composition>, [Part I Chapter 7's composition theorem]), identity maps and composites of homomorphisms remain homomorphisms.
]

#definition("The category of L-structures")[
  For a fixed signature $L$, the category $"Str"(L)$ (in the sense of @co2-def-category) has all $L$-structures as objects and all $L$-structure homomorphisms as morphisms. Its identity arrow at $M$ is $"id"_(|M|)$, and composition is ordinary composition of the underlying functions.
] <co7-def-str-category>

#proposition("Str(L) is a category")[
  The objects, arrows, identities, and composition specified above satisfy the axioms of @co2-def-category.
] <co7-prop-str-category>

#proof[
  The identity map on $|M|$ is a homomorphism and the composite of two homomorphisms is a homomorphism by #part-ref(<co7-thm-hom-composition>, [Part I Chapter 7's composition theorem]). For $h : M -> N$, the equations $"id"_(|N|) compose h = h$ and $h compose "id"_(|M|) = h$ are the identity laws for functions (#part-ref(<co4-thm-comp-id>, [Part I Chapter 4])). For composable $h : M -> N$, $k : N -> P$, and $l : P -> Q$, both $(l compose k) compose h$ and $l compose (k compose h)$ evaluate to $l(k(h(a)))$ at every $a in |M|$, so associativity holds (#part-ref(<co4-thm-comp-assoc>, [Part I Chapter 4])).
] <co7-proof-category>

#example("Substructures and products")[
  If $A subset.eq |M|$ is nonempty, contains the interpretations of all constants and is closed under every interpreted operation, restricting the operations to $A$ and intersecting each relation with $A^n$ gives a substructure of $M$, whose inclusion $A arrow.hook M$ is a monomorphism in $"Str"(L)$. Given two $L$-structures $M$ and $N$, their product has carrier $|M| times |N|$, operations applied coordinatewise, and a relation holding of a tuple exactly when it holds in both coordinates; each coordinate projection is a homomorphism.
] <co7-ex-substructures-products>

Models of a first-order theory form the full subcategory of structures satisfying its axioms; groups, monoids, rings, and partial orders all arise this way. Initiality and terminality characterize an object up to *unique* isomorphism (@co2-prop-initial-terminal-unique), whereas mere isomorphism does not: in $upright("Set")$, the two-element set ${0, 1}$ already admits two distinct isomorphisms to itself---the identity and the swap $0 <-> 1$. What is unique for an isomorphism is the *inverse* of a given invertible morphism (@co2-prop-inverse-unique). All of these notions---invertibility, initiality, terminality, monicity, and epicity---are phrased purely in terms of hom-collections, identities, and composition without inspecting underlying elements or axioms; meanwhile, properties quantified over all ambient objects (such as initiality, terminality, monicity, and epicity) depend on which test objects and morphisms the ambient category admits.

== The Lean Formulation <co2-sec-lean-categories>

Mathlib implements @co2-def-category with type classes. The object type is a parameter `C : Type u`, and `[Category.{v} C]` supplies morphisms, identities, composition, and laws. `CategoryStruct` holds the data; `Category` extends it with proofs of the axioms.

#data-table(
  (
    ([$"Ob" : "Type"_u$], [`C : Type u`]),
    ([$"Hom"(A, B)$], [`X --> Y`]),
    ([$"id"_A$], [`1 X`, `CategoryStruct.id X`]),
    ([$g compose f$], [`f >> g`, `CategoryStruct.comp f g`]),
    ([$"Iso"(A, B)$], [`X ~= Y`]),
    ([$A tilde.eq B$], [`Nonempty (X ~= Y)`]),
    ([$"Mono"(f), "Epi"(f)$], [`Mono f`, `Epi f`]),
  ),
  columns: (1fr, 1.25fr),
  header: ([Mathematics], [Lean]),
)

In Lean, `X ~= Y` stores the forward map, inverse map, and both inverse equations as data, whereas `Nonempty (X ~= Y)` asserts merely that an isomorphism exists. Dependent pairs (`Sigma`) bundle chosen data with evidence, while existential propositions (`exists `) record only existence; similarly, dependent functions (`Pi`) encode `forall `. The prose definitions above stay clear of those implementation distinctions while matching the same mathematics.

The module `lean/Categories/CategoryBasics.lean` proves the identity and associativity laws and uniqueness of inverses (@co2-prop-inverse-unique) for an arbitrary category.

#lean-source("/lean/Categories/CategoryBasics.lean", "co2-categories")
#lean-snippet("/lean/Categories/CategoryBasics.lean", "co2-categories")

The declarations `id_comp'`, `comp_id'`, and `comp_assoc'` project the fields of `Category`, `iso_refl'` constructs the identity isomorphism, and `inv_unique` reproduces the exact squeeze calculation of @co2-prop-inverse-unique. Notice that this snippet works in any `[Category C]`; it does not build the concrete examples of @co2-sec-examples.

Returning to the opening question, we now have an element-free language in which sets, preorders, monoids, groups, and $L$-structures live side by side, and in which inverses, initial/terminal objects, and duality are proved once for all of them. The next chapter moves from morphisms *inside* a category to structure-preserving maps *between* categories---functors and natural transformations---so we can compare constructions across categories.

#key-idea[
  A *category* packages objects, typed morphisms, identities, and associative composition without assuming morphisms are functions. In this language, inverses of isomorphisms are unique and initial or terminal objects are unique up to unique isomorphism, duality reverses every theorem automatically, and cancellation properties (mono/epi) generalize injectivity and surjectivity while separating from them once objects carry structure.
]

== Exercises <co2-sec-exercises-categories>

#exercise("A one-object category is a monoid (foundational)")[
  Let $upright("C")$ be locally small with exactly one object $star$. (a) Show that $"Hom"(star, star)$, with composition and $"id"_star$, is a monoid; conversely construct a category from a monoid. (b) Show that its invertible arrows are exactly the units of the monoid, so the one-object category is a groupoid exactly when the monoid is a group. Explain the role of choosing the sole object.
] <co2-exer-monoid>

#exercise("Isomorphism is an equivalence relation")[
  (a) Show that $"id"_A$ is an isomorphism. (b) If $f : A -> B$ is an isomorphism, show that its inverse is an isomorphism $B -> A$. (c) If $f : A -> B$ and $g : B -> C$ are isomorphisms, show that $g compose f$ is an isomorphism with inverse $f^(-1) compose g^(-1)$. Deduce that $A tilde.eq B$ is an equivalence relation. Do these constructions need uniqueness of inverses, or only specified inverse maps?
] <co2-exer-iso-equiv>

#exercise("Monomorphisms in the opposite category")[
  Let $f : A -> B$. (a) Show that $f$ is mono in $upright("C")$ if and only if the reversed arrow is epi in $upright("C")^"op"$. (b) Deduce by duality that every arrow in a thin category is both mono and epi. (c) Give an example of a mono which is not epi, and an epi which is not mono.
] <co2-exer-dual-mono>

#exercise("Initial and terminal objects")[
  (a) Show that $emptyset$ is initial and every singleton terminal in $upright("Set")$, and that an initial and a terminal object need not be isomorphic. (b) In a preorder, identify initial and terminal objects with least and greatest elements. (c) Give a category with distinct initial objects, and prove that any two initial objects admit exactly one isomorphism between them.
] <co2-exer-initial-terminal>

#exercise("Monomorphisms in groups and monoids")[
  (a) Prove that a group homomorphism $f : G -> H$ is mono in $upright("Grp")$ exactly when its underlying function is injective. For the nontrivial direction, if $f$ is not injective, choose $a != e_G$ with $f(a) = e_H$ and compare the inclusion $"ker"(f) -> G$ with the trivial homomorphism $"ker"(f) -> G$.

  (b) Consider the inclusion $i : (NN, +, 0) -> (ZZ, +, 0)$ as a morphism of additive monoids. Prove that $i$ is mono and epi in $upright("Mon")$ but not an isomorphism. For epicity, show that two monoid homomorphisms $u, v : ZZ -> M$ that agree on $NN$ must agree on negative integers as well.
] <co2-exer-mono-grp>
