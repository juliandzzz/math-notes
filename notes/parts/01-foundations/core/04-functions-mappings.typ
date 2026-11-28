#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, solution, lean-source
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Functions, Mappings, and Order-Preserving Maps <co4>

In elementary algebra, a function is often treated as a formula or a set of ordered pairs $(x, f(x))$, yet both habits break down under scrutiny. A bare set of pairs forgets the intended codomain---so the very same pairs $\{(n, 2n) : n in ZZ\}$ cover their entire target when viewed as $ZZ -> 2 ZZ$ yet miss every odd number when viewed as $ZZ -> ZZ$. Similarly, forwarding subsets preserves unions but breaks intersections and complements whenever two inputs share an output, whereas pulling subsets backward respects all Boolean operations, and one-sided inverses fail to force two-sided invertibility.

To separate these behaviors cleanly within set theory, this chapter defines a function $f : A -> B$ as a triple $(A, B, Gamma_f)$ built from @co2 products and @co3 relations, develops images, preimages, composition, and inverses, constructs function spaces $B^A$ and currying, and characterizes monotone and order-reflecting maps between ordered sets.

#prerequisites[
  - *Formal Core:* Set extensionality, power sets, and Cartesian products from @co2 (@co2-thm-extensionality, @co2-def-power-set, @co2-def-product); relations, composition, converse, quotients, preorders, and partial orders from @co3 (@co3-def-relation, @co3-def-composition, @co3-def-inverse-relation, @co3-def-quotient, @co3-thm-quotient-universal, @co3-def-preorder, @co3-def-partial-order).
  - *Informal intuition (for motivation only):* Familiar integer maps ($n mapsto n^2$, $n mapsto 2n$) and finite listings motivate examples; all definitions and proofs rely solely on #ref(<co2>)--@co3.
]

#reading-guide((
  ([Functions as graphs and extensional objects], [#("\u{00A7}")11.7; #("\u{00A7}")13.5], [#("\u{00A7}")18.2], [#("\u{00A7}")2.3]),
  ([Images, preimages, and composition], [---], [---], [---]),
  ([Injections, inverses, and function spaces], [---], [---], [---]),
  ([Monotone maps and order embeddings], [---], [---], [---]),
))

== Functions as Functional Relations <co4-sec-functional-relations>

Chapter 3 treated a function provisionally as its graph alone; making surjectivity and composition depend explicitly on target sets requires separating a functional relation from the full function triple carrying domain and codomain.

#definition("Function graph as a functional relation")[
  Let $A$ and $B$ be sets. A _function graph from $A$ to $B$_ is a relation
  $Gamma subset.eq A times B$ such that $forall a in A, exists! b in B, (a, b) in Gamma$.
] <co4-def-function>

The quantifier $exists! b in B$ combines two independent conditions: *totality* (every $a in A$ has at least one output) and *uniqueness* (no $a in A$ has two distinct outputs). Neither condition constrains $B$: an element of $B$ may occur as the output of zero inputs or of several inputs.

#definition("Domain, codomain, and graph")[
  A _function_ or _map_ $f : A -> B$ is the triple $(A, B, Gamma_f)$, where $A$ is its
  _domain_, $B$ its _codomain_, and $Gamma_f subset.eq A times B$ is its function graph from
  the preceding definition. For the unique $b$ with $(a,b) in Gamma_f$, write $f(a)=b$.
  Two functions are equal exactly when their domains, codomains, and graphs are equal.
] <co4-def-domain-codomain>

The domain is exactly the set of first coordinates in $Gamma_f$, by totality. The codomain is part of the function triple; it need not be recoverable from the graph alone. For example, the squaring rule gives a function $q: ZZ -> ZZ$ by $q(n)=n^2$. Its graph has no pair whose second coordinate is a negative integer, although its codomain is all of $ZZ$. The same graph paired with the nonnegative integers as codomain gives a distinct function.

For functions $f,g:A -> B$ with the same specified domain and codomain,

  $f = g <=> forall a in A, f(a) = g(a).$

Indeed, equality of graphs immediately gives equality of their unique values at each input. Conversely, if the values agree at every input, then the graphs have precisely the same ordered pairs, so they are equal by set extensionality (@co2-thm-extensionality). Thus pointwise equality is equivalent to equality of the function triples once domain and codomain agree; maps with different domains or codomains are unequal even if their graph sets coincide.

#example("Constant and identity rules")[
  If $b_0 in B$, the rule $c(a)=b_0$ for every $a in A$ defines a function $c:A -> B$. The identity rule $a mapsto a$ on a set $A$ is another example; it will be denoted $"id"_A$ and studied below. In contrast, a relation that leaves even one element of $A$ without an output fails the totality condition.
] <co4-ex-function-examples>

== Images, Preimages, and Codomain versus Image <co4-sec-images-preimages>

Every function induces a forward-image operation on subsets of the domain and a preimage operation on subsets of the codomain, with an asymmetry fixed by quantifiers. Membership $a in f^(-1)[T]$ tests the single value $f(a)$ and commutes with all Boolean operations, whereas $b in f[S]$ introduces an existential quantifier $exists a in S$ that commutes with unions but fails in general for intersections and complements unless $f$ is injective.

#definition("Image of a subset")[
  Let $f:A -> B$ and $S subset.eq A$. The _image_ $f[S]$ is the subset of $B$ characterized by
  $forall b in B, b in f[S] <=> exists a in S, f(a)=b.$
  The image of the whole domain, $f[A]$, is also called the _range_ of $f$.
] <co4-def-image>

#definition("Preimage of a subset")[
  Let $f:A -> B$ and $T subset.eq B$. The _preimage_ $f^(-1)[T]$ is the subset of $A$ characterized by
  $forall a in A, a in f^(-1)[T] <=> f(a) in T.$
  This notation describes a subset operation and does not presuppose that $f$ has an inverse function.
] <co4-def-preimage>

The codomain specifies where outputs may lie, whereas the range $f[A]$ records which outputs actually occur; they coincide precisely under @co4-def-surjective.

#example("Image versus preimage under squaring")[
  For $q : ZZ -> ZZ$ given by $q(n) = n^2$, the range $q[ZZ]$ consists only of nonnegative squares, so $q^(-1)[\{-1\}] = emptyset$ while $q^(-1)[\{4\}] = \{-2, 2\}$ (whose direct image is $q[\{-2, 2\}] = \{4\}$). Moreover, for $S = \{-1\}$ and $R = \{1\}$, $S inter R = emptyset$ gives $q[S inter R] = emptyset$, whereas $q[S] inter q[R] = \{1\}$---confirming why direct image fails intersection preservation whenever distinct inputs share an output.
] <co4-ex-image-preimage>

#proposition("Images and inverse images of unions and intersections")[
  Let $f:A -> B$, $S,R subset.eq A$, and $T,U subset.eq B$. Then
  $
    f[S union R] = f[S] union f[R], quad f[S inter R] subset.eq f[S] inter f[R],
  $
  while
  $f^(-1)[T union U] = f^(-1)[T] union f^(-1)[U],$
  $f^(-1)[T inter U] = f^(-1)[T] inter f^(-1)[U].$
] <co4-prop-image-union-intersection>

#proof[
  An element $b$ belongs to $f[S union R]$ exactly when there is an $a$ in $S union R$ with $f(a)=b$. Such an $a$ lies in $S$ or in $R$, so this is equivalent to $b in f[S] union f[R]$. If $b in f[S inter R]$, one witness $a$ lies in both $S$ and $R$, so $b$ lies in both images; this proves the stated inclusion. For inverse images, an input $a$ belongs to $f^(-1)[T union U]$ exactly when $f(a)$ belongs to $T$ or to $U$, which is equivalent to membership in one of the two inverse images. Replacing "or" by "and" proves the intersection equality.
]

#proposition("Images and preimages of indexed unions and intersections")[
  Let $I$ be a nonempty index set, let $S_i subset.eq A$ and $T_i subset.eq B$ for every $i in I$, and let $f:A -> B$. Then
  $f[union_(i in I) S_i]=union_(i in I) f[S_i],$
  $
    f^(-1)[union_(i in I) T_i]
    &= union_(i in I) f^(-1)[T_i], \
    f^(-1)[inter_(i in I) T_i]
    &= inter_(i in I) f^(-1)[T_i].
  $
  In addition, $f[inter_(i in I) S_i] subset.eq inter_(i in I) f[S_i]$; equality holds if equal outputs force equal inputs.
] <co4-prop-indexed-image-preimage>

#proof[
  An element $b$ lies in the image of the union exactly when it equals $f(a)$ for an $a$ belonging to at least one $S_i$, which is exactly membership in at least one $f[S_i]$. This proves the first identity. For any $a in A$, its value $f(a)$ belongs to the union of the $T_i$ exactly when it belongs to some $T_i$, and it belongs to their intersection exactly when it belongs to every $T_i$. The preimage identities follow by the definition of preimage.

  If $a$ lies in every $S_i$, then $f(a)$ lies in every $f[S_i]$, proving the image inclusion. For the reverse inclusion under the stated condition, let $b$ lie in every $f[S_i]$. Choose one index $i_0 in I$ and an $a_0 in S_(i_0)$ with $f(a_0)=b$. For each $i in I$, membership $b in f[S_i]$ gives an $a_i in S_i$ with $f(a_i)=b$. The condition forces $a_i=a_0$, so $a_0$ lies in every $S_i$ and $b in f[inter_(i in I) S_i]$. This proves equality.
]

#proposition("Images and preimages translate inclusion")[
  Let $f:A -> B$, $S subset.eq A$, and $T subset.eq B$. Then
  $f[S] subset.eq T <=> S subset.eq f^(-1)[T].$
] <co4-prop-image-preimage-inclusion>

#proof[
  Suppose first that $f[S] subset.eq T$. If $a in S$, then $f(a) in f[S]$, hence $f(a) in T$ and $a in f^(-1)[T]$. Therefore $S subset.eq f^(-1)[T]$. Conversely, suppose $S subset.eq f^(-1)[T]$. If $b in f[S]$, choose $a in S$ with $f(a)=b$. The inclusion gives $a in f^(-1)[T]$, so $b=f(a) in T$. Thus $f[S] subset.eq T$.
]

Applying @co4-prop-image-preimage-inclusion to $T=f[S]$ and $S=f^(-1)[T]$ yields the round-trip inclusions $S subset.eq f^(-1)[f[S]]$ and $f[f^(-1)[T]] subset.eq T$; it also says that restricting the graph of $f$ to $S$ admits codomain $T$ precisely when $S subset.eq f^(-1)[T]$.

*Proof strategy.* To build the comparison bijection $u : C -> R$ between two surjection-then-injection factorizations of $f$, note that $u compose e' = e$ forces $u(e'(a)) := f(a)$; surjectivity of $e'$ covers all of $C$, while injectivity of $m$ guarantees that $u$ is well defined and injective.

#theorem("Canonical factorization through the range")[
  Let $f:A -> B$ and set $R=f[A]$. The map $e:A -> R$ given by
  $e(a)=f(a)$ is surjective, and the inclusion $i:R -> B$, $i(r)=r$, is
  injective. Thus $f=i compose e$. If $f=m compose e'$ with $e':A -> C$
  surjective and $m:C -> B$ injective, there is a unique bijection $u:C -> R$
  such that
  $
    u compose e'=e quad and quad i compose u=m.
  $
] <co4-thm-range-factorization>

#proof[
  The canonical $e$ is onto by definition of $R$. For another factorization,
  define $u(e'(a))=f(a)$. If $e'(a)=e'(a')$, then
  $ f(a)=m(e'(a))=m(e'(a'))=f(a'), $
  so $u$ is well defined. Surjectivity
  of $e'$ defines $u$ on all of $C$, and its image is $R$. If $u(c)=u(c')$,
  choose preimages under $e'$; injectivity of $m$ gives $c=c'$. Thus $u$ is
  bijective. For $a in A$,
  $ i(u(e'(a)))=i(f(a))=f(a)=m(e'(a)). $
  Thus $i compose u=m$. Since $e'$ is surjective, the equation
  $u compose e'=e$ makes $u$ unique.
]

In @co4-prop-image-union-intersection, the inclusion $f[S inter R] subset.eq f[S] inter f[R]$ is strict if and only if some output $b in B$ has a preimage in $S$ and a preimage in $R$ while its entire fiber $f^(-1)[\{b\}]$ misses $S inter R$:
$
  exists b in B, quad (f^(-1)[\{b\}] inter S != emptyset) and (f^(-1)[\{b\}] inter R != emptyset) and (f^(-1)[\{b\}] inter (S inter R) = emptyset).
$
For $q(n)=n^2$ with $S=\{-1\}$ and $R=\{1\}$, the fiber $q^(-1)[\{1\}] = \{-1, 1\}$ meets both $S$ and $R$ while $S inter R = emptyset$, so $q[S inter R] = emptyset$ whereas $q[S] inter q[R] = \{1\}$. Merely having distinct elements of $S$ and $R$ share an output does not suffice for strictness: if $S = R = \{0, 1\}$ and $f : \{0, 1\} -> \{0\}$ is constant ($f(0) = f(1) = 0$), then $0 in S$ and $1 in R$ share the output $0$, yet the fiber of $0$ also meets $S inter R = \{0, 1\}$, giving $f[S inter R] = \{0\} = f[S] inter f[R]$. When equal outputs force equal inputs, no fiber contains distinct elements at all, so the two-index case of @co4-prop-indexed-image-preimage upgrades the inclusion to equality for every $S, R subset.eq A$.

#proposition("Complement identities for images and preimages")[
  Let $f:A -> B$, $S subset.eq A$, and $T subset.eq B$. Then
  $f^(-1)[B without T] = A without f^(-1)[T].$
  If equal outputs force equal inputs, so that
  $
    forall a_1 in A, forall a_2 in A, (f(a_1)=f(a_2) ==> a_1=a_2),
  $
  then also
  $f[A without S] = f[A] without f[S].$
] <co4-prop-complement-identities>

#proof[
  For the preimage identity, let $a in A$. By definition,
  $
    a in f^(-1)[B without T]
    &<=> f(a) in B without T \
    &<=> f(a) in.not T \
    &<=> a in.not f^(-1)[T] \
    &<=> a in A without f^(-1)[T].
  $
  Since this equivalence holds for every $a$, extensionality gives the equality.

  Now assume equal outputs force equal inputs. If $b in f[A without S]$, there is $a in A without S$ with $f(a)=b$. If $b$ also belonged to $f[S]$, there would be $s in S$ with $f(s)=b=f(a)$; the assumption would give $a=s$, contrary to $a in.not S$. Thus $b in f[A] without f[S]$. Conversely, if $b in f[A] without f[S]$, choose $a in A$ with $f(a)=b$. This $a$ cannot lie in $S$, since then $b$ would lie in $f[S]$. Hence $a in A without S$ and $b in f[A without S]$. The two inclusions prove the image identity.
]

The condition on equal outputs is exactly injectivity, named at @co4-def-injective. Without it, take distinct inputs $a_1,a_2$ with the same value and let $S$ contain $a_1$ but not $a_2$. Their common value lies in $f[S]$ and in $f[A without S]$, so it cannot lie in $f[A] without f[S]$. The image identity can therefore fail, whereas the preimage identity remains valid for every function. Moreover, replacing $f[A]$ by the full codomain $B$ requires surjectivity in addition to injectivity: for the non-surjective injection $i : \{1\} -> \{1, 2\}$ ($i(1) = 1$) with $S = \{1\} = A$, the left side is $i[A without S] = emptyset$ while $B without i[S] = \{2\}$ (compare @co4-exer-bijection-complement).

== Composition and Identity <co4-sec-composition-identity>

Two functions $f:A -> B$ and $g:B -> C$ compose only when the codomain of the first matches the domain of the second; the graph definition restricts relation composition (@co3-def-composition) to functional graphs.

#definition("Composition of functions")[
  Let $f:A -> B$ and $g:B -> C$. Their _composition_ $g compose f:A -> C$ is the relation determined by
  $
    forall a in A, forall c in C, (a,c) in (g compose f) <=> exists b in B, (a,b) in f and (b,c) in g.
  $
  Equivalently, $(g compose f)(a)=g(f(a))$.
] <co4-def-composition>

For each $a in A$, totality and uniqueness of $f$ give a unique $b=f(a) in B$, and those of $g$ give a unique $c=g(b) in C$, so the composite relation is again a function graph. The rightmost map acts first:

#align(center)[
  $A arrow.r^f B arrow.r^g C$

  $a mapsto f(a) mapsto g(f(a))$
]

#proposition("Images and preimages of a composite")[
  Let $f:A -> B$, $g:B -> C$, $S subset.eq A$, and $T subset.eq C$. Then
  $
    (g compose f)[S]=g[f[S]], quad (g compose f)^(-1)[T]=f^(-1)[g^(-1)[T]].
  $
] <co4-prop-composition-images>

#proof[
  For $c in C$, membership in the first image means that $c=g(f(a))$ for some $a in S$. Writing $b=f(a)$ shows that this is equivalent to the existence of $b in f[S]$ with $g(b)=c$, which is exactly membership in $g[f[S]]$.

  For $a in A$,
  $
    a in (g compose f)^(-1)[T]
    &<=> g(f(a)) in T \
    &<=> f(a) in g^(-1)[T] \
    &<=> a in f^(-1)[g^(-1)[T]].
  $
  This pointwise equivalence gives the second equality by extensionality.
]
#definition("Identity function")[
  For a set $A$, the _identity function_ $"id"_A:A -> A$ is defined by
  $forall a in A, "id"_A (a)=a.$
] <co4-def-identity>

#theorem("Associativity of composition")[
  If $f:A -> B$, $g:B -> C$, and $h:C -> D$, then
  $h compose (g compose f) = (h compose g) compose f.$
] <co4-thm-comp-assoc>

#proof[
  Both sides are functions from $A$ to $D$. For each $a in A$, the definition of composition gives
  $
    ((h compose (g compose f))(a))
    &= h((g compose f)(a)) \
    &= h(g(f(a))).
  $
  It also gives
  $
    (((h compose g) compose f)(a))
    &= (h compose g)(f(a)) \
    &= h(g(f(a))).
  $
  Thus the two functions agree at every input, and function extensionality from the graph characterization proves that they are equal.
]

#theorem("Identity laws for composition")[
  If $f:A -> B$, then $f compose "id"_A = f$ and $"id"_B compose f=f$.
] <co4-thm-comp-id>

#proof[
  For every $a in A$, $(f compose "id"_A)(a)=f("id"_A (a))=f(a)$, and $("id"_B compose f)(a)="id"_B (f(a))=f(a)$. In each case the values agree at every input, so the graph characterization of function equality gives the required identities.
]

Together, @co4-thm-comp-assoc and @co4-thm-comp-id provide the algebraic laws used to prove uniqueness of two-sided inverses in @co4-thm-inverse-unique without evaluating at individual points.

== Injections, Surjections, and Bijections <co4-sec-injections-surjections>

A function graph requires every input in $A$ to have a unique output in $B$, leaving the converse condition on $B$ unconstrained. Injectivity and surjectivity impose uniqueness and existence of preimages for elements of $B$.

#definition("Injective function")[
  A function $f:A -> B$ is _injective_ if
  $ forall a_1 in A, forall a_2 in A, (f(a_1)=f(a_2) ==> a_1=a_2). $
] <co4-def-injective>

Injectivity forbids collisions among outputs of distinct inputs, without asking whether all elements of $B$ are reached.

#definition("Surjective function")[
  A function $f:A -> B$ is _surjective_ if
  $forall b in B, exists a in A, f(a)=b.$
] <co4-def-surjective>

#definition("Bijective function")[
  A function $f:A -> B$ is _bijective_ if it is both injective and surjective---equivalently, every element of $B$ has a unique preimage in $A$:
  $
    forall b in B, exists! a in A, f(a) = b.
  $
] <co4-def-bijective>

Equivalently, $f$ is surjective if and only if $f[A]=B$, and $f$ is bijective if and only if the converse relation $Gamma_f^"op" subset.eq B times A$ satisfies @co4-def-function.

#example("The two failures are independent")[
  The inclusion from a one-element set into a two-element set is injective but not surjective. The constant map from a two-element set to a one-element set is surjective but not injective. The identity map of any set is bijective.
] <co4-ex-injective-surjective>

#example("The codomain controls surjectivity")[
  The doubling rule $d(n)=2n$ is injective as a function $d:ZZ -> ZZ$, but it is not surjective because odd integers are not in its range. If its codomain is instead declared to be the set of even integers, the same rule is bijective. Its values and graph have not changed; only the set against which surjectivity is tested has changed.
] <co4-ex-codomain-surjectivity>

As another worked case, the square rule $q:ZZ -> ZZ$, $q(n)=n^2$, is neither injective nor surjective: $q(-1)=q(1)$, while $-1$ is not a square. Restricted to the nonnegative integers, the same rule becomes injective; if its codomain is the set of square values, it becomes bijective. This separates the two questions: repeated values depend on the domain and the rule, while surjectivity is tested against the chosen codomain.

#lemma("Finite pigeonhole principle")[
  Let $A$ and $B$ be sets admitting finite listings without repetitions of lengths $m$ and $n$ respectively, and let $f : A -> B$. If $m > n$, then $f$ is not injective; if $m < n$, then $f$ is not surjective; and if $m = n$, then $f$ is injective if and only if it is surjective.
] <co3-lem-pigeonhole>

The general proof for arbitrary $m, n in NN$ proceeds by induction on $n$ and is carried out in @co5 immediately after mathematical induction is proved (@co5-thm-pigeonhole); nothing in this chapter depends on @co3-lem-pigeonhole. On small finite sets, all three clauses are checked directly by listing values:

#example("Finite maps and the pigeonhole principle")[
  Let $A = \{1, 2, 3\}$, $B = \{u, v\}$, and $C = \{1, 2\}$. Any map $f : A -> B$ sends each of the three inputs to one of $u$ or $v$, so at least two elements of $A$ must receive the same value (for example $f(1) = f(2)$ or $f(1) = f(3)$ or $f(2) = f(3)$) and $f$ is never injective. In the reverse direction, any map $g : B -> A$ reaches at most the two values $g(u), g(v)$ in $A$, missing at least one element of $A$, so $g$ is never surjective. Finally, for a map $h : C -> B$, if $h(1) != h(2)$ then $\{h(1), h(2)\} = \{u, v\}$, whereas if $h$ covers both $u$ and $v$ then $h(1)$ and $h(2)$ must be distinct; hence injectivity and surjectivity coincide.
] <co4-ex-finite-pigeonhole>

#example("Infinity escapes the pigeonhole bound")[
  Finiteness is essential. On the nonnegative integers, the shift $n mapsto n+1$ is an injective self-map that misses $0$; taking its codomain to be the positive integers makes the same rule bijective. The map defined by $f(2k)=k$ and $f(2k+1)=k$ for every nonnegative integer $k$ is surjective but not injective, since each value has two inputs.
] <co4-ex-infinite-pigeonhole>

Composition preserves both injectivity and surjectivity, whereas the reverse implications are asymmetric: an injective composite forces only the first map to be injective, and a surjective composite forces only the second map to be surjective. If both $f:A -> B$ and $g:B -> C$ are injective, $g(f(a_1))=g(f(a_2))$ gives $f(a_1)=f(a_2)$ by injectivity of $g$ and then $a_1=a_2$ by injectivity of $f$. If both maps are surjective, for any $c in C$ choose $b in B$ with $g(b)=c$ and then $a in A$ with $f(a)=b$. Conversely, if $g compose f$ is injective, $f(a_1)=f(a_2)$ makes the composite values equal and forces $a_1=a_2$; if $g compose f$ is surjective, every $c in C$ equals $g(f(a))$ for some $a$ and hence lies in the image of $g$.

#proposition("Cancellation in composition")[
  Let $f,g:A -> B$. If $h:B -> C$ is injective and $h compose f=h compose g$, then $f=g$. If $k:C -> A$ is surjective and $f compose k=g compose k$, then $f=g$.
] <co4-prop-cancellation>

#proof[
  For every $a in A$, the first equality gives $h(f(a))=h(g(a))$. Injectivity of $h$ gives $f(a)=g(a)$, so extensionality yields $f=g$. For the second claim, let $a in A$. Since $k$ is surjective, there is $c in C$ with $k(c)=a$. The assumed equality gives $f(a)=f(k(c))=g(k(c))=g(a)$. Again the functions agree at every input, so they are equal.
]

== Inverses, Restrictions, and Extensions <co4-sec-inverses-restrictions>

Splitting the two-sided inverse condition into its left and right equations separates injectivity from surjectivity and isolates an asymmetry in set theory: constructing a left inverse of an injection requires only a single default element, whereas constructing a right inverse of an arbitrary surjection requires the axiom of choice.

#definition("Left inverse")[
  For $f:A -> B$, a function $g:B -> A$ is a _left inverse_ of $f$ if $g compose f="id"_A$.
] <co4-def-left-inverse>

#definition("Right inverse")[
  For $f:A -> B$, a function $h:B -> A$ is a _right inverse_ of $f$ if $f compose h="id"_B$.
] <co4-def-right-inverse>

If $g$ is a left inverse, then $f$ is injective: applying $g$ to an equality $f(a_1)=f(a_2)$ yields $a_1=a_2$. If $h$ is a right inverse, then $f$ is surjective, since $b=f(h(b))$ for every $b in B$. The converses require care: a left inverse for an injection may require a default value for inputs outside the image, and a right inverse for a surjection requires choosing one preimage for each target value. Bijections avoid both issues because each target has exactly one preimage.

#proposition("When an injection has a left inverse")[
  If $f:A -> B$ is injective, then it has a left inverse exactly when $A$ is nonempty or $B$ is empty.
] <co4-prop-left-inverse-characterization>

#proof[
  If $A$ is nonempty, choose $a_0 in A$. For each $b in f[A]$, injectivity gives a unique $a in A$ with $f(a)=b$; define $g(b)=a$. For each $b$ outside $f[A]$, define $g(b)=a_0$. This gives a function $g:B -> A$ and $g(f(a))=a$ for every $a$, so $g compose f="id"_A$.

  If $A$ is empty and $B$ is empty, the unique function $B -> A$ is a left inverse. If $A$ is empty but $B$ is nonempty, no function $B -> A$ exists, since it would have to assign an element of the empty set to every $b in B$. These cases prove the exact condition.
]

#example("A one-sided inverse need not be two-sided")[
  Let $A$ have distinct elements $a_0,a_1$ and let $B$ have distinct elements $b_0,b_1,b_2$. Define $i:A -> B$ by $i(a_0)=b_0$ and $i(a_1)=b_1$. The function $r:B -> A$ given by $r(b_0)=a_0$, $r(b_1)=a_1$, and $r(b_2)=a_0$ satisfies $r compose i="id"_A$. It is a left inverse, but $i compose r$ sends $b_2$ to $b_0$, so it is not $"id"_B$.

  In the other direction, let $A$ have three distinct elements $a_0,a_1,a_2$ and let $B$ have distinct elements $b_0,b_1$. Set $f(a_0)=b_0$ and $f(a_1)=f(a_2)=b_1$. The function $s:B -> A$ with $s(b_0)=a_0$ and $s(b_1)=a_1$ satisfies $f compose s="id"_B$, but $s compose f$ sends $a_2$ to $a_1$. Thus a right inverse does not make a surjection injective, just as a left inverse does not make an injection surjective.
] <co4-ex-one-sided-inverse>

#definition("Inverse function")[
  If $f:A -> B$ is bijective, its _inverse function_ $f^(-1):B -> A$ is defined by
  $ forall b in B, forall a in A, (f(a)=b <=> a=f^(-1)(b)). $
] <co4-def-inverse>

#theorem("Bijections are exactly the functions with two-sided inverses")[
  A function $f:A -> B$ is bijective if and only if there is a function $g:B -> A$ such that
  $g compose f="id"_A quad and quad f compose g="id"_B.$
] <co4-thm-bijection-inverse>

#proof[
  Suppose first that $f$ is bijective. For each $b in B$, surjectivity supplies an $a$ with $f(a)=b$, and injectivity makes that $a$ unique. Define $g(b)$ to be this unique input. Then $g(f(a))=a$ for every $a$, so $g compose f="id"_A$, while $f(g(b))=b$ for every $b$, so $f compose g="id"_B$. Conversely, suppose both equations hold. If $f(a_1)=f(a_2)$, applying $g$ gives $a_1=g(f(a_1))=g(f(a_2))=a_2$, hence $f$ is injective. For any $b in B$, the equation $f(g(b))=b$ exhibits a preimage, hence $f$ is surjective. Thus $f$ is bijective.
]

#theorem("Uniqueness of the inverse")[
  If $g,h:B -> A$ are both two-sided inverses of $f:A -> B$, then $g=h$.
] <co4-thm-inverse-unique>

#proof[
  Using the identity laws and associativity already proved,
  $
    g
    &= g compose "id"_B \
    &= g compose (f compose h) \
    &= (g compose f) compose h \
    &= "id"_A compose h \
    &= h.
  $
  Each equality follows from one of the two inverse equations, the identity laws, or associativity. Therefore there is at most one two-sided inverse of $f$.
]

By @co4-thm-bijection-inverse and @co4-thm-inverse-unique, a bijection has a unique two-sided inverse $f^(-1)$, characterized by $f^(-1) compose f="id"_A$ and $f compose f^(-1)="id"_B$. When $f$ is bijective, the preimage $f^(-1)[T]$ coincides with the direct image of $T$ under $f^(-1)$; the square brackets distinguish the subset preimage operation, which is defined for every function whether or not an inverse function exists.

#definition("Restriction of a function")[
  Let $f:A -> B$ and $S subset.eq A$. The _restriction_ $f|_S:S -> B$ is the function obtained by keeping the pairs in $Gamma_f$ whose first coordinate belongs to $S$:
  $
    Gamma_(f|_S) = \{(a, b) in Gamma_f | a in S\}, quad forall a in S, (f|_S)(a) = f(a).
  $
] <co4-def-restriction>

#definition("Extension of a function")[
  Let $f:A -> B$ and let $C$ be a set containing $A$. A function $g:C -> B$ is an _extension_ of $f$ if $g$ restricts to $f$ on $A$:
  $
    g|_A = f quad <=> quad forall a in A, g(a) = f(a).
  $
] <co4-def-extension>

Unlike restriction, which always exists and is unique, an extension to $C$ may fail to exist or fail to be unique. If $B$ is empty and $C$ contains an element outside $A$, no extension exists because no output in $B$ can be assigned there; if $B$ is nonempty, choosing any rule on the elements outside $A$ (for instance, assigning a constant $b_0 in B$) produces an extension, and distinct rules yield distinct extensions whenever $B$ has at least two elements and $C$ strictly contains $A$.

#proposition("Restriction and inverse laws")[
  Let $f:A -> B$, $g:B -> C$, and $S subset.eq A$. Then
  $ (g compose f)|_S = g compose (f|_S). $
  If $f$ is bijective, define $f_S:S -> f[S]$ by the same rule as $f|_S$.
  Then $f_S$ is bijective and
  $ f_S^(-1)=f^(-1)|_(f[S]). $
  The restriction on the right is regarded as a map into $S$.
] <co4-prop-restriction-laws>

#proof[
  For each $a in S$, both sides of the first equation map $a$ to $g(f(a))$.
  For $y in f[S]$, the unique $a in S$ with $f(a)=y$ is the value of
  both inverse maps.
]

== Function Spaces and Products <co4-sec-function-spaces>

Collecting all functions $A -> B$ into a set $B^A subset.eq cal(P)(A times B)$ makes function spaces first-class objects in set theory and yields set-theoretic analogues of the exponent laws: $(B times C)^A <-> B^A times C^A$, $B^(S union T) <-> B^S times B^T$ for disjoint $S, T$, and $C^(A times B) <-> (C^B)^A$.

#definition("Function space")[
  For sets $A$ and $B$, the _function space_ $B^A$ is the set of all functions from $A$ to $B$. It is a subset of the power set of $A times B$, since each such function is a graph contained in the Cartesian product.
] <co4-def-function-space>

The domain appears in the superscript: $B^A$ consists of maps from $A$ into $B$. If $A$ is empty, the empty graph is the unique map from $A$ to any $B$ (including $B = emptyset$). If $A$ is nonempty and $B$ is empty, $B^A$ is empty because totality requires an output in $B$ for every element of $A$.

=== Canonical maps and universal descriptions <co4-sec-canonical-maps>

Products and function spaces are characterized not by their internal set-theoretic encoding but by maps into them: a map into $B times C$ is uniquely determined by its two coordinate projections, and a map into $B^A$ by a two-variable map out of a product.

#definition("Canonical maps for subsets and products")[
  If $S subset.eq A$, the _inclusion_ $iota_S:S -> A$ sends each $s$ to itself. For sets $B$ and $C$, the _coordinate projections_ are
  $
    pi_1:B times C -> B, quad pi_1(b,c)=b; quad pi_2:B times C -> C, quad pi_2(b,c)=c.
  $
  The _diagonal map_ $Delta_A:A -> A times A$ is defined by $Delta_A (a)=(a,a)$. All three rules are functions because each input receives exactly one displayed output.
] <co4-def-canonical-maps>

For any $f:A -> B$, restriction to a subset is composition with its inclusion: $f compose iota_S=f|_S$. The diagonal is injective because applying either projection recovers the original input; in equations, $pi_1 compose Delta_A="id"_A=pi_2 compose Delta_A$.

#proposition("Universal property of a product")[
  Given $u:X -> B$ and $v:X -> C$, there is exactly one function $p:X -> B times C$ such that
  $pi_1 compose p=u quad and quad pi_2 compose p=v.$
] <co4-prop-product-universal>

#proof[
  Define $p(x)=(u(x),v(x))$. Then $pi_1(p(x))=u(x)$ and $pi_2(p(x))=v(x)$ for every $x$, so both required composition equations hold. If $q:X -> B times C$ also has these equations, its value at any $x$ is the ordered pair with first coordinate $u(x)$ and second coordinate $v(x)$. Hence $q(x)=(u(x),v(x))=p(x)$ for every $x$. Function extensionality gives $q=p$, proving uniqueness.
]

We write this unique map as $lr(chevron.l  u,v  chevron.r)$. Thus specifying a function into $B times C$ is exactly the same as specifying its two coordinate functions. Taking $u=v="id"_A$ recovers the diagonal. In particular, the assignments $h mapsto (pi_1 compose h, pi_2 compose h)$ and $(u,v) mapsto lr(chevron.l  u,v  chevron.r)$ are mutually inverse, giving the exponential law

  $(B times C)^A  <->  B^A times C^A.$

As for the canonical maps themselves, if $C$ is nonempty, the projection $pi_1:B times C -> B$ is surjective: fix one $c_0 in C$ and use $(b,c_0)$ above any $b in B$. If $B$ is nonempty and $C$ has two distinct elements, the same projection is not injective. Likewise, the diagonal is not surjective when $A$ has two distinct elements, since an off-diagonal pair is not its value.

The canonical map for a function space, playing the role that projections play for a product, is evaluation:

#definition("Evaluation map")[
  For sets $A$ and $B$, $"ev":B^A times A -> B$ is defined by $"ev"(f,a)=f(a).$
] <co4-def-evaluation>

#proposition("Universal property of a function space")[
  For every set $X$, a function $u:X -> B^A$ determines a function $H_u:X times A -> B$ by $H_u (x,a)=u(x)(a)$. Conversely, a function $H:X times A -> B$ determines $u_H:X -> B^A$ by $u_H (x)(a)=H(x,a)$. These assignments are mutually inverse.
] <co4-prop-function-space-universal>

#proof[
  Starting with $u$, the round trip has values $u_(H_u)(x)(a)=H_u (x,a)=u(x)(a)$ for every $x$ and $a$, so extensionality gives $u_(H_u)=u$. Starting with $H$, the other round trip gives $H_(u_H)(x,a)=u_H (x)(a)=H(x,a)$ for every pair, so extensionality gives $H_(u_H)=H$. Therefore the correspondence is a bijection.
]

In terms of @co4-def-evaluation, the correspondence reads $H_u (x,a) = "ev"(u(x), a)$: every two-variable map $H:X times A -> B$ factors uniquely through evaluation via $u_H:X -> B^A$.

#example("Currying a two-by-two table")[
  Let $A = \{0, 1\}$, $B = \{u, v\}$, and define $H : A times B -> ZZ$ by $H(0, u) = 1$, $H(0, v) = 2$, $H(1, u) = 3$, $H(1, v) = 4$. Currying packages row $0$ into the function $u_H (0) : B -> ZZ$ ($u |-> 1, v |-> 2$) and row $1$ into $u_H (1) : B -> ZZ$ ($u |-> 3, v |-> 4$), giving a single map $u_H : A -> ZZ^B$ that determines $H$ uniquely.
] <co4-ex-currying>

#proposition("Functions on a disjoint union are pairs")[
  Suppose $A=S union T$ and $S inter T=emptyset$. For every set $B$, restriction defines a bijection from $B^A$ to $B^S times B^T$ by
  $f mapsto (f|_S,f|_T).$
] <co4-prop-function-space-partition>

#proof[
  Given $u:S -> B$ and $v:T -> B$, define $g:A -> B$ by $g(a)=u(a)$ when $a in S$ and $g(a)=v(a)$ when $a in T$. Since the pieces are disjoint and cover $A$, exactly one clause applies to each input. The restrictions of $g$ are $u$ and $v$. If another function has those restrictions, it agrees with $g$ on both pieces, hence on all of $A$; extensionality makes it equal to $g$. Thus gluing the two maps is the inverse to restricting them.
]

For example, giving separate rules on the even and odd integers determines a unique function on $ZZ$. Disjointness $S inter T = emptyset$ is necessary for surjectivity of the restriction map: if $S inter T$ is nonempty and $B$ has at least two elements, pairs $(u,v) in B^S times B^T$ that disagree on $S inter T$ do not glue to a function on $S union T$.

Rewriting @co4-prop-function-space-universal for a product domain $A times B$ yields currying. A function $F:A times B -> C$ determines, for each $a in A$, a function $F_a:B -> C$ by $F_a (b)=F(a,b)$, hence a map $A -> C^B$. Conversely, $K:A -> C^B$ gives $F(a,b)=K(a)(b)$. Starting with $F$, this round trip returns $F_a (b)=F(a,b)$ at every pair; starting with $K$, it returns at each $a$ the same function $b mapsto K(a)(b)$ as $K(a)$. The assignments are mutually inverse by function extensionality, yielding the bijection

  $C^(A times B)  <->  (C^B)^A.$

#proposition("Currying commutes with changes of variables")[
  Let $r:A' -> A$, $s:B' -> B$, $t:C -> D$, and $F:A times B -> C$. Define $F':A' times B' -> D$ by $F'(a',b')=t(F(r(a'),s(b')))$. Define $tau:C^B -> D^(B')$ by $tau(k)(b')=t(k(s(b')))$. Then
  $"cur"(F')=tau compose "cur"(F) compose r,$
  where $"cur"(F)(a)(b)=F(a,b)$ is the currying assignment.
] <co4-prop-currying-naturality>

#proof[
  For each $a' in A'$ and $b' in B'$, the left-hand side has value
  $"cur"(F')(a')(b')=F'(a',b')=t(F(r(a'),s(b'))).$
  The right-hand side has the same value, since
  $
    (tau compose "cur"(F) compose r)(a')(b')
    &= tau("cur"(F)(r(a')))(b') \
    &= t("cur"(F)(r(a'))(s(b'))) \
    &= t(F(r(a'),s(b'))).
  $
  Thus the two maps agree on every input, and function extensionality proves the equality.
]

For a surjection $f:A -> B$, every $b in B$ has at least one preimage, so the sets of its preimages form a family of nonempty sets. Choosing one preimage for each $b$ defines a map $s:B -> A$ with $f compose s="id"_B$, a right inverse. Conversely, any right inverse proves that $f$ is surjective. For an arbitrary family of nonempty sets, the assertion that one can choose an element from each is the axiom of choice; accordingly, the claim that every surjection of sets has a right inverse is a choice principle. No such choice is needed for a bijection, whose inverse values are already uniquely determined.


== Order-Preserving Maps <co3-sec-maps>

A monotone map preserves existing comparisons, but it may still collapse distinct elements or introduce new comparisons among their images. Requiring order reflection rules out both distortions.

#definition("Monotone map")[
  Let $(P, prec.curly.eq_P)$ and $(Q, prec.curly.eq_Q)$ be preordered sets. A map $f:P -> Q$ is *monotone* (or *order-preserving*) if it preserves comparisons:
  $
    forall x, y in P, quad (x prec.curly.eq_P y ==> f(x) prec.curly.eq_Q f(y)).
  $
  For partially ordered sets, we usually write $<=_P$ and $<=_Q$ for the comparison.
] <co3-def-monotone>

#definition("Order embedding and order isomorphism")[
  Let $(P, <=_P)$ and $(Q, <=_Q)$ be partially ordered sets. A map $f:P -> Q$ is *order-reflecting* if comparisons on outputs force comparisons on inputs, an *order embedding* if it is both monotone and order-reflecting, and an *order isomorphism* if it is an order embedding whose values cover $Q$:
  $
    f "is order-reflecting" &<=> forall x, y in P, (f(x) <=_Q f(y) ==> x <=_P y), \
    f "is an order embedding" &<=> forall x, y in P, (x <=_P y <=> f(x) <=_Q f(y)), \
    f "is an order isomorphism" &<=> f "is an order embedding and" \
    &quad quad forall q in Q, exists p in P, f(p) = q.
  $
] <co3-def-order-embedding>

An order embedding is necessarily injective: if $f(x)=f(y)$, then both $f(x)<=f(y)$ and $f(y)<=f(x)$; reflection gives $x<=y$ and $y<=x$, so antisymmetry yields $x=y$.

#example("A monotone bijection whose inverse is not monotone")[
  Let $P = {a, b}$ carry the discrete antichain order (where only $a <=_P a$ and $b <=_P b$ hold), and let $Q = {0, 1}$ carry the chain order $0 <=_Q 1$. The bijection $f(a) = 0$, $f(b) = 1$ is monotone vacuously (it preserves all self-comparisons), yet $f(a) <=_Q f(b)$ holds while $a <=_P b$ fails. Hence $f$ is a bijective monotone map that neither reflects order nor admits a monotone inverse.
] <co4-ex-monotone-bijection>

#recall("Quotient sets and the universal property")[
  From @co3-def-quotient and @co3-thm-quotient-universal: an equivalence relation $approx$ on $A$ yields the quotient $A / approx$ and canonical surjection $pi : A -> A / approx$, and any map $f : A -> B$ invariant under $approx$ factors uniquely through $pi$ via $overline(f)([a]) = f(a)$.
]

A preorder fails to be a partial order only when distinct elements satisfy $x prec.curly.eq y$ and $y prec.curly.eq x$ simultaneously; applying the quotient construction to this mutual-comparison relation eliminates all such failures universally.

*Proof strategy.* First check that mutual comparability $x approx y$ is an equivalence relation and that $x prec.curly.eq y$ depends only on the equivalence classes of $x$ and $y$, making $[x] <= [y]$ a well-defined partial order; then apply @co3-thm-quotient-universal to factor any monotone map into a poset $Q$, noting antisymmetry in $Q$ forces $f$ to be constant on each class.

#proposition("Posetal reflection of a preorder")[
  Let $(P,prec.curly.eq)$ be a preorder and define the relation $approx$ by
  $x approx y <=> (x prec.curly.eq y and y prec.curly.eq x)$.
  The quotient $P / approx$ is partially ordered by
  $[x] <= [y] <=> x prec.curly.eq y$. The canonical map $q:P -> P / approx$ is
  monotone and order-reflecting, and for every partially ordered set $Q$ each monotone map
  $f:P -> Q$ factors uniquely as a monotone map $overline(f):P / approx -> Q$
  with $f=overline(f) compose q$.
] <co3-prop-poset-reflection>

#proof[
  First, $approx$ is an equivalence relation: reflexivity follows from
  $x prec.curly.eq x$, symmetry is immediate, and transitivity follows by composing
  the two forward comparisons and the two reverse comparisons. Define the
  quotient comparison by $[x]<= [y] <=> x prec.curly.eq y$. It is independent of
  representatives. Indeed, if $x approx x'$, $y approx y'$, and $x prec.curly.eq y$,
  then $x' prec.curly.eq x prec.curly.eq y prec.curly.eq y'$, so $x' prec.curly.eq y'$. Reflexivity and
  transitivity descend from $prec.curly.eq$. If $[x]<=[y]$ and $[y]<=[x]$, then
  $x approx y$, whence $[x]=[y]$ by @co3-thm-classes-partition. Thus the
  quotient comparison is antisymmetric and is a partial order.

  The map $q(x)=[x]$ is monotone by the definition of the quotient order, and
  it is order-reflecting because $q(x)<=q(y)$ is defined to mean $x prec.curly.eq y$. For
  a monotone $f:P -> Q$, if $x approx y$, then monotonicity gives both
  $f(x)<=f(y)$ and $f(y)<=f(x)$. Antisymmetry in $Q$ yields $f(x)=f(y)$.
  The quotient universal property @co3-thm-quotient-universal therefore gives
  a unique map $overline(f)$ with $overline(f)([x])=f(x)$. It is monotone: if
  $[x]<=[y]$, then $x prec.curly.eq y$, and monotonicity of $f$ gives
  $overline(f)([x])=f(x)<=f(y)=overline(f)([y])$. Uniqueness is inherited from the
  quotient universal property.
]

As an optional forward preview, a preorder can also be read as a *thin category*: its elements serve as objects, and an arrow from $x$ to $y$ is present exactly when $x prec.curly.eq y$. Reflexivity gives identities, and transitivity gives composition. Part II develops categories in full; in that language, the preorder quotient identifies precisely the elements connected by arrows in both directions.

#key-idea[
  Modeling a function $f : A -> B$ as a triple $(A, B, Gamma_f)$ makes the codomain explicit so surjectivity and inverses are well-posed, separates preimages (which preserve all Boolean set operations) from direct images (which preserve intersections and relative complements $f[A without S] = f[A] without f[S]$ under injectivity, and full-codomain complements $f[A without S] = B without f[S]$ only when $f$ is bijective), identifies bijections with two-sided invertible maps, characterizes products and function spaces via projections and currying, and separates monotone bijections from order isomorphisms.
]

== Exercises

#exercise[
  Let $R subset.eq A times B$. State the two conditions that make $R$ the graph of a function $A -> B$. Show that both totality and uniqueness are necessary by giving, for each condition, a relation that fails only that condition.
] <co4-exer-functional-relation>

#exercise[
  Let $f:A -> B$, $S,R subset.eq A$, and $T,U subset.eq B$. Prove the two inverse-image identities for unions and intersections in the proposition on images. Give an example showing that the inclusion $f[S inter R] subset.eq f[S] inter f[R]$ can be strict.
] <co4-exer-image-preimage>

#exercise[
  Suppose $f:A -> B$, $g:B -> C$, and $h:C -> D$. Prove that if $g compose f$ is injective, then $f$ is injective, and that if $h compose g$ is surjective, then $h$ is surjective. Give an example showing that the converse of each implication can fail.
] <co4-exer-composition-cancellation>

#exercise[
  Prove that for a bijection $f:A -> B$, the image of a complement satisfies $f[A without S]=B without f[S]$ for every $S subset.eq A$. Explain why the assumption that $f$ is surjective is needed for the right side to use $B$ rather than $f[A]$.
] <co4-exer-bijection-complement>

#exercise[
  Let $f:A -> B$ and $g:B -> A$. Prove that if $g compose f="id"_A$, then $f$ is injective, and that if $f compose g="id"_B$, then $f$ is surjective. Does either equation alone imply that $f$ is bijective? Justify your answer with examples.
] <co4-exer-one-sided-inverse>

#exercise[
  Let $S subset.eq A$ and $f:A -> B$. Prove that restricting first to $S$ and then to a subset $T subset.eq S$ gives the same function as restricting $f$ directly to $T$. If $B$ is nonempty, prove that every extension of the domain to a set $C$ with $A subset.eq C$ is possible.
] <co4-exer-restriction-extension>

#exercise[
  Construct explicit mutually inverse bijections between $(B times C)^A$ and $B^A times C^A$, and between $C^(A times B)$ and $(C^B)^A$. Verify both inverse equations pointwise.
] <co4-exer-exponential-laws>

#exercise[
  Let $S subset.eq A$ and let $iota_S:S -> A$ be inclusion. For maps $u:X -> B$ and $v:X -> C$, construct the unique map $p:X -> B times C$ with $pi_1 compose p=u$ and $pi_2 compose p=v$. Show that taking $X=A$ and $u=v="id"_A$ gives the diagonal, and that $f compose iota_S=f|_S$ for every $f:A -> D$.
] <co4-exer-product-universal>

#exercise("Preorder quotient")[
  Let $P$ be a preorder, and relate $x$ and $y$ when $x prec.curly.eq y$ and
  $y prec.curly.eq x$. Prove that a monotone map from $P$ to a partial order is
  constant on these equivalence classes, and explain why it induces a unique
  monotone map on the quotient.
] <co3-exer-preorder-quotient>
