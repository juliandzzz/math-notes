#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Algebraic Structures and Homomorphisms <co3-unit-groups>

In Part I, we wrote down the axioms for binary operations, groups, subgroups, and homomorphisms, yet the axioms alone leave two concrete structural questions unanswered. First, why do the six symmetries of an equilateral triangle ($S_3$) admit subgroups of orders $1$, $2$, $3$, and $6$ but never $4$ or $5$, and how does symmetry counting organize a finite set under group transformations? Second, when we collapse elements of a group by an equivalence relation---such as identifying integers with the same remainder modulo $n$, or identifying invertible matrices with the same determinant---when does the group operation pass cleanly to a well-defined operation on equivalence classes?

On a bare set, *any* equivalence relation gives a quotient set. Inside $S_3$, however, grouping elements by the two-element reflection subgroup $H = {"id", (1 2)}$ partitions the six permutations into three pairs, yet multiplying cosets depends on which representatives we choose. Isolating the exact repair condition---*normality*---unlocks the quotient construction and the first isomorphism theorem, setting the blueprint that rings, modules, and linear spaces adapt in Chapters 2--5.

#prerequisites[
  - *Formal Part I Core:* Equivalence relations, equivalence classes, partitions, and quotient sets from Part I, #part-ref(<co3>, [Chapter 3: Relations and Orders]) (#part-ref(<co3-def-equivalence>, [equivalence relations]), #part-ref(<co3-thm-classes-partition>, [classes partition]), #part-ref(<co3-def-quotient>, [quotient sets])); binary operations, semigroups, monoids, groups, subgroups, homomorphisms, and kernels from Part I, #part-ref(<co6>, [Chapter 6: Operations and Algebraic Structures]) (#part-ref(<co6-def-group>, [group axioms]), #part-ref(<co6-thm-subgroup-criterion>, [subgroup criterion]), #part-ref(<co6-thm-hom-preserves>, [homomorphism preservation])).
  - *Formal Part II Core (used in @co3-sec-categorical):* Categories and functors from Part II, #part-ref(<co2-unit-categories>, [Chapter 1]) and #part-ref(<co2-unit-functors>, [Chapter 2])\; universal properties and free--forgetful adjunctions from Part II, #part-ref(<co2-unit-adjunctions>, [Chapter 5]).
  - *Informal intuition (for motivation only):* Symmetries of regular polygons, integer remainder arithmetic modulo $n$, and real $n times n$ matrices motivate examples and never substitute for Core proofs.
]

#reading-guide((
  ([Magmas, semigroups, monoids, groups], [#("\u{00A7}")3.2], [---], [---]),
  ([Subgroups and cosets], [#("\u{00A7}")3.3, #("\u{00A7}")6.1--6.2], [---], [---]),
  ([Homomorphisms and isomorphisms], [#("\u{00A7}")9.1, #("\u{00A7}")11.1], [---], [---]),
  ([Normal subgroups and quotient groups], [#("\u{00A7}")10.1], [---], [---]),
  ([The isomorphism theorems], [#("\u{00A7}")11.2], [---], [---]),
  ([Group actions], [#("\u{00A7}")14.1--14.2], [---], [---]),
))

== The Ladder of Structures <co3-sec-ladder>

#recall("Magmas, semigroups, monoids, and groups (Part I C6)")[
  In Part I, #part-ref(<co6-def-semigroup>, [Chapter 6]) defines a *magma* as a set with a binary operation, a *semigroup* as an associative magma, a *monoid* as a semigroup with a two-sided identity $e$, and a *group* as a monoid in which every element $g$ has a two-sided inverse $g^(-1)$ (#part-ref(<co6-def-group>, [group definition])). An *abelian group* additionally satisfies $a b = b a$.
]

Each rung of the ladder adds a single equational law and strictly narrows the class of structures, as verified by the separating examples below.

#block(width: 100%)[
  #set text(size: 9.5pt)
  #table(
    columns: (auto, 1fr, 1fr),
    inset: 5pt,
    align: (left, left, left),
    table.header([*Rung*], [*Equation added*], [*Stops at this rung*]),
    [magma], [none], [$(ZZ, -)$],
    [semigroup], [associativity], [${2, 4, 6, dots}$ under $+$],
    [monoid], [a two-sided identity], [$(NN, +)$],
    [group], [two-sided inverses], [$(S_3, compose)$],
    [abelian group], [commutativity], [$(ZZ, +)$],
  )
]

#example("A magma that is not a semigroup")[
  The set $ZZ$ with $a dot b := a - b$ is a magma. It is not associative, since
  $(1 dot 2) dot 3 = -4$ while $1 dot (2 dot 3) = 2$. Subtraction has a right
  identity $a - 0 = a$ and no left identity, since $0 - a = a$ only for $a = 0$.
] <co3-ex-magma>

#example("A semigroup that is not a monoid")[
  The set $S = {2, 4, 6, dots}$ of positive even integers under addition is a
  semigroup: it is closed under addition, and addition is associative. It has no
  identity, because $e in S$ with $e + 2 = 2$ would force $e = 0$, which is not
  positive. The example is cancellative, so an identity is the only thing
  missing.
] <co3-ex-semigroup>

#example("A monoid that is not a group")[
  $(NN, +)$ is a monoid with identity $0$ and not a group, since $1$ has no
  additive inverse. $(ZZ, dot)$ is a second example: a monoid with identity $1$
  whose only invertible elements are $plus.minus 1$. Together with the group
  $(ZZ, +)$, $(ZZ, dot)$ shows that the operation rather than the underlying set
  determines which axioms hold (@co3-sec-categorical).
] <co3-ex-monoid>

#example("A group that is not abelian")[
  In $S_3$, the group of bijections of ${1, 2, 3}$, let $sigma$ be the cycle
  $1 |-> 2 |-> 3 |-> 1$ and let $tau$ swap $1, 2$ and fix $3$. Writing composition in
  diagrammatic order ($g compose f$ means first $f$, then $g$, matching Part II),
  $sigma compose tau$ sends $1 |-> 3$ and $2 |-> 2$, while $tau compose sigma$
  sends $1 |-> 1$ and $2 |-> 3$, so $S_3$ is not abelian; it is the smallest
  non-abelian group.
] <co3-ex-s3>

Different group theorems depend on different axioms: Lagrange's theorem
(@co3-thm-lagrange) requires inverses (for the coset bijection $h |-> g h$),
#part-ref(<co3-thm-first-iso>, [the first isomorphism theorem for groups])
requires normality, and neither requires commutativity.

Among the group axioms, the inverse condition can be weakened to a one-sided
condition if the identity stays two-sided, whereas associativity cannot be
dropped without losing uniqueness of inverses.

#remark("One-sided inverses suffice in a monoid")[
  In a monoid, if every element has a left inverse, then every element has a
  two-sided inverse; see #part-ref(<co6-lem-left-inverses>, [Part I C6, "One-sided inverses in a monoid"]).
] <co3-lem-one-sided>

The right-inverse version follows by applying this result to the opposite monoid.
In a finite cancellative monoid, inverses can also be derived rather than assumed.

#remark("A finite cancellative monoid is a group")[
  A finite cancellative monoid is a group; see
  #part-ref(<co6-prop-finite-cancellative>, [Part I C6, "A finite cancellative monoid is a group"]).
] <co3-prop-finite-cancellative>

#example("Associativity cannot be dropped")[
  Let $H = {0, 1, 2}$ and let $x dot y$ be the residue of $x + y$ modulo $3$,
  except that $1 dot 1 := 0$ rather than $2$. Then $0$ is a two-sided identity and
  every element has a two-sided inverse: $0 dot 0 = 0$, $1 dot 1 = 0$ and
  $2 dot 1 = 1 dot 2 = 0$. But the operation is not associative, since
  $(1 dot 1) dot 2 = 2$ while $1 dot (1 dot 2) = 1$. So identity and two-sided
  inverses do not make a group without associativity, and $1$ has two inverses,
  $1$ and $2$ --- which is why the uniqueness proof for inverses needed associativity.
] <co3-ex-nonassoc>

== Subgroups and Lagrange's Theorem <co3-sec-subgroups>

#remark("Subgroup criterion from Part I C6")[
  The subgroup definition and the equivalent nonempty-subset criterion ($H <= G$ iff
  $H != emptyset$ and $a b^(-1) in H$ for all $a, b in H$) are established in
  #part-ref(<co6-def-subgroup>, [Part I C6])\; see also
  #part-ref(<co6-thm-subgroup-criterion>, [the subgroup criterion there]).
] <co3-prop-subgroup-criterion>

Applying the criterion directly shows that any intersection of subgroups is a
subgroup, and that the image and preimage of a subgroup under a homomorphism are
subgroups.

#remark("Subgroups of the integers")[
  Every subgroup of $(ZZ, +)$ is either the zero subgroup or $d ZZ$ for a unique positive
  integer $d$, by #part-ref(<co6-thm-subgroups-of-integers>, [Part I C6, Theorem "Subgroups of the integers"]).
  Every such subgroup is normal because $ZZ$ is abelian. By contrast, an additive subgroup
  of a ring need not support a quotient ring: as previewed in Chapter 2 (@co3-sec-rings-categorical),
  the constants $ZZ$ in $ZZ[x]$ are not closed under multiplication by $x$.
] <co3-ex-subgroups-z>

To measure the size of a subgroup $H <= G$ inside a finite group $G$, we slice $G$ into translated copies of $H$.

#definition("Cosets and index")[
  Let $H <= G$ and $g in G$. The _left coset_ of $H$ through $g$ is
  $ g H = {g h : h in H}, $
  and the _right coset_ is $H g = {h g : h in H}$. The _index_ $[G : H]$ is the number of distinct
  left cosets, when that number is finite.
] <co3-def-coset>

#example([Left versus right cosets in $S_3$])[
  Let $H = {"id", (1 2)} <= S_3$, and write permutations in cycle notation with composition right-to-left.
  The left cosets of $H$ are
  $
    H = {"id", (1 2)}, quad (1 3) H = {(1 3), (1 2 3)}, quad (2 3) H = {(2 3), (1 3 2)}.
  $
  These three pairs are disjoint and cover $S_3$, so $[S_3 : H] = 3$. By contrast, the right coset
  $H (1 3) = {(1 3), (1 3 2)}$ differs from $(1 3) H$: left and right cosets need not coincide.
  For the subgroup $A_3 = {"id", (1 2 3), (1 3 2)}$, however, $[S_3 : A_3] = 2$ and the two left cosets
  $A_3$ and $(1 2) A_3 = {(1 2), (1 3), (2 3)}$ equal the two right cosets.
] <co3-ex-cosets-s3>

#recall("Equivalence relations and partitions (Part I C3)")[
  By #part-ref(<co3-thm-classes-partition>, [Part I C3]), the equivalence classes of an equivalence relation on a set $G$ are nonempty, pairwise disjoint, and cover $G$.
]

Because $G$ has inverses, left translation $h |-> g h$ turns the partition into equal-sized blocks.

#lemma("Cosets partition the group and have the same size")[
  Let $H <= G$. The relation $x tilde y$ defined by $x^(-1) y in H$ is an
  equivalence relation whose classes are the left cosets $x H$, so the cosets are
  nonempty, pairwise disjoint and cover $G$. For each $g$ the map
  $H -> g H$, $h |-> g h$, is a bijection.
] <co3-lem-cosets>

#proof[
  For the relation: $x^(-1) x = e in H$; $(x^(-1) y)^(-1) = y^(-1) x in H$; and
  from $x^(-1) y, y^(-1) z in H$ also $x^(-1) z = (x^(-1) y)(y^(-1) z) in H$. The
  class of $x$ consists of the $y$ with $y = x h$ for some $h in H$, that is, the
  coset $x H$. The map $h |-> g h$ is surjective by the definition of $g H$ and
  injective because $g h = g h'$ gives $h = h'$ after multiplying on the left by $g^(-1)$.
]
Since the cosets form a partition into blocks of identical size $|H|$, counting the elements of $G$ block by block immediately yields Lagrange's theorem.

#theorem("Lagrange")[
  Let $G$ be a finite group and $H <= G$. Then
  $ |G| = [G : H] dot |H|; $
  in particular $|H|$ divides $|G|$.
] <co3-thm-lagrange>

#proof[
  By @co3-lem-cosets the left cosets partition $G$ and each has $|H|$ elements.
  Adding the sizes of the $[G : H]$ cosets gives $|G| = [G : H] dot |H|$, and
  $[G : H]$ is an integer.
]

Applying Lagrange's divisibility relation to the cyclic subgroup generated by a single element turns a group-wide order count into arithmetic on individual elements.

#corollary("Consequences of Lagrange")[
  Let $G$ be a finite group. The order of $g in G$ divides $|G|$ and
  $g^(|G|) = e$, because $op("ord")(g) = |lr(chevron.l  g  chevron.r)|$ and
  $g^(|G|) = (g^(op("ord")(g)))^k$ when $|G| = op("ord")(g) k$. A group of prime
  order $p$ is cyclic: any $g != e$ has order dividing $p$ and not equal to $1$,
  so $lr(chevron.l  g  chevron.r) = G$.
] <co3-cor-lagrange-consequences>

#example("Computing modular powers and element orders")[
  In the group $(ZZ slash 15 ZZ)^times = {1, 2, 4, 7, 8, 11, 13, 14}$ of units modulo $15$,
  there are $8$ elements. By @co3-cor-lagrange-consequences, every element $a$ satisfies
  $a^8 equiv 1 (mod 15)$ and has order dividing $8$. Note that $2^2 = 4$ and
  $2^4 = 16 equiv 1 (mod 15)$ give $op("ord")(2) = 4$, while $14 equiv -1$ has order $2$.
  Those two orders alone could still appear inside a cyclic group of order $8$, so we check
  every unit: modulo $15$, $1^2 = 1$, $4^2 = 16 equiv 1$, $11^2 equiv (-4)^2 equiv 1$, and
  $14^2 equiv (-1)^2 = 1$, while $2^2 = 4$, $7^2 = 49 equiv 4$, $8^2 = 64 equiv 4$, and
  $13^2 equiv (-2)^2 = 4$. Since $1^2 equiv 1$ and $4^2 equiv 1 (mod 15)$, every unit
  satisfies $a^4 equiv 1 (mod 15)$ (reflecting that every unit $a$ satisfies
  $a^2 equiv 1 (mod 3)$ and $a^4 equiv 1 (mod 5)$, so $15 | (a^4 - 1)$). Hence every
  element has order dividing $4$, $(ZZ slash 15 ZZ)^times$ has no element of order $8$, and
  the group is not cyclic even though $8$ divides $|G|$.
] <co3-ex-lagrange-mod15>

#remark("The converse of Lagrange fails")[
  Lagrange's theorem does not say that every divisor of $|G|$ occurs as a subgroup order: $A_4$, of
  order $12$, has no subgroup of order $6$ (a subgroup of index $2$ would have to contain every
  element's square, forcing all eight $3$-cycles to lie inside it, which exceeds $6$). The Sylow
  theorems in Extended Note 1 show that every prime power dividing $|G|$ does occur, and $6 = 2 dot 3$ is not one.
]

== Homomorphisms, Kernels and Normal Subgroups <co3-sec-homomorphisms>

#remark("Group homomorphisms from Part I C6")[
  Part I C6 defines group homomorphisms (#part-ref(<co6-def-homomorphism>, [homomorphisms])),
  kernels and images (#part-ref(<co6-def-kernel>, [kernels])\;
  #part-ref(<co6-def-image>, [images])), and proves identity and inverse preservation
  (#part-ref(<co6-thm-hom-preserves>, [the homomorphism preservation theorem])).
] <co3-def-kernel>

To check whether a homomorphism loses information, we do not need to test every pair of elements: because $phi(a) = phi(b)$ is equivalent to $phi(a b^(-1)) = e_H$, collapsing reduces entirely to the fiber over the identity.

#lemma("The kernel is a normal subgroup, and measures injectivity")[
  Let $phi : G -> H$ be a group homomorphism. Then $phi$ is injective if and only
  if $"ker" phi = {e_G}$, and $"ker" phi$ is closed under conjugation by all elements of $G$:
  $
    (forall a, b in G, thin (phi(a) = phi(b) ==> a = b)) &<=> "ker" phi = {e_G}, \
    forall g in G, forall n in "ker" phi, &quad g n g^(-1) in "ker" phi.
  $
] <co3-lem-kernel>

#proof[
  Part I C6 proves that the kernel and image are subgroups
  (#part-ref(<co6-thm-hom-preserves>, [the homomorphism preservation theorem])). If $phi$ is
  injective then only $e_G$ maps to $e_H$. Conversely, if $"ker" phi = {e_G}$
  and $phi(a) = phi(b)$, then $phi(a b^(-1)) = e_H$, so $a b^(-1) = e_G$ and
  $a = b$. Finally, for $g in G$ and $n in "ker" phi$,
  $phi(g n g^(-1)) = phi(g) e_H phi(g)^(-1) = e_H$, so $g n g^(-1) in "ker" phi$.
]

Conjugation invariance is precisely the property separating subgroups that occur as kernels from arbitrary subgroups.

#definition("Normal subgroup")[
  Let $G$ be a group. A subgroup $N <= G$ is _normal_, written $N lt.closed.eq G$, if it is
  closed under conjugation by every element of $G$ (equivalently, every left coset equals
  the corresponding right coset):
  $
    N lt.closed.eq G &<=> forall g in G, forall n in N, quad g n g^(-1) in N \
      &<=> forall g in G, quad g N g^(-1) = N \
      &<=> forall g in G, quad g N = N g.
  $
] <co3-def-normal>

#example([Normal versus non-normal subgroups in $S_3$ and matrices])[
  (a) In $S_3$, the subgroup $H = lr(chevron.l (1 2) chevron.r) = {"id", (1 2)}$ is *not* normal:
  conjugating by $(1 3)$ gives $(1 3)(1 2)(1 3)^(-1) = (2 3) in.not H$. As seen in @co3-ex-cosets-s3,
  left and right cosets of $H$ disagree. Consequently, trying to multiply left cosets of $H$ fails:
  $(1 3) H = {(1 3), (1 2 3)}$ and $(2 3) H = {(2 3), (1 3 2)}$, yet picking $(1 3)$ and $(2 3)$ gives
  $(1 3)(2 3) H = (1 3 2) H$, whereas picking $(1 2 3)$ and $(1 3 2)$ gives
  $(1 2 3)(1 3 2) H = "id" dot H = H != (1 3 2) H$.

  (b) By contrast, $A_3 = lr(chevron.l (1 2 3) chevron.r)$ of order $3$ *is* normal in $S_3$, because
  any subgroup $H <= G$ of index $2$ is normal: for $g in H$ we have $g H = H = H g$, and for
  $g in.not H$ both $g H$ and $H g$ equal the complement $G minus H$ (@co3-exer-index-two).

  (c) For matrices, $op("SL")_n (RR) = {A in op("GL")_n (RR) : op("det") A = 1}$ is normal in
  $op("GL")_n (RR)$ because it is the kernel of the homomorphism $op("det") : op("GL")_n (RR) -> RR^times$
  (@co3-lem-kernel).
] <co3-ex-normal-vs-nonnormal>

== Quotient Groups and the First Isomorphism Theorem <co3-sec-quotient>

Every kernel is normal (@co3-lem-kernel); conversely, every normal subgroup is
the kernel of a quotient map characterized by a universal property.

#definition("Quotient group")[
  Let $G$ be a group and $N lt.closed.eq G$. The _quotient group_ is the set of left cosets
  $ G slash N = {a N : a in G}, $
  equipped with the multiplication $(a N)(b N) := a b N$, identity $e N = N$, and inverse
  $(a N)^(-1) := a^(-1) N$.
] <co3-def-quotient-group>

Why does coset multiplication work here when it failed for $H = {"id", (1 2)}$ in @co3-ex-normal-vs-nonnormal? Conjugating $n_1 in N$ across $b$ replaces $n_1 b$ by $b (b^(-1) n_1 b)$, and normality forces $b^(-1) n_1 b in N$ so the error gets absorbed into $N$ on the right.

#lemma("The quotient operation is well defined")[
  Let $G$ be a group and $N lt.closed.eq G$. If $a N = a' N$ and $b N = b' N$ then
  $a b N = a' b' N$. Hence @co3-def-quotient-group defines a group structure on
  $G slash N$. Conversely, if this multiplication is well defined on the left cosets of a
  subgroup $N <= G$, then $N$ is normal.
] <co3-lem-quotient-well-defined>

#proof[
  Write $a' = a n_1$ and $b' = b n_2$ with $n_1, n_2 in N$. Then
  $a' b' = a n_1 b n_2 = a b (b^(-1) n_1 b) n_2$, and
  $b^(-1) n_1 b in N$ by normality, so $a' b' in a b N$; associativity is
  inherited from $G$, $N$ is an identity, and $a^(-1) N$ is the inverse of $a N$.

  Conversely, suppose coset multiplication is well defined. Since $g N = (g n) N$ for $n in N$,
  computing $(g N)(g^(-1) N)$ with representatives $g$ and $g n$ gives
  $N = (g n g^(-1)) N$. Thus $g n g^(-1) in N$ for all $g in G$ and $n in N$.
]

Once $G slash N$ is a group, the projection $pi : G -> G slash N$, $g |-> g N$, is a surjective homomorphism with kernel $N$. More importantly, it is the *universal* group homomorphism killing $N$: every homomorphism $phi : G -> H$ whose kernel contains $N$ factors uniquely through $G slash N$.

#theorem("Universal property of the quotient")[
  Let $G$ be a group, $N lt.closed.eq G$, and let $pi : G -> G slash N$, $g |-> g N$, be the
  quotient map. Let $phi : G -> H$ be a homomorphism with $N subset.eq "ker" phi$.
  Then there is a unique homomorphism $overline(phi) : G slash N -> H$ with
  $ overline(phi) compose pi = phi. $
] <co3-thm-quotient-group-universal>

#dgm-img("part3-core-unit01-algebraic-structures-340")

#proof[
  *Proof strategy.* To build $overline(phi)$ on a coset $a N$, try the formula $overline(phi)(a N) = phi(a)$. We must check that this depends only on the coset---where $N subset.eq "ker" phi$ enters---and then verify that $overline(phi)$ is a homomorphism and is forced by $overline(phi) compose pi = phi$.

  *Well defined and existence.* If $a N = b N$ then $a^(-1) b in N subset.eq "ker" phi$, so
  $phi(a)^(-1) phi(b) = e_H$ and $phi(a) = phi(b)$; hence $overline(phi)(a N) :=
  phi(a)$ is a well-defined function. It is a homomorphism because
  $overline(phi)((a N)(b N)) = phi(a b) = phi(a) phi(b)$, and
  $overline(phi) compose pi = phi$ by construction.

  *Uniqueness.* If $psi : G slash N -> H$ satisfies $psi compose pi = phi$,
  then $psi(g N) = psi(pi(g)) = phi(g) = overline(phi)(g N)$ for every coset,
  so $psi = overline(phi)$.
]

Setting $N = "ker" phi$ makes the induced homomorphism $overline(phi)$ injective
as well as surjective onto $"im" phi$, yielding the isomorphism theorem below
(whose universal-algebra generalization appears in @ext3G-thm-first-iso).

#theorem("First isomorphism theorem")[
  Let $phi : G -> H$ be a homomorphism of groups. Then
  $ G slash "ker" phi tilde.equiv "im" phi, $
  by the map $g "ker" phi |-> phi(g)$.
] <co3-thm-first-iso>

#proof[
  Put $N = "ker" phi$. The universal property (@co3-thm-quotient-group-universal) applied
  to $N subset.eq "ker" phi$ gives a homomorphism
  $overline(phi) : G slash N -> H$ with $overline(phi)(g N) = phi(g)$. Its image is
  $"im" phi$. It is injective: if $overline(phi)(g N) = e_H$ then $phi(g) = e_H$,
  so $g in N$ and $g N$ is the identity of the quotient, and a homomorphism with
  trivial kernel is injective (@co3-lem-kernel).
]

#example("Quotients identified by the first isomorphism theorem")[
  (a) The determinant $op("det") : op("GL")_n (RR) -> RR^times$ is surjective, because the diagonal matrix
  with entries $(lambda, 1, dots, 1)$ has determinant $lambda$, and its kernel is
  $op("SL")_n (RR)$. By @co3-thm-first-iso, $op("GL")_n (RR) slash op("SL")_n (RR) tilde.equiv RR^times$.

  (b) For $n >= 2$, the sign homomorphism $op("sgn") : S_n -> {plus.minus 1}$ is surjective with kernel
  $A_n$, so $S_n slash A_n tilde.equiv {plus.minus 1}$ and $|A_n| = n! slash 2$.

  (c) Reducing integers modulo $n$ is a surjective homomorphism $ZZ -> ZZ slash n ZZ$ with kernel $n ZZ$,
  recovering $ZZ slash n ZZ$ as a quotient of $(ZZ, +)$.
] <co3-ex-first-iso-instances>

== Group Actions and the Orbit--Stabilizer Theorem <co3-sec-actions>

Groups rarely appear in isolation; they arise as symmetries acting on sets---vertices of a polygon, vectors in space, or elements of the group itself.

#definition("Group action")[
  A _left action_ of a group $G$ on a set $X$ is a map $G times X -> X$,
  $(g, x) |-> g dot x$, satisfying the identity and compatibility axioms:
  $
    forall x in X, quad e dot x &= x, \
    forall g, h in G, forall x in X, quad (g h) dot x &= g dot (h dot x).
  $
  Equivalently, it is a group homomorphism $G -> op("Sym")(X)$, $g |-> (x |-> g dot x)$.
] <co3-def-action>

The symmetric group $S_n$ acts on ${1, dots, n}$ by $sigma dot i = sigma(i)$, and
$D_n$ acts on the vertices and on the edges of a regular $n$-gon. Every group acts
on itself by left multiplication, $g dot x = g x$, and by conjugation,
$g dot x = g x g^(-1)$; a subgroup is normal if and only if it is a union of
conjugacy classes, the orbits of conjugation.

#definition("Orbit and stabilizer")[
  Let $G$ act on $X$ and let $x in X$. The _orbit_ of $x$ is
  $ G dot x = {g dot x : g in G} $
  and the _stabilizer_ is
  $ G_x = {g in G : g dot x = x}. $
] <co3-def-orbit-stabilizer>

#example([Symmetries of the square ($D_4$) acting on vertices])[
  Let $D_4$ (the $8$ symmetries of a square with vertices $1, 2, 3, 4$ in cyclic order) act on the
  vertex set $X = {1, 2, 3, 4}$. Any vertex can be rotated to any other, so the orbit of vertex $1$
  is $D_4 dot 1 = {1, 2, 3, 4}$ of size $4$. The stabilizer of vertex $1$ consists of the elements
  fixing $1$: only the identity and the reflection across the diagonal through $1$ and $3$, so
  $|G_1| = 2$. Notice that $|D_4 dot 1| dot |G_1| = 4 dot 2 = 8 = |D_4|$: the four cosets of $G_1$
  correspond bijectively to the four vertices in the orbit.
] <co3-ex-d4-action>

The bijection visible in @co3-ex-d4-action holds for any group action, turning orbit counting into a direct corollary of Lagrange's theorem.

#lemma("The stabilizer is a subgroup, and orbits are quotient sets")[
  Let $G$ act on a set $X$ and let $x in X$. Then $G_x <= G$, and
  $G slash G_x -> G dot x$, $g G_x |-> g dot x$, is a well-defined bijection.
] <co3-lem-orbit-stabilizer-bijection>

#proof[
  If $g, h in G_x$ then $(g h) dot x = g dot x = x$ and
  $g^(-1) dot x = g^(-1) dot (g dot x) = x$, so $G_x <= G$. For the map,
  $g G_x = h G_x$ if and only if $h^(-1) g in G_x$, if and only if
  $g dot x = h dot x$; this gives well-definedness and injectivity at once, and
  surjectivity is the definition of the orbit.
]


Combining this bijection between cosets and points of the orbit with @co3-thm-lagrange gives the fundamental counting formula for group actions.

#theorem("Orbit\u{2013}stabilizer")[
  Let a finite group $G$ act on a set $X$ and let $x in X$. Then
  $ |G| = |G dot x| dot |G_x|. $
] <co3-thm-orbit-stabilizer>

#proof[
  By @co3-lem-orbit-stabilizer-bijection the stabilizer is a subgroup and the
  orbit is in bijection with $G slash G_x$, so $|G dot x| = [G : G_x]$. Lagrange
  (@co3-thm-lagrange) gives $|G| = [G : G_x] dot |G_x|$.
]

Applying orbit--stabilizer to $G$ acting on itself by conjugation breaks $|G|$ into central elements plus non-trivial conjugacy classes.

#theorem("The class equation")[
  Let $G$ be a finite group acting on itself by conjugation, and let
  $x_1, dots, x_r$ be representatives of the conjugacy classes that are not
  singletons. Then
  $ |G| = |Z(G)| + sum_(i=1)^r [G : C_G (x_i)], $
  where $Z(G)$ is the center of $G$ and $C_G (x) = {g in G : g x = x g}$.
] <co3-thm-class-equation>

#proof[
  The conjugacy classes partition $G$. A class is a singleton exactly when its
  element is central, so the singleton classes contribute $|Z(G)|$. The stabilizer
  of $x$ under conjugation is $C_G (x)$, so the class has $[G : C_G (x)]$
  elements by @co3-thm-orbit-stabilizer. Summing over the representatives gives
  the identity.
]

#example([The class equation of $S_3$])[
  Under conjugation in $S_3$, the conjugacy classes are determined by cycle type:
  ${"id"}$ (size $1$), ${(1 2), (1 3), (2 3)}$ (size $3$), and ${(1 2 3), (1 3 2)}$ (size $2$).
  Thus $Z(S_3) = {"id"}$ has size $1$, the centralizer of $(1 2)$ is $lr(chevron.l (1 2) chevron.r)$
  of order $2$ (index $3$), and the centralizer of $(1 2 3)$ is $A_3$ of order $3$ (index $2$).
  The class equation reads $6 = 1 + 3 + 2$.
] <co3-ex-class-s3>

Extended Note 1 uses @co3-thm-class-equation to prove Cauchy's theorem and to show that a
group of order $p^2$ is abelian, using only that $[G : C_G (x_i)]$ divides $|G|$.

== Changing the Structure Changes the Category <co3-sec-categorical>

#recall("Free\u{2013}forgetful adjunctions (Part II C5)")[
  In Part II, #part-ref(<co2-thm-free-forgetful>, [Chapter 5]) constructs a *free* monoid on a set $X$ (words over $X$ under concatenation) as the left adjoint to the forgetful functor $U : op("Mon") -> op("Set")$: every function $X -> U(M)$ extends uniquely to a monoid homomorphism.
]

*One set, three structures.* Take $X = {0, 1, 2, 3}$. As a bare set it is an
object of $op("Set")$, whose morphisms are all functions. Under multiplication
modulo $4$ it is a monoid with identity $1$, and not a group: $0$ has no inverse,
since $0 dot x = 0$ for every $x$, and neither does $2$, since $2 dot x$ is always
even. Under addition modulo $4$ the same set is a group, cyclic of order $4$,
generated by $1$. So one set carries a group structure and a strictly weaker
monoid structure, and both $op("Grp")$ and $op("Mon")$ contain an object with
underlying set $X$. The same doubling occurs with infinite sets: $ZZ$ is a monoid
under addition and a monoid under multiplication, but only the first is a group,
since $2$ has no multiplicative inverse.

*Forgetful functors.* Dropping inverses and then dropping the operation defines a
chain of forgetful functors:

#dgm-img("part3-core-unit01-algebraic-structures-470")

Each functor is the identity on underlying sets and maps, preserving composition,
while forgetting strictly more structure from left to right.
$U_1$ forgets inverses: the additive monoid $(NN, +)$ is not in its essential
image, since its element $1$ has no inverse. Its underlying set $NN$ is the image
under $U_2$ of that monoid. $U_2$ forgets the identity and the operation as well;
it is not full, since not every function between underlying sets is a monoid
homomorphism, and its left adjoint is the free monoid on a set. The free group
on a set is the left adjoint of the composite, and those adjunctions are the
precise sense in which a group is a monoid with extra structure; Part II, Chapter 5
develops the pattern.

*A kernel submonoid does not determine a monoid quotient.* For a group homomorphism
$phi : G -> H$ the kernel is a normal subgroup and determines the congruence
$a tilde b$ exactly when $a^(-1) b in "ker" phi$; the quotient $G slash "ker" phi$
is a group, and $phi$ factors through it with an injective map
(#part-ref(<co3-thm-first-iso>, [the first isomorphism theorem for groups])). A monoid homomorphism also has a categorical kernel, the
submonoid $phi^(-1)({1})$, but that submonoid alone need not determine the kernel
congruence $a tilde b$ exactly when $phi(a) = phi(b)$ or its quotient.

#example("The same kernel, two different quotients")[
  Let $F = {a, b}^*$ be the free monoid on two generators, the monoid of words in
  $a$ and $b$ under concatenation. The identity map $F -> F$ has kernel ${e}$, the
  set consisting of the empty word, and so does the homomorphism
  $g : F -> NN times NN$ sending a word to the pair (number of $a$'s, number of
  $b$'s), since a word maps to $(0, 0)$ only when it is empty. In $op("Grp")$ a
  homomorphism with trivial kernel is injective, so its quotient is the group
  itself; here the quotients are $F$ and $NN times NN$, which are not isomorphic.
  The preimage of the identity does not determine the quotient.
] <co3-ex-same-kernel>

The failure comes from replacing the kernel congruence $x tilde y$ if and only if
$f(x) = f(y)$ by the single fiber $f^(-1)({1})$. In $op("Mon")$ the isomorphism theorem
reads $M slash tilde tilde.equiv "im" f$, and the data is the congruence, not the submonoid. In $op("Set")$ every equivalence relation $tilde$
on a set $X$ has a quotient $X slash tilde$ and every surjective map is a quotient
by "same image"; no compatibility condition is needed, because there is no
  operation to be compatible with. In $op("Grp")$ the left-coset set $G slash N$ inherits group
  multiplication exactly when $N$ is normal (#part-ref(<co3-lem-quotient-well-defined>, [the quotient-group construction])), and the compatible equivalence
relations correspond bijectively to the normal subgroups, because inverses reduce
every relation $a tilde b$ to membership of $a^(-1) b$ in the class of $e$.
Without inverses, $f^(-1)({1})$ cannot determine the congruence in $op("Mon")$
(@co3-ex-same-kernel).

Returning to the two questions from the opening: coset partitioning proves Lagrange's theorem and the orbit--stabilizer identity for counting symmetries, while conjugation invariance ($g N g^(-1) = N$) isolates exactly when cosets inherit a well-defined multiplication---giving quotient groups and the first isomorphism theorem. Chapters 2 and 3 adapt this exact quotient pattern to ideals in rings and submodules in modules.

#key-idea[
  In a group $G$, inverses turn subgroup translation into equal-sized cosets ($|G| = [G : H] dot |H|$ and $|G| = |G dot x| dot |G_x|$) and collapse every compatible equivalence relation onto the single fiber of $e$. That collapse works if and only if the fiber $N$ is normal ($g N g^(-1) = N$), which is why quotients and the first isomorphism theorem $G slash "ker" phi tilde.equiv "im" phi$ are controlled by normal subgroups in $op("Grp")$, whereas monoids lack inverses and require full congruences.
]

#reference-note[
  The group ladder, cosets, Lagrange's theorem, normal subgroups, quotient groups, isomorphism theorems, and group actions correspond to Judson, *Abstract Algebra: Theory and Applications* (2026 ed.), #("\u{00A7}")#("\u{00A7}")3.2--3.3, #("\u{00A7}")#("\u{00A7}")6.1--6.2, #("\u{00A7}")9.1, #("\u{00A7}")10.1, #("\u{00A7}")#("\u{00A7}")11.1--11.2, and #("\u{00A7}")#("\u{00A7}")14.1--14.2. For congruences and the universal-algebra perspective on quotient structures, see Burris and Sankappanavar, *A Course in Universal Algebra* (2012 ed.), Ch. II, #("\u{00A7}")#("\u{00A7}")5--6.
]

== In Lean <co3-sec-groups-lean>

Two regions of `lean/AlgebraAndRepresentation/AlgebraicStructures.lean` formalize the group and
quotient statements above.

#block(breakable: false)[#lean-source("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-groups")
  #lean-snippet("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-groups")]

`ker_normal` is the
instance mathlib installs for the kernel of an arbitrary group homomorphism,
corresponding to @co3-lem-kernel. `mem_ker_iff` is the elementwise reading of
@co3-def-kernel, not the definition. `card_subgroup_dvd_card` is Lagrange's
theorem in the `Nat.card` form, which is `0` for an infinite type; it says nothing
about the index, and nothing about the converse that @co3-sec-subgroups records as
failing. `orbit_stabilizer` is @co3-thm-orbit-stabilizer with the finiteness of
the orbit and of the stabilizer assumed explicitly, because Lean does not infer
the finiteness of the orbit from that of the group.

#block(breakable: false)[#lean-source("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-quotient")
  #lean-snippet("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-quotient")]

`quotient_mk_surjective` and `quotient_ker` are the computations that make the
quotient map usable, and `quotient_lift` is the *equation* half of
@co3-thm-quotient-group-universal: the induced map composes with the quotient map to
give $phi$ back. It does not assert uniqueness; that is a separate lemma in
mathlib. `quotient_ker_equiv_range` is #part-ref(<co3-thm-first-iso>, [the first isomorphism theorem for groups]) as an explicit
equivalence; being `noncomputable`, it is an isomorphism assembled from quotient
representatives rather than a function that can be evaluated.

The displayed extracts use normality as a typeclass assumption when constructing a quotient
group. They do not state the converse that representative-independent multiplication forces
normality. The same Lean file also proves the class equation in `class_equation`, summing the
sizes of the noncentral conjugacy classes directly without choosing representatives.

== Exercises <co3-sec-groups-exercises>

#exercise("Classifying two-element structures (foundational) \u{25C6}")[
  Let $X = {1, a}$. (a) List the binary operations on $X$ that make it a group,
  and say how many there are. (b) List those that make it a monoid but not a
  group. (c) Give one that makes it a semigroup but not a monoid, with proof.
  (d) Explain why "the operation of $X$" is ambiguous once (a) and (c) coexist.
] <co3-exer-two-element>

#exercise("Subgroups of cyclic groups \u{25C6}")[
  (a) Show that a subgroup of a cyclic group is cyclic. (b) List, by order, all
  subgroups of $ZZ slash 12 ZZ$, and draw the lattice.
  (c) Show that there is exactly one subgroup of order $d$ for each divisor $d$
  of $12$, namely the image of $(12 slash d) ZZ$ modulo $12$. (d) Which are normal, and why
  is the question not interesting here?
] <co3-exer-subgroups-cyclic>

#exercise("Subgroups of index two are normal")[
  Let $G$ be a group and $H <= G$ a subgroup of index $2$. (a) Show that the left
  cosets of $H$ are $H$ and its complement, and likewise on the right. (b) Deduce
  that $g H = H g$ for every $g$, and hence that $H lt.closed.eq G$. (c) Show that the
  conclusion fails for index $3$, by a non-normal subgroup of index $3$ in $S_3$.
] <co3-exer-index-two>

#exercise("The first isomorphism theorem, applied \u{25C6}")[
  Let $RR^times$ be the multiplicative group of nonzero reals and $RR_(> 0)$ its
  subgroup of positive reals. (a) Show that $abs(dot)$ is a surjective
  homomorphism $RR^times -> RR_(> 0)$ and compute its kernel. (b) Deduce
  $RR^times slash "ker" abs(dot) tilde.equiv RR_(> 0)$. (c) Show that
  $RR^times tilde.equiv {plus.minus 1} times RR_(> 0)$ and explain why this is compatible
  with (b). (d) State the theorem for $exp : (RR, +) -> (RR_(> 0), dot)$.
] <co3-exer-first-iso-applied>

#exercise("Counting orbits")[
  Let a finite group $G$ act on a finite set $X$, and for $g in G$ let
  $"Fix"(g) = {x in X : g dot x = x}$. (a) Show that
  $
    sum_(g in G) abs("Fix"(g)) = sum_(x in X) abs(G_x).
  $
  (b) Using
  @co3-thm-orbit-stabilizer, deduce Burnside's lemma:
  $ "number of orbits" = 1/abs(G) sum_(g in G) abs("Fix"(g)) . $
  (c) Apply it to the action of the cyclic group of order $4$ on the colorings of
  the vertices of a square with two colors, and check the answer by hand.
] <co3-exer-burnside>
