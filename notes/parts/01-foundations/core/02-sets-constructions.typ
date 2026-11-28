#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lean-source, lemma, prerequisites, proof, proof-sketch,
  proposition, recall, reference-note, remark, solution, theorem,
)
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": data-table

= Sets and Constructions <co2>

Using @co1, we can state properties $P(x)$ precisely, yet two naive assumptions about collecting objects into sets fail immediately. First, letting $\{x | P(x)\}$ form a set without restricting $x$ to an existing collection permits self-referential conditions such as $x in.not x$ that collapse into contradiction. Second, roster sets ignore order---$\{a, b\} = \{b, a\}$ whenever $a != b$---so unordered braces alone cannot tell $(a, b)$ apart from $(b, a)$.

To prevent paradox while recovering order, this chapter anchors every set-builder expression and complement inside a fixed ambient set $U$. Extensionality turns set equality into propositional equivalence, indexed families handle arbitrary unions and intersections, and Kuratowski pairs encode coordinate order inside pure sets.

#prerequisites[
  - *Formal Core:* Propositional connectives, tautologies, logical equivalences (distributivity, De Morgan), and quantifiers from @co1 (@co1-def-connective, @co1-sec-equivalences, @co1-def-quantifier, @co1-prop-negation-quantifiers).
  - *Informal intuition (for motivation only):* Familiar number collections ($NN$, $ZZ$) illustrate examples, and "finite" is used informally for sets admitting finite listings before @co5 formalizes natural numbers and induction.
]

== Reading Guide

The chapter is self-contained. A dash indicates that no specific companion-text section is assigned for that topic.

#reading-guide((
  ([Membership, equality, and subsets], [---], [---], [---]),
  ([Union, intersection, difference, and complement], [---], [---], [---]),
  ([Power sets, indexed families, pairs, and products], [---], [---], [---]),
))

== Sets and Membership <co2-sec-membership>

Every set-builder expression below draws elements from a fixed ambient set $U$; @co2-rem-universe explains why omitting $U$ produces a contradiction.

#definition("Sets and membership")[
  Fix an ambient set $U$. A _set_ considered here is a collection of elements drawn from $U$, and $x in A$ means that $x$ is a member of the set $A$. Two notations describe such a collection. Roster notation lists its members, as in $A = \{a, b, c\}$. Set-builder notation selects exactly those elements of $U$ satisfying a stated condition:

  $ A = \{x in U | P(x)\}. $

  Here $P(x)$ is a condition that each $x in U$ either satisfies or does not satisfy. The braces denote the resulting set, not the written description. Thus order and repetition in a roster make no difference: $\{a, b, a\} = \{b, a\}$.
] <co2-def-set>

#remark("Foundational axioms for set constructions")[
  To ensure that every construction below---complements, power sets, Kuratowski pairs, Cartesian products, and later quotient sets---yields a legitimate set without circularity, we explicitly adopt four working axioms:
  + *Extensionality:* two sets having exactly the same members are equal.
  + *Bounded separation:* for any set $U$ and property $P(x)$, $\{x in U | P(x)\}$ is a set.
  + *Pairing and union:* for any objects $a, b$, the unordered pair $\{a, b\}$ is a set; for any family of sets, its union is a set.
  + *Power set:* every set $X$ has a power set $cal(P)(X)$ collecting all subsets of $X$.
] <co2-rem-axioms>

In the statements below, all sets are subsets of a fixed ambient set $U$. Applying the Axiom of Extensionality inside $U$ turns set equality into a membership equivalence tested solely on elements of $U$:

#theorem("Extensionality")[
  For all sets $A, B subset.eq U$,

  $ A = B quad <=> quad forall x in U, (x in A <=> x in B). $
] <co2-thm-extensionality>

#proof[
  If $A = B$, substituting equals for equals gives $x in A <=> x in B$ for every $x in U$. Conversely, suppose $forall x in U, (x in A <=> x in B)$. Since $A subset.eq U$ and $B subset.eq U$, any member of $A$ or of $B$ already belongs to $U$, so the hypothesis yields $x in A <=> x in B$ unconditionally for every object $x$. The Axiom of Extensionality therefore gives $A = B$.
]

#definition("Subset")[
  For sets $A, B subset.eq U$, $A$ is a _subset_ of $B$, written $A subset.eq B$, when every member of $A$ is a member of $B$:

  $ A subset.eq B quad <=> quad forall x in U, (x in A ==> x in B). $
] <co2-def-subset>

Splitting the biconditional of @co2-thm-extensionality into its two implications yields the standard mutual-inclusion proof pattern:

#proposition("Equality by two inclusions")[
  For sets $A, B subset.eq U$, $A = B$ if and only if $A subset.eq B$ and $B subset.eq A$.
] <co2-prop-mutual-inclusion>

#proof[
  If $A = B$, each member of either set is a member of the other, so both inclusions hold. If both inclusions hold, then for every $x in U$, membership in $A$ implies membership in $B$, and membership in $B$ implies membership in $A$. Hence $x in A <=> x in B$. Extensionality gives $A = B$.
]

The empty set and the singleton of $a in U$ are defined by

$ emptyset = \{x in U | x != x\}, quad \{a\} = \{x in U | x = a\}. $

By @co2-thm-extensionality, any two sets with no members are equal, so $emptyset$ does not depend on the choice of $U$, and $emptyset subset.eq A$ holds vacuously for every set $A$.

In this chapter, _finite_ is used informally for a set whose members can all be exhausted by some finite list; a set that cannot be exhausted by such a list is _infinite_. Roster notation enumerates a set completely only when the set is finite, such as $\{a,b,c\}$; an infinite set such as the natural numbers requires a defining predicate or inductive rule.

#remark("Ambient sets and Russell's paradox")[
  A chosen ambient set $U$ is not a set of everything. If one were allowed to form a set from an unrestricted condition on all sets, then the condition $x in.not x$ would define $R = \{x | x in.not x\}$. Substituting $R$ for $x$ would give $R in R <=> R in.not R$, a contradiction. This is Russell's paradox. Ordinary set theories therefore do not permit unrestricted comprehension and do not contain a set of all sets. The bounded construction $\{x in U | P(x)\}$ used here selects members from an already specified set $U$; in particular, every complement below is relative to such a set.
] <co2-rem-universe>

== Set Operations and Identities <co2-sec-operations>

For subsets $A, B subset.eq U$, the four basic set operations correspond directly to the propositional connectives $or$, $and$, and $not$ applied to membership.

#definition("Union")[
  The _union_ of $A$ and $B$ contains the elements that belong to at least one of them:

  $ A union B := \{x in U | x in A or x in B\}. $
] <co2-def-union>

#definition("Intersection")[
  The _intersection_ of $A$ and $B$ contains the elements that belong to both:

  $ A inter B := \{x in U | x in A and x in B\}. $
] <co2-def-intersection>

Sets $A$ and $B$ are called _disjoint_ when $A inter B = emptyset$.

#definition("Difference")[
  The _difference_ $A without B$ consists of the members of $A$ that are not members of $B$:

  $ A without B := \{x in U | x in A and x in.not B\}. $
] <co2-def-difference>

Unlike union and intersection, difference is not symmetric ($A without B != B without A$ whenever one set contains an element missing from the other), and the complement below depends essentially on the ambient set $U$: the complement of $\{1, 2\}$ is $\{3\}$ inside $U = \{1, 2, 3\}$, but $\{3, 4\}$ inside $U = \{1, 2, 3, 4\}$.

#definition("Complement relative to a universe")[
  The _complement_ of $A$ relative to $U$ is

  $ A^c_U := U without A. $

  When the ambient set is fixed, we abbreviate this as $A^c$.
] <co2-def-complement>

#example("A finite calculation")[
  Take $U = \{a,b,c,d\}$, $A = \{a,c\}$, and $B = \{c,d\}$. Then $A union B = \{a,c,d\}$, $A inter B = \{c\}$, $A without B = \{a\}$, and $A^c_U = \{b,d\}$. The element $c$ belongs to both sets, so it appears in their intersection and is removed by the difference.
] <co2-ex-basic-operations>

Combining these definitions with @co2-thm-extensionality yields _element chasing_: to prove two sets equal, fix an arbitrary $x in U$, rewrite membership on both sides using logical connectives, apply a propositional equivalence from Chapter 1, and conclude equality by extensionality.

#recall("Propositional distributivity and De Morgan laws")[
  From @co1-sec-equivalences: conjunction distributes over disjunction as $P and (Q or R) equiv (P and Q) or (P and R)$ and disjunction over conjunction as $P or (Q and R) equiv (P or Q) and (P or R)$, while De Morgan's laws give $not (P or Q) equiv (not P and not Q)$ and $not (P and Q) equiv (not P or not Q)$.
]

#theorem("Distributive laws")[
  For all $A, B, C subset.eq U$,

  $ A inter (B union C) = (A inter B) union (A inter C), $

  and

  $ A union (B inter C) = (A union B) inter (A union C). $
] <co2-thm-distributive>

#proof[
  Fix $x in U$. By the definition of union and intersection, and then the distributive law for conjunction over disjunction,

  $ x in A inter (B union C) <=> x in A and (x in B or x in C) $

  $ <=> (x in A and x in B) or (x in A and x in C) <=> x in (A inter B) union (A inter C). $

  This proves the first equality by extensionality. For the second, propositional disjunction distributes over conjunction:

  $ x in A union (B inter C) <=> x in A or (x in B and x in C) $

  $ <=> (x in A or x in B) and (x in A or x in C) <=> x in (A union B) inter (A union C). $

  Extensionality gives the second equality as well.
]

#theorem("De Morgan's laws")[
  For all $A, B subset.eq U$,

  $ (A union B)^c_U = A^c_U inter B^c_U, quad (A inter B)^c_U = A^c_U union B^c_U. $
] <co2-thm-de-morgan>

#proof[
  Fix $x in U$. Since $x in U$ is fixed, membership in a relative complement simplifies to nonmembership in the original set; propositional De Morgan laws then give

  $ x in (A union B)^c_U <=> not (x in A or x in B) <=> (x in.not A and x in.not B) <=> x in A^c_U inter B^c_U. $

  The first and last expressions show the first equality by extensionality. Similarly,

  $ x in (A inter B)^c_U <=> not (x in A and x in B) <=> (x in.not A or x in.not B) <=> x in A^c_U union B^c_U. $

  This proves the second equality.
]

#proposition("Absorption")[
  For all $A, B subset.eq U$,

  $ A union (A inter B) = A, quad A inter (A union B) = A. $
] <co2-prop-absorption>

#proof[
  For each $x in U$, membership in the left side of the first equality is equivalent to $x in A or (x in A and x in B)$, which is equivalent to $x in A$. Membership in the left side of the second is equivalent to $x in A and (x in A or x in B)$, again equivalent to $x in A$. Applying extensionality to each equivalence proves both identities.
]

== Power Sets and Indexed Families <co2-sec-families>

By the Power Set Axiom, the ambient set $U$ has a power set $cal(P)(U)$ collecting all subsets of $U$. Separating subsets of $A subset.eq U$ out of $cal(P)(U)$ provides the ambient set needed later for Cartesian products, closures, and quotient sets without leaving bounded comprehension.

#definition("Power set")[
  Let $A subset.eq U$. Using the set $cal(P)(U)$ granted by the Power Set Axiom, bounded separation defines the _power set_ of $A$ as

  $ cal(P)(A) := \{X in cal(P)(U) | X subset.eq A\}. $

  Its members are precisely all subsets of $A$. In particular, taking $A = U$ simply recovers the power set $cal(P)(U)$ via the condition $X subset.eq U$.
] <co2-def-power-set>

#example("A small power set")[
  If $A = \{p,q\}$, then

  $ cal(P)(A) = \{emptyset, \{p\}, \{q\}, \{p,q\}\}. $

  Here $p$ is a member of $A$, whereas $\{p\}$ (not $p$ itself) is a member of $cal(P)(A)$; both $emptyset$ and $A$ always belong to $cal(P)(A)$.
] <co2-ex-powerset-two>

A relation is a _partial order_ when it is reflexive, antisymmetric, and transitive (formalized later in @co3). When $A$ has at least two elements, subsets such as $\{p\}$ and $\{q\}$ are incomparable under $subset.eq$, so inclusion orders $cal(P)(A)$ only partially:

#proposition("Inclusion orders the power set")[
  Inclusion on $cal(P)(A)$ is a partial order: $X subset.eq X$; if $X subset.eq Y$ and $Y subset.eq X$, then $X=Y$; and if $X subset.eq Y$ and $Y subset.eq Z$, then $X subset.eq Z$.
] <co2-prop-subset-order>

#proof[
  Every $x in X$ satisfies $x in X$, giving $X subset.eq X$. Antisymmetry is @co2-prop-mutual-inclusion. If $X subset.eq Y$ and $Y subset.eq Z$, then $x in X$ implies $x in Y$, which implies $x in Z$, so $X subset.eq Z$.
]

Binary union and intersection iterate only over finitely many sets; handling arbitrary (possibly infinite) collections requires labeling the sets by an index set.

#definition("Indexed family")[
  Let $I$ be a set of indices and $U$ an ambient set. An _I-indexed family_ of subsets of $U$ specifies one set $A_i subset.eq U$ for every $i in I$. We write $(A_i)_(i in I)$. The index is a label: two different indices may name the same subset.
] <co2-def-indexed-family>

Replacing finite conjunction and disjunction over indices with the quantifiers $forall i in I$ and $exists i in I$ extends union and intersection to arbitrary families:

#definition("Arbitrary union")[
  For an $I$-indexed family $(A_i)_(i in I)$ of subsets of $U$, its _union_ consists of all elements belonging to at least one set in the family:
  $ union_(i in I) A_i := \{x in U | exists i in I, x in A_i\}. $
] <co2-def-arbitrary-union>

#definition("Arbitrary intersection")[
  For an $I$-indexed family $(A_i)_(i in I)$ of subsets of $U$, its _intersection_ consists of all elements belonging to every set in the family:
  $ inter_(i in I) A_i := \{x in U | forall i in I, x in A_i\}. $
] <co2-def-arbitrary-intersection>

When $I = emptyset$, the existential condition in @co2-def-arbitrary-union fails for every $x in U$, so $union_(i in emptyset) A_i = emptyset$, whereas the universal condition in @co2-def-arbitrary-intersection holds vacuously for every $x in U$, giving $inter_(i in emptyset) A_i = U$. Without a fixed ambient set $U$, the empty intersection would collect every object unconditionally, reproducing the universal-set obstruction of @co2-rem-universe.

#example("Finite and infinite indexed families")[
  Let $I=\{1,2,3\}$, $U=\{a,b,c,d\}$, and $A_1=\{a,b\}$, $A_2=\{b,c\}$, $A_3=\{b,d\}$. Then $union_(i in I) A_i=\{a,b,c,d\}$ and $inter_(i in I) A_i=\{b\}$. For an infinite example, take $U=NN$ and $A_n=\{m in NN | n <= m\}$ for each $n in NN$. Every natural number belongs to $A_0$, so the union is $NN$; no natural number is at least every natural number, so the intersection is empty.
] <co2-ex-indexed>

== Ordered Pairs and Cartesian Products <co2-sec-products>

By extensionality, $\{a,b\} = \{b,a\}$, so an unordered two-element set erases coordinate order whenever $a != b$. To build Cartesian products and relations inside set theory, an ordered pair must be encoded as a set from which both coordinates are uniquely recoverable.

#definition("Ordered pair")[
  For any objects $a$ and $b$, define the _ordered pair_ $(a,b)$ by the Kuratowski construction

  $ (a,b) := \{\{a\}, \{a,b\}\}. $
] <co2-def-ordered-pair>

#example("Kuratowski pairs when coordinates match or differ")[
  For distinct objects $0$ and $1$, $(0, 1) = \{\{0\}, \{0, 1\}\}$ and $(1, 0) = \{\{1\}, \{0, 1\}\}$ are unequal because $\{0\} != \{1\}$; by contrast, the naive unordered set $\{0, 1\}$ equates both orders. When both coordinates agree, $(0, 0) = \{\{0\}, \{0, 0\}\} = \{\{0\}\}$ has only one member, yet its intersection and union still both equal $\{0\}$, recovering $0$ unambiguously.
] <co2-ex-kuratowski>

*Proof strategy.* To deduce $a = c$ and $b = d$ from $(a, b) = (c, d)$ without assuming $a != b$, intersect the members of each pair to isolate the singleton $\{a\}$ first, and then take the union of the members to extract $\{a, b\}$ and compare the second coordinate in the two cases $b = a$ and $b != a$.

#theorem("The characteristic property of ordered pairs")[
  For all $a,b,c,d$,

  $ (a,b) = (c,d) quad <=> quad (a=c and b=d). $
] <co2-thm-pair-characterization>

#proof[
  The reverse implication follows by substituting $a=c$ and $b=d$ in the defining expression for the pair. For the forward implication, the intersection of all members of $(a,b)$ is $\{a\}$, including when $a=b$. Equality of the pairs therefore gives $\{a\}=\{c\}$, and hence $a=c$.

  Comparing the unions of the two pairs settles the second coordinate. The union of the members of $(a,b)$ is $\{a,b\}$. If $b=a$, this union is $\{a\}$; equality with the union $\{a,d\}$ of $(a,d)$ forces $d=a$, so $b=d$. If $b != a$, then equality $\{a,b\}=\{a,d\}$ implies that $b$ belongs to $\{a,d\}$. Since $b$ is not $a$, it must be $d$. Thus in either case $b=d$, which proves the characteristic property.
]

#definition("Tuples and Cartesian products")[
  An _I-tuple_ is a set $t$ of ordered pairs such that $t subset.eq I times U$, with exactly one pair having first coordinate $i$ for each $i in I$. In symbols, for every $i in I$ there exists exactly one $x in U$ with $(i,x) in t$. We write its coordinates as $t=(x_i)_(i in I)$. The pair property proved above ensures that the coordinate at each index is unambiguous.

  For sets $A,B$, their _Cartesian product_ is the set of ordered pairs with first coordinate in $A$ and second coordinate in $B$. In the usual shorthand,

  $ A times B := \{(a,b) | a in A and b in B\}. $

  This builder is bounded by a set of candidates. Since $a,b in A union B$, the Kuratowski pair $(a,b)$ is a member of $cal(P)(cal(P)(A union B))$, and the product can equivalently be written

  $ A times B = \{z in cal(P)(cal(P)(A union B)) | exists a in A, exists b in B, z=(a,b)\}. $

  More generally, for an indexed family $(A_i)_(i in I)$ of subsets of $U$, its product is the set of all $I$-tuples whose coordinate at $i$ belongs to $A_i$:

  $
    product_(i in I) A_i
    &:= \{t in cal(P)(I times U) | (forall i in I, exists! x in A_i, (i,x) in t) \
    & quad and (forall i in I, forall x in U, ((i,x) in t ==> x in A_i))\}.
  $
] <co2-def-product>

For example, if $A=\{0,1\}$ and $B=\{u,v\}$, then $A times B=\{(0,u),(0,v),(1,u),(1,v)\}$; by @co2-thm-pair-characterization, $(0,u) != (u,0)$ because $0 != u$. For the empty index set $I=emptyset$, the universal condition in @co2-def-product holds vacuously only for $t = emptyset subset.eq emptyset times U$, so $product_(i in emptyset) A_i = \{emptyset\}$ has one element rather than none.

== Constructions in Use <co2-sec-constructions>

Replacing relative complement by set difference from $A$ yields a De Morgan identity by the same element-chasing pattern:

#proposition("Difference over a union")[
  For all $A,B,C subset.eq U$,

  $ A without (B union C) = (A without B) inter (A without C). $
] <co2-prop-difference-union>

#proof[
  Fix $x in U$. Then

  $ x in A without (B union C) <=> (x in A and not (x in B or x in C)) $

  $ <=> (x in A and x in.not B and x in.not C) <=> x in (A without B) inter (A without C). $

  The first and last conditions are equivalent for every $x in U$, so extensionality proves the equality.
]

Not every set is defined by a direct membership test on individual elements; when a set is specified by a starting element and a generation rule, intersecting all closed supersets constructs the smallest such set from above.

#definition("Closure generated by a rule")[
  Let $U$ be a set, let $e in U$, and let $s$ be a rule assigning to every $x in U$ an element $s(x) in U$. A subset $B subset.eq U$ is _admissible_ for $(e,s)$ if $e in B$ and $x in B$ implies $s(x) in B$. The collection of admissible subsets is

  $ C_(e,s) := \{B in cal(P)(U) | e in B and forall x in U, (x in B ==> s(x) in B)\}. $

  It is nonempty because $U$ is admissible. The _closure generated by $e$ under $s$_ is

  $ G_s (e) := inter_(B in C_(e,s)) B. $
] <co2-def-closure>

#theorem("Closure is the least admissible set")[
  The set $G_s (e)$ contains $e$, is closed under $s$, and is a subset of every admissible set for $(e,s)$:
  $
    e in G_s (e), quad forall x in U, (x in G_s (e) ==> s(x) in G_s (e)), \
    forall B in C_(e, s), G_s (e) subset.eq B.
  $
] <co2-thm-closure-minimal>

#proof[
  Every admissible $B$ contains $e$, so $e$ belongs to their intersection $G_s (e)$. If $x in G_s (e)$, then $x$ belongs to every admissible $B$. Each such $B$ is closed under $s$, so $s(x)$ also belongs to every admissible $B$, hence to $G_s (e)$. Finally, if $D$ is any admissible set, then $D$ is one of the sets intersected in the definition of $G_s (e)$; therefore the intersection is a subset of $D$. These three facts prove the claim.
]

#example("A closure in a finite universe")[
  Let $U=\{a,b,c,d\}$ and specify the rule by $s(a)=b$, $s(b)=c$, $s(c)=c$, and $s(d)=d$. The admissible subsets containing $a$ must contain $b$ and $c$, while $\{a,b,c\}$ is itself admissible. Thus $G_s (a)=\{a,b,c\}$. The intersection definition gives this least set without first listing a sequence of repeated applications of $s$.
] <co2-ex-closure>

@co2-thm-closure-minimal is the set-theoretic basis of induction (developed in Chapter 5): if a predicate $P$ on $U$ satisfies $P(e)$ and $P(x) -> P(s(x))$ for all $x in U$, then $\{x in U | P(x)\}$ is admissible, so $G_s (e) subset.eq \{x in U | P(x)\}$ and $P$ holds throughout $G_s (e)$.

#pagebreak(weak: true)

In the summary of set identities below, every unsubscripted complement is taken relative to the fixed ambient set $U$.

#data-table(
  (
    ([Neutral elements], [$A union emptyset = A$ and $A inter U = A$]),
    ([Domination], [$A union U = U$ and $A inter emptyset = emptyset$]),
    ([Idempotence], [$A union A = A$ and $A inter A = A$]),
    ([Commutativity], [$A union B = B union A$ and $A inter B = B inter A$]),
    ([Associativity], [$(A union B) union C = A union (B union C)$ and $(A inter B) inter C = A inter (B inter C)$]),
    ([Absorption], [$A union (A inter B) = A$ and $A inter (A union B) = A$]),
    ([Complements], [$A union A^c = U$ and $A inter A^c = emptyset$]),
    (
      [Distributivity],
      [$A inter (B union C) = (A inter B) union (A inter C)$ and $A union (B inter C) = (A union B) inter (A union C)$],
    ),
    ([De Morgan], [$(A union B)^c = A^c inter B^c$ and $(A inter B)^c = A^c union B^c$]),
  ),
  columns: (auto, 1fr),
  header: ([Law], [Identity]),
)

#key-idea[
  Bounding every comprehension by an ambient set $U$ avoids Russell-style contradictions while extensionality (@co2-thm-extensionality) reduces set identities to element-level logic. Power sets (@co2-def-power-set), indexed families, Kuratowski pairs (@co2-def-ordered-pair), Cartesian products (@co2-def-product), and least rule-closures (@co2-def-closure, @co2-thm-closure-minimal) supply the exact set-theoretic primitives for relations (@co3), functions (@co4), and induction (@co5).
]

== Exercises <co2-sec-exercises>

#exercise("A roster from a condition")[
  In $U=\{1,2,3,4,5,6\}$, let $A=\{x in U | x$ is even$\}$. Write $A$ in roster notation and show that it is the same set as $\{2,4,6\}$.
] <co2-exer-roster-build>

#exercise("Equality and inclusion")[
  Prove that for any $A,B subset.eq U$, $A=B$ if and only if $A subset.eq B$ and $B subset.eq A$.
] <co2-exer-mutual-inclusion>

#exercise("Compute the operations")[
  Let $U=\{a,b,c,d,e\}$, $A=\{a,b,c\}$, and $B=\{b,d\}$. Find $A union B$, $A inter B$, $A without B$, and $B^c_U$.
] <co2-exer-compute-operations>

#exercise("Difference and union")[
  Prove, for all subsets $A,B,C$ of a fixed ambient set $U$, that
  $
    A without (B union C) = (A without B) inter (A without C).
  $
] <co2-exer-difference-union>

#exercise("Power set of an intersection")[
  Prove that $cal(P)(A inter B)=cal(P)(A) inter cal(P)(B)$ for all sets $A$ and $B$.
] <co2-exer-powerset-intersection>

#exercise("An indexed family of tails")[
  For $n in NN$, put $A_n=\{m in NN | n <= m\}$. Determine $union_(n in NN)A_n$ and $inter_(n in NN)A_n$, and justify both answers.
] <co2-exer-tail-family>

#exercise("Coordinates in a product")[
  Let $A=\{0,1\}$ and $B=\{u,v\}$. List the members of $A times B$ and use the characteristic property of ordered pairs to explain why $(0,u)$ cannot equal $(1,u)$.
] <co2-exer-product-coordinates>

#exercise("A generated closure")[
  Let $U=\{p,q,r,s,t\}$ and define a rule by $T(p)=q$, $T(q)=r$, $T(r)=r$, $T(s)=t$, and $T(t)=t$. Find the closure generated by $p$ and prove that it is least among the admissible subsets containing $p$.
] <co2-exer-closure>