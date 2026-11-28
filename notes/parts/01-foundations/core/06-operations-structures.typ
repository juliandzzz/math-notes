#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, solution, lean-source
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": data-table

= Operations and Algebraic Structures <co6>

Integer addition, function composition, $2 times 2$ real matrix multiplication, concatenation of finite words, and symmetries of a square obey overlapping subsets of the same algebraic equations---yet subtraction on $ZZ$ fails associativity, addition on positive even integers lacks an identity, and addition on $NN$ lacks inverses. Rather than proving uniqueness of identities, uniqueness of inverses, and cancellation separately for every new setting, we isolate the exact laws each theorem requires.

Using @co2 products, @co3 quotients, @co4 functions and bijections, and @co5 recursion for finite words, this chapter constructs binary operations and the ladder of semigroups, monoids, and groups, proves which laws force unique identities and inverses, and studies substructures, homomorphisms, kernels, and isomorphisms.

#prerequisites[
  - *Formal Core:* Cartesian products and closures from @co2 (@co2-def-product, @co2-def-closure); equivalence relations and quotients from @co3 (@co3-def-equivalence, @co3-def-quotient, @co3-thm-quotient-universal); functions, composition, and bijections from @co4 (@co4-def-domain-codomain, @co4-def-image, @co4-def-composition, @co4-thm-comp-assoc, @co4-thm-comp-id, @co4-thm-bijection-inverse); induction and recursion from @co5 (@co5-thm-induction, @co5-thm-strong-induction, @co5-thm-recursion).
  - *Informal intuition (for motivation only):* Arithmetic on $ZZ$ and $RR$, elementary $2 times 2$ real matrices, and symmetries of a square serve as test examples.
]

#reading-guide((
  ([Operations and equations], [---], [---], [---]),
  ([Semigroups, monoids, and groups], [---], [---], [---]),
  ([Substructures and maps], [---], [---], [---]),
))

== Operations <co6-sec-operations>

Treating an $n$-ary operation as a function $A^n -> A$ builds closure into the codomain: subtraction is a binary operation on $ZZ$, but not on $NN$ because $1 - 2$ leaves $NN$.

#definition("Operations and closure")[
  Let $A$ be a set and let $n$ be a positive integer. An n-ary operation on $A$ is a function $f : A^n -> A$, where $A^n$ is the $n$-fold Cartesian product. For $n=1$ this is a unary operation, and for $n=2$ it is a binary operation. If $f : A^n -> A$ and $S subset.eq A$, then $S$ is closed under $f$ if
  $
    forall x_1, dots, x_n in S, quad f(x_1, dots, x_n) in S.
  $
  In particular, a binary operation on $S$ is the restriction of an operation on $A$ exactly when $S$ is closed under that operation.
] <co6-def-operation>

For example, addition and multiplication are binary operations on $ZZ$ and $RR$, while subtraction is a binary operation on $ZZ$. Composition is a binary operation on the set of all functions $X -> X$; concatenation is a binary operation on finite words over a fixed alphabet; and multiplication of $n times n$ real matrices is a binary operation because every entry of a product is a sum of products of real entries.

Set union and intersection are binary operations on the power set $P(X)$ of a fixed set $X$: the results are subsets of $X$, by the definitions of @co2-def-union and @co2-def-intersection. The same set can therefore support several operations, and an operation is not specified by its carrier alone.

#definition("Operation table")[
  If $A$ is finite and $star$ is a binary operation on $A$, an _operation table_ has one row and one column for each element of $A$. The entry in row $a$ and column $b$ is $a star b$. The table completely specifies the operation on a finite carrier $A$; infinite carriers cannot be specified by a table.
] <co6-def-operation-table>

For example, the maximum operation on $A={0,1,2}$ has the table

#data-table(
  (
    ([$0$], [$0$], [$1$], [$2$]),
    ([$1$], [$1$], [$1$], [$2$]),
    ([$2$], [$2$], [$2$], [$2$]),
  ),
  columns: 4,
  align: center,
  header: ([$"max"$], [$0$], [$1$], [$2$]),
)

In an operation table, commutativity appears as symmetry across the main diagonal and idempotence appears as each diagonal entry matching its row header; associativity, by contrast, cannot be read off by inspection of single entries.

On the same carrier $P(X)$, union and intersection are both associative, commutative, and idempotent ($S union S=S=S inter S$), yet they have different identities --- $emptyset$ for union and $X$ for intersection --- and neither provides inverses for non-identity subsets (since $S union T = emptyset$ forces $S = emptyset$ and $S inter T = X$ forces $S = X$).

== Laws and Units <co6-sec-laws>

The equational and existential properties below are logically independent (separated by examples in @co6-sec-ladder), and theorems depend selectively on them: uniqueness of an identity (@co6-thm-identity-unique) requires no associativity, whereas uniqueness of inverses (@co6-thm-inverse-unique) and cancellation (@co6-prop-cancellation) rely essentially on associativity.

#definition("Associativity")[
  A binary operation $star$ on $A$ is _associative_ if
  $
    forall a,b,c in A, quad (a star b) star c = a star (b star c).
  $
] <co6-def-associative>

Associativity justifies writing $a star b star c$ without parentheses (for instance in integer addition and function composition); subtraction fails it, since $(1 - 2) - 3 = -4 != 2 = 1 - (2 - 3)$.

#definition("Commutativity")[
  A binary operation $star$ on $A$ is _commutative_ if
  $forall a,b in A, quad a star b = b star a.$
] <co6-def-commutative>

Function composition and matrix multiplication are associative without being commutative, whereas integer addition and maximum are both associative and commutative.

#definition("Idempotence")[
  A binary operation $star$ on $A$ is _idempotent_ if
  $ forall a in A, a star a = a. $
] <co6-def-idempotent>

Set union, set intersection, and $"max"$ on ${0, 1, 2}$ are idempotent, whereas addition on $ZZ$ is not ($1 + 1 != 1$). Requiring both $e star a = a$ and $a star e = a$ in the next definition is needed for uniqueness: in @co6-thm-identity-unique below, $e$ acts on the left while $e_1$ acts on the right. Without both sides, a noncommutative operation can have a one-sided identity without a two-sided one (such as $0$ for subtraction in @co6-ex-nonassoc).

#definition("Identity element")[
  An element $e in A$ is an _identity_ for $star$ if
  $forall a in A, quad e star a = a = a star e.$
] <co6-def-identity>

#theorem("Identity elements are unique")[
  If a binary operation has an identity, it has exactly one identity.
] <co6-thm-identity-unique>

#proof[
  Suppose $e$ and $e_1$ are both identities. Applying the defining equations to the pair $e,e_1$ gives $e star e_1 = e_1$, since $e$ is an identity, and $e star e_1 = e$, since $e_1$ is an identity. Thus $e=e_1$.
]

Because @co6-thm-identity-unique fixes $e$ uniquely whenever an identity exists, inverses are defined unambiguously relative to $e$:

#definition("Inverse")[
  Let $e$ be an identity for $star$. An element $b in A$ is an _inverse_ of $a in A$ if

  $b star a = e = a star b.$
  An element with a two-sided inverse is called a _unit_.
  When each element has an inverse and inverses are unique, write the inverse of $a$ as $a^(-1)$.
] <co6-def-inverse>

#theorem("Inverse elements are unique in an associative operation")[
  Suppose $star$ is associative and has identity $e$. If $b$ and $c$ are both inverses of $a$, then $b=c$.
] <co6-thm-inverse-unique>

#proof[
  Using the identity, the inverse equations, and associativity in that order,
  $
    b
    &= b star e \
    &= b star (a star c) \
    &= (b star a) star c \
    &= e star c \
    &= c.
  $
]

A binary operation is left cancellative if $a star b=a star c$ implies $b=c$, right cancellative if $b star a=c star a$ implies $b=c$, and _cancellative_ if both hold. Every group is cancellative (@co6-prop-cancellation); the converse fails for infinite monoids such as $(NN, +, 0)$, though it holds for finite monoids (@co6-prop-finite-cancellative).

#proposition("Cancellation in groups")[
  In a group, both left and right cancellation hold.
] <co6-prop-cancellation>

#proof[
  Suppose $a star b=a star c$. Multiplying on the left by $a^(-1)$ gives $a^(-1) star (a star b)=a^(-1) star (a star c)$. Associativity and $a^(-1) star a=e$ reduce this to $b=c$. If $b star a=c star a$, multiply on the right by $a^(-1)$ instead; associativity and $a star a^(-1)=e$ again give $b=c$.
]

#lemma("One-sided inverses in a monoid")[
  In a monoid, if every element has a left inverse, then every element has a two-sided inverse.
] <co6-lem-left-inverses>

#proof[
  Fix $a$ and choose $b$ with $b star a=e$. Since every element has a left inverse, choose $c$ with $c star b=e$. Associativity gives
  $
    a
    &= e star a \
    &= (c star b) star a \
    &= c star (b star a) \
    &= c star e \
    &= c.
  $
  Hence $a star b=c star b=e$, so $b$ is also a right inverse of $a$. This argument uses the two-sided identity and associativity; it does not assume commutativity.
]

#proposition("A finite cancellative monoid is a group")[
  Every finite cancellative monoid is a group.
] <co6-prop-finite-cancellative>

#proof[
  Let $M$ be a finite monoid and fix $a in M$. The map $x |-> a star x$ from $M$ to itself is injective by left cancellation. An injective map from a finite set to itself is surjective, so there is $b in M$ with $a star b=e$. Similarly, the map $x |-> x star a$ is injective by right cancellation and therefore surjective, so there is $c in M$ with $c star a=e$. Then
  $
    b
    &= e star b \
    &= (c star a) star b \
    &= c star (a star b) \
    &= c star e \
    &= c.
  $
  Thus $b=c$ is a two-sided inverse of $a$. Since $a$ was arbitrary, every element has an inverse and $M$ is a group.
]

The _opposite operation_ reverses the order of multiplication: its value on $(a,b)$ is $b star a$. If $star$ is associative, then the two bracketings of the opposite product reduce, respectively, to $c star (b star a)$ and $(c star b) star a$, which are equal. The identity and the inverses of an associative operation with identity are unchanged when the operation is replaced by its opposite, so the opposite of a monoid or group is again a monoid or group. Applying @co6-lem-left-inverses to the opposite monoid immediately gives its right-sided counterpart: a monoid in which every element has a right inverse is also a group.

== Semigroups, Monoids, and Groups <co6-sec-ladder>

Each structure below pairs a carrier set and operations (data) with equational laws (axioms). Including $e$ and $"inv"$ as explicit tuple components lets substructures require closure under them directly, while @co6-thm-identity-unique and @co6-thm-inverse-unique ensure those components are uniquely determined by $star$.

#definition("Semigroup")[
  A _semigroup_ is a pair $(M,star)$ consisting of a set $M$ and a binary operation $star : M times M -> M$ satisfying associativity (@co6-def-associative):
  $
    forall a, b, c in M, quad (a star b) star c = a star (b star c).
  $
] <co6-def-semigroup>

Because $star$ is associative, parenthesization of finite products in a semigroup is unambiguous, yet a semigroup need not possess any identity element.

#definition("Monoid")[
  A _monoid_ is a triple $(M,star,e)$ in which $(M,star)$ is a semigroup and $e in M$ is an identity for $star$:
  $
    forall a in M, quad e star a = a = a star e.
  $
] <co6-def-monoid>

Recording $e$ explicitly in the tuple means a submonoid must share the ambient identity $e$; elements in a monoid still need not admit inverses.

#definition("Group")[
  A _group_ is a tuple $(G,star,e,"inv")$ in which $(G,star,e)$ is a monoid, $"inv" : G -> G$, and
  $ forall a in G, "inv"(a) star a = e = a star "inv"(a). $
  We write $a^(-1)$ for $"inv"(a)$.
] <co6-def-group>

#definition("Abelian group")[
  An _abelian group_ is a group $(G,star,e,"inv")$ whose operation is commutative:
  $
    forall a, b in G, quad a star b = b star a.
  $
  In additive notation its operation is written $+$, its identity is written $0$, and the inverse of $a$ is written $-a$.
] <co6-def-abelian-group>

Each layer in this hierarchy strictly refines the previous one; the four examples below show that closure, associativity, identity, inverses, and commutativity are each strictly stronger than the preceding conditions.

#example("An operation need not be associative")[
  On $ZZ$, subtraction is a binary operation but is not associative. Indeed, $(1-2)-3=-4$, whereas $1-(2-3)=2$. Thus closure alone does not yield a semigroup. Subtraction also shows that an identity must work on both sides: $0$ is a right identity because $a-0=a$, but there is no left identity. If $e-a=a$ for every integer $a$, taking $a=0$ would force $e=0$, while taking $a=1$ would then require $-1=1$.
] <co6-ex-nonassoc>

#example("A semigroup need not have an identity")[
  The positive even integers $E={2,4,6,dots}$ form a semigroup under addition: sums remain in $E$ and addition is associative. There is no identity in $E$, since an additive identity $e$ would have to satisfy $e+2=2$, hence $e=0$, which is not positive. So this semigroup is not a monoid.
] <co6-ex-no-identity>

#example("A monoid need not be a group")[
  The nonnegative integers $NN$ under addition form a monoid with identity $0$. The element $1$ has no additive inverse in $NN$, so this monoid is not a group. Under multiplication, $ZZ$ is another monoid, with identity $1$ and only $1$ and $-1$ invertible.
] <co6-ex-no-inverse>

#example("A group need not be abelian")[
  Let $S_3$ be the bijections of ${1,2,3}$ under composition. Let $sigma$ send $1$ to $2$, $2$ to $3$, and $3$ to $1$, and let $tau$ interchange $1$ and $2$ while fixing $3$. Then $sigma compose tau$ sends $1$ to $3$, whereas $tau compose sigma$ sends $1$ to $1$. The operation is not commutative, so $S_3$ is a group but not an abelian group.
] <co6-ex-nonabelian>

Function composition gives a basic monoid construction. For any set $X$, let the endomorphism set of $X$ be the set of functions $X -> X$. This set is closed under composition, which is associative by @co4-thm-comp-assoc, and the identity function is its identity by @co4-thm-comp-id. The subset of bijections $X -> X$ is closed under composition and under inverses, so it forms the permutation group of $X$. In the special case $X={1,2,3}$ this is the group $S_3$ above.

#proposition("Units in the endomorphism monoid")[
  A function $f:X->X$ is invertible under composition if and only if it is a bijection.
] <co6-prop-endomorphism-units>

#proof[
  If $g:X->X$ satisfies $f compose g=id_X$ and $g compose f=id_X$, then $f$ is surjective because every $y$ equals $f(g(y))$. It is injective because $f(x)=f(x')$ implies $g(f(x))=g(f(x'))$, hence $x=x'$. Conversely, a bijection has an inverse function, and the defining equations for that inverse make it a two-sided inverse in the monoid of self-maps.
]

A different construction starts from an alphabet $S$. A finite word is a finite sequence of elements of $S$, and $S^*$ is the set of all such words, including the empty word $epsilon$. Concatenation joins two sequences end to end. It is associative because either bracketing lists the same entries in the same order, and $epsilon$ is its identity; therefore $(S^*, "concatenation", epsilon)$ is a monoid.

#theorem("The free monoid property")[
  Let $M$ be a monoid and let $f : S -> M$ be any function. There is exactly one function $hat(f) : S^* -> M$ satisfying $hat(f)(epsilon)=e_M$, $hat(f)(s)=f(s)$ for each letter $s$, and $hat(f)(u v)=hat(f)(u) star hat(f)(v)$ for all words $u,v$.
] <co6-thm-free-monoid>

#proof[
  Set $hat(f)(epsilon)=e_M$ and define $hat(f)(w s)=hat(f)(w) star f(s)$ recursively, where $w s$ denotes the word obtained by appending the letter $s$ to the word $w$. The recursion on finite sequences is available from @co5-thm-recursion. Induction on the length of a word shows that $hat(f)(u v)=hat(f)(u) star hat(f)(v)$, where $u v$ is concatenation. If $g$ is another function satisfying the three displayed conditions, induction on word length, beginning with the empty word and extending by one letter, forces $g(w s)=g(w) star f(s)=hat(f)(w s)$. Thus $g=hat(f)$, proving existence and uniqueness.
]

This universal property explains the word _free_: no equations hold among distinct words beyond associativity and the empty word, so every map $f: S -> M$ on letters extends uniquely to words without obstruction.

== Substructures <co6-sec-substructures>

Because equational laws such as associativity hold automatically on every subset once the operations restrict, passing to a substructure requires checking only closure under the operations and distinguished constants in the tuple. Omitting an operation changes the notion: $NN subset.eq ZZ$ is a submonoid of $(ZZ, +, 0)$ but fails to be a subgroup because it is not closed under negation.

#definition("Substructure")[
  Let a set $A$ carry distinguished elements $c_i in A$ ($i in I$) and operations $f_j : A^(n_j) -> A$ ($j in J$). A subset $H subset.eq A$ is a _substructure_ if it contains each distinguished element and is closed under every operation:
  $
    &forall i in I, quad c_i in H, \
    &forall j in J, forall x_1, dots, x_(n_j) in H, quad f_j (x_1, dots, x_(n_j)) in H.
  $
  The restricted operations and constants then give $H$ the same kind of structure as $A$.
] <co6-def-substructure>

A subset of a semigroup closed under its binary operation is a subsemigroup. A subset of a monoid is a submonoid when it is closed under the operation and contains the ambient identity. For groups, inverse closure must also hold.

#definition("Subgroup")[
  Let $(G,star,e,"inv")$ be a group. A subset $H subset.eq G$ is a _subgroup_ of $G$ if $e in H$
  and it is closed under the operation and inverse:
  $ forall a,b in H, a star b in H. $
  $ forall a in H, a^(-1) in H. $
  The restricted operation, identity, and inverse make $H$ a group.
] <co6-def-subgroup>

Provided $H$ is nonempty (ruling out $H = emptyset$, where the universal condition holds vacuously without containing $e$), the three clauses of @co6-def-subgroup collapse into a single test:

#theorem("The subgroup criterion")[
  If $H$ is a nonempty subset of a group $G$, then $H$ is a subgroup if and only if
  $forall a,b in H, quad a star b^(-1) in H.$
] <co6-thm-subgroup-criterion>

#proof[
  If $H$ is a subgroup, it contains $b^(-1)$ and is closed under the operation, so $a star b^(-1) in H$. Conversely, suppose $H$ is nonempty and is closed under this expression. Choose $a in H$. Then $a star a^(-1)=e$, so $e in H$. For any $b in H$, the closure condition applied to $e,b$ gives $e star b^(-1)=b^(-1) in H$. Finally, if $a,b in H$, applying the condition to $a$ and $b^(-1)$ gives $a star (b^(-1))^(-1)=a star b in H$. Thus $H$ contains the identity, is closed under inverses, and is closed under the operation, as required.
]

Intersections preserve substructures. If $(H_i)_(i in I)$ is a nonempty family of subgroups of $G$, then an element in the intersection belongs to every $H_i$, so its inverse and the product of any two elements in the intersection belong to every $H_i$ as well; furthermore, each $H_i$ contains $e$. Thus the intersection is a subgroup. The same argument applies to subsemigroups and submonoids, with the relevant closure and identity conditions. If the family is empty, its intersection is interpreted as the whole ambient structure.

For any subset $S subset.eq G$, the subgroup generated by $S$, written $lr(chevron.l  S  chevron.r)$, is the intersection of all subgroups containing $S$. This family is nonempty because it contains $G$. Equivalently, $lr(chevron.l  S  chevron.r)$ consists of the identity and all finite products of elements of $S$ and their inverses. Such products form a subgroup containing $S$, and every subgroup containing $S$ must contain each such product; this proves both the description and the minimality of the intersection. For instance, in the additive group $ZZ$, the subgroup generated by an integer $d$ is $d ZZ={d n:n in ZZ}$.

*Proof strategy.* To classify all subgroups of $(ZZ, +)$, use well-ordering (every nonempty subset of positive integers has a least element, equivalent to @co5-thm-strong-induction) on a nonzero subgroup $H$ to pick its least positive element $d$, and then use division with remainder to show no element of $H$ can leave a nonzero remainder modulo $d$.

#theorem("Subgroups of the integers")[
  Every subgroup of the additive group $ZZ$ is either ${0}$ or $d ZZ$ for a unique positive integer $d$.
] <co6-thm-subgroups-of-integers>

#proof[
  The zero subgroup is already of the stated form. If $H$ is nonzero, then it contains a positive integer: for a nonzero $h in H$, either $h$ or its additive inverse is positive. Let $d$ be the least positive element of $H$, which exists by well-ordering (from @co5-thm-strong-induction). Every multiple $d n$ belongs to $H$, so $d ZZ subset.eq H$. For the reverse inclusion, take $h in H$ and divide by $d$ to write $h=q d+r$ with $0<=r<d$. Since $h$ and $q d$ belong to $H$, their difference $r$ belongs to $H$. Minimality of $d$ forces $r=0$, so $h=q d$ lies in $d ZZ$. Hence $H=d ZZ$. The positive generator is unique because it is the least positive element of $H$.
]

== Homomorphisms and Isomorphisms <co6-sec-homomorphisms>

Homomorphisms compare structures on different carriers by preserving their operations; as @co6-thm-hom-preserves shows, inverses in a group force identity preservation automatically, whereas monoids must impose it separately.

#definition("Homomorphism")[
  Let $(G,star)$ and $(H,bullet)$ be semigroups, monoids, or groups. A _homomorphism_ is a function $phi : G -> H$ such that
  $
    forall a,b in G, quad phi(a star b)=phi(a) bullet phi(b).
  $
  When $(G,star,e_G)$ and $(H,bullet,e_H)$ are monoids, we additionally require $phi(e_G)=e_H$. For group homomorphisms, preservation of the identity and inverses follows from preservation of the operation (@co6-thm-hom-preserves).
] <co6-def-homomorphism>

#example("Two homomorphisms and why monoids require identity preservation")[
  On the additive group $(ZZ, +, 0)$, the doubling map $d(n) = 2n$ satisfies $d(m + n) = 2(m + n) = d(m) + d(n)$ and is a group homomorphism; similarly the sign map $(RR^times, times, 1) -> (\{-1, 1\}, times, 1)$ sending $x |-> x / |x|$ preserves products. In a monoid without inverses, however, preserving the binary operation does not force $phi(e_G)=e_H$: on the multiplicative monoid $(ZZ, times, 1)$, the constant map $n |-> 0$ satisfies $phi(a b)=phi(a) phi(b)$ yet sends $1$ to $0 != 1$.
] <co6-ex-hom-examples>

#definition("Kernel")[
  For a group homomorphism $phi:G->H$, the _kernel_ is the set of elements sent to the identity of $H$:
  $"ker" phi={a in G : phi(a)=e_H}.$
] <co6-def-kernel>

#definition("Image")[
  For a function $phi:G->H$, its _image_ is the set of its values:
  $"im" phi={phi(a):a in G} subset.eq H.$
] <co6-def-image>

*Proof strategy.* To show a group homomorphism $phi : G -> H$ preserves the identity, rewrite $phi(e_G) = phi(e_G star e_G) = phi(e_G) bullet phi(e_G)$ and cancel in $H$; then check $phi(a) bullet phi(a^(-1)) = phi(e_G) = e_H$ for inverses, and apply the subgroup criterion (@co6-thm-subgroup-criterion) to $"ker" phi$ and $"im" phi$.

#theorem("Homomorphisms preserve identities and inverses")[
  If $phi:G->H$ is a group homomorphism, then $phi(e_G)=e_H$ and $phi(a^(-1))=phi(a)^(-1)$ for every $a in G$. Moreover, the kernel and image of $phi$ are subgroups of $G$ and $H$, respectively.
] <co6-thm-hom-preserves>

#proof[
  Operation preservation gives $phi(e_G)=phi(e_G star e_G)=phi(e_G) bullet phi(e_G)$. Multiply this equality by $phi(e_G)^(-1)$ in the group $H$ to obtain $phi(e_G)=e_H$. Next,
  $
    phi(a) bullet phi(a^(-1))
    &= phi(a star a^(-1)) \
    &= phi(e_G) \
    &= e_H,
  $
  and the same calculation in the other order shows that $phi(a^(-1))$ is a two-sided inverse of $phi(a)$. Uniqueness of inverses gives $phi(a^(-1))=phi(a)^(-1)$.

  The kernel contains $e_G$. If $a,b$ lie in the kernel, then
  $
    phi(a star b^(-1))
    &= phi(a) bullet phi(b)^(-1) \
    &= e_H bullet e_H \
    &= e_H,
  $
  so the subgroup criterion shows that the kernel is a subgroup. The image contains $e_H=phi(e_G)$. If $phi(a)$ and $phi(b)$ lie in the image, then $phi(a) bullet phi(b)^(-1)=phi(a star b^(-1))$ also lies in the image. The same criterion makes the image a subgroup.
]


#theorem("Images and preimages of subgroups")[
  Let $phi:G->K$ be a group homomorphism. If $H$ is a subgroup of $G$,
  then $phi[H]$ is a subgroup of $K$. If $L$ is a subgroup of $K$, then
  its preimage is
  $
    phi^(-1)[L] = {g in G | phi(g) in L}.
  $
  This preimage is a subgroup of $G$.
] <co6-thm-subgroup-images-preimages>

#proof[
  The image contains $e_K=phi(e_G)$. If $phi(a),phi(b)$ lie in $phi[H]$,
  then
  $
    phi(a) bullet phi(b)^(-1)=phi(a star b^(-1)).
  $
  Since $a star b^(-1) in H$, the displayed value lies in $phi[H]$; the
  subgroup criterion gives the claim. The preimage contains $e_G$ because
  $phi(e_G)=e_K in L$. If $a,b$ lie in the preimage, then
  $
    phi(a star b^(-1))=phi(a) bullet phi(b)^(-1).
  $
  Since $L$ is a subgroup, this value lies in $L$, and the same criterion
  proves that the preimage is a subgroup.
]

For the quotient-by-kernel isomorphism theorem, see
#part-ref(<co3-thm-first-iso>, [the first isomorphism theorem for groups]) in
Part IV.

For a general function or monoid homomorphism, checking the preimage of a single element cannot establish injectivity; in a group, inverses translate every equality $phi(a)=phi(b)$ into $phi(a star b^(-1))=e_H$, reducing injectivity to a single test at $e_H$:

#theorem("The kernel detects injectivity")[
  A group homomorphism $phi:G->H$ is injective if and only if $"ker" phi={e_G}$.
] <co6-thm-kernel-injective>

#proof[
  If $phi$ is injective and $phi(a)=e_H=phi(e_G)$, then $a=e_G$, so the kernel is the singleton containing the identity. Conversely, suppose the kernel is that singleton and $phi(a)=phi(b)$. Then
  $phi(a star b^(-1))=phi(a) bullet phi(b)^(-1)=e_H,$
  so $a star b^(-1)$ belongs to the kernel and equals $e_G$. Multiplying on the right by $b$ gives $a=b$. Therefore $phi$ is injective.
]

#definition("Isomorphism")[
  A group homomorphism $phi : G -> H$ is an _isomorphism_ if it is bijective:
  $
    &forall a, b in G, quad phi(a star b) = phi(a) bullet phi(b), \
    &forall h in H, exists! g in G, quad phi(g) = h.
  $
  Groups $G$ and $H$ are _isomorphic_, written $G tilde.equiv H$, if there exists an isomorphism $phi : G -> H$.
] <co6-def-isomorphism>

An isomorphism has a homomorphic inverse. If $phi:G->H$ is bijective and preserves products, write $y_i=phi(x_i)$. Then
  $
    phi^(-1)(y_1 bullet y_2)
    &= phi^(-1)(phi(x_1 star x_2)) \
    &= x_1 star x_2,
  $
so $phi^(-1)$ preserves products.

#proposition("Homomorphisms compose")[
  If $phi:G->H$ and $psi:H->K$ are group homomorphisms, then $psi compose phi:G->K$ is a group homomorphism. If both maps are isomorphisms, so is their composite.
] <co6-prop-hom-compose>

#proof[
  For $a,b in G$:
  $
    (psi compose phi)(a star b)
    &= psi(phi(a star b)) \
    &= psi(phi(a) bullet phi(b)) \
    &= psi(phi(a)) diamond psi(phi(b)),
  $
  where $star$, $bullet$, and $diamond$ denote the operations on $G$, $H$, and $K$. Thus the composite preserves the operation. A composite of bijections is bijective, so it is an isomorphism when both factors are.
]

#theorem("Isomorphism is an equivalence relation")[
  Isomorphism is reflexive, symmetric, and transitive on groups.
] <co6-thm-isomorphism-equivalence>

#proof[
  The identity map on a group is an isomorphism, proving reflexivity. If $phi:G->H$ is an isomorphism, its inverse is a homomorphism by the preceding calculation and is bijective, so it is an isomorphism $H->G$; this proves symmetry. If $phi:G->H$ and $psi:H->K$ are isomorphisms, their composite is an isomorphism by the preceding proposition; this proves transitivity.
]

A homomorphism need not be bijective; for example, the constant map from any group to the one-element group is a homomorphism and is not injective unless its domain is trivial.

#recall("Quotient sets and well-definedness")[
  From @co3-def-quotient and @co3-thm-quotient-universal: an equivalence relation $approx$ on $A$ forms the quotient $A / approx$, and a rule on classes is well defined precisely when it returns equal outputs on equivalent representatives.
]

#example("Quotient groups modulo n and the doubling isomorphism")[
  Let $n$ be a positive integer. Declare $a$ equivalent to $b$ when $a-b$ is divisible by $n$, and write $[a]$ for the equivalence class of $a$. The set of classes is $ZZ slash n ZZ$, using the equivalence-class and quotient constructions of @co3-def-class and @co3-def-quotient. Define $[a]+[b]=[a+b]$. This is well-defined: replacing $a$ by $a+k n$ and $b$ by $b+l n$ changes the sum by $(k+l) n$, leaving its class unchanged. Under this addition, the quotient forms a group with identity $[0]$ and inverse $[-a]$. The reduction map $q_n:ZZ->ZZ slash n ZZ$, given by $q_n (a)=[a]$, preserves addition, has image all of $ZZ slash n ZZ$, and has kernel $n ZZ$. For $n>1$, it is not injective.

  The doubling map $d:ZZ->2 ZZ$, defined by $d(k)=2 k$, is another useful homomorphism. It preserves addition, is injective, and is surjective onto its codomain, so it is an isomorphism from $(ZZ,+)$ to $(2 ZZ,+)$. Viewed instead as a map $ZZ->ZZ$, it has the same trivial kernel but is not surjective. This distinction shows why the codomain is part of the structure-preserving map.
] <co6-ex-quotient-doubling>

== One Axiom, Many Structures <co6-sec-many-structures>

The group axioms constrain the interaction of an operation, an identity, and inverses, but do not prescribe what the elements look like. Consequently the same equations govern objects as different as functions, matrices, integer residue classes, and symmetries.

#example("Bijections, matrices, residues, and square symmetries")[
  The bijections of a set $X$ form a group under composition. The identity function is the identity element, the inverse bijection is the group inverse, and associativity is inherited from composition of functions. As a second example, the invertible two-by-two real matrices form a group under matrix multiplication. The identity matrix is the group identity, and products remain invertible because $(A B)^(-1)=B^(-1) A^(-1)$. Associativity is the associativity of matrix multiplication. This group is not commutative: the invertible matrices
  $A=mat(1,1;0,1), quad B=mat(1,0;1,1)$
  satisfy $A B=mat(2,1;1,1)$ and $B A=mat(1,1;1,2)$, which are different. Both are invertible: their inverses are $mat(1,-1;0,1)$ and $mat(1,0;-1,1)$, respectively. In this notation, the semicolon separates the two rows of each matrix.

  The residue classes $ZZ slash n ZZ$ constructed above form an additive group for every positive $n$. A square gives a geometric example: its four rotations and four reflections are closed under composition, the identity motion preserves the square, and each motion has an inverse motion; associativity comes from composition of functions on the square.
] <co6-ex-many-groups>

#definition("Group expressions")[
  A group expression is formed recursively from variables and the identity $e$: if $u$ and $v$ are expressions, then so are their product $u star v$ and the inverse $u^(-1)$.
] <co6-def-group-expression>

#theorem("Isomorphisms preserve equations")[
  Let $phi:G->H$ be a group isomorphism. For every group expression $t$ in variables $x_1,dots,x_m$ and every tuple $(a_1,dots,a_m)$ from $G$,
  $phi(t_G (a_1,dots,a_m))=t_H (phi(a_1),dots,phi(a_m)).$
  Consequently, an equation between group expressions holds for every tuple in $G$ if and only if the corresponding equation holds for every tuple in $H$.
] <co6-thm-isomorphism-invariance>

#proof[
  The evaluation identity is proved by induction on the construction of $t$. If $t$ is a variable, it says that the image of that input is the corresponding input. If $t$ is $e$, it is the identity-preservation statement of @co6-thm-hom-preserves. If $t=u star v$, the homomorphism law and the induction hypotheses for $u$ and $v$ give the result. If $t=u^(-1)$, the inverse-preservation statement of @co6-thm-hom-preserves and the induction hypothesis give the result.

  If an equation $s=t$ holds in $G$, applying $phi$ and the evaluation identity proves that it holds in $H$ on the images of all inputs. Since $phi$ is surjective, those images range over every tuple in $H$. Conversely, apply the same argument to the inverse isomorphism $phi^(-1)$. This proves both directions.
]

In particular, commutativity ($a star b=b star a$) is preserved by every isomorphism, so the contrapositive gives a non-isomorphism test: the nonabelian group $S_3$ (@co6-ex-nonabelian) cannot be isomorphic to any abelian group such as $ZZ slash 6 ZZ$.

For example, the four rotations of a square form a subgroup of its symmetries. Mapping the class $[k]$ in $ZZ slash 4 ZZ$ to rotation through $k$ quarter-turns is bijective and takes addition of classes to composition of rotations. It is an isomorphism: the same cyclic group has one description in terms of residues and another in terms of motions.

An algebraic structure can be presented as a tuple consisting of a carrier, specified operations, distinguished elements, and axioms asserting equations among these data. The carrier, operations, and distinguished elements are explicit mathematical data; associativity, identity, and inverse conditions constrain which tuples qualify. In a formal proof assistant, a _structure_ packages the fields and their proofs in a record. A _type class_ is such a structure registered for automatic instance search: a theorem can take an operation satisfying the semigroup fields and then apply to every carrier equipped with those fields. This is an implementation of the tuple viewpoint, not a different algebraic definition. @co7 makes the choice of operation symbols and their arities explicit as a signature, separating the language of a structure from the particular set on which it is interpreted.

#key-idea[
  Packaging a carrier, operations, and equational laws separates semigroups, monoids, and groups cleanly: in a monoid, associativity and a two-sided identity force the identity to be unique (@co6-thm-identity-unique) and force any two-sided inverse that exists to be unique (@co6-thm-inverse-unique), though inverses and cancellation can still fail (for example in $(\{0, 1\}, dot, 1)$, where $0$ has no inverse and $0 dot 0 = 0 dot 1$); in a group, every element has a unique inverse, which implies both left and right cancellation (@co6-prop-cancellation). Substructures reduce to closure via @co6-thm-subgroup-criterion, and *group* homomorphisms reduce injectivity to trivial kernels (@co6-thm-kernel-injective; for general monoids this fails---for instance, $h : (NN, +, 0) -> (\{0, 1\}, max, 0)$ with $h(0) = 0$ and $h(n) = 1$ for $n >= 1$ has trivial kernel $\{0\}$ yet $h(1) = h(2)$), while isomorphisms preserve all equational laws across diverse models. @co7 next separates the formal signature of a structure from any particular carrier, laying the foundation for model semantics.
]

== Exercises <co6-sec-exercises>

#exercise("Read an operation table")[
  On $A={0,1,2}$ define $a star b=max(a,b)$. Write its operation table and determine whether the operation is associative, commutative, and idempotent. Does it have an identity?
] <co6-exer-max-table>

#exercise("Units among the integers")[
  Regard $ZZ$ as a monoid under multiplication. Prove that its invertible elements are exactly $1$ and $-1$.
] <co6-exer-integers-units>

#exercise("Left and right inverses")[
  Let $M$ be a monoid. Suppose $b star a=e$ and $a star c=e$. Prove that $b=c$.
] <co6-exer-two-sided-inverse>

#exercise("An additive subgroup")[
  Use the subgroup criterion to prove that $2 ZZ={2 k:k in ZZ}$ is a subgroup of $(ZZ,+)$.
] <co6-exer-even-subgroup>

#exercise("Reduction modulo n")[
  For $n>1$, prove that the reduction homomorphism $q_n:ZZ->ZZ slash n ZZ$ is surjective and has kernel $n ZZ$. Deduce that it is not injective.
] <co6-exer-reduction-kernel>

#exercise("The opposite group")[
  Let $G$ be a group and let $G^op$ be its opposite group. Prove that $a |-> a^(-1)$ is an isomorphism $G->G^op$.
] <co6-exer-opposite-isomorphism>

#exercise("Units of the endomorphism monoid")[
  For a set $X$, prove that the invertible elements of the endomorphism monoid under composition are exactly the bijections $X->X$.
] <co6-exer-endomorphism-units>