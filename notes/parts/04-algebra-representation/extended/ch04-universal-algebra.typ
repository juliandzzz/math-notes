= Universal Algebra <ext3G>

#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/lean.typ": lean-snippet

Groups, rings and modules appear in Part IV's first three Core chapters, while Structural Synthesis (#part-ref(<co3-unit-synthesis>, [Part V's Structural Synthesis])) compares their
categories, morphisms and universal properties. Their definitions look different, but the proofs
share a pattern. In each setting, the first isomorphism theorem identifies a quotient by the
pairs a map cannot distinguish, and products are built coordinatewise. Likewise, free groups and
free modules arise as left adjoints to forgetful functors. Universal algebra isolates this shared structure
so that the isomorphism, product, and free-algebra theorems are proved once for an arbitrary
functional signature, covering groups, rings, modules, and lattices uniformly.

The data is a *functional signature*: a set of operation symbols, each with an arity, and nothing
else. An algebra for a signature is a nonempty carrier together with one operation of the prescribed
arity for each symbol. The axioms --- associativity, commutativity and distributivity --- are not part of
the signature. They are *identities*, equations between terms, and a class of algebras defined by
identities is a *variety*. Separating operation arities from equational axioms lets one proof
cover all varieties of a given signature.

A functional signature has only operation symbols, each interpreted as a total function of fixed
arity. A first-order signature may also contain relation symbols, and first-order formulas may
quantify, negate and disjoin. The equational fragment has no relation symbols or logical connectives,
and its only quantifiers are the universal quantifiers implicit in an identity. Part I's #part-ref(<co1>, [Chapter 1: Logic and Formal Language]) and #part-ref(<co7>, [Chapter 7: Formal Syntax and Model Semantics]) develop the
larger language; this chapter stays with the equational
fragment and marks the boundary in @ext3G-sec-connections.

The easy inclusion of Birkhoff's theorem ($op("HSP")(K) subset.eq op("Mod")(op("Id")_K)$) is
proved in full. The converse sketch embeds a free term quotient into a product of members of $K$;
@ext3G-sec-connections ties the constructions back to Parts I--IV and Part II's
#note-ref(<extF-order-theory>, [Order Theory note]).

#block[
  #set text(size: 9pt)
  #set par(justify: false)
  #table(
    columns: (1.8fr, 1.3fr, 0.75fr),
    inset: 4.5pt,
    align: (left, left, left),
    table.header([*Topic*], [*Burris--Sankappanavar*], [*In this chapter*]),
    [Algebras, signatures, examples], [Ch. II #("\u{00A7}")1], [#("\u{00A7}")1],
    [Subalgebras and isomorphisms], [Ch. II #("\u{00A7}")2], [#("\u{00A7}")3],
    [Congruences and quotient algebras], [Ch. II #("\u{00A7}")5], [#("\u{00A7}")4],
    [Homomorphisms and isomorphism theorems], [Ch. II #("\u{00A7}")6], [#("\u{00A7}")4],
    [Direct products], [Ch. II #("\u{00A7}")7], [#("\u{00A7}")5],
    [Class operators and varieties], [Ch. II #("\u{00A7}")9], [#("\u{00A7}")7],
    [Terms, term algebras, free algebras], [Ch. II #("\u{00A7}")10], [#("\u{00A7}")2, #("\u{00A7}")6],
    [Identities and Birkhoff's theorem], [Ch. II #("\u{00A7}")11], [#("\u{00A7}")7],
  )
]

== Signatures and algebras <ext3G-sec-signatures>

#recall("Functional signatures")[
  Specializing #part-ref(<ch01-def-language>, [Part I Chapter 1's definition of a signature]) to the case with no relation symbols ($R = emptyset$), a *functional signature* $Sigma$ is a set of *operation symbols* with an arity map $op("ar") : Sigma -> NN$. Symbols of arity $0, 1, 2, n$ are *constants*, *unary*, *binary*, and *$n$-ary*, and we write $Sigma_n = {f in Sigma : op("ar")(f) = n}$; the signature is *finite* if $Sigma$ is finite, and all signatures here are single-sorted.
]

The arity function is part of the data, not a convention attached afterwards. The same symbol may
be binary in one signature and unary in another, and the two signatures have different algebras.
We usually write a finite signature by listing its symbols with their arities, as in
$(dot, ""^(-1), e)$ for the signature of groups, where the arities are $2, 1, 0$ in that order.

#recall([$Sigma$-algebras])[
  By #part-ref(<ch02-def-structure>, [Part I Chapter 7's definition of an $L$-structure]) specialized to a functional signature $Sigma$, a *$Sigma$-algebra* $A$ consists of a nonempty *carrier* set $A$ together with a *fundamental operation* $f^A : A^(op("ar")(f)) -> A$ for each $f in Sigma$ (a constant $f in Sigma_0$ names an element $f^A in A$, since $A^0$ is a singleton). We write $A$ for the carrier and $f$ for $f^A$ when clear, and $bold(A)$ for the pair when distinguishing carrier from structure.
]

Fixing a carrier determines neither the signature nor the interpretation: changing the operations
for a fixed signature changes which maps are homomorphisms, and adding or forgetting operation
symbols changes which terms and identities can be formed.

#example("Groups, monoids and rings")[
  The signature of groups is $(dot, ""^(-1), e)$ with arities $(2, 1, 0)$; a group is a
  $Sigma$-algebra whose operations satisfy the usual identities. Without those identities a
  $Sigma$-algebra is just a set with a binary operation, a unary operation and a distinguished
  element, and need not be a group. The signature of monoids is $(dot, e)$ with arities $(2, 0)$,
  and that of semigroups is $(dot)$ with arity $(2)$. The signature of rings is
  $(+, dot, -, 0, 1)$ with arities $(2, 2, 1, 0, 0)$; commutativity is an identity, not part of
  the signature.
] <ext3G-ex-groups>

#example("Lattices and Boolean algebras")[
  The signature of lattices is $(inter.sq, union.sq)$, both binary. A bounded lattice adds constants $0$ and
  $1$, and a Boolean algebra is usually presented with $(inter.sq, union.sq, op("neg"), 0, 1)$ of arities
  $(2, 2, 1, 0, 0)$; complementation is a fundamental operation, not a defined one. The same
  carrier ${0, 1}$ with $inter.sq = op("min")$ and $union.sq = op("max")$ is a lattice; with the constants
  added it is a bounded lattice; with complementation added it is a Boolean algebra. These are
  three algebras on one carrier, and the terms available in each are different.
] <ext3G-ex-lattices>

#example("Modules, pointed sets and unary algebras")[
  Let $R$ be a ring. The signature of left $R$-modules has a constant $0$, a binary $+$, a unary
  $-$, and one unary symbol $lambda_r$ for each $r in R$, interpreted as scalar multiplication
  $x |-> r x$. The signature is infinite when $R$ is infinite, and the ring elements act as
  operations rather than as elements of the carrier. A pointed set is a $Sigma$-algebra for the
  one-symbol signature with a constant $p$; a unary algebra is a $Sigma$-algebra for a signature
  with a single unary symbol. The empty signature, with no symbols at all, has the nonempty sets
  as its algebras, and its homomorphisms are arbitrary functions.
] <ext3G-ex-modules>

#definition("Reduct and expansion")[
  Let $Sigma subset.eq Sigma'$ be signatures with the same arities on the shared symbols. The
  *$Sigma$-reduct* of a $Sigma'$-algebra $A$ is the $Sigma$-algebra with the same carrier and only
  the operations named in $Sigma$; one also says that $A$ is an *expansion* of its reduct. A class
  of $Sigma$-algebras is a class of reducts when it is described by forgetting operations.
] <ext3G-def-reduct>

Reduction changes which terms exist, hence which identities can be stated. On $ZZ$ and on $NN_(>= 1)$ take the single binary operation of addition. Then $ZZ$ is a
group, while $NN_(>= 1)$ is a subsemigroup of its reduct to the signature $(+)$, with no additive
identity and no inverses. If the class of groups, viewed as algebras for the signature $(+)$, were
defined by a set of identities, then every subalgebra of every member would satisfy those identities,
by @ext3G-lem-identities-preserved. The subsemigroup $NN_(>= 1)$ would then be a group, which it is
not. So the class of groups is not an equational class in the signature $(+)$. The usual group
signature names both inversion and the identity, but the constant is not needed. In the signature
with multiplication and inversion, impose associativity and the identities
$
  x x^(-1) approx y y^(-1), quad x^(-1) x approx x x^(-1), quad
  (x x^(-1)) y approx y, quad y (x x^(-1)) approx y.
$
The common value of $x x^(-1)$ is then a two-sided identity, and $x^(-1)$ is a two-sided inverse.

== Terms and evaluation <ext3G-sec-terms>

#definition("Terms")[
  Let $Sigma$ be a signature and $X$ a set of *variables*, taken disjoint from $Sigma$. The set
  $op("Term")(Sigma, X)$ of *terms* is the smallest set such that
  + $X subset.eq op("Term")(Sigma, X)$, and
  + if $f in Sigma_n$ and $t_1, dots, t_n in op("Term")(Sigma, X)$, then the formal expression
    $f(t_1, dots, t_n)$ belongs to $op("Term")(Sigma, X)$.
  For $n = 0$ the clause gives the symbol $f$ alone, written without parentheses. The *variables
  of* a term are the elements of $X$ occurring in it; a term is *closed* if it has none. When
  $op("Term")(Sigma, X) != emptyset$, the *term algebra* $bold(T)_Sigma (X)$ has this set as
  carrier and operations
  $ f^(bold(T)) (t_1, dots, t_n) = f(t_1, dots, t_n). $
] <ext3G-def-terms>

This generalizes #part-ref(<ch01-def-terms>, [Part I Chapter 1's grammar of first-order terms]) by
allowing an arbitrary variable set $X$ (with no relation symbols) and equipping $op("Term")(Sigma, X)$
with the operations of $bold(T)_Sigma (X)$. Terms are finite trees, and the definition is a least-set definition: nothing is a term that is not
forced by the two clauses. It follows that every term is either a variable or has a unique outer
symbol $f$ and a unique tuple of immediate subterms. This *unique readability* licenses definitions
by recursion on the outer symbol and proofs by structural induction. If $X = emptyset$ and $Sigma_0 = emptyset$, then $op("Term")(Sigma, X) =
emptyset$: no term can be started. In that case there is no term algebra, and free algebras on no
generators will need a separate hypothesis below.

#recall("Term evaluation and term functions")[
  Adapting #part-ref(<ch02-def-term-denotation>, [Part I Chapter 7's definition of term denotation]) to an arbitrary variable set $X$, for a $Sigma$-algebra $A$ and an *assignment* $alpha : X -> A$, the *evaluation* $hat(alpha) : op("Term")(Sigma, X) -> A$ is defined recursively (by #part-ref(<ch01-thm-recursion>, [Part I Chapter 7's recursion theorem])) via $hat(alpha)(x) = alpha(x)$ and $hat(alpha)(f(t_1, dots, t_n)) = f^A (hat(alpha)(t_1), dots, hat(alpha)(t_n))$. For a term $t$ in variables among $x_1, dots, x_n$, the *term function* $t^A : A^n -> A$ is $t^A (a_1, dots, a_n) = hat(alpha)(t)$ where $alpha(x_i) = a_i$.
] <ext3G-def-evaluation>

When the term algebra exists, evaluation is the unique homomorphism from it extending $alpha$;
see @ext3G-thm-term-free. Evaluation depends only on the values assigned to variables occurring
in the term, and it commutes with every homomorphism, extending the term-lifting step of
#part-ref(<co7-thm-iso-invariance>, [Part I Chapter 7's isomorphism-invariance theorem]) from
isomorphisms to arbitrary homomorphisms.

#lemma("Evaluation is natural")[
  Let $h : A -> B$ be a homomorphism of $Sigma$-algebras and $alpha : X -> A$ an assignment.
  Put $beta = h compose alpha$. Then for every $t in op("Term")(Sigma, X)$,
  $ h (hat(alpha)(t)) = hat(beta)(t). $
] <ext3G-lem-natural>

#proof[
  Induct on $t$. For $t = x$ both sides are $h(alpha(x)) = beta(x)$. For
  $t = f(t_1, dots, t_n)$, the definition of a homomorphism and the induction hypothesis give
  $
    h(hat(alpha)(f(t_1, dots, t_n)))
    &= h(f^A (hat(alpha)(t_1), dots, hat(alpha)(t_n))) \
    &= f^B (h (hat(alpha)(t_1)), dots, h (hat(alpha)(t_n))) \
    &= f^B (hat(beta)(t_1), dots, hat(beta)(t_n)),
  $
  which is $hat(beta)(f(t_1, dots, t_n))$. The case of a constant is the nullary clause of the
  homomorphism definition.
] <ext3G-proof-natural>

#definition("Substitution")[
  A *substitution* is a map $sigma : X -> op("Term")(Sigma, Y)$. It extends to a map
  $
    hat(sigma) : op("Term")(Sigma, X) -> op("Term")(Sigma, Y)
  $
  by
  $ hat(sigma)(x) = sigma(x), quad hat(sigma)(f(t_1, dots, t_n)) = f(hat(sigma)(t_1), dots, hat(sigma)(t_n)). $
  We write $t[sigma]$ for $hat(sigma)(t)$ and $t[s_1 slash x_1, dots, s_n slash x_n]$ for the
  simultaneous substitution of $s_i$ for $x_i$.
] <ext3G-def-substitution>

Substitution is composition of term maps, extending single-variable replacement in
#part-ref(<ch01-def-term-operations>, [Part I Chapter 7's definition of term operations]) to
simultaneous substitution across arbitrary variable sets: evaluating $t[sigma]$ under an assignment
$beta : Y -> A$ is evaluating $t$ under the assignment $x |-> hat(beta)(sigma(x))$. This is the
same induction as @ext3G-lem-natural, read with the recursive clauses of $hat(sigma)$ in place of
the operations of an algebra.

#example("A worked evaluation, and why terms are not functions")[
  Take the lattice signature and the chain $C_3 = {0, 1, 2}$ with $inter.sq = op("min")$ and
  $union.sq = op("max")$. Let $t = (x inter.sq (y union.sq z)) union.sq (x inter.sq y)$ and assign $x = 1$, $y = 2$, $z = 0$.
  Reading the tree from the leaves up gives $y union.sq z = 2$, then $x inter.sq 2 = 1$, and $x inter.sq y = 1$, so
  $t^(C_3)(1, 2, 0) = 1 union.sq 1 = 1$. Under $x = 0$, $y = 2$, $z = 1$ the value is $0$, since
  $y union.sq z = 2$, $x inter.sq 2 = 0$ and $x inter.sq y = 0$. The two computations use only the recursion clauses,
  not the shape of the Hasse diagram.

  Now let $M_3$ be the five-element lattice with bottom $0$, top $1$ and three pairwise
  incomparable atoms $a, b, c$. The terms $t$ and $s = (x inter.sq y) union.sq (x inter.sq z)$ define the same
  function on $C_3$, because a chain is distributive. On $M_3$ they differ: at $x = a$, $y = b$,
  $z = c$ one has $t^(M_3) = a inter.sq (b union.sq c) = a inter.sq 1 = a$, while
  $s^(M_3) = (a inter.sq b) union.sq (a inter.sq c) = 0 union.sq 0 = 0$. Two distinct terms, one pair of term functions,
  equal in one algebra and different in another: a term is syntax, and its term function is
  relative to an algebra.
] <ext3G-ex-evaluation>

Because distinct terms can induce the same term function in one algebra ($C_3$) and different term
functions in another ($M_3$), equational axioms must be pairs of formal terms rather than functions.

== Homomorphisms and subalgebras <ext3G-sec-homomorphisms>

#definition("Homomorphism, isomorphism")[
  Let $A$ and $B$ be $Sigma$-algebras. A *homomorphism* $h : A -> B$ is a function of carriers
  such that for every $f in Sigma$ and all $a_1, dots, a_n in A$,
  $ h(f^A (a_1, dots, a_n)) = f^B (h(a_1), dots, h(a_n)). $
  For a constant this reads $h(f^A) = f^B$. A bijective homomorphism is an *isomorphism*, and an
  isomorphism $A -> A$ is an *automorphism*. We write $op("Hom")_Sigma (A, B)$ for the set of
  homomorphisms and $A tilde.equiv B$ for isomorphism.
] <ext3G-def-hom>

This specializes #part-ref(<co7-def-homomorphism>, [Part I Chapter 7's definition of structure homomorphisms])
to functional signatures ($R = emptyset$), subsuming group homomorphisms (@co3-sec-homomorphisms; see also
#part-ref(<co6-def-homomorphism>, [Part I Chapter 6's group-homomorphism definition]) and
#part-ref(<co6-def-isomorphism>, [group-isomorphism definition])), ring homomorphisms
(@co3-def-ring-hom), and $R$-module homomorphisms (@co3-def-kernel-image) as special cases.

The definition has one clause per symbol, and the clause for a constant is not automatic: it says
that the distinguished elements are preserved, not merely that the function is defined there. A
bijection of carriers that preserves every operation is an isomorphism, and its inverse is
automatically a homomorphism: applying $h^(-1)$ to the equation for $h$ and writing $b_i = h(a_i)$
gives the preservation clause for $h^(-1)$. This is a genuine feature of functional signatures: for
a relational structure a bijective homomorphism need not reflect the relation, and for a
topological algebra the inverse need not be continuous. We return to the boundary in
@ext3G-sec-connections.

#recall("Subuniverses and subalgebras")[
  Matching #part-ref(<co6-def-substructure>, [Part I Chapter 6's definition of a substructure]), a subset $S subset.eq A$ of a $Sigma$-algebra $A$ is a *subuniverse* if it is closed under every fundamental operation ($f^A (s_1, dots, s_n) in S$ for $f in Sigma_n$ and $s_i in S$, and $f^A in S$ for $f in Sigma_0$). A *subalgebra* is a *nonempty* subuniverse equipped with the restricted operations. We write $op("Sub")(A)$ for all subuniverses and $op("Sub")^+ (A)$ for all subalgebras, ordered by inclusion.
]

The empty set is a subuniverse exactly when $Sigma$ has no constants, and it is never a subalgebra.
In the chain $C_3$ of @ext3G-ex-evaluation every subset is a
subuniverse, because the minimum and maximum of two elements of a subset of a chain are again in
that subset; there are eight subuniverses and seven subalgebras. The subalgebras ${0}$ and ${2}$
have empty intersection, so $op("Sub")^+ (C_3)$ is not closed under intersections, while
$op("Sub")(C_3)$ is the eight-element Boolean lattice of all subsets. The generated subalgebra is
therefore defined through subuniverses, not through subalgebras.

#definition("Generated subuniverse")[
  Let $A$ be a $Sigma$-algebra and $X subset.eq A$. The *subuniverse generated by* $X$ is
  $ op("Sg")_A (X) = inter.big {S in op("Sub")(A) : X subset.eq S}, $
  the intersection of all subuniverses containing $X$. The family is nonempty because $A$ itself
  is a subuniverse. When $op("Sg")_A (X)$ is nonempty it is the *subalgebra generated by* $X$, and
  we say that $X$ *generates* $A$ when $op("Sg")_A (X) = A$.
] <ext3G-def-generated>

For modules over a ring, this intersection construction specializes to the submodule span of
@co3-def-span.

#proposition("Generation is a closure operator")[
  Let $A$ be a $Sigma$-algebra and $X, Y subset.eq A$.
  + The intersection of any family of subuniverses of $A$ is a subuniverse.
  + $op("Sg")_A (X)$ is the least subuniverse of $A$ containing $X$, and
    $ op("Sg")_A (X) = {t^A (a_1, dots, a_n) : t " a term in " n " variables, " a_1, dots, a_n in X}. $
  + $X subset.eq op("Sg")_A (X)$, $X subset.eq Y$ implies
    $op("Sg")_A (X) subset.eq op("Sg")_A (Y)$, and
    $op("Sg")_A (op("Sg")_A (X)) = op("Sg")_A (X)$. The fixed points are exactly the subuniverses.
  + $op("Sg")_A (X)$ is a subalgebra if and only if it is nonempty, which holds whenever $X$ is
    nonempty or $Sigma$ has a constant. In that case it is the least subalgebra containing $X$.
] <ext3G-prop-generated>

#proof[
  *(1)* Let ${S_i}$ be subuniverses and let
  $
    a_1, dots, a_n in inter.big S_i.
  $
  Each $S_i$ contains all
  $a_j$, hence $f^A (a_1, dots, a_n) in S_i$ for every $i$, so the element lies in the
  intersection; constants lie in every $S_i$. For the empty family the intersection is $A$, which
  is a subuniverse.

  *(2)* The intersection is a subuniverse by (1), contains $X$, and is contained in every
  subuniverse containing $X$, so it is the least one. For the term description, let $T$ be the set
  on the right. Every subuniverse $S$ containing $X$ contains $X$ and is closed under the
  operations, so it contains every $t^A (a_1, dots, a_n)$ by induction on $t$; hence
  $T subset.eq S$ for every such $S$, and therefore $T subset.eq op("Sg")_A (X)$. Conversely
  $T$ contains $X$ (take the term $x$) and is closed under $f$: given elements
  $t_i^A (a_(i 1), dots, a_(i n_i))$ of $T$, rename the variable tuples so that they are disjoint,
  and evaluate the single term $f(t_1, dots, t_n)$ at the concatenated tuple; the result is
  $f^A$ of the given elements. Hence $T$ is a subuniverse containing $X$, so
  $ op("Sg")_A (X) subset.eq T. $

  *(3)* The first two properties are the definition. For idempotence, $op("Sg")_A (X)$ is a
  subuniverse, so it contains the least subuniverse containing itself, which is itself; the
  reverse inclusion is extensivity. A set $S$ is fixed exactly when it is a subuniverse: if
  $op("Sg")_A (S) = S$ then $S$ is an intersection of subuniverses, and conversely a subuniverse
  contains $S$ and is contained in every subuniverse containing $S$.

  *(4)* If $X != emptyset$ then $X subset.eq op("Sg")_A (X)$ is nonempty; if $f in Sigma_0$ then
  $f^A$ lies in every subuniverse, including the intersection. If $X = emptyset$ and there is no
  constant, then $emptyset$ is a subuniverse, so $op("Sg")_A (emptyset) = emptyset$. When
  nonempty, the generated subuniverse is a subalgebra, and every subalgebra containing $X$ is a
  subuniverse containing $X$, so it contains $op("Sg")_A (X)$.
] <ext3G-proof-generated>

This extends single-operation closure
(#part-ref(<co6-def-operation>, [Part I Chapter 6's closure definition])) and the unary-rule
least-set theorem (#part-ref(<co2-def-closure>, [Part I Chapter 2's rule-closure definition])
and #part-ref(<co2-thm-closure-minimal>, [least-admissible-set theorem])) to arbitrary signatures
and generator sets, adding the term description and closure-operator laws.

#corollary("Homomorphisms agree on generators")[
  Let $A = op("Sg")_A (X)$ and let $h, k : A -> B$ be homomorphisms with $h(x) = k(x)$ for every
  $x in X$. Then $h = k$.
] <ext3G-cor-agreement>

#proof[
  The set ${a in A : h(a) = k(a)}$ contains $X$ and is a subuniverse: it is closed under every
  operation because $h$ and $k$ are homomorphisms and the two values agree on the arguments.
  Since $X$ generates $A$, the set is all of $A$.
] <ext3G-proof-agreement>

The corollary supplies the uniqueness half of the free-algebra universal properties in this
chapter, generalizing the uniqueness clause of
#part-ref(<co6-thm-free-monoid>, [Part I Chapter 6's free-monoid property]) from words to any
algebra generated by a subset $X$. In particular, an endomorphism fixing the generators pointwise
is the identity. The generated subalgebra itself has a universal property: generation is left
adjoint to inclusion. In the Lean module, `generated_le` and `subset_generated` give this property
for arbitrary signatures; `adjoin_le_iff` and `subset_adjoin` give the $R$-algebra instance.

== Congruences and quotients <ext3G-sec-congruences>

#definition("Congruence")[
  Let $A$ be a $Sigma$-algebra. An equivalence relation $theta$ on $A$ is a *congruence* if it is
  compatible with every fundamental operation: whenever $a_i theta b_i$ for $1 <= i <= n$, then
  $ f^A (a_1, dots, a_n) theta f^A (b_1, dots, b_n). $
  We write $op("Con")(A)$ for the set of congruences on $A$, ordered by inclusion, and $Delta_A$
  and $nabla_A$ for the diagonal and the universal relation.
] <ext3G-def-congruence>

Compatibility is the exact well-definedness condition for each $f^A$ to descend to equivalence
classes independent of representatives; for nullary constants it holds vacuously, while each
constant still marks a distinguished class $[f^A]$ in the quotient.

#definition("Quotient algebra")[
  Let $theta in op("Con")(A)$. The *quotient algebra* $A slash theta$ has carrier the set
  $A slash theta$ of equivalence classes and operations
  $ f^(A slash theta) ([a_1], dots, [a_n]) = [f^A (a_1, dots, a_n)]. $
  The *natural map* $pi_theta : A -> A slash theta$, $a |-> [a]$, is a surjective homomorphism,
  and $ker pi_theta = theta$.
] <ext3G-def-quotient>

This equips the quotient set and canonical map of
#part-ref(<co3-def-quotient>, [Part I Chapter 3's quotient construction]) with signature
operations via congruence compatibility, subsuming quotient groups (@co3-def-quotient-group),
quotient rings (@co3-def-quotient-ring), and quotient modules (@co3-def-module-quotient).

#theorem("The kernel of a homomorphism is a congruence")[
  Let $h : A -> B$ be a homomorphism of $Sigma$-algebras and
  $ op("ker") h = {(a, b) in A times A : h(a) = h(b)}. $ Then $op("ker") h$ is a congruence on
  $A$. Moreover $h$ is injective if and only if $op("ker") h = Delta_A$.
] <ext3G-thm-kernel>

#proof[
  The relation is reflexive, symmetric and transitive because equality is. For compatibility,
  suppose $a_i op("ker") h b_i$ for all $i$. Then
  $
    h(f^A (a_1, dots, a_n)) &= f^B (h(a_1), dots, h(a_n)) \
      &= f^B (h(b_1), dots, h(b_n)) = h(f^A (b_1, dots, b_n)),
  $
  so $f^A (a_1, dots, a_n) op("ker") h f^A (b_1, dots, b_n)$. The last sentence is immediate from
  the definition of injectivity.
] <ext3G-proof-kernel>

Here the kernel is a congruence relation on $A$ rather than an identity fiber
(#part-ref(<co6-def-kernel>, [Part I Chapter 6's group-kernel definition])), generalizing the
injectivity and normality criterion of @co3-lem-kernel to arbitrary functional signatures. The
Core first isomorphism theorems for groups, rings, and modules appear at @co3-thm-first-iso,
@co3-thm-first-iso-ring, and @co3-thm-first-iso-modules.

#theorem("First isomorphism theorem")[
  Let $h : A -> B$ be a homomorphism of $Sigma$-algebras, and let $op("im") h$ be the subalgebra
  of $B$ with carrier $h(A)$. Then
  $ A slash op("ker") h tilde.equiv op("im") h, $
  by the map $Phi([a]) = h(a)$.
] <ext3G-thm-first-iso>

#proof[
  Let $theta = op("ker") h$. *Well defined and injective.* If $[a] = [b]$ then $h(a) = h(b)$ by
  the definition of $theta$, so $Phi$ is a function; conversely $Phi([a]) = Phi([b])$ gives
  $a theta b$, hence $[a] = [b]$. *Surjective.* Every element of $op("im") h$ is $h(a)$ for some
  $a$, so it is $Phi([a])$. *A homomorphism.* For every $f in Sigma_n$,
  $
    Phi(f^(A slash theta)([a_1], dots, [a_n]))
    &= Phi([f^A (a_1, dots, a_n)]) \
    &= h(f^A (a_1, dots, a_n)) \
    &= f^B (h(a_1), dots, h(a_n)) \
    &= f^(op("im") h) (Phi([a_1]), dots, Phi([a_n])).
  $
  Constants are preserved for the same reason: $Phi([f^A]) = h(f^A) = f^B$. Hence $Phi$ is a
  bijective homomorphism, and by the remark after @ext3G-def-hom its inverse is a homomorphism.
] <ext3G-proof-first-iso>

#corollary("Homomorphism theorem")[
  A homomorphism $h : A -> B$ factors as the composite of the natural map, the isomorphism of
  @ext3G-thm-first-iso and the inclusion:
  $ pi : A arrow.r.twohead A slash op("ker") h, quad Phi : A slash op("ker") h tilde.equiv op("im") h, quad i : op("im") h arrow.r.hook B, quad h = i compose Phi compose pi. $
  Consequently, if $h$ is surjective, then $B tilde.equiv A slash op("ker") h$.
] <ext3G-cor-homomorphism>

This makes explicit the canonical quotient--image--inclusion factorization underlying the concrete
isomorphism theorems for groups (@co3-thm-first-iso) and rings (@co3-thm-first-iso-ring).

#proposition("The congruence lattice")[
  For every $Sigma$-algebra $A$, the set $op("Con")(A)$ is a complete lattice under inclusion:
  the meet of a family is its intersection, and the join is the congruence generated by the union.
  Arbitrary intersections of congruences are congruences. The lattice is algebraic, and its
  compact elements are the finitely generated congruences.
] <ext3G-prop-con-lattice>

The meet statement follows as in @ext3G-prop-generated; the join is the intersection of congruences containing the union. We use only meet and order; completeness and algebraicity are cited, not proved.
#reference-note[Burris and Sankappanavar, *A Course in Universal Algebra*, Ch. II #("\u{00A7}")5, develops the congruence lattice and its algebraicity; that assertion is cited here, not proved.]

#example("The three-element chain in full")[
  Let $C_3 = {0, 1, 2}$ be the chain $0 < 1 < 2$ as a lattice. Every subset is a subuniverse, so
  there are seven subalgebras: ${0}$, ${1}$, ${2}$, ${0,1}$, ${0,2}$, ${1,2}$ and $C_3$. The
  empty set is a subuniverse but not a subalgebra.

  The five equivalence relations on a three-element set are
  $Delta$, $nabla$, $theta_1 = {{0,1},{2}}$, $theta_2 = {{0},{1,2}}$ and
  $theta_3 = {{0,2},{1}}$. The first four are congruences. For $theta_1$, the block of the minimum
  and maximum is determined by the operand blocks. If both operands are in the same block, both
  outputs stay there. If one operand is in ${0,1}$ and the other is $2$, the minimum is in
  ${0,1}$ and the maximum is $2$. The verification for $theta_2$ is symmetric. The relation
  $theta_3$ fails: $0 theta_3 2$ and $1 theta_3 1$, but
  $0 inter.sq 1 = 0$ is not $theta_3$-equivalent to $2 inter.sq 1 = 1$. Hence
  $op("Con")(C_3) = {Delta, theta_1, theta_2, nabla}$, a four-element lattice with
  $theta_1 inter.sq theta_2 = Delta$ and $theta_1 union.sq theta_2 = nabla$: the diamond, which is the
  Boolean lattice on two generators.

  The quotients are $C_3 slash Delta tilde.equiv C_3$, $C_3 slash theta_1 tilde.equiv C_2$,
  $C_3 slash theta_2 tilde.equiv C_2$, and $C_3 slash nabla$ the one-element lattice. The two
  two-element quotients are the two ways of collapsing an interval of length two; the congruence
  $theta_3$ would collapse the two ends and leave the middle, and the failure above is exactly the
  failure of the collapsed relation to be a lattice congruence.
] <ext3G-ex-chain>

#example([Congruences of $S_3$])[
  In a group, congruences correspond to normal subgroups: for $N lt.closed.eq G$, the relation
  $a theta_N b$ iff $a b^(-1) in N$ is a congruence, every congruence arises from the normal
  subgroup $[e]$, and $G slash theta_N tilde.equiv G slash N$. The symmetric group $S_3$ has exactly
  three normal subgroups, ${e}$, $A_3$ and $S_3$. Hence $op("Con")(S_3)$ has three elements:
  $Delta$, the relation whose classes are $A_3$ and the three transpositions, and $nabla$. The
  corresponding quotients are $S_3$, $C_2$ and the trivial group. This is the universal-algebraic
  content of the group-theoretic first isomorphism theorem; the same computation for rings uses
  ideals, and for modules uses submodules.
] <ext3G-ex-groups-quotient>

#example("A relation compatible with one operation but not another")[
  On $ZZ$, define $a tilde b$ iff $(a = 0 <=> b = 0)$. This is an equivalence relation with two
  classes: the singleton ${0}$ and the nonzero integers.

  It is compatible with multiplication. If $a tilde b$ and $c tilde d$, then, since $ZZ$ has no
  zero divisors,
  $ a c = 0 <=> (a = 0 or c = 0) <=> (b = 0 or d = 0) <=> b d = 0. $
  Thus $a c tilde b d$. It is not compatible with addition: $1 tilde -1$ and $1 tilde 1$, but
  $1 + 1 = 2$ is not equivalent to $-1 + 1 = 0$. Thus the relation is a congruence for
  $(ZZ, dot)$ but not for $(ZZ, +)$: compatibility is relative to the signature, not to the carrier.
] <ext3G-ex-not-congruence>

The Lean module states the first isomorphism theorem for monoids in congruence form. Mathlib's
`Con` is the type of congruence relations on a type with operations, `Con.ker f` is the kernel
congruence of a monoid homomorphism `f : M ->* P`, `(Con.ker f).Quotient` is the quotient monoid,
and `MonoidHom.mrange f` is the range, a submonoid of `P`. The declaration `quotient_ker_range`
is the isomorphism $(op("ker") f).op("Quotient") tilde.eq* op("mrange") f$ obtained from
`Con.quotientKerEquivRange`.

#lean-source("/lean/AlgebraAndRepresentation/UniversalAlgebra.lean", "p5-ua-quotient")
#lean-snippet("/lean/AlgebraAndRepresentation/UniversalAlgebra.lean", "p5-ua-quotient")

The displayed statement is a monoid instance of @ext3G-thm-first-iso using Mathlib's `Con`.
The same Lean module separately defines `Signature`, `SigmaAlgebra` and `Congruence`;
its `first_isomorphism` proves the theorem for these general signatures.

== Products and constructions <ext3G-sec-products>

#definition("Direct product")[
  Let ${A_i}_(i in I)$ be a family of $Sigma$-algebras. The *direct product*
  $product_(i in I) A_i$ has carrier the set of functions
  $
    a : I -> union.big_(i in I) A_i
  $
  with
  $a(i) in A_i$ for every $i$, and operations defined coordinatewise:
  $ f^(product A_i) (a_1, dots, a_n)(i) = f^(A_i) (a_1 (i), dots, a_n (i)). $
  The *projections* $pi_j : product_i A_i -> A_j$ are the homomorphisms $a |-> a(j)$. For $I =
  emptyset$ the product is the one-element algebra, the terminal object of the category of
  $Sigma$-algebras.
] <ext3G-def-product>

This equips the indexed Cartesian product of sets
(#part-ref(<co2-def-product>, [Part I Chapter 2's product definition])) with coordinatewise
operations so that it realizes the categorical product
(#part-ref(<co2-def-categorical-product>, [Part II Chapter 3's product definition])) in the
category of $Sigma$-algebras. The carrier of a product of nonempty sets is a set of choice
functions, and that it is nonempty is the axiom of choice, which we use. The product over the
empty index is the one-element algebra, which is one reason an algebra is required only to be
nonempty.

#theorem("Universal property of the product")[
  Let ${A_i}_(i in I)$ be $Sigma$-algebras, $P = product_i A_i$, and let $f_i : B -> A_i$ be
  homomorphisms. There is a unique homomorphism $f : B -> P$ with $pi_i compose f = f_i$ for every
  $i$.
] <ext3G-thm-product-up>

#proof[
  Define $f(b)(i) = f_i (b)$. This is a function $B -> P$ because each $f_i (b)$ lies in $A_i$.
  For $g in Sigma_n$ and $b_1, dots, b_n in B$, the $i$-th coordinate of $f(g^B (b_1, dots, b_n))$
  is
  $
    f_i (g^B (b_1, dots, b_n)) = g^(A_i) (f_i (b_1), dots, f_i (b_n)),
  $
  which is the $i$-th
  coordinate of $g^P (f(b_1), dots, f(b_n))$; constants are treated by the same coordinate
  computation. So $f$ is a homomorphism, and $pi_i (f(b)) = f_i (b)$ by construction. If $f'$ is
  another such homomorphism, then $f'(b)(i) = pi_i (f'(b)) = f_i (b) = f(b)(i)$ for every $i$,
  so $f' = f$.
] <ext3G-proof-product-up>

This lifts the mediating-map property of sets
(#part-ref(<co4-prop-product-universal>, [Part I Chapter 4's universal property of products])) to
arbitrary $Sigma$-algebras, recovering constructions such as the product ring
(@co3-thm-product-ring) uniformly across signatures.

#example("Products of lattices and groups")[
  The product of the two-element chain $C_2$ and the three-element chain $C_3$ is a six-element
  lattice under coordinatewise minimum and maximum. It is not a chain: $(1, 0)$ and $(0, 1)$ are
  incomparable. The product of two groups is a group under coordinatewise multiplication, with
  coordinatewise identity and inverse, and the projections are group homomorphisms. The product of
  two $R$-modules is an $R$-module with coordinatewise addition and scalar multiplication. In each
  case the universal property of @ext3G-thm-product-up is the same statement, and the proof above did
  not use any axiom of the theory beyond the signature.
] <ext3G-ex-product>

#definition("Subdirect product")[
  A *subdirect product* of a nonempty family ${A_i}_(i in I)$ is a subalgebra $B subset.eq product_i A_i$
  such that every projection $pi_i |_B : B -> A_i$ is surjective; a *subdirect representation*
  of $A$ is an isomorphism from $A$ onto such a $B$. An algebra is *subdirectly irreducible* if
  every subdirect representation of it has at least one coordinate projection restricted to the
  represented copy of $A$ that is an isomorphism. It is *finitely subdirectly irreducible* if this
  condition is required only for representations with finitely many factors. For a nontrivial algebra,
  subdirect irreducibility is equivalent to its congruence lattice having a least nonzero congruence,
  called its *monolith*. Finite subdirect irreducibility is equivalent to the intersection of any two
  nonzero congruences being nonzero; it agrees with subdirect irreducibility when the algebra is finite,
  but can be weaker for infinite algebras.
] <ext3G-def-subdirect>

#example("A subdirect product that is not a product")[
  In $C_2 times C_2$ let $S = {(0,0), (1,0), (1,1)}$. The set is closed under coordinatewise
  minimum and maximum: the three pairs form a chain $(0,0) < (1,0) < (1,1)$, and a chain is
  closed under both operations. Both projections are surjective, since the first coordinates
  include $0$ and $1$ and the second coordinates do too. So $S$ is a subdirect product of two
  copies of $C_2$. It is not a direct product: it has three elements, while $C_2 times C_2$ has
  four. The algebra $S$ is isomorphic to $C_3$, so $C_3$ is a subdirect product of two copies of
  $C_2$ without being their product. This is the simplest example of the subdirect representation
  theory that Birkhoff's theorem uses. Neither factor projection is an isomorphism, so $C_3$ is
  not subdirectly irreducible. By contrast, the diagonal embedding $A -> A times A$,
  $a |-> (a,a)$, is a subdirect representation for every nontrivial algebra $A$ and both
  projections restrict to isomorphisms; merely being isomorphic to some subdirect product of two
  nontrivial algebras therefore cannot define subdirect irreducibility.
]

For a subdirect representation, the kernels of the coordinate projections, pulled back to $A$,
intersect in $Delta_A$. If there is a least nonzero congruence $mu$, not all these kernels can be
nonzero, since every nonzero kernel would contain $mu$; hence one kernel is $Delta_A$, and that
projection is already surjective and is therefore an isomorphism. Conversely, if a nontrivial algebra
has no least nonzero congruence, its nonzero proper congruences are a nonempty family with intersection
$Delta_A$ (a nonzero intersection would itself be least). The quotient maps by all of them give a
subdirect representation into nontrivial quotients, and none of its coordinate projections is an
isomorphism. This is why the general condition must allow representations with arbitrarily many factors.

The definition of a variety in @ext3G-def-variety below builds in closure under products; the
substantive statement that a product satisfies the identities of its factors is
@ext3G-lem-identities-preserved.

== Free algebras <ext3G-sec-free>

#definition("Free algebra")[
  Let $K$ be a class of $Sigma$-algebras and $X$ a set. A *free algebra on $X$ for $K$* is a pair
  $(F, eta)$ with $F in K$ and a map $eta : X -> F$ such that $F = op("Sg")_F (eta(X))$ and, for
  every $A in K$ and every map $f : X -> A$, there is a unique homomorphism
  $overline(f) : F -> A$ with $overline(f) compose eta = f$. The map $eta$ is the *insertion of
  generators*; its image is a set of *free generators*.
] <ext3G-def-free>

The insertion need not be injective. If $K$ is the variety of algebras satisfying $x approx y$,
then every member is trivial and the free algebra on any nonempty $X$ is the one-element algebra,
so all generators are identified. In the varieties of groups, rings and lattices the insertion is
injective (just as for words in
#part-ref(<co6-thm-free-monoid>, [Part I Chapter 6's free-monoid theorem])), but that is a
theorem about those varieties, not a clause of the definition. In @ext3G-def-free, requiring
that every $f : X -> A$ admit a *unique* extending homomorphism
$overline(f) : F -> A$ already determines $(F, eta)$ up to unique isomorphism: given two such
pairs $(F, eta)$ and $(F', eta')$, the unique extensions $phi : F -> F'$ of $eta'$ and
$psi : F' -> F$ of $eta$ satisfy $(psi compose phi) compose eta = eta = id_F compose eta$ and
$(phi compose psi) compose eta' = eta' = id_(F') compose eta'$, so uniqueness forces
$psi compose phi = id_F$ and $phi compose psi = id_(F')$. Moreover, whenever the generated
subalgebra $S = op("Sg")_F (eta(X))$ is nonempty and lies in $K$ (for example, in any variety
when $X != emptyset$ or $Sigma_0 != emptyset$), uniqueness also forces $F = S$: applying
uniqueness to $j compose overline(eta)_S$ and $id_F$, where $j : S arrow.r.hook F$ is the
inclusion and $overline(eta)_S : F -> S$ extends $eta : X -> S$, gives
$j compose overline(eta)_S = id_F$ so $j$ is surjective. By contrast, requiring only *existence*
of an extension (dropping both uniqueness and generation) guarantees only homomorphisms in both
directions preserving $eta$, not even equivalence up to retract: in the variety of groups with a
one-element set $X$, both $ZZ times C_2$ and $ZZ times C_3$ with $eta(x) = (1, 0)$ admit extending
homomorphisms (via projection onto $ZZ$), yet neither is a retract of the other because each has
torsion of a prime order absent from the other. If a genuine free object $(F, eta)$ exists in $K$,
however, uniqueness on $F$ makes $(F, eta)$ a retract of every such existence-only candidate;
conversely, adding $F = op("Sg")_F (eta(X))$ makes uniqueness automatic from existence by
@ext3G-cor-agreement.

#recall("The term algebra is absolutely free")[
  Let $Sigma$ be a signature and $X$ a set with $X != emptyset$ or $Sigma_0 != emptyset$ (ensuring a nonempty carrier), with inclusion $iota : X -> op("Term")(Sigma, X)$. Because terms are freely generated by $X$ and the operations of $Sigma$ (#part-ref(<ch01-thm-unique-readability>, [Part I Chapter 7's unique readability theorem])), $X$ generates $bold(T)_Sigma (X)$ and #part-ref(<ch01-thm-recursion>, [Part I Chapter 7's recursion theorem]) yields, for any $Sigma$-algebra $A$ and map $f : X -> A$, a unique homomorphism $hat(f) : bold(T)_Sigma (X) -> A$ --- namely the evaluation of @ext3G-def-evaluation --- with $hat(f) compose iota = f$. Thus $(bold(T)_Sigma (X), iota)$ is free on $X$ for all $Sigma$-algebras.
] <ext3G-thm-term-free>

#theorem("Free algebras in a variety")[
  Let $V$ be a nonempty variety of $Sigma$-algebras, let $X$ be a set with
  $op("Term")(Sigma, X) != emptyset$, and let
  $ theta_X = {(s, t) in op("Term")(Sigma, X)^2 : V models s approx t}. $
  Then $theta_X$ is a congruence on the term algebra, and
  $(bold(T)_Sigma (X) slash theta_X, eta)$ with $eta(x) = [x]$ is free on $X$ for $V$.
] <ext3G-thm-free-variety>

#proof[
  We check that $theta_X$ is a congruence, embed the quotient into a product of members of $V$,
  and factor evaluation homomorphisms through the quotient.

  *Congruence.* Reflexivity, symmetry and transitivity hold because equality in every member of $V$
  is an equivalence relation. If $s_i theta_X t_i$ for $1 <= i <= n$, then for every $A in V$ and
  every assignment the values of $s_i$ and $t_i$ agree, so the values of $f(s_1, dots, s_n)$ and
  $f(t_1, dots, t_n)$ agree; hence $f(s) theta_X f(t)$.

  *Product embedding and membership.* Put $T = bold(T)_Sigma (X)$. The embedding argument works
  for any nonempty class $K$, without a closure assumption. For such $K$, equality of term values
  under all assignments in members of $K$ is the intersection of the kernels of all evaluation
  homomorphisms into members of $K$. The realized kernels form a set $D subset.eq op("Con")(T)$.
  This set is nonempty: choose any algebra in $K$ and assign every variable to one of its elements.
  For each kernel, restrict the witnesses to those of least set-theoretic rank if $K$ is a proper
  class, so the available witnesses for that kernel form a set. By choice, select one evaluation
  $h_kappa : T -> A_kappa$ into a member of $K$ with kernel $kappa$ for each $kappa in D$.
  The map
  $ [t] |-> (h_kappa (t))_(kappa in D) $
  is a well-defined homomorphism $T slash (inter.big D) -> product_(kappa in D) A_kappa$. It is
  injective because equality in every coordinate is exactly membership in $inter.big D$. Taking
  $K = V$ gives $inter.big D = theta_X$, so $T slash theta_X$ belongs to $V$ by closure under
  products and subalgebras up to isomorphism.

  *Universal property.* Let $A in V$ and $f : X -> A$. The evaluation $hat(f) : bold(T)_Sigma (X)
  -> A$ is a homomorphism. If $s theta_X t$, then $V models s approx t$, so $A models s approx t$
  and $hat(f)(s) = hat(f)(t)$; therefore $hat(f)$ factors through the quotient, giving a
  homomorphism $overline(f) : bold(T)_Sigma (X) slash theta_X -> A$ with
  $overline(f)([t]) = hat(f)(t)$. On generators, $overline(f)(eta(x)) = hat(f)(x) = f(x)$.
  Uniqueness follows from @ext3G-cor-agreement, since the classes $eta(x)$ generate the quotient.
  Finally $eta(X)$ generates the quotient because $X$ generates the term algebra and the natural
  map is surjective. So the quotient is free.
] <ext3G-proof-free-variety>

#recall("Uniqueness of free algebras")[
  For a fixed class $K$ and set $X$, a free algebra $(F, eta)$ on $X$ in $K$ is initial among pairs $(A, f : X -> A)$ with $A in K$ (equivalently, it represents $A |-> op("Hom")_"Set" (X, U A)$ on $K$). Hence any two free algebras $(F, eta)$ and $(F', eta')$ on $X$ for $K$ admit a unique isomorphism $h : F -> F'$ with $h compose eta = eta'$, by #part-ref(<co2-prop-initial-terminal-unique>, [Part II Chapter 1's uniqueness of initial objects]) and #part-ref(<co2-thm-representing-unique>, [Part II Chapter 3's uniqueness of representing objects]) (and, for the functorial adjunction on a variety, #part-ref(<co2-thm-adjoint-unique>, [Part II Chapter 5's uniqueness of adjoints])).
]

#proposition("The free-forgetful adjunction")[
  Let $C_Sigma$ be the full subcategory of $op("Set")$ on the sets $X$ for which $op("Term")(Sigma, X) != emptyset$. Let $V$ be a variety and, for each $X in C_Sigma$, let
  $op("Free") X = bold(T)_Sigma (X) slash theta_X$ be the free algebra of
  @ext3G-thm-free-variety. Then $op("Free")$ extends to a functor $C_Sigma -> V$ left adjoint to
  the restricted forgetful functor $U : V -> C_Sigma$: for every $A in V$ there is a bijection
  $ op("Hom")_V (op("Free") X, A) tilde.equiv op("Hom")_(C_Sigma)(X, U A), quad h |-> U h compose eta, $
  natural in $X$ and $A$. If $Sigma$ has a constant then $C_Sigma = op("Set")$; otherwise its objects are the nonempty sets.
] <ext3G-prop-adjunction>

#proof[
  The inverse sends $f : X -> A$ to the unique extension $overline(f)$ of
  @ext3G-thm-free-variety. The two composites are identities by uniqueness of extensions: from $h$
  one recovers $U h compose eta$, whose extension is $h$; from $f$ one recovers $overline(f)$, and
  its restriction to generators is $f$. For naturality in $A$, let $g : A -> B$; then
  $g compose overline(f)$ is a homomorphism extending $g compose f$, so it equals
  $overline(g compose f)$ by uniqueness. For naturality in $X$, let $sigma : X -> Y$; the
  homomorphism $overline(f) compose op("Free")(sigma)$ extends $f compose sigma$, so it equals
  $overline(f compose sigma)$. The functor laws for $op("Free")$ follow from the same uniqueness:
  both sides of each law agree on generators.
] <ext3G-proof-adjunction>

This realizes the free--forgetful adjunction
(#part-ref(<co2-def-adjunction>, [Part II Chapter 5's definition of an adjunction]) and
#part-ref(<co3-def-syn-adjunction>, [Part V's free--forgetful adjunction schema])) concretely for
any variety $V$, subject to the domain restriction $C_Sigma$ when $Sigma_0 = emptyset$.

#example("Free monoids, groups and modules")[
  The free monoid on $X$ is $(X^*, "concatenation", epsilon)$, the monoid of finite words, with
  $eta(x)$ the one-letter word. On one generator $x$ the elements are the words $x^n$ for
  $n in NN$, with $x^m x^n = x^(m+n)$; two words $x^m$ and $x^n$ are equivalent exactly when
  $m = n$, because $(NN, +, 0)$ separates them. The map $[x^n] |-> n$ is an isomorphism onto
  $(NN, +, 0)$ sending the generator to $1$. This is the computation behind the slogan that the
  free monoid on one generator is $NN$.

  The free group on $X$ is the group of reduced words in $X union X^(-1)$, with cancellation of
  adjacent inverse pairs; on one generator it is $ZZ$. The free $R$-module on $X$ is the direct
  sum $R^((X))$ of copies of $R$, with $eta(x)$ the standard basis vector. The same construction
  applied to lattices gives the free lattice, which we do not compute here; for nonempty $X$, the
  free semilattice on $X$ is the set of nonempty finite subsets of $X$ under union, used in
  @ext3G-exer-free.
] <ext3G-ex-free>

The Lean module contains a semiring-instance of the universal property for $R$-algebras, with
$R$ a commutative semiring and target $A$ a semiring. Its signature has $0, 1, +, dot$ and scalar
multiplication by each $r in R$; it has no negation operation, matching the source assumptions
`[CommSemiring R] [Semiring A] [Algebra R A]`. `FreeAlgebra R X` is the free $R$-algebra on
`X`, `FreeAlgebra.iota R : X -> FreeAlgebra R X` is the insertion of generators, and
`FreeAlgebra.lift R f : FreeAlgebra R X ->\u{2090}[R] A` is the homomorphism extending `f : X -> A`.
The first declaration is the evaluation equation on a generator; the second is the uniqueness form
of the universal property: a homomorphism out of the free algebra is determined by its values on
the generators.

#lean-source("/lean/AlgebraAndRepresentation/UniversalAlgebra.lean", "p5-ua-free")
#lean-snippet("/lean/AlgebraAndRepresentation/UniversalAlgebra.lean", "p5-ua-free")

The declaration `free_lift_unique` states
  $
    (forall x, g (op("\u{03B9}") x) = f x) arrow.l.r.double g = op("lift") f,
  $
  the uniqueness clause of @ext3G-def-free for this signature. Separately, `term_algebra_is_free`
  in the same module proves @ext3G-thm-term-free for a general functional signature.

== Identities, varieties and Birkhoff's theorem <ext3G-sec-varieties>

#recall("Identities and equational satisfaction")[
  Specializing #part-ref(<ch02-def-satisfies>, [Part I Chapter 7's definition of Tarski satisfaction]) to universally quantified equations, an *identity* over a variable set $X$ is a pair $(s, t) in op("Term")(Sigma, X)^2$, written $s approx t$. Writing $s^A (alpha) := hat(alpha)(s)$, an algebra $A$ *satisfies* $s approx t$ ($A models s approx t$) if $s^A (alpha) = t^A (alpha)$ for every assignment $alpha : X -> A$, and a class $K$ satisfies it ($K models s approx t$) if every member does. We put $op("Id")_K (X) = {s approx t : K models s approx t}$ (abbreviated $op("Id")_K$ when $X$ is fixed countably infinite, as each identity uses only finitely many variables), and write $op("Mod")(Phi)$ for the class of $Sigma$-algebras satisfying every identity in $Phi$.
]

An identity is not a first-order formula with free variables: it is the universal closure of an
equation, and its semantics quantifies over all assignments. In particular there is no negation,
conjunction or existential quantifier inside it. This is why the preservation lemma below is short:
one checks each of the three constructions directly, and none of them can turn an equation into a
non-equation.

#definition("Class operators and varieties")[
  For a class $K$ of $Sigma$-algebras, let
  + $op("I")(K)$ be the class of algebras isomorphic to a member of $K$;
  + $op("S")(K)$ be the class of algebras isomorphic to subalgebras of members of $K$;
  + $op("H")(K)$ be the class of homomorphic images of members of $K$;
  + $op("P")(K)$ be the class of direct products of nonempty families of members of $K$.
  A *variety* is a nonempty class $K$ with $op("H")(K) subset.eq K$, $op("S")(K) subset.eq K$ and
  $op("P")(K) subset.eq K$. The *variety generated by* $K$, written $op("V")(K)$, is the intersection
  of all varieties containing $K$. The class of all $Sigma$-algebras is one such variety. Each
  variety contains a fixed one-element $Sigma$-algebra, as a homomorphic image of any of its members.
  Thus the intersection is nonempty and inherits all three closure properties.
] <ext3G-def-variety>

#example("Varieties and non-varieties")[
  Groups, monoids, semigroups, rings, left $R$-modules, lattices and Boolean algebras are varieties
  in their usual signatures. The class of fields is not: $ZZ$ is a subalgebra of $QQ$ in the ring
  signature, and $ZZ$ is not a field, so $op("S")$ fails. Integral domains are not: the quotient
  map $ZZ -> ZZ \/ 6 ZZ$ is a surjective ring homomorphism and $ZZ \/ 6 ZZ$ has zero divisors, so
  $op("H")$ fails. Torsion-free abelian groups are not: $ZZ -> ZZ \/ 2 ZZ$ is a homomorphic image
  and the target has torsion, so $op("H")$ fails. Finite groups are not: an infinite product of
  copies of $C_2$ is a product of finite groups and is infinite, so $op("P")$ fails. Simple groups
  are not: $C_2 times C_2$ is a product of simple groups and has a nontrivial proper normal
  subgroup, so $op("P")$ fails.
] <ext3G-ex-varieties>

#lemma("Homomorphisms, subalgebras and products preserve identities")[
  For every class $K$ of $Sigma$-algebras and every set $X$ of variables,
  $ op("Id")_K (X) = op("Id")_(op("I")(K)) (X) = op("Id")_(op("S")(K)) (X) = op("Id")_(op("H")(K)) (X) = op("Id")_(op("P")(K)) (X). $
] <ext3G-lem-identities-preserved>

#proof[
  *Isomorphism.* An isomorphism commutes with evaluation and is bijective, so it reflects and
  preserves every equation.

  *Subalgebra.* If $B$ is a subalgebra of $A$ and $A models s approx t$, then for every assignment
  $beta : X -> B$ the values computed in $B$ are the values computed in $A$ under the same
  assignment; they are equal. Hence $B models s approx t$.

  *Homomorphic image.* Let $h : A -> B$ be surjective and $A models s approx t$. Given
  $beta : X -> B$, let $V$ be the finite set of variables occurring in $s$ or $t$. For each
  $x in V$ choose $alpha(x) in A$ with $h(alpha(x)) = beta(x)$, and extend $alpha$ to all of $X$
  using one element of the nonempty set $A$. By @ext3G-lem-natural,
  $ h(s^A (alpha)) = s^B (h compose alpha) = s^B (beta), $ and similarly for $t$. Since
  $s^A (alpha) = t^A (alpha)$, the images are equal, so $B models s approx t$.

  *Product.* Let $A_i models s approx t$ for all $i$ and let $beta : X -> product_i A_i$. Each
  coordinate $beta_i = pi_i compose beta$ is an assignment in $A_i$, so
  $ s^(product A_i)(beta)(i) = s^(A_i)(beta_i) = t^(A_i)(beta_i) = t^(product A_i)(beta)(i) $
  for every $i$. Functions with equal coordinates are equal, so the product satisfies the
  identity.
] <ext3G-proof-identities-preserved>

Whereas #part-ref(<co6-thm-hom-preserves>, [Part I Chapter 6's homomorphism-preservation theorem])
checks preservation of the group identity and inverses directly, this lemma shows that every
equational identity is invariant under $op("I")$, $op("S")$, $op("H")$, and $op("P")$.

#theorem("The easy half of Birkhoff's theorem")[
  Let $K$ be a nonempty class of $Sigma$-algebras. Then
  $ op("HSP")(K) subset.eq op("Mod")(op("Id")_K). $
] <ext3G-thm-hsp-sound>

#proof[
  By @ext3G-lem-identities-preserved applied to $op("P")$, then $op("S")$, then $op("H")$,
  $ op("Id")(op("HSP")(K)) = op("Id")(op("SP")(K)) = op("Id")(op("P")(K)) = op("Id")(K). $
  Hence every member of $op("HSP")(K)$ satisfies every identity in $op("Id")_K$, which is the
  definition of $op("Mod")(op("Id")_K)$.
] <ext3G-proof-hsp-sound>

#theorem("Birkhoff's HSP theorem")[
  Let $K$ be a nonempty class of $Sigma$-algebras. The following are equivalent:
  + $K$ is a variety;
  + $K = op("Mod")(Phi)$ for some set $Phi$ of identities;
  + $K = op("Mod")(op("Id")_K)$.
  Moreover,
  $ op("V")(K) = op("HSP")(K) = op("Mod")(op("Id")_K). $
] <ext3G-thm-birkhoff>

The implication (2) $=>$ (1) is @ext3G-lem-identities-preserved: an equational class is closed under
$op("H")$, $op("S")$ and $op("P")$, and it is nonempty because the one-element algebra satisfies
every identity. The implication (1) $=>$ (3) follows from the hard inclusion
$op("Mod")(op("Id")_K) subset.eq op("HSP")(K)$ sketched below; (3) $=>$ (2) is immediate.
Tarski's class-operator proof of $op("V")(K) = op("HSP")(K)$ is cited rather than reproduced;
see @ext3G-exer-hsp.

#reference-note[Burris and Sankappanavar, *A Course in Universal Algebra*, Ch. II #("\u{00A7}")9, proves the class-operator result $op("V")(K)=op("HSP")(K)$; Ch. II #("\u{00A7}")11 develops Birkhoff's identity characterization and the free-algebra argument. We state the theorem and prove its easy inclusion here; the converse proof below is explicitly a sketch.]

#proof-sketch[
  Let $V = op("Mod")(op("Id")_K)$, a variety containing $K$, and let $A in V$. Choose one variable
  $x_a$ per element $a in A$, forming a set $X$ disjoint from $Sigma$. The identities of $K$ and $V$
  agree over $X$: an identity uses finitely many variables, which can be renamed into the fixed
  countable variable set of $op("Id")_K$. Assignments on those variables extend because carriers
  are nonempty. Thus
  $
    F = op("Free")_V (X) = bold(T)_Sigma (X) slash theta_X, quad
    theta_X = op("Id")_K (X) = op("Id")_V (X).
  $

  *(1) $A$ is a homomorphic image of $F$.* The assignment $x_a |-> a$ extends to a homomorphism
  $F -> A$ by freeness, and it is surjective since every $a in A$ is the image of $[x_a]$.

  *(2) $F in op("SP")(K)$.* Apply the product-embedding argument in the proof of
  @ext3G-thm-free-variety to $K$: $theta_X$ is the intersection of the evaluation kernels, so $F$
  embeds into a product of members of $K$. Restricting each coordinate target to the image of its
  evaluation gives a subdirect representation into members of $op("S")(K)$. The embedding into
  the original product gives $F in op("SP")(K)$.

  *(3) Conclusion.* By (1) and (2), $A in op("HSP")(K)$. Since $A in V$ was arbitrary,
  $V subset.eq op("HSP")(K)$; the reverse inclusion is @ext3G-thm-hsp-sound. Every variety
  containing $K$ contains $op("HSP")(K)$, and $V$ is itself a variety containing $K$. Therefore
  $ op("V")(K) = op("HSP")(K) = op("Mod")(op("Id")_K). $
] <ext3G-sketch-birkhoff>

#remark("What the theorem does not say")[
  Birkhoff's theorem does not say that every first-order axiomatizable class is equational: the
  class of fields is first-order axiomatizable and, by @ext3G-ex-varieties, not a variety. It does
  not provide a finite equational basis, nor a decision procedure for whether an identity holds in
  a variety. The Lean module formalizes the easy inclusion via `hsp_sound`, but does not formalize
  the converse or the kernel-indexed embedding of the free term quotient used here.
] <ext3G-rem-birkhoff-scope>

== Connections and the first-order boundary <ext3G-sec-connections>

*Part I.* Part I's chapters on logical systems build first-order signatures,
terms and formulas, and its semantics chapter defines satisfaction in a
structure. A $Sigma$-algebra is a structure for a first-order language whose signature has no
relation symbols; conversely, a first-order signature with relation symbols has structures, but
not algebras in the sense of this chapter. An equational theory is a first-order theory whose
axioms are universally quantified equations. Every variety is an elementary class, but not
conversely: in the ring signature fields are finitely axiomatizable in first-order logic, yet are
not closed under subalgebras, since $ZZ$ is a ring subalgebra of the field $QQ$.

*Part II.* Part II's #part-ref(<co2-unit-adjunctions>, [Chapter 5: Adjunctions]) develops free
constructions as left adjoints. The bijection of @ext3G-prop-adjunction is the special case of the
free-forgetful adjunction for a variety, with the unit $eta$ of @ext3G-def-free. The term algebra of
@ext3G-thm-term-free is the free algebra for the theory with no identities, and the quotient of
@ext3G-thm-free-variety is the free algebra for an equational theory; both are instances of the same
universal property, not two constructions.

*Part IV.* Chapters 1--3 (@co3-unit-groups, #part-ref(<co3-unit-rings>, [Part IV's chapter on rings and fields]) and @co3-unit-modules) develop the
concrete group, ring and module homomorphisms, kernels and quotients. Here their common structure is
visible: a group congruence is determined by its identity class, a normal subgroup; a ring
congruence by its zero class, a two-sided ideal; and a module congruence by its zero class, a
submodule. The general theorem @ext3G-thm-first-iso recovers the concrete first isomorphism
theorems #part-ref(<co3-thm-first-iso>, [the first isomorphism theorem for groups]), #part-ref(<co3-thm-first-iso-ring>, [the first isomorphism theorem for ring]) and #part-ref(<co3-thm-first-iso-modules>, [the first isomorphism theorem for modules])\; the group
case is computed for $S_3$ in @ext3G-ex-groups-quotient.

The coordinatewise product here is the algebraic instance of the categorical products compared in
#part-ref(<co3-sec-syn-products>, [the product comparison in Part V's synthesis]), including the product ring of #part-ref(<co3-thm-product-ring>, [the product ring construction]). The free group from
Chapter 1, the polynomial ring from @co3-thm-poly-universal and the free module of
#part-ref(<ext3C-thm-free-universal>, [Part IV's Extended Note on module theory]) are all instances of the free-forgetful adjunction in
#part-ref(<co3-sec-syn-adjunctions>, [the adjunction comparison in Part V's synthesis]). Those Core definitions and their concrete proofs remain in place; this
chapter provides their common signature-level account.

*Order theory.* Part II's #note-ref(<extF-order-theory>, [Order Theory note]) develops lattices and closure
operators. The operator $op("Sg")_A$ of @ext3G-prop-generated is a closure operator whose fixed points
are the subuniverses, and $op("Sub")(A)$ and $op("Con")(A)$ are algebraic lattices as that theory
predicts. For a group $op("Con")(A)$ is the lattice of normal subgroups; for a lattice it inherits
the special properties of that variety.

A *free algebra* is a universal object mapping into every model of an equational theory rather than
an arbitrary model selected by it:

#block[
  #set text(size: 9pt)
  #set par(justify: false)
  #table(
    columns: (auto, 1fr, 1fr),
    table.header([*Notion*], [*Universal algebra*], [*First-order logic*]),
    [signature], [operation symbols with arities], [operation and relation symbols with arities],
    [axioms], [identities $s approx t$], [arbitrary formulas],
    [morphism], [homomorphism], [homomorphism of structures],
    [distinguished object], [free algebra], [model of a theory],
  )
]

The displayed Lean snippets treat $R$-algebras and monoids. The same module,
`lean/AlgebraAndRepresentation/UniversalAlgebra.lean`, also formalizes functional signatures,
algebras, terms and congruences, and proves absolute freeness of the term algebra, the general
first isomorphism theorem, and HSP soundness. It does not prove the converse of Birkhoff's
theorem. Mathlib's `FirstOrder.Language` provides general signatures, terms and structures,
but this chapter does not develop that API.

== Exercises <ext3G-sec-exercises>

#exercise("(foundational) Subalgebras and congruences of a unary algebra \u{25C6}")[
  Let $A = ({0, 1, 2}, s)$ be the unary algebra with $s(0) = 1$, $s(1) = 2$ and $s(2) = 2$.
  + List every subuniverse and every subalgebra of $A$.
  + There are five equivalence relations on a three-element set. Decide which of them are
    congruences, and for each failure exhibit the pair of arguments that breaks compatibility.
  + For each congruence $theta$, describe the quotient $A slash theta$ by its carrier and its
    unary operation.
] <ext3G-exer-unary>

#exercise("Free monoid and free semilattice computations \u{25C6}")[
  Let $Sigma = (dot, e)$ be the signature of monoids.
  + Show that the free monoid on a set $X$ is $(X^*, "concatenation", epsilon)$, and identify the
    free monoid on one generator with $(NN, +, 0)$.
  + Evaluate the term $(x dot y) dot (y dot x)$ in the free monoid on ${a, b}$ under the
    assignment $x |-> a b$, $y |-> b a$.
  + For the variety of semilattices, with $dot$ associative, commutative and idempotent, let
    $X$ be nonempty. Show that the free algebra on $X$ is the set of nonempty finite subsets of
    $X$ under union. Compute it for $X = {a, b}$ and count its elements for $|X| = n$.
] <ext3G-exer-free>

#exercise("The universal property of the free semilattice")[
  Let $X$ be nonempty, and let $F$ be the set of nonempty finite subsets of $X$, with operation union; let
  $eta(x) = {x}$. Prove in detail that $(F, eta)$ is free on $X$ for the variety of semilattices:
  construct the extension of a map $f : X -> S$ to a semilattice homomorphism, prove that it is a
  homomorphism, and prove uniqueness using generation. Deduce that the free semilattice on two
  generators has three elements, while the free semilattice on three generators has seven, so the
  former is not free on three generators.
] <ext3G-exer-semilattice>

#exercise("A bijection that is not an isomorphism \u{25C6}")[
  + Show that $n |-> -n$ is an automorphism of $(ZZ, +)$ and a bijection of $ZZ$, but not a
    homomorphism of $(ZZ, dot)$.
  + Explain why this does not contradict the fact that a bijective homomorphism of
    $Sigma$-algebras is an isomorphism.
  + Find a signature $Sigma$ with two unary operations and two $Sigma$-algebras on the same carrier
    such that the identity map preserves one operation and not the other.
] <ext3G-exer-signature>

#exercise("Congruences of modules (cross-chapter) \u{25C6}")[
  Let $R$ be a ring and $M$ a left $R$-module, as in @co3-unit-modules.
  + For a submodule $N subset.eq M$, show that $a tilde_N b$ iff $a - b in N$ is a congruence on
    $M$ for the module signature.
  + Show that every congruence on $M$ is $tilde_N$ for $N = {m : m tilde 0}$.
  + Conclude that $M slash N tilde.equiv M slash tilde_N$, and identify the result with the
    isomorphism theorem of @ext3G-thm-first-iso. Name the Part IV result you are using.
] <ext3G-exer-modules>

#exercise("HSP closure and Tarski's theorem")[
  Let $K$ be a nonempty class of $Sigma$-algebras. Using the operator inclusions
  $op("S")op("H") subset.eq op("H")op("S")$, $op("P")op("S") subset.eq op("S")op("P")$ and
  $op("P")op("H") subset.eq op("H")op("P")$ (Burris Ch. II #("\u{00A7}")9), prove that $op("HSP")(K)$ is
  closed under $op("H")$, $op("S")$ and $op("P")$. Conclude that
  $op("V")(K) = op("HSP")(K)$, and explain where the hypothesis that $K$ is nonempty is used.
] <ext3G-exer-hsp>
