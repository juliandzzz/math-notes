#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lean-source, lemma, prerequisites, proof, proof-sketch,
  proposition, recall, reference-note, remark, solution, theorem,
)
#import "/notes/common/references.typ": note-ref
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/diagrams.typ": dgm-img

= Relations and Orders <co3>

In mathematics we continually treat distinct expressions as the same object---for instance $3 - 5$ and $0 - 2$ as integers, or $1$ and $13$ on a $12$-hour clock---and we compare objects such as subsets under inclusion or integers under divisibility where many pairs cannot be compared at all. Two immediate questions arise: how do we collapse equivalent descriptions into a single object without relying on arbitrary representatives, and what happens to operations defined on representatives if a formula gives different answers on equivalent inputs?

Modeling a relation purely as a subset of a Cartesian product from @co2 resolves both questions cleanly. Separating five basic axioms splits relations into two great families: equivalence relations (which partition a set into blocks and support a universal well-definedness test on quotients) and orders (which organize comparisons from preorders up to lattices and total orders).

#prerequisites[
  - *Formal Core:* Set extensionality, power sets, ordered pairs, and Cartesian products from @co2 (@co2-def-set, @co2-thm-extensionality, @co2-def-power-set, @co2-def-ordered-pair, @co2-def-product).
  - *Informal intuition (for motivation only):* Familiar arithmetic on $NN$, $ZZ$, and $RR$ (divisibility, inequalities) supplies concrete examples; all definitions and proofs rely solely on @co2 sets.
]

#reading-guide((
  ("Relations", "\u{00A7}A.2", "\u{2014}", "\u{2014}"),
  ("Equivalence relations and quotients", "\u{00A7}A.2", "\u{2014}", "\u{00A7}12.4"),
  ("Preorders and partial orders", "\u{2014}", "\u{2014}", "\u{2014}"),
  ("Bounds and extremal elements", "\u{2014}", "\u{2014}", "\u{2014}"),
))

== Relations and Their Algebra <co3-sec-relations>

#recall("Ordered pairs and Cartesian products")[
  By @co2-thm-pair-characterization, $(a, b) = (c, d)$ iff $a = c$ and $b = d$. The Cartesian product $A times B$ (@co2-def-product) collects all ordered pairs $(a, b)$ with $a in A$ and $b in B$.
]

Using ordered pairs and Cartesian products, any pairing between two sets---whether a comparison, an equivalence, or the graph of a function---becomes a subset of a product, allowing reversal and composition to be defined purely by membership.

#definition("Relation")[
  Let $A$ and $B$ be sets. A *relation from $A$ to $B$* is a subset
  $R subset.eq A times B$. We write $a R b$ when $(a, b) in R$. A relation *on*
  $A$ is a subset of $A times A$.
] <co3-def-relation>

By extensionality, two conditions that select the same subset of $A times B$ define the same relation. Because $(a,b)$ is an ordered pair, $(a,b) in R$ does not imply $(b,a) in R$: a relation from $A$ to $B$ cannot in general be read from $B$ to $A$, and even when $A=B$ a relation such as $<$ differs from its converse.

#definition("Domain and range")[
  For $R subset.eq A times B$, its *domain* and *range* are the sets
  $"dom"(R) = {a in A | exists b in B, a R b}$ and
  $"ran"(R) = {b in B | exists a in A, a R b}$.
] <co3-def-domain-range>

Neither $"dom"(R)$ nor $"ran"(R)$ need exhaust its ambient factor. For instance, if $R={(1,u),(3,u)} subset.eq {1,2,3} times {u,v}$, then its domain $"dom"(R)={1,3}$ omits $2$, while its range $"ran"(R)={u}$ omits $v$.

For this chapter, a *function* $f:A -> B$ is a relation $G_f subset.eq A times B$
such that for each $a in A$ there exists exactly one $b in B$ with
$(a,b) in G_f$; we write that value as $f(a)$. Thus a function is a relation
with existence and uniqueness of an output, while an arbitrary relation can have
no output or several outputs at a given input. Chapter 4 develops functions
in full; this provisional description suffices for the quotient and order
constructions below.

#definition("Converse relation")[
  If $R subset.eq A times B$, its *converse* is the relation
  $R^"op" = {(b,a) in B times A | a R b}$.
] <co3-def-inverse-relation>

The converse of the graph of a function $f:A -> B$ is always a relation from $B$ to $A$, but it is the graph of a function only when every element of $B$ has a unique preimage in $A$ (i.e., $f$ is bijective in the sense of Chapter 4). Taking the converse twice is an involution: $(R^"op")^"op"=R$.

#definition("Composition of relations")[
  Let $R subset.eq A times B$ and $S subset.eq B times C$. Their composition, in
  the order that first uses $R$ and then $S$, is the relation
  $
    S compose R = {(a,c) in A times C | exists b in B, a R b and b S c}.
  $
] <co3-def-composition>

Writing $S compose R$ with $R$ on the right ensures that when $R$ and $S$ are graphs of functions $f:A -> B$ and $g:B -> C$, $S compose R$ is the graph of the composite function $g compose f$. Relation composition is associative: for $T subset.eq C times D$, both $T compose (S compose R)$ and $(T compose S) compose R$ relate $a in A$ to $d in D$ exactly when there exist $b in B$ and $c in C$ with $a R b$, $b S c$, and $c T d$.

#definition("Identity relation")[
  On a set $A$, the *identity relation* is
  $Delta_A = {(a,a) in A times A | a in A}$.
] <co3-def-identity-relation>

For every $R subset.eq A times B$, composing with the appropriate identity leaves it unchanged: $R compose Delta_A=R$ and $Delta_B compose R=R$. The converse reverses the order of composition, $(S compose R)^"op"=R^"op" compose S^"op"$, because a chain from $a$ through $b$ to $c$ becomes a chain from $c$ through $b$ to $a$.

#example("Equality, comparison, divisibility, and graphs")[
  Equality on $A$ is $Delta_A$. The usual order on the real numbers is the
  relation $<= subset.eq RR times RR$ given by $x <= y$ precisely when $x$ is
  no greater than $y$. On the positive integers, divisibility is the relation
  $a | b$ precisely when $b=k a$ for some positive integer $k$. Each function
  defines a relation by its graph, but order and divisibility usually relate
  several possible pairs and are not graphs of functions.
] <co3-ex-relations>

== Properties and Equivalence Relations <co3-sec-properties>

Equivalence relations and order relations are separated by which of five axioms hold on a relation $R subset.eq A times A$. A common mistake is to treat symmetry and antisymmetry as logical opposites: in fact equality $Delta_A$ satisfies both, and many relations satisfy neither.

#definition("Reflexive relation")[
  A relation $R$ on $A$ is *reflexive* if
  $ forall a in A, a R a. $
] <co3-def-reflexive>

Reflexivity asks that the entire diagonal $Delta_A$ be contained in $R$: on $RR$, $<=$ is reflexive while $<$ is not.

#definition("Symmetric relation")[
  A relation $R$ on $A$ is *symmetric* if
  $ forall a,b in A, (a R b ==> b R a). $
] <co3-def-symmetric>

#definition("Antisymmetric relation")[
  A relation $R$ on $A$ is *antisymmetric* if
  $ forall a,b in A, ((a R b and b R a) ==> a = b). $
] <co3-def-antisymmetric>

Antisymmetry places no constraint on diagonal pairs $(a,a)$: when $a=b$, the conclusion $a=b$ holds automatically, so a relation such as $<=$ or $Delta_A$ can be both reflexive and antisymmetric. Excluding diagonal pairs is a separate condition (irreflexivity, defined below). Moreover, whenever $a R b$ and $b R a$ never occur together for distinct elements, antisymmetry holds vacuously.

#example("Symmetry, antisymmetry, both, and neither")[
  On $A = {0, 1, 2}$, compare four relations:
  - $R_1 = {(0, 1), (1, 0)}$ is symmetric (every pair has its reverse) and not antisymmetric ($0 R_1 1$ and $1 R_1 0$ while $0 != 1$).
  - $R_2 = {(0, 1)}$ is antisymmetric vacuously (no pair $(a, b)$ satisfies both $a R_2 b$ and $b R_2 a$), and not symmetric.
  - $Delta_A = {(0, 0), (1, 1), (2, 2)}$ is both symmetric and antisymmetric; in fact, any relation that is both symmetric and antisymmetric must be a subset of $Delta_A$.
  - $R_3 = {(0, 1), (1, 0), (0, 2)}$ is neither symmetric (it lacks $(2, 0)$) nor antisymmetric (both $(0, 1)$ and $(1, 0)$ appear).
] <co3-ex-sym-antisym>

#definition("Transitive relation")[
  A relation $R$ on $A$ is *transitive* if
  $ forall a,b,c in A, ((a R b and b R c) ==> a R c). $
] <co3-def-transitive>

Non-equality $!=$ on ${0, 1}$ is symmetric yet fails transitivity: $0 != 1$ and $1 != 0$, while $0 != 0$ is false.

#definition("Irreflexive relation")[
  A relation $R$ on $A$ is *irreflexive* if
  $ forall a in A, not (a R a). $
] <co3-def-irreflexive>

On $RR$, the non-strict order $<=$ is reflexive, antisymmetric, and transitive without being symmetric, whereas the strict order $<$ is irreflexive, transitive, and vacuously antisymmetric.

#definition("Equivalence relation")[
  A relation $approx$ on $A$ is an *equivalence relation* if it is reflexive, symmetric, and transitive: for all $a, b, c in A$,
  $
    a approx a, \
    a approx b &==> b approx a, \
    (a approx b and b approx c) &==> a approx c.
  $
] <co3-def-equivalence>

The three axioms of @co3-def-equivalence are exactly the hypotheses required by @co3-thm-classes-partition: reflexivity ensures every element belongs to its own class, and symmetry together with transitivity forces any two overlapping classes to coincide.

#example("Congruence and failed equivalence")[
  For a positive integer $n$, define $a approx_n b$ on $ZZ$ by $n | (a-b)$.
  It is reflexive because $n|0$, symmetric because $n|x$ implies $n|(-x)$,
  and transitive because divisibility is preserved by addition. Thus it is an
  equivalence relation: two integers are related exactly when they have the
  same remainder on division by $n$. By contrast, the strict relation $<$ on
  $RR$ is not an equivalence relation, since it is neither reflexive nor
  symmetric. Divisibility on $ZZ$ is reflexive and transitive, but not
  antisymmetric: $2$ divides $-2$ and $-2$ divides $2$, while $2 != -2$.
] <co3-ex-equivalence-examples>

== Equivalence Classes and Quotients <co3-sec-quotients>

To collapse equivalent elements of $A$ into single objects within set theory, each equivalence class is taken as a subset of $A$, forming a quotient set $A / approx subset.eq cal(P)(A)$. Because each class has multiple representatives, any map defined on $A / approx$ via representatives must pass the well-definedness test of @co3-thm-quotient-universal.

#definition("Equivalence class")[
  Let $approx$ be an equivalence relation on $A$. The *equivalence class* of
  $a in A$ is the subset
  $[a]_approx = {x in A | x approx a}$.
] <co3-def-class>

By symmetry, $[a]_approx = {x in A | a approx x}$; as a subset of $A$, every equivalence class belongs to $cal(P)(A)$.

#definition("Partition")[
  A *partition* of $A$ is a family $Pi subset.eq cal(P)(A)$ of nonempty subsets of $A$ whose union is $A$ and any two distinct members of which are disjoint:
  $
    forall B in Pi, (B != emptyset), quad union.big_(B in Pi) B = A, \
    forall B, C in Pi, (B != C ==> B inter C = emptyset).
  $
] <co3-def-partition>

#example("Classes and blocks on a finite set")[
  On $A = {0, 1, 2, 3}$, declare $a approx b$ when $a$ and $b$ have the same parity. Then $[0]_approx = [2]_approx = {0, 2}$ and $[1]_approx = [3]_approx = {1, 3}$. The two distinct classes ${{0, 2}, {1, 3}}$ are nonempty, disjoint, and cover $A$, forming a partition.
] <co3-ex-finite-partition>

*Proof strategy.* To prove @co3-thm-classes-partition, use reflexivity to show no class is empty and every element lies in its own class; then deduce $[a]_approx = [b]_approx$ from $a approx b$ (and disjointness of distinct classes) by chaining symmetry and transitivity.

#theorem("Equivalence classes form a partition")[
  Let $approx$ be an equivalence relation on $A$. Then $[a]_approx=[b]_approx$
  if and only if $a approx b$. The family of all equivalence classes is a
  partition of $A$.
] <co3-thm-classes-partition>

#proof[
  Reflexivity gives $a approx a$, so $a in [a]_approx$ and every class is
  nonempty. Every $x in A$ belongs to $[x]_approx$, so the classes cover
  $A$. Suppose first that $[a]_approx=[b]_approx$. Since $a$ belongs to
  its own class, equality of the classes gives $a in [b]_approx$, hence
  $a approx b$.

  Conversely, suppose $a approx b$. If $x in [a]_approx$, then $x approx a$
  and transitivity with $a approx b$ gives $x approx b$, so $x in
  [b]_approx$. Symmetry gives $b approx a$, and the same argument with
  $a$ and $b$ exchanged proves the reverse inclusion. Thus the classes are
  equal. Finally, if $[a]_approx$ and $[b]_approx$ have a common element
  $x$, then $x approx a$ and $x approx b$. By symmetry and transitivity,
  $a approx x approx b$, so the classes are equal by the result just proved.
  Therefore distinct classes are disjoint, completing the partition proof.
]

#theorem("Partitions determine equivalence relations")[
  Let $Pi$ be a partition of $A$, and define $approx_Pi$ by
  $
    a approx_Pi b <=> exists C in Pi, (a in C and b in C).
  $
  Then $approx_Pi$ is an equivalence relation, and its equivalence classes are
  exactly the blocks of $Pi$.
] <co3-thm-partition-equivalence>

#proof[
  Every $a in A$ belongs to a block, so $a approx_Pi a$. Symmetry follows
  from the definition. If $a approx_Pi b$ and $b approx_Pi c$, the two
  witnessing blocks both contain $b$; disjointness forces them to be the same
  block, so $a approx_Pi c$.

  For any $a in A$, let $C$ be its unique block. If $x in [a]_(approx_Pi)$,
  a block contains both $x$ and $a$, so it is $C$ and $x in C$. Conversely,
  every $x in C$ satisfies $x approx_Pi a$. Thus $[a]_(approx_Pi)=C$, and
  every block occurs because it is nonempty.
]

#definition("Quotient set and canonical map")[
  The *quotient set* of $A$ by $approx$ is
  $A / approx = {[a]_approx | a in A}$. Its *canonical map* is the function
  $pi:A -> A / approx$ defined by $pi(a)=[a]_approx$.
] <co3-def-quotient>

By @co3-thm-classes-partition, the canonical map $pi$ satisfies $pi(a)=pi(b)$ if and only if $a approx b$. Moreover, every element of $A / approx$ has the form $pi(a)$ for at least one $a in A$, which gives the uniqueness step in @co3-thm-quotient-universal.

*Proof strategy.* To define $overline(f)$ on equivalence classes, assign $f(a)$ to $[a]_approx$ and show that $[a]_approx = [b]_approx$ forces $f(a) = f(b)$ via @co3-thm-classes-partition and the hypothesis on $f$; uniqueness follows because every class has the form $pi(a)$.

#theorem("Universal property of the quotient")[
  Let $approx$ be an equivalence relation on $A$, and let $f:A -> B$ be a
  function such that $a approx b$ implies $f(a)=f(b)$ for all $a,b in A$.
  Then there exists a unique function $overline(f):A / approx -> B$ such that
  $overline(f)([a]_approx)=f(a)$ for every $a in A$. Equivalently,
  $f=overline(f) compose pi$.
] <co3-thm-quotient-universal>

#proof[
  Define $overline(f)([a]_approx)=f(a)$. To see that this is a function on the
  quotient rather than merely on chosen representatives, suppose
  $[a]_approx=[b]_approx$. By @co3-thm-classes-partition, $a approx b$,
  and the hypothesis on $f$ gives $f(a)=f(b)$. The proposed value therefore
  does not depend on which representative describes the class. Its defining
  equation immediately gives $f=overline(f) compose pi$.

  For uniqueness, let $g:A / approx -> B$ also satisfy
  $g([a]_approx)=f(a)$ for every $a$. Every element of $A / approx$ is a
  class $[a]_approx$, by the definition of the quotient set. Hence $g$ and
  $overline(f)$ agree on every element of their domain, so they are equal. This
  proves existence and uniqueness.
]

The hypothesis $a approx b -> f(a)=f(b)$ is the *well-definedness* condition; it is also necessary, since $f = overline(f) compose pi$ and $a approx b$ imply $f(a)=overline(f)([a]_approx)=overline(f)([b]_approx)=f(b)$. Defining a binary operation on $A / approx$ via representatives requires checking well-definedness in both arguments simultaneously, as in the next two examples.

#example("Failure of well-definedness")[
  Under parity equivalence $approx_2$ on $ZZ$, attempt to define $h([a]_(approx_2)) = a$. Since $0 approx_2 2$, we have $[0]_(approx_2) = [2]_(approx_2)$, yet the formula gives $0$ for representative $0$ and $2$ for representative $2$. Thus $h$ is not a function on $ZZ / approx_2$. By contrast, $f([a]_(approx_2)) = (-1)^a$ satisfies $a approx_2 b => (-1)^a = (-1)^b$, so @co3-thm-quotient-universal produces a genuine function on the quotient.
] <co3-ex-ill-defined>

#example("Constructing the integers from pairs of naturals")[
  Take pairs $(m,n) in NN times NN$, with $(m,n)$ intended to represent the
  formal difference $m-n$. Define
  $(m,n) approx (m',n') <=> m+n'=m'+n$.
  Reflexivity and symmetry follow from equality. For transitivity, add the
  equations $m+n'=m'+n$ and $m'+n''=m''+n'$ and cancel the common terms
  $m'+n'$ to obtain $m+n''=m''+n$. Thus the relation is an equivalence relation.
  Its quotient identifies exactly pairs with the same formal difference, so
  it is a set-theoretic construction of the integers from natural-number pairs.

  Addition on classes is given by
  $[(m,n)] + [(r,s)] = [(m+r,n+s)]$.
  If $(m,n) approx (m',n')$ and $(r,s) approx (r',s')$, adding the two
  defining equalities shows $(m+r,n+s) approx (m'+r',n'+s')$. The
  universal property therefore certifies that addition does not depend on the
  chosen representatives.
] <co3-ex-integers>

#example("Residue classes modulo n")[
  For a positive integer $n$, the relation $a approx_n b$ on $ZZ$ defined by
  $n | (a-b)$ is an equivalence relation. Its quotient $ZZ / approx_n$
  consists of residue classes; the class of $a$ contains precisely the integers
  with the same remainder as $a$ on division by $n$. The division algorithm
  gives representatives $0,1,...,n-1$. In particular, when $n=2$, the
  quotient has the even and odd classes. Addition of residues is well defined
  because adding congruent integers produces congruent sums.
] <co3-ex-residues>

== Preorders, Partial Orders, and Total Orders <co3-sec-orders>

Order relations form a three-step hierarchy obtained by adding antisymmetry and then comparability to reflexivity and transitivity. Dropping antisymmetry leaves a preorder, in which distinct elements can satisfy $x prec.curly.eq y$ and $y prec.curly.eq x$ simultaneously; antisymmetry forbids distinct mutually comparable elements, and totality forbids incomparable pairs.

#definition("Preorder")[
  A *preorder* on $P$ is a relation $prec.curly.eq$ on $P$ that is reflexive and transitive: for all $x, y, z in P$,
  $
    x prec.curly.eq x, quad (x prec.curly.eq y and y prec.curly.eq z) ==> x prec.curly.eq z.
  $
] <co3-def-preorder>

#definition("Partial order")[
  A *partial order* $<=$ on $P$ is a preorder that is antisymmetric: for all $x, y, z in P$,
  $
    x <= x, \
    (x <= y and y <= x) &==> x = y, \
    (x <= y and y <= z) &==> x <= z.
  $
  A *partially ordered set* (or *poset*) is a set $P$ equipped with a partial order $<=$.
] <co3-def-partial-order>

The adjective *partial* indicates that two elements need not be comparable in either direction (such as $2$ and $3$ under divisibility, or disjoint singletons under inclusion), not that the axioms hold only partially.

#example("Preorder versus partial order under divisibility")[
  On $ZZ$, divisibility $a | b$ is a preorder (reflexive since $a = 1 dot a$, transitive since $a | b$ and $b | c$ give $a | c$) that fails antisymmetry because $2 | (-2)$ and $(-2) | 2$ while $2 != -2$. Restricting to positive integers eliminates opposite signs, making divisibility a partial order on ${1, 2, 3, dots}$.
] <co3-ex-preorder-vs-poset>

#definition("Total order")[
  A *total order* is a partial order $<=$ on $P$ in which every two elements are comparable:
  $
    forall x, y in P, quad (x <= y or y <= x).
  $
] <co3-def-total-order>

Between an arbitrary poset and a total order sit posets in which every pair of elements still has a closest common lower bound and upper bound:

#definition("Lattice")[
  A partially ordered set $(P, <=)$ is a _lattice_ if every $x,y in P$ has a
  meet $m$ and join $j$ characterized by the following conditions:
  $ forall z in P, ((z<=x and z<=y) <=> z<=m). $
  $ forall z in P, ((x<=z and y<=z) <=> j<=z). $
  These elements are unique by antisymmetry.
] <co3-def-lattice>

#example("Power sets are lattices; missing joins break the lattice property")[
  For any set $A$, the poset $(cal(P)(A), subset.eq)$ is a lattice with $m(X,Y)=X inter Y$ and $j(X,Y)=X union Y$. Under divisibility on the positive integers, meet and join are greatest common divisor and least common multiple. By contrast, on $S = {1, 2, 3}$ ordered by divisibility, $2$ and $3$ have meet $1$ but no common upper bound in $S$ at all, so $(S, |)$ is a poset that is not a lattice.
] <co3-ex-lattice-nonlattice>

In any lattice, meet and join satisfy commutativity, associativity, idempotence, and absorption for all $x,y,z in P$:
$ m(x,y)=m(y,x), quad j(x,y)=j(y,x), $
$ m(m(x,y),z)=m(x,m(y,z)), quad j(j(x,y),z)=j(x,j(y,z)), $
$ m(x,x)=x, quad j(x,x)=x, $
$ m(x,j(x,y))=x, quad j(x,m(x,y))=x. $

#definition("Strict order")[
  Given a partial order $<=$, its associated *strict order* is defined by
  $x < y <=> x <= y and x != y$.
] <co3-def-strict-order>

#proposition("Strict and non-strict partial orders correspond")[
  The strict relation $<$ derived from a partial order $<=$ is irreflexive and transitive. Conversely, an irreflexive transitive relation $<$ determines a partial order by declaring $x <= y$ iff $x<y$ or $x=y$. If the partial order is total, then for every $x, y$ exactly one of $x<y$, $x=y$, or $y<x$ holds.
] <co3-prop-strict-nonstrict>

#proof[
  For the strict relation derived from a partial order, $x < x$ would require both $x <= x$ and $x != x$; the latter is false, so $<$ is irreflexive. If $x < y$ and $y < z$, then $x <= y$ and $y <= z$ give $x <= z$ by transitivity; if $x = z$, then $y <= z = x$ together with $x <= y$ would force $x = y$ by antisymmetry, contradicting $x < y$. Hence $x != z$, so $x < z$.

  Conversely, let $<$ be irreflexive and transitive and put $x <= y$ iff $x < y$ or $x = y$. Reflexivity holds because $x = x$. For transitivity, suppose $x <= y$ and $y <= z$. If $x = y$, then $x <= z$ is $y <= z$; if $y = z$, then $x <= z$ is $x <= y$; otherwise $x < y$ and $y < z$, so $x < z$ by transitivity of $<$, giving $x <= z$. For antisymmetry, suppose $x <= y$ and $y <= x$. If $x != y$, then both $x < y$ and $y < x$, so transitivity gives $x < x$, contradicting irreflexivity; thus $x = y$. Finally, if $<=$ is total, comparability gives $x <= y$ or $y <= x$; separating equality from strict inequality makes the three alternatives $x < y$, $x = y$, and $y < x$ mutually exclusive by irreflexivity and antisymmetry.
]

#definition("Comparability, chains, and antichains")[
  In a partially ordered set $(P, <=)$, elements $x, y in P$ are *comparable* if $x <= y or y <= x$; otherwise they are *incomparable*. A subset $C subset.eq P$ is a *chain* if its elements are pairwise comparable, and $A subset.eq P$ is an *antichain* if every two distinct elements of $A$ are incomparable:
  $
    C "is a chain" &<=> forall x, y in C, (x <= y or y <= x), \
    A "is an antichain" &<=> forall x, y in A, (x <= y ==> x = y).
  $
] <co3-def-chain-antichain>

A total order is a partial order in which the whole underlying set is a chain. For example, positive integers ordered by divisibility are not totally ordered because $2$ and $3$ are incomparable, and the power set of a set ordered by inclusion contains chains of nested subsets alongside antichains such as its singleton subsets.

#definition("Product order")[
  If $P$ and $Q$ are partially ordered sets, their *product order* on $P times Q$
  is given by
  $(p,q) <= (p',q') <=> p <=_P p' and q <=_Q q'$.
] <co3-def-product-order>

Even when $P$ and $Q$ are both totally ordered, their product order need not be total: $(0,1)$ and $(1,0)$ are incomparable in $RR times RR$. Preserving totality on a product requires comparing coordinates sequentially rather than simultaneously.

#definition("Lexicographic order")[
  On the product of two partially ordered sets, the *lexicographic order* is
  $
    (p,q) <=_"lex" (p',q') <=> p <_P p' or (p=p' and q <=_Q q').
  $
] <co3-def-lexicographic-order>

#proposition("Product and lexicographic partial orders")[
  Both the product order and the lexicographic order on $P times Q$ are partial orders. Moreover, the lexicographic order is total whenever both $P$ and $Q$ are totally ordered, whereas the product order fails totality whenever both factors have at least two comparable distinct elements.
] <co3-prop-product-lex-orders>

#proof[
  For the product order, reflexivity, antisymmetry, and transitivity follow directly coordinatewise from the corresponding axioms in $P$ and $Q$: $(p, q) <= (p', q')$ and $(p', q') <= (p, q)$ give $p = p'$ and $q = q'$, hence $(p, q) = (p', q')$. If $p_1 <_P p_2$ in $P$ and $q_1 <_Q q_2$ in $Q$, then $(p_1, q_2)$ and $(p_2, q_1)$ are incomparable in the product order.

  For the lexicographic order, $(p, q) <=_"lex" (p, q)$ holds because $p = p$ and $q <=_Q q$. For antisymmetry, suppose $(p, q) <=_"lex" (p', q')$ and $(p', q') <=_"lex" (p, q)$. We cannot have $p <_P p'$ and $p' <_P p$ (that would give $p <_P p$), nor $p <_P p'$ with $p' = p$. Hence $p = p'$, which reduces both inequalities to $q <=_Q q'$ and $q' <=_Q q$, forcing $q = q'$. For transitivity, suppose $(p, q) <=_"lex" (p', q')$ and $(p', q') <=_"lex" (p'', q'')$. If $p <_P p'$ and $p' <=_P p''$, or $p <=_P p'$ and $p' <_P p''$, strict transitivity in $P$ yields $p <_P p''$, giving $(p, q) <=_"lex" (p'', q'')$; otherwise $p = p' = p''$, and transitivity of $<=_Q$ gives $q <=_Q q''$. Finally, if both $P$ and $Q$ are total, compare $p$ and $p'$: if $p <_P p'$ or $p' <_P p$, the pairs are lexicographically ordered; if $p = p'$, totality of $Q$ compares $q$ and $q'$.
]

#definition("Dual order")[
  The *dual order* $P^"op"$ has the same elements as $P$ and the reversed
  comparison: $x <=_(P^"op") y <=> y <=_P x$.
] <co3-def-dual-order>

Because $P^"op"$ is again a poset, every general theorem about posets yields a dual theorem by reversing all inequalities; in @co3-sec-extrema, duality exchanges lower with upper bounds, least with greatest elements, and minimal with maximal elements.

== Bounds, Extremal Elements, and Hasse Diagrams <co3-sec-extrema>

For a subset $S subset.eq P$ of a poset, three notions of extreme position must be kept separate: bounds lie in the ambient poset $P$ and need not belong to $S$, whereas least/greatest and minimal/maximal elements must belong to $S$.

#definition("Upper and lower bounds")[
  Let $S subset.eq P$ in a partially ordered set $(P, <=)$. An element $u in P$ is an *upper bound* of $S$, and $l in P$ is a *lower bound* of $S$, when
  $
    u "is an upper bound of" S &<=> forall s in S, s <= u, \
    l "is a lower bound of" S &<=> forall s in S, l <= s.
  $
  A set $S$ is *bounded above* if $exists u in P, forall s in S, s <= u$, and *bounded below* if $exists l in P, forall s in S, l <= s$.
] <co3-def-bounds>

#example("Bounds outside the subset")[
  In $(D_12, |)$ from @co3-ex-divisors-12 below, the subset $S = {2, 3}$ has upper bounds $6$ and $12$ and lower bound $1$; none of those bounds belongs to $S$. Likewise in $(RR, <=)$, the open interval $(0, 1)$ has upper bounds $[1, infinity)$ and lower bounds $(-infinity, 0]$, again all outside $(0, 1)$.
] <co3-ex-bounds-outside>

As an optional forward reference for infinite posets, #note-ref(<ch10-thm-zorn>, [Zorn's lemma in Extended Note 2]) gives a criterion for maximal elements when every chain has an upper bound.

#definition("Least and greatest elements")[
  Let $S subset.eq P$ in a partially ordered set $(P, <=)$. An element $l in S$ is the *least element* of $S$, and $g in S$ is the *greatest element* of $S$, when
  $
    l "is least in" S &<=> (l in S and forall s in S, l <= s), \
    g "is greatest in" S &<=> (g in S and forall s in S, s <= g).
  $
] <co3-def-least-greatest>

#definition("Minimal and maximal elements")[
  Let $S subset.eq P$ in a partially ordered set $(P, <=)$. An element $m in S$ is *minimal in $S$* if no element of $S$ lies strictly below $m$, and $n in S$ is *maximal in $S$* if no element of $S$ lies strictly above $n$:
  $
    m "is minimal in" S &<=> (m in S and not exists s in S, s < m), \
    n "is maximal in" S &<=> (n in S and not exists s in S, n < s).
  $
] <co3-def-minimal-maximal>

In a total order, minimal and least coincide: if no element of $S$ lies strictly below $m$, comparability forces $m <= s$ for every $s in S$. In a general poset they separate: a subset may have multiple incomparable minimal elements and no least element, whereas a least element is unique by antisymmetry and automatically minimal. The dual statements hold for greatest and maximal elements.

#proposition("Uniqueness of least and greatest elements")[
  In a partially ordered set, a subset has at most one least element and at
  most one greatest element. Every least element is minimal, and every greatest
  element is maximal.
] <co3-prop-unique-extrema>

#proof[
  If $l$ and $l'$ are both least elements, then $l<=l'$ because $l'$ belongs
  to the subset, and $l'<=l$ because $l$ belongs to it. Antisymmetry gives
  $l=l'$. Reversing the inequalities proves uniqueness of a greatest element.
  Now let $l$ be least. If some $s$ satisfied $s<l$, then $l<=s$ by leastness
  and $s<=l$ by the definition of $<$, so antisymmetry would imply $s=l$,
  contradicting strictness. Thus $l$ is minimal. The dual argument proves that
  a greatest element is maximal.
]

#definition("Hasse diagram")[
  In a partially ordered set $(P, <=)$, $y$ *covers* $x$ (written $x prec y$) if $x < y$ and no element lies strictly between them:
  $
    x prec y quad <=> quad (x < y and not exists z in P, (x < z and z < y)).
  $
  For a finite partially ordered set, a *Hasse diagram* places one point for each element, draws an edge from $x$ upward to $y$ exactly when $y$ covers $x$, and omits loops and comparisons implied by transitivity.
] <co3-def-hasse>

In a finite poset, every strict comparison $x<y$ decomposes into a finite chain of cover edges (repeatedly inserting intermediate elements terminates by finiteness), so the Hasse diagram uniquely determines the entire order. Finiteness is essential: in an infinite dense order such as $RR$, no element covers another, so the cover relation is empty.

#example("Divisors of 12")[
  Let $D_12=\{1,2,3,4,6,12\}$ be ordered by divisibility. The divisibility relation is a partial order here, because for positive integers each divides the other only when they are equal. Its Hasse diagram places $1$ at the bottom, $2,3$ on the next level, $4,6$ above them, and $12$ at the top, with the seven upward cover edges $1 prec 2$, $1 prec 3$, $2 prec 4$, $2 prec 6$, $3 prec 6$, $4 prec 12$, and $6 prec 12$:

  #dgm-img("part1-core-03-relations-orders-hasse")

  Here $1$ is the least element and $12$ is the greatest. To read off a comparison such as $1 | 6$, follow an upward chain of cover edges from $1$ through $2$ (or $3$) to $6$: there is no direct edge from $1$ to $6$ because $2$ and $3$ lie strictly between them ($1 | 2 | 6$), so $6$ does not cover $1$ and transitivity already supplies the comparison.
] <co3-ex-divisors-12>

#example("A powerset and the real line")[
  Order the power set of ${a,b}$ by inclusion. Its Hasse diagram has bottom
  $emptyset$, middle elements ${a}$ and ${b}$, and top ${a,b}$; each
  lower set is joined to a set obtained by adding one element. The middle
  elements are incomparable. In the subfamily $S={{a},{b}}$, each member is
  both minimal and maximal, but $S$ has neither a least nor a greatest element;
  $emptyset$ is a lower bound and ${a,b}$ is an upper bound. In the usual total
  order on $RR$, the interval $(0,1)$ has lower bound 0 and upper bound 1, but
  neither is in the interval. It has no least element, since for every
  $x in (0,1)$ the number $x/2$ is a smaller member, and no greatest element,
  since $(x+1)/2$ is a larger member. Bounds therefore need not be attained,
  and having a least element is stronger than being bounded below.
] <co3-ex-powerset-reals>

#key-idea[
  Viewing relations as subsets of $A times B$ reduces relational composition and converse to set membership (@co3-def-relation, @co3-def-composition), while five independent axioms split relations into equivalence relations---whose classes partition the set and license representative-independent maps via #ref(<co3-thm-quotient-universal>)---and order relations, separating preorders, partial orders, total orders, and extremal elements. @co4 next isolates functional relations to build mappings, images, preimages, and order-preserving maps.
]

== Exercises

#exercise("Relational algebra")[
  Let $R subset.eq A times B$ and $S subset.eq B times C$. Prove that
  $(S compose R)^"op"=R^"op" compose S^"op"$. Then verify directly that composition with
  an identity relation leaves $R$ unchanged on both sides.
] <co3-exer-relational-algebra>

#exercise("Divisibility and mutual divisibility")[
  Prove that divisibility on the positive integers is a partial order, but
  divisibility on $ZZ$ is only a preorder. Describe the equivalence classes
  under mutual divisibility on $ZZ$ and identify the induced quotient order.
] <co3-exer-mutual-divisibility>

#exercise("Classes modulo a positive integer")[
  For $n>0$, show that $a approx_n b <=> n | (a-b)$ is an equivalence relation
  on $ZZ$. Describe its classes and prove that there are exactly $n$ of them.
] <co3-exer-modulo-n>

#exercise("A map out of a quotient")[
  Let $h:A -> C$ be a function and define $a approx b <=> h(a)=h(b)$. Use
  the quotient universal property to show
  that $h$ induces a bijection from $A / approx$ to the range of $h$.
] <co3-exer-quotient-map>

#exercise("Two orders on pairs")[
  On $NN times NN$ compare pairs by the product order and by the lexicographic
  order. Show that both are partial orders, determine which is total, and give
  a pair of elements comparable in one order but incomparable in the other.
] <co3-exer-orders-on-pairs>

#exercise("Bounds and extrema")[
  In the divisibility order on $D_30=\{1,2,3,5,6,10,15,30\}$, list all cover
  pairs and draw its Hasse diagram. For $S=\{2,3,5\}$, find its upper bounds and lower bounds, and determine
  all minimal and maximal elements of $S$. Does $S$ have a least or greatest
  element? Justify each answer.
] <co3-exer-bounds-divisors>