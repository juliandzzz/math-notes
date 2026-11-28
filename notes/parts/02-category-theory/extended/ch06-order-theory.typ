#import "/notes/common/template.typ": definition, theorem, proposition, lemma, example, exercise, remark, recall, key-idea, proof, reference-note, lean-source
#import "/notes/common/references.typ": part-ref
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/diagrams.typ": dgm-img

= Order Theory and Thin Categories <extF-order-theory>

A reflexive, transitive relation (a preorder) fails antisymmetry whenever
distinct elements compare in both directions, as with mutual divisibility on
$ZZ$ or mutual provability of formulas. Theorems asserting unique least
elements, meets, or joins fail unless equivalent elements are quotiented into
a partial order. Reversing all comparisons yields a dual order in which every
order-theoretic theorem dualizes automatically (least with greatest, meets with
joins, closure operators with interior operators).

Building on Part II's thin-category view of preorders (@co2-ex-poset), poset
products (@co2-ex-product-poset), and Galois connections
(@co2-ex-adjoint-examples), these notes develop the order-theoretic counterparts
of limits, reflective subcategories, adjunctions, and monotone fixed points.
The order-theoretic exposition follows Davey--Priestley (Chapters 1--2, 4, 7--8,
10) and Burris--Sankappanavar (Chapter I, #("\u{00A7}")#("\u{00A7}")1, 3--5, and Preliminaries).

== Relations, orders and duality <extF-sec-orders>

#recall("Binary relations and their properties")[
  A binary relation on $P$ (a subset $R subset.eq P times P$, written $x R y$),
  together with *reflexivity*, *irreflexivity*, *symmetry*, *antisymmetry*,
  and *transitivity*, is as in #part-ref(<co3-def-relation>, [Part I's definition of a relation])
  (see #part-ref(<co3-sec-properties>, [Part I Chapter 3])). We also call $R$
  *asymmetric* if $forall x, y in P, (x R y => not (y R x))$.
] <extF-def-relation>

Antisymmetry and asymmetry are not variants of one condition: antisymmetry
permits $x R x$, while asymmetry forbids it. An irreflexive transitive
relation is asymmetric, because $x R y$ and $y R x$ together with transitivity
give $x R x$. Conversely, an asymmetric relation is irreflexive and has no
cycles of length two, but it need not be transitive. The strict order of a
poset is the model to keep in mind: it is irreflexive and transitive, and the
non-strict order is recovered by adding the diagonal.

#remark("Preorder and strict-order conventions")[
  Preorders, partial orders, and total orders are as in
  #part-ref(<co3-def-preorder>, [Part I C3's preorder definition]),
  #part-ref(<co3-def-partial-order>, [Part I C3's partial-order definition]), and
  #part-ref(<co3-def-total-order>, [Part I C3's total-order definition]). Here a
  *strict partial order* is irreflexive and transitive; it is *strict total* when
  distinct elements are comparable.
] <extF-def-order>

If $<=$ is a partial order, put $x < y$ exactly when $x <= y$ and
$x != y$. Then $<$ is irreflexive and transitive, and $x <= y$ exactly when
$x < y$ or $x = y$. Conversely, if $<$ is a strict partial order, put
$x <= y$ exactly when $x < y$ or $x = y$; reflexivity is immediate,
antisymmetry uses irreflexivity, and transitivity is a case check. A strict
order is therefore not extra structure on a poset but the same structure with
the diagonal removed.

The divisibility relation on the positive integers, $a <= b$ iff $a$ divides
$b$, is a partial order: reflexivity and transitivity are immediate, and
antisymmetry holds because positive divisors of a positive integer cannot
exceed it. It is not total, since $2$ and $3$ are incomparable. The same
formula on all of $ZZ$ is only a preorder, repaired by quotienting out mutual
divisibility in @extF-ex-divisibility. Subset inclusion on a powerset is a
partial order, total only when the underlying set has at most one element.
The relation "is a prefix of" on finite words is a partial order. It is not
total if the alphabet has at least two letters and has no greatest element if
the alphabet is nonempty. This is the tree order in which a word lies below
its extensions, and it reappears on the nodes of a computation tree.

Recall #part-ref(<co3-def-chain-antichain>, [Part I's definitions of chains and antichains]),
writing $x parallel y$ when $x$ and $y$ are incomparable. A total order is
exactly a poset whose carrier is a chain. In a powerset, every
chain of subsets is linearly ordered by inclusion, while the family of
singletons is an antichain. In the divisibility poset on positive integers, the
powers of a fixed prime form a chain and the primes form an antichain. Chains
measure height in a poset, whereas antichains measure width. Dilworth's theorem,
which lies outside these notes, identifies the width of a finite poset with
the minimum number of chains in a partition.

#remark("Monotone and antitone maps")[
  Monotonicity, order reflection, order embeddings, and order isomorphisms are as in
  #part-ref(<co3-def-monotone>, [Part I C4's monotone-map definition]) and
  #part-ref(<co3-def-order-embedding>, [Part I C4's order-embedding definition]).
  We also use *antitone* for a map reversing order: $x <= y$ implies $f y <= f x$.
] <extF-def-monotone>

An order embedding is automatically injective: if $f x = f y$, then
$f x <= f y$ and $f y <= f x$, so $x <= y$ and $y <= x$, hence $x = y$. A
monotone bijection need not be an order isomorphism. Let $P$ be a two-element
antichain and $Q$ a two-element chain; the bijection sending the two elements
of $P$ to the bottom and top of $Q$ is monotone because $P$ has no nontrivial
comparisons, but its inverse is not monotone. The missing condition is order
reflection ($f x <= f y ==> x <= y$), which forces the inverse of a monotone
bijection to be monotone.

#recall("Dual order, cover relation, and Hasse diagram")[
  By #part-ref(<co3-def-dual-order>, [Part I's dual-order definition]), the *dual*
  $P^op$ has the same carrier as $P$, with $x <= y$ in $P^op$ iff $y <= x$ in
  $P$. By #part-ref(<co3-def-hasse>, [Part I's Hasse-diagram definition]), $y$
  *covers* $x$ (written $x prec y$) when $x < y$ and there is no $z$ with
  $x < z < y$, and for a finite poset the *Hasse diagram* draws $y$ above $x$
  joined by an edge exactly when $x prec y$, omitting loops and comparisons
  implied by transitivity.
] <extF-def-dual>

Duality is a syntactic operation on statements: reverse every $<=$,
interchange $inter.sq$ and $union.sq$, interchange $bot$ and $top$, and interchange least
and greatest. A statement true in every poset has a dual statement true in
every poset, because the dual statement in $P$ is the original statement in
$P^op$. The Hasse diagram of $P^op$ is the diagram of $P$ turned upside down.
A cover need not be unique in either direction: an element can cover several
elements and be covered by several. The finiteness hypothesis in the
definition of the Hasse diagram guarantees that the cover relation
determines the order, since every comparison is then a finite chain of covers.

== Preorders, partial orders and thin categories <extF-sec-preorders>

#recall("Preorders as thin categories")[
  By @extF-def-order, a preorder has reflexive, transitive comparison
  $prec.curly.eq$, and a partial order additionally has antisymmetry. By
  @co2-ex-poset, $P$ forms a thin category whose unique arrow $x -> y$ witnesses
  $x prec.curly.eq y$.
]

In this category, $x$ and $y$ are isomorphic exactly when $x prec.curly.eq y$
and $y prec.curly.eq x$. Thus antisymmetry says precisely that isomorphic
objects are equal, not merely that the hom-sets are thin.

#remark("The quotient of a preorder is a partial order (posetal reflection)")[
  The quotient construction, factorization property, and proof are given in
  #part-ref(<co3-prop-poset-reflection>, [Part I C4's posetal-reflection theorem]).
  In the thin-category correspondence above, it identifies precisely the objects
  isomorphic to one another.
] <extF-prop-posetal-reflection>

#example("Associates under divisibility")[
  On $ZZ$, let $a prec.curly.eq b$ mean that $a$ divides $b$. This is a preorder. It is not
  antisymmetric: $2$ and $-2$ divide each other, and $2 != -2$. The quotient
  classes are ${n, -n}$ for $n != 0$, together with ${0}$. The induced order
  on the quotient is isomorphic to divisibility on the nonnegative integers,
  under ${n, -n} mapsto |n|$ and ${0} mapsto 0$. The class of $1$ is least and
the class of $0$ is greatest, since every integer divides $0$; the zero class
  is not identified with any nonzero class.
] <extF-ex-divisibility>

A functor between thin categories is exactly a monotone map: preserving arrows
is the order-preserving condition, and once the object map is monotone there is
at most one possible image for each arrow. This is why order arguments can be
read categorically without diagram chases. In @extF-ex-divisibility, passing
to the quotient collapses each isomorphic pair ${n, -n}$ into one object,
producing a skeletal thin category.

== Bounds and extremal elements <extF-sec-bounds>

#recall("Upper and lower bounds")[
  Upper bounds, lower bounds, and subsets *bounded above* or *bounded below*
  are as in #part-ref(<co3-def-bounds>, [Part I's definition of bounds]).
  A subset $S subset.eq P$ is *bounded* if it is both bounded above and
  bounded below.
] <extF-def-bounds>

An upper bound need not belong to $S$: in $RR$, $1$ is an upper bound of
$(0, 1)$ and $0$ is a lower bound, although neither lies in the interval. The
empty set is a special case: every element of $P$ is both an upper and a lower
bound of $emptyset$, because the condition is vacuous. Hence $emptyset$ has a
least upper bound exactly when $P$ has a least element, and a greatest lower
bound exactly when $P$ has a greatest element.

#recall("Least, greatest, minimal, and maximal elements")[
  Least and greatest elements of $S subset.eq P$, and minimal and maximal
  elements of $S$, are as in
  #part-ref(<co3-def-least-greatest>, [Part I's definition of least and greatest elements]) and
  #part-ref(<co3-def-minimal-maximal>, [Part I's definition of minimal and maximal elements]).
] <extF-def-extremal>

A least element is minimal: if $s < l$ and $l$ is least, then $l <= s$,
contradicting $s < l$. Minimality is local (no element strictly below) whereas
leastness is global (below every element), so the converse fails, as
@extF-ex-minimal-not-least shows.

#example("Two minimal elements and no least")[
  Let $P = {a, b, c}$ with $a < c$ and $b < c$, and with $a$ and $b$
incomparable. The Hasse diagram is

  #dgm-img("part2-extended-extF-order-theory-229")

  The minimal elements are $a$ and $b$; there is no least element. The greatest
  element is $c$. The subset ${a, b}$ has upper bound $c$ and no lower bound,
  so its supremum is $c$ and its infimum does not exist. The subset ${a}$ has
  least element $a$ and greatest element $a$, so its infimum and supremum are
  both $a$.
] <extF-ex-minimal-not-least>

#definition("Infimum and supremum")[
  Let $S subset.eq P$. The *infimum* of $S$, written $inter.sq S$ or $inf S$, is the
greatest lower bound of $S$; the *supremum*, written $union.sq S$ or $sup S$, is the
least upper bound of $S$. Either may fail to exist. When $S$ is written as a
pair, one writes $x inter.sq y$ and $x union.sq y$ for the infimum and supremum of ${x, y}$.
] <extF-def-infsup>

An infimum or supremum of $S$ need not belong to $S$: in $RR$, $(0, 1)$ has
infimum $0$ and supremum $1$ but neither a least nor a greatest element.
Whenever a greatest element of $S$ exists it equals $sup S$ (and a least
element equals $inf S$), whereas the converse fails whenever the extremum lies
outside $S$.

#proposition("Least and greatest elements, infima and suprema are unique")[
  Let $S subset.eq P$. If $l$ and $l'$ are least elements of $S$, then $l = l'$.
  If $g$ and $g'$ are greatest elements, then $g = g'$. If $m$ and $m'$ are
  infima of $S$, then $m = m'$. If $u$ and $u'$ are suprema of $S$, then $u = u'$.
] <extF-prop-unique-extrema>

#proof[
  If $l$ and $l'$ are least elements of $S$, then $l <= l'$ because $l$ is
  least and $l' in S$, and $l' <= l$ because $l'$ is least and $l in S$.
  Antisymmetry gives $l = l'$. The argument for greatest elements is the same
  with the inequalities reversed. An infimum of $S$ is a greatest element of
  the set of lower bounds of $S$, so two infima are two greatest elements of
  that set and are equal by the previous case. A supremum is a least element
  of the set of upper bounds, so two suprema are equal by the first case.
]

#definition("Bounded poset")[
  A poset is *bounded* if it has a least element $bot$ and a greatest element
  $top$. A bounded lattice is a lattice that is bounded as a poset.
] <extF-def-bounded>

Boundedness is weaker than being a lattice. Take
$bot < a, b < c, d < top$, with $c$ and $d$ incomparable and no other
comparisons. The poset is bounded, but $a$ and $b$ have two minimal upper
bounds $c$ and $d$ and no least upper bound, so it is not a lattice. The empty
set is the reason complete lattices are bounded: in a complete lattice,
$inter.sq emptyset$ is $top$ and $union.sq emptyset$ is $bot$.

#example("Bounds in the divisor lattice of 12")[
  Let $D_12 = {1, 2, 3, 4, 6, 12}$ be ordered by divisibility. Meets are
  greatest common divisors and joins are least common multiples, both computed
  inside $D_12$.

  + For $S = {2, 3}$, the lower bounds are ${1}$ and the upper bounds are
    ${6, 12}$; hence $inf S = 1$ and $sup S = 6$.
  + For $S = {4, 6}$, the lower bounds are ${1, 2}$ and the upper bounds are
    ${12}$; hence $inf S = 2$ and $sup S = 12$.
  + For $S = {2, 4}$, the lower bounds are ${1, 2}$ and the upper bounds are
    ${4, 12}$; hence $inf S = 2$ and $sup S = 4$.
  + For $S = emptyset$, every element is both an upper and a lower bound, so
    $inf emptyset = 12$ and $sup emptyset = 1$.

  The identities $inf emptyset = top$ and $sup emptyset = bot$ hold in every
  bounded lattice.
] <extF-ex-divisor-bounds>

Completeness in @extF-sec-lattices requires every subset to have an infimum
and supremum in $P$, not a least or greatest element inside the subset itself.

== Meets, joins and complete lattices <extF-sec-lattices>

#recall("Lattices, meets, and joins")[
  By #part-ref(<co3-def-lattice>, [Part I's lattice definition]), a *lattice*
  is a poset in which every pair $x, y$ has a *meet* $x inter.sq y$ (infimum of
  ${x, y}$) and a *join* $x union.sq y$ (supremum of ${x, y}$, @extF-def-infsup).
]

#definition("Semilattices and complete lattices")[
  A *meet-semilattice* is a poset in which every pair $x, y$ has a meet
  $x inter.sq y$; a *join-semilattice* is a poset in which every pair has a
  join $x union.sq y$. A *complete lattice* is a poset in which every subset,
  including the empty subset, has both an infimum and a supremum.
] <extF-def-lattice>

#definition("Sublattice and lattice homomorphism")[
  A subset $S subset.eq L$ of a lattice is a *sublattice* if it is nonempty and
  closed under the binary meet and join of $L$. It is a *bounded sublattice*
  if in addition $bot, top in S$. A map $f : L -> M$ between lattices is a
  *lattice homomorphism* if $f (x inter.sq y) = f x inter.sq f y$ and
  $f (x union.sq y) = f x union.sq f y$ for all $x, y$; it is *bounded* if it also preserves
  $bot$ and $top$. A *lattice isomorphism* is a bijective homomorphism whose
  inverse is a homomorphism.
] <extF-def-sublattice>

A sublattice with the inherited order is a lattice, but the converse is false:
a subset can be a lattice in its own right without being closed under the
ambient operations. A nonempty chain in a lattice is a sublattice: any two of
its elements are comparable, so their meet and join are the smaller and larger
elements, respectively, and both lie in the chain. The subgroup lattice
inherits its order from the powerset but need not be a sublattice of it, since
the union of two subgroups need not be a subgroup. It is a complete lattice
under its own order, with intersection as meet and generated subgroup as join.

Preimage along a map is a bounded lattice homomorphism: for $f : X -> Y$, the
map $f^(-1) : cal(P)(Y) -> cal(P)(X)$ preserves intersections and unions and
sends $emptyset$ to $emptyset$ and $Y$ to $X$. Image preserves unions but not
intersections, so it is not a lattice homomorphism in general; this is why
preimage is the better-behaved operation and the one in @extF-sec-galois.

The algebraic presentation of a lattice is a set with two binary operations
satisfying the following identities:

$ x inter.sq y = y inter.sq x, quad x union.sq y = y union.sq x, $
$ x inter.sq (y inter.sq z) = (x inter.sq y) inter.sq z, quad x union.sq (y union.sq z) = (x union.sq y) union.sq z, $
$ x inter.sq (x union.sq y) = x, quad x union.sq (x inter.sq y) = x, $
$ x inter.sq x = x, quad x union.sq x = x. $

The first two lines are commutativity and associativity; the third is
absorption; the fourth is idempotence. The order is recovered from the
operations by $x <= y$ exactly when $x inter.sq y = x$, or equivalently $x union.sq y = y$.

#theorem("The order and algebraic definitions of a lattice agree")[
  Let $L$ be a lattice with order $<=$. Then its meet and join satisfy the
  identities above, and $x <= y$ exactly when $x inter.sq y = x$. Conversely, let
  $L$ be a set with binary operations $inter.sq$ and $union.sq$ satisfying those identities.
  Define $x <= y$ exactly when $x inter.sq y = x$. Then $<=$ is a partial order, and
  $x inter.sq y$ and $x union.sq y$ are the meet and join of $x$ and $y$.
] <extF-thm-lattice-axioms>

#proof[
  *From order to algebra.* Binary meets and joins are commutative because
  ${x, y} = {y, x}$. Associativity follows from the universal property: both
  $(x inter.sq y) inter.sq z$ and $x inter.sq (y inter.sq z)$ are the greatest lower bound of
  ${x, y, z}$, and similarly for joins. For absorption, $x$ is a lower bound
  of $x$ and $x union.sq y$, and any lower bound $z$ of those two satisfies $z <= x$;
  hence $x inter.sq (x union.sq y) = x$. The join absorption is dual. Idempotence follows
  from absorption: $x inter.sq x = x inter.sq (x union.sq (x inter.sq x)) = x$, using
  $x union.sq (x inter.sq x) = x$ and then the first absorption law. Finally, $x <= y$
  implies that $x$ is a lower bound of ${x, y}$ and is above every lower
  bound, so $x inter.sq y = x$; conversely $x inter.sq y = x$ gives $x = x inter.sq y <= y$.

  *From algebra to order.* Reflexivity is $x inter.sq x = x$. If $x inter.sq y = x$ and
  $y inter.sq x = y$, commutativity gives $x = y$, so $<=$ is antisymmetric. If
  $x inter.sq y = x$ and $y inter.sq z = y$, then
  $x inter.sq z = (x inter.sq y) inter.sq z = x inter.sq (y inter.sq z) = x inter.sq y = x$, so $<=$ is transitive.

  *The operations are bounds.* First,
  $(x inter.sq y) inter.sq x = x inter.sq (x inter.sq y) = (x inter.sq x) inter.sq y = x inter.sq y$, so $x inter.sq y <= x$;
  the same computation with $y$ gives $x inter.sq y <= y$. If $z <= x$ and $z <= y$,
  then $z inter.sq x = z$ and $z inter.sq y = z$, hence
  $z inter.sq (x inter.sq y) = (z inter.sq x) inter.sq y = z inter.sq y = z$, so $z <= x inter.sq y$. Thus
  $x inter.sq y$ is the greatest lower bound. For the join, $x inter.sq (x union.sq y) = x$ is
  absorption, so $x <= x union.sq y$, and similarly $y <= x union.sq y$. If $x <= z$ and
  $y <= z$, then $x union.sq z = z$ and $y union.sq z = z$; using the equivalence between
  $a inter.sq b = a$ and $a union.sq b = b$, we get
  $(x union.sq y) union.sq z = x union.sq (y union.sq z) = x union.sq z = z$, so $x union.sq y <= z$. Hence
  $x union.sq y$ is the least upper bound.
]

#key-idea[
  A lattice is an order in which every pair has a best lower and a best upper
  approximation. The algebraic identities are not additional axioms imposed
  from outside; they are the universal properties of those two approximations
  written in equational form. This is why lattice theory can be developed
  either geometrically, through Hasse diagrams, or algebraically, through
  terms and equations.
]

#theorem("Every nonempty finite lattice is complete")[
  Let $L$ be a nonempty finite lattice. Then every subset of $L$ has an
  infimum and a supremum; in particular $L$ is a complete lattice.
] <extF-thm-finite-complete>

#proof[
  *Bottom and top.* Since $L$ is finite and nonempty, it has a minimal element
  $m$: start with any element and replace it by a strictly smaller one as long
  as possible. If $m$ were not least, there would be $x$ with
  $not (m <= x)$. Then $m inter.sq x <= m$, and $m inter.sq x = m$ would give $m <= x$, so
  $m inter.sq x < m$, contradicting minimality. Hence $m = bot$. The dual argument
  gives $top$.

  *All suprema.* We prove by induction on the cardinality of $S subset.eq L$ that
  $S$ has a supremum. For $S = emptyset$, the supremum is $bot$. For
  $S = T union {x}$ with $x in.not T$, the induction hypothesis gives $j = sup T$.
  Then $j union.sq x$ is an upper bound of $S$, and if $u$ is any upper bound of
  $S$, it bounds $T$ and $x$, so $j <= u$ and $x <= u$, hence $j union.sq x <= u$.
  Thus $sup S = j union.sq x$.

  *All infima.* For $S subset.eq L$, let $op("Lb")(S)$ be the set of lower
  bounds of $S$. It is finite, so the previous paragraph gives
  $m = sup op("Lb")(S)$. For each $s in S$, every element of
  $op("Lb")(S)$ is below $s$, so $s$ is an upper bound of
  $op("Lb")(S)$ and $m <= s$; thus $m$ is a lower bound of $S$. If $l$ is
  any lower bound of $S$, then $l in op("Lb")(S)$, so $l <= m$. Hence $m = inf S$.
]

Every complete lattice is bounded (with $top = inter.sq emptyset$ and $bot = union.sq emptyset$),
and by @extF-thm-finite-complete every nonempty finite lattice is complete; for
infinite lattices, boundedness does not imply completeness, and completeness
does not imply distributivity.

#recall("Meets, joins, and extrema as categorical limits")[
  In the thin category associated with a poset (@co2-ex-poset), the product
  universal property (@co2-def-products, worked in @co2-ex-product-poset and
  @co2-ex-products-coproducts) identifies binary products with meets
  $a inter.sq b$ and binary coproducts with joins $a union.sq b$. By
  @co2-thm-empty-limit (and @co2-ex-poset-limit), the empty limit is a terminal
  object (the greatest element $top$) and the empty colimit is an initial
  object (the least element $bot$).
] <extF-prop-meet-product>
More generally, let $P$ be a set-sized poset regarded as a category and
$D : J -> P$ a small diagram. A cone with apex $x$ exists exactly when
$x <= D(j)$ for every object $j$ of $J$; its compatibility equations hold
automatically because the category is thin. Consequently,

$
  op("lim") D &= inter.sq_(j in J) D(j), \
  op("colim") D &= union.sq_(j in J) D(j).
$

Thus a complete lattice is exactly a poset category with all small limits and
colimits. This is the thin case of @co2-def-limit and
@extB-thm-complete: equalizer conditions add no information when parallel
arrows are necessarily equal.

#example("The powerset lattice")[
  For a set $X$, the subsets ordered by inclusion form a complete,
  distributive lattice: $A inter.sq B = A inter B$, $A union.sq B = A union B$,
  $bot = emptyset$, and $top = X$.
  The meet of a family is its intersection and its join is its union. In the
  associated category these are products and coproducts, respectively; the
  product here is intersection, not the cartesian product of the underlying
  sets.
] <extF-ex-powerset>

Completeness can fail even in a bounded lattice. While $(ZZ, <=)$ fails
completeness merely by lacking top and bottom elements, the rational interval
$QQ inter [0, 2]$ is a bounded lattice in which ${q in QQ inter [0, 2] : q^2 < 2}$ has
no supremum: its real supremum $sqrt(2)$ is irrational, and density of $QQ$ leaves
no least rational upper bound.

#example("Lattices from sets, divisibility and algebra")[
  The five lattices below separate boundedness, completeness, modularity,
  distributivity, and Boolean complementation:

  + *Divisibility.* The positive integers under divisibility form a lattice
    with meet $gcd$ and join $lcm$; the divisors of a fixed $n$ form a finite
    sublattice. The whole lattice has $bot = 1$ but no top.
  + *Subgroups.* For a group $G$, subgroups ordered by inclusion form a complete
    lattice with meet $H inter K$ and join the subgroup generated by $H union K$. The
    lattice is not distributive in general: for the Klein four-group it is the
    diamond $M_3$ of @extF-ex-m3.
  + *Ideals.* For a ring $R$, ideals ordered by inclusion form a complete
    lattice with meet $I inter J$ and join $I + J$. The lattice is modular; for
    $ZZ$ it is anti-isomorphic to divisibility on the nonnegative integers,
    with inclusion corresponding to reverse divisibility.
  + *Subspaces.* For a vector space $V$, subspaces ordered by inclusion form a
    complete lattice with meet $U inter W$ and join $U + W$. Three distinct lines
    through the origin in $RR^2$, together with ${0}$ and $RR^2$, form a diamond,
    so the lattice is not distributive.
  + *Open sets.* For a topological space $X$, the open sets ordered by
    inclusion form a complete lattice with join an arbitrary union and meet
    the interior of the intersection. It is a Heyting algebra, generally not
    Boolean; @extF-ex-open-excluded gives the standard failure of excluded
    middle.
]

== Distributive, modular, Boolean and Heyting lattices <extF-sec-algebras>

#definition("Distributive and modular lattices")[
  A lattice is *distributive* if
  $x inter.sq (y union.sq z) = (x inter.sq y) union.sq (x inter.sq z)$ for all $x,y,z$. It is *modular* if
  $x <= y$ implies
  $x union.sq (z inter.sq y) = (x union.sq z) inter.sq y$ for all $z$. The modular law is self-dual.
  The dual distributive law follows from the displayed one by distributivity
  and absorption:
  $
    (x union.sq y) inter.sq (x union.sq z)
      &= x union.sq ((x union.sq y) inter.sq z) \
      &= x union.sq ((x inter.sq z) union.sq (y inter.sq z)) \
      &= x union.sq (y inter.sq z).
  $
] <extF-def-distributive-modular>

#proposition("Every distributive lattice is modular")[
  Let $L$ be a distributive lattice. Then $L$ is modular.
] <extF-prop-distributive-modular>

#proof[
  By the dual distributive law and $x <= y$,
  $ x union.sq (z inter.sq y) = (x union.sq z) inter.sq (x union.sq y) = (x union.sq z) inter.sq y. $
]

#definition("Boolean and Heyting lattices")[
  A *Boolean algebra* is a bounded distributive lattice in which every element
  $x$ has a complement $x'$ satisfying $x inter.sq x' = bot$ and $x union.sq x' = top$.
  A *Heyting algebra* is a bounded lattice equipped with an operation
  $x => y$, the *relative pseudocomplement* of $x$ in $y$, such that
  $z <= x => y$ iff $z inter.sq x <= y$ for all $x,y,z$. Negation is defined by
  $ not x = x => bot . $
] <extF-def-boolean-heyting>

#lemma("Complements in a Boolean algebra are unique")[
  Let $L$ be a Boolean algebra and $x in L$. If $x inter.sq y = bot$ and
  $x union.sq y = top$, then $y = x'$.
] <extF-lem-complement-unique>

#proof[
  Let $y$ be a complement of $x$. Using distributivity and the complement
  laws for $x'$,
  $ y = y inter.sq top = y inter.sq (x union.sq x') = (y inter.sq x) union.sq (y inter.sq x')
    = bot union.sq (y inter.sq x') = y inter.sq x' . $
  The same computation with $y$ and $x'$ interchanged gives $x' = x' inter.sq y$. Hence
  $ y = y inter.sq x' = x' inter.sq y = x' . $
]

The complement is unique when it exists, so it is a function determined by the
order. A bounded distributive lattice may have some complemented elements and
not others; a Boolean algebra is the case where every element is complemented.

#proposition("De Morgan's laws")[
  In a Boolean algebra, $(x inter.sq y)' = x' union.sq y'$ and $(x union.sq y)' = x' inter.sq y'$ for
  all $x, y$.
] <extF-prop-demorgan>

#proof[
  By @extF-lem-complement-unique it is enough to show that $x' union.sq y'$ is a
  complement of $x inter.sq y$. For the meet,
  $ (x inter.sq y) inter.sq (x' union.sq y') = ((x inter.sq y) inter.sq x') union.sq ((x inter.sq y) inter.sq y')
    = bot union.sq bot = bot . $
  For the join, distributivity of $union.sq$ over $inter.sq$ gives
  $ (x inter.sq y) union.sq (x' union.sq y')
    = (x union.sq x' union.sq y') inter.sq (y union.sq x' union.sq y') = top inter.sq top = top . $
  Hence $(x inter.sq y)' = x' union.sq y'$. The other law is the dual computation, or the
  same argument with $inter.sq$ and $union.sq$ interchanged.
]

Every Boolean algebra is a Heyting algebra, with $x => y = x' union.sq y$: if
$z inter.sq x <= y$, then
$z = (z inter.sq x) union.sq (z inter.sq x') <= y union.sq x'$; conversely,
$z <= x' union.sq y$ implies
$ z inter.sq x <= (x' union.sq y) inter.sq x = (x' inter.sq x) union.sq (y inter.sq x) <= y . $

The defining equivalence says that $x => y$ is the greatest element $z$ with
$z inter.sq x <= y$. Equivalently, for each fixed $x$, the map $(- inter.sq x)$ is left
adjoint to $(x => -)$ in the thin category of the lattice: $z inter.sq x <= y$ iff
$z <= x => y$, so implication is uniquely determined by meet as its right
adjoint.

#example([The diamond $M_3$ is not distributive])[
  Let $M_3 = {0, a, b, c, 1}$ with $0 < a, b, c < 1$ and with $a, b, c$
pairwise incomparable. It is a lattice: any two of $a, b, c$ have meet $0$
and join $1$, and comparisons with $0$ and $1$ are automatic. Its Hasse
diagram is

  #dgm-img("part2-extended-extF-order-theory-605")

  Distributivity fails at $a, b, c$:
  $ a inter.sq (b union.sq c) = a inter.sq 1 = a,
    quad (a inter.sq b) union.sq (a inter.sq c) = 0 union.sq 0 = 0, $
  and $a != 0$. The lattice is modular: the only strict comparisons $x < y$
have $x = 0$ or $y = 1$, and the modular law is immediate in those cases.
] <extF-ex-m3>

#example([The pentagon $N_5$ is not modular])[
  Let $N_5 = {0, a, b, c, 1}$ with $0 < a < b < 1$, $0 < c < 1$, and $c$
incomparable with $a$ and $b$. It is a lattice, with the Hasse diagram

  #dgm-img("part2-extended-extF-order-theory-624")

  Take $x = a$, $y = b$, and $z = c$. Then $a <= b$, while
  $ a union.sq (c inter.sq b) = a union.sq 0 = a,
    quad (a union.sq c) inter.sq b = 1 inter.sq b = b, $
  and $a != b$. The modular law therefore fails. The lattice is not
  distributive either: with the same elements,
  $ b inter.sq (a union.sq c) = b inter.sq 1 = b $
  while
  $ (b inter.sq a) union.sq (b inter.sq c) = a union.sq 0 = a . $
] <extF-ex-n5>

#example("Excluded middle fails for open sets")[
  Let $X = RR$ and let $L$ be the lattice of open subsets of $X$. For open
  $U, V$, put $U => V = op("int")((X without U) union V)$. For open $W$,
  $W subset.eq U => V$ holds exactly when $W subset.eq (X without U) union V$,
  because $W$ is open. The latter is equivalent to $W inter U subset.eq V$.
  Hence $L$ is a Heyting algebra with negation $not U = op("int")(X without U)$.

  Take $U = RR without {0}$, which is open. Then
  $not U = op("int")({0}) = emptyset$, so
  $not not U = op("int")(RR without emptyset) = RR$. Thus
  $U union.sq not U = U != RR$: excluded middle fails, and $L$ is not a Boolean
  algebra.
] <extF-ex-open-excluded>

#reference-note[Stone's representation theorem states that every Boolean algebra
is isomorphic to a field of sets, that is, a Boolean subalgebra of a powerset
lattice. This is a statement only: the representation theorem is neither
proved nor used here.]

The powerset lattice is Boolean. The subspace lattice of a vector space is
modular: when $U <= W$, the identity $U + (Z inter W) = (U + Z) inter W$ follows by
writing a vector in the right-hand side as $u+z$, with $u in U subset.eq W$, so
$z in Z inter W$. It need not be distributive: three distinct lines in a plane,
together with the zero subspace and the plane, realize the diamond $M_3$ of
@extF-ex-m3, which is modular but not distributive. Thus modularity is strictly
weaker than distributivity, while the pentagon @extF-ex-n5 shows that not every
lattice is modular. The lattice of open subsets of a topological space is
Heyting but need not be Boolean, as @extF-ex-open-excluded shows. This
distinguishes classical Boolean negation from the intuitionistic
pseudocomplement in a concrete lattice.

== Closure operators and reflective subcategories <extF-sec-closure>

#definition("Closure and interior operators; closure system")[
  A *closure operator* on a poset $P$ is a monotone map $c : P -> P$ that is
  extensive, $x <= c(x)$, and idempotent, $c(c(x)) = c(x)$. An *interior
  operator* is a map $i : P -> P$ that is *contractive*, *monotone*, and
  *idempotent*: $i(x) <= x$ for every $x$, $x <= y ==> i(x) <= i(y)$ for all
  $x, y$, and $i(i(x)) = i(x)$ for every $x$. On a complete lattice $L$, a
  *closure system* is a subset $C subset.eq L$ closed under arbitrary infima,
  including the empty infimum $top$.
] <extF-def-closure-system>

The fixed points of a closure operator $c$ are its *closed* elements, and the
fixed points of an interior operator $i$ are its *open* elements; an interior
operator on $P$ is a closure operator on $P^op$.

Being a closure system is stronger than closure under binary meets: it
includes arbitrary families and the empty family. In a powerset, a closure
system is a family
closed under arbitrary intersections and containing the whole set. Closed sets
of a topology form one; open sets form the dual notion, since arbitrary unions
of opens are open but arbitrary intersections need not be.

#theorem("Closure operators and closure systems are equivalent")[
  For a closure operator $c$ on a complete lattice $L$, $"Fix"(c)$ is a closure
  system and
  $c(x) = inter.sq {y in "Fix"(c) : x <= y}$. Conversely, if $C$ is a closure system,
  this formula defines a closure operator whose fixed points are exactly $C$.
  The two constructions are inverse.
] <extF-thm-closure-systems>

#proof[
  *From a closure operator to a closure system.* Let $S subset.eq "Fix"(c)$ and
  $m = inter.sq S$. For each $s in S$ we have $m <= s$, so $c(m) <= c(s) = s$;
  hence $c(m) <= m$. Extensivity gives $m <= c(m)$, so $m in "Fix"(c)$,
  and $"Fix"(c)$ is a closure system. For $x in L$, let
  $y = inter.sq {z in "Fix"(c) : x <= z}$. The set is nonempty because $top$ is
  fixed, and $y$ is fixed because it is an infimum of fixed points. Since
  $x <= z$ for every $z$ in the set, $x <= y$. Also $c(x)$ is a fixed point
  above $x$, so it belongs to the set and $y <= c(x)$. On the other hand,
  $x <= y$ and monotonicity give $c(x) <= c(y) = y$. Hence $c(x) = y$.

  *From a closure system to a closure operator.* Let $C$ be a closure system
  and define $c(x) = inter.sq {y in C : x <= y}$. The set is nonempty because
  $top in C$. If $x <= x'$, the set for $x'$ is contained in the set for $x$,
  so the infimum over the larger set is below the infimum over the smaller
  one; hence $c(x) <= c(x')$. Every element of the set is above $x$, so
  $x <= c(x)$. Since $C$ is closed under infima, $c(x) in C$; then
  $c(c(x)) = inter.sq {y in C : c(x) <= y} = c(x)$, because $c(x)$ itself belongs
  to the set and is a lower bound of it. Finally, if $x in C$, then $x$ is
the least element of ${y in C : x <= y}$, so $c(x) = x$; conversely
  $c(x) = x$ puts $x in C$. Thus $"Fix"(c) = C$, and the two constructions
  are inverse.
]

Let $i : "Fix"(c) -> L$ be the inclusion and regard $c$ as a map
$L -> "Fix"(c)$. For $x in L$ and fixed $y$,
$c(x) <= y$ iff $x <= i(y)$: one direction uses $x <= c(x)$, and the other
uses monotonicity and $c(y)=y$. Hence $c tack.l i$. Categorically, the fixed
points form a reflective full subcategory, exactly the situation of
@extC-def-reflective. By @co2-def-adjunction and @extC-prop-reflective, the
inclusion $i$ creates all infima (limits) of $"Fix"(c)$ inside $L$, while
suprema (colimits) in $"Fix"(c)$ are formed by applying $c$ to the supremum
in $L$.

#example("Generated subobjects (subgroups as a closure system)")[
  Let $op("Sub")(G)$ be the subgroup lattice of a group $G$. The map
  $S mapsto lr(chevron.l  S  chevron.r)$ sending a subset to the subgroup it generates is left adjoint
to the inclusion $op("Sub")(G) -> cal(P)(G)$:
  $ lr(chevron.l  S  chevron.r) <= H quad <==> quad S subset.eq H . $
  The induced closure operator is $S mapsto lr(chevron.l  S  chevron.r)$, and its fixed points are
  the subgroups. The same pattern gives the ideal generated by a subset of a
  ring, the span of a subset of a vector space, and the $sigma$-algebra generated
  by a family of sets. In each case the right adjoint is an inclusion of a
  closure system.
] <extF-ex-generated-subgroup>

Topological interior is the dual construction: the inclusion of the open sets
into the powerset is left adjoint to the interior, and the composite is an
interior operator rather than a closure operator, exchanging closure under
arbitrary intersections with closure under arbitrary unions. Passing to the dual order
turns that example into the closure-operator case, which is why the same
theorem serves both. A Galois connection between a poset and its dual is often
called *antitone*; the ideal--variety correspondence of algebraic geometry is
the standard example, and it is not a special case of the monotone definition
but of the same definition after reversing one order.

== Galois connections as order-theoretic adjunctions <extF-sec-galois>

#definition("Galois connection")[
  Let $P$ and $Q$ be posets. A pair of maps $l : P -> Q$ and $u : Q -> P$
is a *Galois connection*, written $l tack.l u$, if
  $ l(p) <= q quad <==> quad p <= u(q) $
  for all $p in P$ and $q in Q$. The map $l$ is the *left adjoint* and $u$ is
  the *right adjoint* (the poset specialization of @co2-def-adjunction; see
  @co2-ex-adjoint-examples).
] <extF-def-galois>

The definition is equivalent to two inequalities together with monotonicity:
$p <= u(l(p))$ and $l(u(q)) <= q$. The first comes from the adjunction
with $q = l(p)$, the second with $p = u(q)$. Conversely, monotone $l, u$
satisfying the two inequalities give the equivalence. The inequality form is
easier to verify; the equivalence form matches the categorical notion of
adjunction.

#recall("Galois connections as thin-category adjunctions")[
  As shown in @co2-ex-galois-ceil and summarized in @co2-ex-adjoint-examples,
  a pair of monotone maps $l : P -> Q$ and $u : Q -> P$ between posets is
  an adjunction (@co2-def-adjunction) between their associated thin categories
  if and only if $l tack.l u$: every hom-set in a thin category has size $1$
  when $<=$ holds and $0$ otherwise, so a bijection
  $Q(l(p), q) tilde.eq P(p, u(q))$ reduces to $l(p) <= q <==> p <= u(q)$,
  and naturality is automatic (see also @co2-exer-galois).
] <extF-prop-galois-adjunction>

#theorem("Galois connections and closure operators")[
  (a) If $l tack.l u$ is a Galois connection between posets $P$ and $Q$, then
  $c = u compose l$ is a closure operator on $P$. (b) If $c$ is a closure
  operator on a poset $P$, then $c$, regarded as a map $P -> "Fix"(c)$, is
  left adjoint to the inclusion $"Fix"(c) -> P$, and the induced closure
  operator is $c$ itself.
] <extF-thm-galois-closure>

#proof[
  (a) Monotonicity of $l$ and $u$ follows from the adjunction: if $p <= p'$, then
  $p <= p' <= u(l(p'))$, so $l(p) <= l(p')$; the argument for $u$ is dual.
  Hence $c = u compose l$ is monotone. The inequality
  $p <= u(l(p))$ is exactly $p <= c(p)$, so $c$ is extensive. For
  idempotence, $l(u(l(p))) <= l(p)$ is the second inequality with
  $q = l(p)$; applying the monotone map $u$ gives $c(c(p)) <= c(p)$, while
  extensivity applied to $c(p)$ gives $c(p) <= c(c(p))$. Hence
  $ c(c(p)) = c(p) . $

  (b) Let $i : "Fix"(c) -> P$ be the inclusion. For $p in P$ and
  $q in "Fix"(c)$, the equivalence $c(p) <= q <==> p <= q$ holds: if
  $c(p) <= q$, then $p <= c(p) <= q$; conversely, if $p <= q$, then
  $c(p) <= c(q) = q$. Therefore $c tack.l i$. The composite $i compose c$ is $c$,
  so the closure operator attached to this connection is the original one, and
the fixed points of $c$ are exactly the objects of $"Fix"(c)$.
]

#example("Image and preimage")[
  For a function $f : X -> Y$, direct image and inverse image form a Galois
  connection:
  $f[A] subset.eq B$ iff $A subset.eq f^(-1)[B]$.
  The resulting closure on $cal(P)(X)$ is $A |-> f^(-1)[f[A]]$; it replaces
  $A$ by the union of all fibers of $f$ that meet $A$. Its fixed sets are
  exactly the unions of fibers.
] <extF-ex-image-preimage>

#block(breakable: false)[
  #lean-source("/lean/Categories/OrderTheory.lean", "p5-order-galois")
  #lean-snippet("/lean/Categories/OrderTheory.lean", "p5-order-galois")
]

The displayed Lean region defines the closure operator attached to a Galois
connection and proves its value and extensivity. The construction uses the
monotonicity of the adjoints as well as the unit and counit inequalities;
the inequalities alone do not imply the closure laws. The converse
correspondence with closure systems is proved above in prose.

Adjunctions also explain preservation. If $l tack.l u$ between complete lattices,
then $l$ preserves arbitrary joins and $u$ preserves arbitrary meets:
$ l(union.sq_(i in I) x_i) = union.sq_(i in I) l(x_i), quad
  u(inter.sq_(i in I) y_i) = inter.sq_(i in I) u(y_i). $
These are the thin-category instances of the general theorems that left
adjoints preserve colimits and right adjoints preserve limits
(@co2-cor-left-adjoint-colimits, @co2-thm-right-adjoint-limits). In the
order formulation the reason is direct: for every $q$, the condition
$l(union.sq x_i) <= q$ is equivalent, by adjunction, to $x_i <= u(q)$ for every
$i$, which characterizes the least upper bound of the $l(x_i)$; the meet case
is dual.

== Order in logic, algebra and computation <extF-sec-connections>

Order appears in three guises. In logic, $x <= y$ means that $x$ entails $y$;
in algebra, that $x$ is a subobject of $y$; in computation, that $x$ carries
less information than $y$. The algebraic laws are the same in all three cases;
only the interpretation of the elements and of the comparison changes.

*Logic.* Fix classical or intuitionistic propositional logic with falsity,
conjunction, disjunction, and implication, and let $Phi$ be its set of formulas.
Syntactic provability is the relation $phi tack.r psi$: there is a derivation of
$psi$ from $phi$. It is reflexive and transitive, so it is a preorder, and it is
not antisymmetric: $phi$ and $psi$ may prove each other without being the same
formula. The quotient by mutual provability is the *Lindenbaum algebra*; its
elements are equivalence classes $[phi]$, with $[phi] <= [psi]$ exactly when
$phi tack.r psi$. The class of a theorem is the greatest element, the class of
falsity is the least, conjunction is meet, and disjunction is join. Implication
is the relative pseudocomplement: the deduction theorem
$ gamma, phi tack.r psi quad <==> quad gamma tack.r phi -> psi $
for a single premise $gamma$ becomes the Heyting algebra equivalence
$[gamma] inter.sq [phi] <= [psi] <==> [gamma] <= [phi -> psi]$.
Classical propositional logic has a Boolean Lindenbaum algebra. Intuitionistic
propositional logic has a Heyting one that need not be Boolean, and
@extF-ex-open-excluded is a semantic model of that case.

Three relations must be kept apart. Syntactic provability $tack.r$ is
proof-theoretic and is a preorder on formulas; logical equivalence $eq.triple$,
defined by $phi tack.r psi$ and $psi tack.r phi$, is the equivalence relation of that
preorder, not a new order. Semantic entailment $models$ is model-theoretic:
for classical propositional formulas, $phi models psi$ means that every
valuation satisfying $phi$ satisfies $psi$. For classical first-order
sentences, use structures in place of valuations; for open formulas, test
all premises and the conclusion in the same structure and under the same
assignment to free variables. Soundness gives $phi tack.r psi ==> phi models psi$,
and classical first-order completeness gives the converse for sentences.
The semantic deduction equivalence
$Gamma, phi models psi <==> Gamma models phi -> psi$ holds because implication
is evaluated at the same valuation, or structure and assignment, as the premises.

*Algebra.* Part IV's #part-ref(<co3-unit-groups>, [Chapter 1: Algebraic Structures and Homomorphisms])
develops the subgroup lattice of a group alongside the analogous ideal and
module lattices.

A complete lattice is *algebraic* if each element is a supremum of compact
elements below it; $k$ is *compact* if $k <= sup D$ entails $k <= d$ for some
$d in D$ whenever $D$ is nonempty directed (each pair has an upper bound in
$D$). In $cal(P)(X)$, compact elements are exactly finite subsets: directedness
places any finite subset below a union in one member, while an infinite set is
the directed union of its finite subsets and lies in none. Thus powersets and
finite nondistributive $M_3$ are algebraic, so algebraicity does not imply
distributivity; see Burris--Sankappanavar, *A Course in Universal Algebra*,
Chapter I #("\u{00A7}")4.

*Computation.* @extF-sec-preorders and @extF-sec-galois specialize
@co2-unit-categories and @co2-unit-adjunctions to thin categories. In
computation, an inductive
definition specifies a monotone operator $F$ on a powerset, and its least
fixed point is the set inductively generated by the rules. A program analysis
in least-fixed-point form specifies a monotone transfer function on a complete
lattice of abstract states. Its least fixed point can be computed by Kleene
iteration from bottom when the lattice is finite or the function is $omega$-continuous.

== Monotone fixed points and Knaster--Tarski <extF-sec-fixed-points>

#definition("Fixed, pre-fixed and post-fixed points")[
  For a map $f : P -> P$, the set of *fixed points* is
  $ "Fix"(f) = {x : f(x) = x} , $
  the set of *pre-fixed points* is
  $ "Pre"(f) = {x : f(x) <= x} , $
  and the set of *post-fixed points* is
  $ "Post"(f) = {x : x <= f(x)} . $
] <extF-def-fixed-points>

A fixed point is both pre-fixed and post-fixed, but either condition alone is
weaker. For a monotone map on a complete lattice, the least fixed point is the
infimum of the pre-fixed points; that set is easier to describe than the
fixed-point set and is nonempty because it contains $top$.

#theorem("Knaster\u{2013}Tarski")[
  Let $L$ be a complete lattice and $f : L -> L$ monotone. Then $f$ has a
  least fixed point $mu f$ and a greatest fixed point $nu f$, given by
  $ mu f = inter.sq {x in L : f(x) <= x}, quad
    nu f = union.sq {x in L : x <= f(x)}. $
  Every fixed point $x$ satisfies $mu f <= x <= nu f$.
] <extF-thm-tarski>

#proof[
  Let $A = {x : f(x) <= x}$, the set of pre-fixed points. It is nonempty
  because $top in A$. Put $mu f = inter.sq A$. For every $x in A$ we have
  $mu f <= x$, so monotonicity gives $f(mu f) <= f(x) <= x$. Hence $f(mu f)$
  is a lower bound of $A$, and therefore $f(mu f) <= mu f$. Applying
  monotonicity again, $f(f(mu f)) <= f(mu f)$, so $f(mu f) in A$; since $mu f$
  is a lower bound of $A$, $mu f <= f(mu f)$. Thus $f(mu f) = mu f$, and $mu f$
  is a fixed point. If $x$ is any fixed point, then $x in A$, so $mu f <= x$;
  hence $mu f$ is the least fixed point.

  The greatest fixed point is dual. Let $B = {x : x <= f(x)}$, nonempty
  because $bot in B$, and put $nu f = union.sq B$. For $x in B$, $x <= nu f$ and
  monotonicity gives $x <= f(x) <= f(nu f)$, so $f(nu f)$ is an upper bound
  of $B$ and $nu f <= f(nu f)$. Then $f(nu f) <= f(f(nu f))$, so
  $f(nu f) in B$ and $f(nu f) <= nu f$; equality follows. If $x$ is a fixed
  point, then $x in B$, so $x <= nu f$, and $nu f$ is the greatest fixed point.
]

#proposition("The fixed points form a complete lattice")[
  Let $L$ be a complete lattice and $f : L -> L$ monotone. Then
  $"Fix"(f)$ is a complete lattice. For every $S subset.eq "Fix"(f)$, its
  supremum in $"Fix"(f)$ is the following infimum in $L$:

  $ sup_("Fix"(f)) S = inf { y in L : (forall s in S, s <= y) \
    and f(y) <= y }. $

  Its infimum in $"Fix"(f)$ is the following supremum in $L$:

  $ inf_("Fix"(f)) S = sup { y in L : (forall s in S, y <= s) \
    and y <= f(y) }. $
] <extF-prop-fixed-lattice>

#proof[
  Let $P$ be the set of pre-fixed upper bounds of $S$. It contains $top$. Put
  $q = inf P$. Each $s in S$ is a lower bound of $P$, so $s <= q$. For each
  $y in P$, $q <= y$, hence $f(q) <= f(y) <= y$; thus $f(q) <= q$. Also
  $s = f(s) <= f(q)$ for every $s in S$, so $f(q)$ is an upper bound of $S$.
  Monotonicity and $f(q) <= q$ give $f(f(q)) <= f(q)$, hence $f(q) in P$ and
  $q <= f(q)$. Therefore $q$ is fixed and is the least fixed upper bound of
  $S$: every fixed upper bound belongs to $P$.

  Dually, let $Q$ be the set of post-fixed lower bounds of $S$; it contains
  $bot$. Put $r = sup Q$. Each $s in S$ is an upper bound of $Q$, so $r <= s$.
  For each $y in Q$, $y <= r$ and $y <= f(y)$, hence $y <= f(r)$ and
  $r <= f(r)$. Monotonicity gives $f(r) <= f(s) = s$ for each $s in S$, so
  $f(r)$ is a lower bound of $S$. Since $r <= f(r)$, monotonicity also gives
  $f(r) <= f(f(r))$, so $f(r) in Q$ and $f(r) <= r$. Thus $r$ is fixed and
  is the greatest fixed lower bound of $S$.
]

Monotonicity alone guarantees existence; it does *not* say that iteration from
$bot$ reaches the least fixed point after finitely many steps, or even at stage
$omega$. A finite lattice does guarantee finite stabilization. More generally, if
$f$ preserves suprema of increasing $omega$-chains, iteration converges at their
supremum.

#proposition("Monotone iteration converges to the least fixed point (Kleene iteration)")[
  Let $L$ be a complete lattice, $f : L -> L$ monotone,
  $x_0 = bot$, and $x_(n+1) = f(x_n)$. If $L$ is finite, the sequence is
  eventually constant at $mu f$. If $f$ preserves suprema of increasing
  $omega$-chains, then $x_omega = union.sq_(n in NN) x_n$ is $mu f$.
] <extF-prop-kleene>

#proof[
  The sequence is increasing, by induction from $bot <= f(bot)$ and
  monotonicity. In a finite lattice it must stabilize, and the stable point is
  below every pre-fixed point: if $f(y) <= y$, induction gives $x_n <= y$
  for all $n$. Knaster--Tarski therefore identifies the stable point with $mu f$.

  In the chain-continuous case, the same induction gives $x_n <= y$ for every
  pre-fixed $y$, hence $x_omega <= y$. Preservation of the chain supremum gives
  $ f(x_omega) = union.sq_n f(x_n) = union.sq_n x_(n+1) = x_omega , $
  since dropping the first element does not change the supremum of an increasing chain. Thus $x_omega$ is the least
  fixed point.
]

Finiteness stabilizes the sequence for cardinality reasons; $omega$-continuity makes its limit fixed without any finiteness---specifically at the first equality $f(x_omega) = union.sq_n f(x_n)$ above. Without $omega$-continuity, even stage $omega$ can fail to fix $f$: on the complete chain $NN union {omega, omega + 1}$ ($0 < 1 < dots < omega < omega + 1$), the monotone map defined by $f(n) = n + 1$ and $f(omega) = f(omega + 1) = omega + 1$ gives $x_n = n$ and $x_omega = sup_n n = omega$, yet
$ f(sup_n n) = omega + 1 > omega = sup_n f(n), $
so $mu f = omega + 1$ is reached only at stage $omega + 1$. A sup-preserving map is $omega$-continuous, but not conversely, which is why this case is stated for increasing chains only. The finite case is used in @extF-ex-reachability.

#example("Reachability as a least fixed point")[
  Let a finite directed graph have vertices $V$ and start vertex $s$. On
  $cal(P)(V)$ define
  $ F(S) = {s} union {v in V : "there is" u in S "with" u -> v}. $
  This map is monotone. Its least fixed point is precisely the set of vertices
  reachable from $s$: iterating from $emptyset$ adds the start, then its
  successors, and then successors of those vertices until the finite sequence
  stabilizes. The greatest fixed point has a different meaning in general; it
  collects the largest set closed under the same equation, not merely the
  vertices generated from the start.

  For the graph on ${1, 2, 3, 4}$ with edges $1 -> 2$, $2 -> 3$, $3 -> 2$
  and $2 -> 4$, take
  $ F (S) = {1} union {v : "there is" u in S "with" u -> v}. $
  Starting at $S_0 = emptyset$ gives $S_1 = {1}$,
  $S_2 = {1, 2}$ and $S_3 = {1, 2, 3, 4} = S_4$; the stable set is the
  vertices reachable from $1$, and @extF-prop-kleene identifies it with the
  least fixed point. The greatest fixed point is also ${1, 2, 3, 4}$; adding
  an unreachable self-loop would separate the two.
] <extF-ex-reachability>

#block(breakable: false)[
  #lean-source("/lean/Categories/OrderTheory.lean", "p5-order-tarski")
  #lean-snippet("/lean/Categories/OrderTheory.lean", "p5-order-tarski")
]

The displayed Lean region wraps mathlib's complete-lattice fixed-point
interfaces: it verifies that `OrderHom.lfp` and `OrderHom.gfp` are fixed and
extremal among pre-fixed and post-fixed points. The completeness hypothesis is
`CompleteLattice`; no finiteness and no continuity are assumed. It does not
prove that iteration reaches the fixed point; the iteration results above are
proved in prose under their stated finiteness or continuity hypotheses.

== CPOs and recursive semantics <extF-sec-cpo>

#definition("CPO and Scott continuity")[
  A subset $A$ of a poset is *directed* if it is nonempty and every pair of
  elements of $A$ has an upper bound in $A$. Here a *CPO* means a poset in which
  every directed subset has a supremum; a *pointed CPO* also has a least
  element $bot$. A map between CPOs is *Scott-continuous* if it is monotone
  and preserves suprema of directed subsets.
] <extF-def-cpo>

A CPO need not be a complete lattice: it promises suprema only for directed
subsets. This is enough for recursive semantics when the functionals are
continuous. If $D$ is a pointed CPO and $F : D -> D$ is Scott-continuous, then
Kleene iteration gives
$ mu F = union.sq_(n in NN) F^(n)(bot). $
The iterates form an increasing chain, and continuity makes its supremum a
fixed point; induction shows it is below every pre-fixed point. This is the
CPO counterpart of the $omega$-chain case of @extF-prop-kleene. By contrast,
Knaster--Tarski applies to monotone maps on complete lattices and gives fixed
points without continuity, but does not by itself justify this $omega$-iteration
formula.

In denotational semantics, the order commonly records information or definedness;
directed suprema combine compatible approximations, and a continuous functional
can express one unfolding of a recursive definition. Its least fixed point is
the least solution of the recursive equation. Reachability above is the
set-valued version of the same construction, without attempting to develop a
programming-language semantics here.

#key-idea[
  There are two distinct guarantees: completeness plus monotonicity gives
  least and greatest fixed points (Knaster--Tarski), while a pointed CPO plus
  continuity gives a least fixed point as the supremum of finite unfoldings
  (Kleene). The second yields an explicit $omega$-approximation sequence, and
  its continuity hypothesis is essential to the iteration argument.
]

== Well-foundedness and Zorn's lemma <extF-sec-wellfounded>

#remark("Well-founded relation, well-order, and order type")[
  General well-foundedness and its induction principle are given in
  #part-ref(<ch08-def-well-founded>, [Part I's Extended Note "Inductive Types and Mathematical Structures": definition]) and
  #part-ref(<ch08-thm-wf-induction>, [Part I's Extended Note "Inductive Types and Mathematical Structures": induction theorem]).
  A well-order and its order type were introduced in Part I's Extended Note "Cardinals, Ordinals, and Choice"
  (#part-ref(<ch10-def-wellorder>, [the well-order definition])\;
  #part-ref(<ch10-def-order-iso>, [the order-type definition])).
] <extF-def-wellfounded>

#remark("Well-founded induction")[
  For induction on any well-founded relation, see
  #part-ref(<ch08-thm-wf-induction>, [Part I's Extended Note "Inductive Types and Mathematical Structures": well-founded-induction theorem]).
] <extF-thm-wf-induction>

The same relation supports recursion: a rule assigning $h(x)$ from the
predecessor values $h(y)$ for $r y x$ defines a function recursively. The
general existence-and-uniqueness result is
#part-ref(<ch10-thm-wellfounded-recursion>, [Part I's Extended Note "Cardinals, Ordinals, and Choice": well-founded-recursion theorem])\;
for a well-order this is transfinite recursion. Totality is needed for neither
well-founded induction nor recursion.

#example("Well-founded and total are independent")[
  On the three-element set ${0, 1, 2}$, the strict order $0 < 1$ alone is
  well founded, because every nonempty subset has a minimal element, but it is
  not total: $0$ and $2$ are incomparable. On $ZZ$, the usual strict order is
total but not well founded, since the whole set has no least element. Hence
  neither condition implies the other. A well-order is the conjunction of the
two: a total well-founded order.
] <extF-ex-wf-total>

Order types distinguish well-orders that are not isomorphic. A finite chain
with $n$ elements has order type $n$; the natural numbers with their usual
order have order type $omega$. Adding a new greatest element to $NN$ gives
the order type $omega + 1$, which is not isomorphic to $omega$: the latter has
no greatest element. The arithmetic of these symbols belongs to the cardinal
and ordinal chapter of this Part; here they serve only to show that well-orders
carry more information than their cardinality.

#remark("Zorn's lemma")[
  Under the axiom of choice, Part I's Extended Note "Cardinals, Ordinals, and Choice" states the principle used here in
  #part-ref(<ch10-thm-zorn>, [Part I's Extended Note "Cardinals, Ordinals, and Choice": Zorn-lemma statement]).
] <extF-thm-zorn>

The nonemptiness of $P$ cannot be dropped: the empty poset satisfies the chain
condition vacuously and has no maximal element. Keeping it separate from the
chain condition also separates the two roles in the argument. Zorn's lemma is
an existence statement, not an algorithm.

#remark("Maximality principles")[
  The choice-equivalent forms used here are summarized in Part I's Extended Note "Cardinals, Ordinals, and Choice"
  (#part-ref(<ch10-thm-choice-equivalents>, [the equivalent-forms-of-choice theorem]));
  this chapter uses the order-theoretic form of @extF-thm-zorn for maximality applications.
]

Well-founded induction needs a minimal counterexample; transfinite induction
on a well-order also allows passage to limits, because every initial segment
is well ordered. Zorn's lemma is the non-constructive substitute when the
poset is not assumed well ordered: assume choice, obtain a maximal element,
and use maximality.

== Exercises <extF-sec-exercises>

#exercise("Products and coproducts in a thin category (foundational)")[
  Let $P$ be a poset regarded as a category. Verify directly from the universal
  properties that a binary product is a meet and a binary coproduct is a join.
  Then show that a complete lattice gives all small limits and colimits in this
  category.
] <extF-exer-thin-lattices>

#exercise("The universal property of posetal reflection")[
  Let $P$ be a preorder and $Q$ a poset. Prove that every monotone
  $f : P -> Q$ factors uniquely through $P / tilde.op$. Then give a monotone map
  from a preorder $P$ to a preorder $Q$ that sends two equivalent elements of
  $P$ to distinct elements of $Q$.
] <extF-exer-posetal-reflection>

#exercise("Implication as a right adjoint")[
  For open sets $U,V,W$ in a topological space, verify that
  $U => V = op("int")((X without U) union V)$ satisfies
  $W subset.eq U => V$ iff $W inter U subset.eq V$. Deduce that meet with $U$ is left
  adjoint to implication from $U$.
] <extF-exer-heyting>

#exercise("Abstract iteration and its hypotheses")[
  For a finite directed graph, compute the successive approximants of the
  reachability operator in @extF-ex-reachability. Then on the complete chain
  $NN union {infinity}$ define $f(n)=n+1$ for $n in NN$ and $f(infinity)=infinity$. Show that its
  iterates from bottom do not stabilize at a finite stage, even though $f$ is
  monotone, and identify its least fixed point $infinity$ at stage $omega$.
  Now relabel $infinity$ as $omega$ and adjoin a new greatest element $omega + 1$ (so
  $0 < 1 < dots < omega < omega + 1$), setting $g(n) = n + 1$ for $n in NN$ and
  $g(omega) = g(omega + 1) = omega + 1$. Verify that $g$ is monotone, compute
  $g(sup_n n) = omega + 1 > omega = sup_n g(n)$, locate the exact equality in the proof of
  @extF-prop-kleene that fails without $omega$-continuity, and identify $mu g$.
] <extF-exer-iteration>

#exercise("Prefixes of finite words (foundational)")[
  Let $W$ be the set of finite words over an alphabet $A$, including the
  empty word $epsilon$. Define $u <= v$ when $u$ is a prefix of $v$, that is,
  $v = u w$ for some word $w$.
  (a) Show that $<=$ is a partial order. (b) Show that it is not total when
  $A$ has at least two letters.
  (c) Determine the least element and the maximal elements of $W$. Is there a
greatest element?
] <extF-exer-prefixes>

#exercise("A concrete poset")[
  Let $P = {0, a, b, c, d}$ with $0 < a < c$, $0 < b < c$, and $0 < d$, and
  with $c$ and $d$ incomparable; all other pairs are incomparable unless
  forced by transitivity. The Hasse diagram is

  #dgm-img("part2-extended-extF-order-theory-1214")

  For each of $S = {a, b}$, ${c, d}$, ${a, d}$, ${a, c}$ and $emptyset$,
  compute the upper and lower bounds, the least and greatest elements if they
  exist, and the infimum and supremum if they exist; explain each failure.
] <extF-exer-calculation>

#exercise("Completeness from suprema")[
  Let $P$ be a poset. Show that $P$ is a complete lattice if and only if every
  subset of $P$ has a least upper bound. Deduce the dual statement for greatest
  lower bounds, and explain how the empty subset produces the least element
  and why the hypothesis therefore forces $P$ to be nonempty.
] <extF-exer-complete-sup>

#exercise("The subgroup lattice of the Klein four-group")[
  Let $V_4 = {1, a, b, c}$ be the Klein four-group, with every nonidentity
  element of order $2$. Show that its subgroup lattice is the diamond $M_3$
and that it is not distributive. Identify the three subgroups of order $2$ and
  compute the meet and join of two of them.
] <extF-exer-klein-four>

#exercise("Thin categories (cross-Part)")[
  Regard a preorder $P$ as a category: objects are elements, and there is a
  unique arrow $x -> y$ exactly when $x <= y$. (a) Show that a functor between
  thin categories is a monotone map. (b) Show that an adjunction between thin
  categories is exactly a Galois connection. (c) Show that if $P$ is a poset
  with binary meets, then the meet $x inter.sq y$ is the categorical product of $x$
and $y$. Name Part II's @co2-unit-categories and @co2-unit-adjunctions in your
  answer.
] <extF-exer-thin-categories>

#exercise("Maximal chains from Zorn")[
  Assume Zorn's lemma. Let $P$ be a poset and let $C subset.eq P$ be a chain. Show
  that $C$ is contained in a maximal chain of $P$. State exactly where the
  choice assumption is used, and explain why the result can fail without it.
] <extF-exer-zorn>

#reference-note[
  The order-theoretic results in these notes are standard treatments of preorders,
  lattices, closure systems, Galois connections, fixed points, well-foundedness
  and maximality; see Davey--Priestley, *Introduction to Lattices and Order*,
  Chapters 1--2, 4, 7--8, 10, and Burris--Sankappanavar, *A Course in Universal
  Algebra*, Chapter I, #("\u{00A7}")#("\u{00A7}")1, 3, 4, 5, and the Preliminaries on Zorn's lemma.
  The thin-category, limit and adjunction formulations are linked to Part II's
  definitions and results cited above. The CPO paragraph is a preview of domain
  theory, not a full development of recursive semantics.
]
