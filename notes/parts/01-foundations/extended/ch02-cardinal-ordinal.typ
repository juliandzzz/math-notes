#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/references.typ": part-ref
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": data-table

#let core1 = [Part I]

= Cardinals, Ordinals, and Choice <ch10>

Two sets can be compared in two ways: by counting each of them, or by pairing their elements with nothing left over on either
side. The methods agree for finite sets, which is why counting feels like the definition of size, but only the second mentions
no numbers, so only the second says what it means for two arbitrary sets to have the same size.

That definition immediately produces facts a theory of counting would not predict. The map $n |-> n + 1$ is a bijection from
$NN$ onto the proper subset $NN without {0}$, so an infinite set can be equinumerous with a part of itself; @ch10-ex-hilbert is
the usual picture of the resulting hotel. The sets $NN$, $ZZ$ and $QQ$ all have the same size (@ch10-prop-nn-zz,
@ch10-cor-rationals), while $RR$ does not (@ch10-cor-continuum-uncountable), and Cantor's theorem (@ch10-thm-cantor) shows that
there is no largest size at all: every set is strictly smaller than its power set.

The historical order was the reverse of the logical one used here. Cantor's transfinite ordinals grew out of his work on
derived sets and on trigonometric series in the 1870s and 1880s: they were indices of an iteration before they were sizes of
sets, and the cardinals were isolated afterwards, when the question became how many elements a set has rather than how long a
process runs. Von Neumann's definition of 1923 made each ordinal a particular transitive set well ordered by membership, and
defining the cardinals as the initial ordinals then unified the two notions. That unification is exactly where the axiom of
choice enters the subject.

Throughout these notes, results provable in ZF without choice are separated from
those that require choice: countable choice, Zorn's lemma, and the well-ordering
theorem appear as explicit hypotheses wherever used, and every result is marked
as proved, sketched, or cited.

== Reading Guide

#reading-guide((
  ("Induction and well-founded recursion", [MLC #("\u{00A7}")1.2; #("\u{00A7}")8.4--8.5], [---], [TPIL #("\u{00A7}")8.5]),
  ("Inductive types and structural recursion", [MLC #("\u{00A7}")17.6; #("\u{00A7}")8.4--8.5], [---], [TPIL #("\u{00A7}")7.1--7.6; #("\u{00A7}")8.3]),
  ("Countability, completeness, and model theory", [MLC #("\u{00A7}")5.5; #("\u{00A7}")15.1--15.2], [LAMR #("\u{00A7}")8.7; #("\u{00A7}")10.3], [---]),
))

The primary set-theoretic source is the Open Logic Project's *Set Theory: An Open
Introduction* (Tim Button, Fall 2021 remix, revision 2138a50). The source map is:
equinumerosity and Hilbert's hotel, #("\u{00A7}")#("\u{00A7}")7.1 and 14.1; Cantor--Bernstein, #("\u{00A7}")7.5;
well-orders and order isomorphisms, #("\u{00A7}")#("\u{00A7}")10.3--10.4; von Neumann ordinals and their
basic properties, #("\u{00A7}")#("\u{00A7}")10.5--10.6; order types, successors, and limits, #("\u{00A7}")#("\u{00A7}")10.9--10.10;
ordinal arithmetic, #("\u{00A7}")#("\u{00A7}")13.2--13.5; cardinals and countability, #("\u{00A7}")#("\u{00A7}")14.1--14.4; cardinal
arithmetic, #("\u{00A7}")#("\u{00A7}")15.1--15.3; choice and comparability, #("\u{00A7}")#("\u{00A7}")16.2--16.6. The notes below
retain precise result-level citations and distinguish full proofs, sketches, and
cited results. The presentation develops only the set-theoretic tools needed here;
it is not a systematic treatment of ZF or ZFC.

== Equinumerosity and cardinality <ch10-sec-equinumerosity>

#definition("Equinumerous sets")[
  A map $f : A -> B$ is a *bijection* if it is both injective and surjective. Two sets are *equinumerous*, written $A ~ B$,
  if some bijection $f : A -> B$ exists, and one writes $|A| = |B|$. A set
  $A$ is *dominated* by $B$, written $A prec.curly.eq B$, if there is an injection $A arrow.r.hook B$; $A prec B$ means that $A prec.curly.eq B$
  and not $A ~ B$.
] <ch10-def-equinumerous>

At this point $|A|$ is a symbol: the formula $|A| = |B|$ abbreviates $A ~ B$.
Representing every size by an initial ordinal uses the well-ordering theorem
(@ch10-sec-choice). The full equivalence class of sets of a given size generally
is not itself a set.

#proposition("Equinumerosity is an equivalence relation")[
  For all sets $A$, $B$, $C$: (i) $A ~ A$; (ii) $A ~ B$ implies $B ~ A$; (iii) $A ~ B$ and $B ~ C$ imply $A ~ C$. The
  relation $prec.curly.eq$ is reflexive and transitive.
] <ch10-prop-equinumerosity>

#proof[
  (i) The identity is bijective. (ii) A bijection is injective and surjective, so it has an inverse function, which is again
  bijective. (iii) A composite of bijections is a bijection. The same witnesses serve for $prec.curly.eq$, with "injective" in place of
  "bijective" throughout.
]

#definition("Finite and infinite")[
  For $n in NN$ put $[n] = {0, 1, dots, n - 1}$, so that $[0] = emptyset$. A set $A$ is *finite* if
  $A ~ [n]$ for some $n in NN$, and *infinite* otherwise.
] <ch10-def-finite>

#recall("Finite pigeonhole principle")[
  By @co3-lem-pigeonhole, if $m > n$ then there is no injection $[m] -> [n]$ (since $[m]$
  and $[n]$ admit finite listings without repetitions of lengths $m$ and $n$).
] <ch10-lem-pigeonhole>

Consequently the integer in @ch10-def-finite is unique: if $A ~ [m]$ and $A ~ [n]$ with $m > n$, composing the two bijections
would give an injection $[m] -> [n]$, which @ch10-lem-pigeonhole forbids. So $|A| = n$ is well defined for a finite $A$ and agrees with
the everyday count. A subset of a finite set is finite, by the same induction, and a proper subset of $[n]$ is equinumerous
with $[m]$ for a unique $m < n$.

#definition("Dedekind infinite")[
  A set $A$ is *Dedekind infinite* if there is an injection $f : A arrow.r.hook A$ whose range is a proper subset of
  $A$, that is, if $A ~ B$ for some proper subset $B subset A$. A set that is not Dedekind infinite is
  *Dedekind finite*.
] <ch10-def-dedekind>

#proposition("A Dedekind infinite set is infinite")[
  Every Dedekind infinite set is infinite; equivalently, a finite set is equinumerous with no proper subset of itself.
] <ch10-prop-dedekind-finite>

#proof[
  Let $A$ be finite, say $A ~ [n]$, and suppose $A ~ B$ with $B subset A$ proper. Transporting along a bijection $[n] -> A$
  gives $B' subset [n]$ proper with $[n] ~ B'$. A proper subset of $[n]$ is equinumerous with $[m]$ for some $m < n$, so
  $[n] ~ [m]$ with $m < n$, contradicting the bound in @ch10-lem-pigeonhole.
]

The converse is not available in ZF: without a choice principle there can be an infinite set that is Dedekind finite, so "not
finite" and "equinumerous with a proper part" come apart. That is a limitation of the bijection definition of size, not a gap
in the argument above, and the end of @ch10-sec-choice records it. Under choice the two notions coincide, by
@ch10-thm-comparability (ii).

#example("Hilbert's hotel")[
  The map $s : NN -> NN$, $s (n) = n + 1$, is injective and its range is $NN without {0}$, so $NN$ is Dedekind infinite. In
  the hotel of the name, every room is occupied: a new guest takes room $0$ and each old guest moves from $n$ to $n + 1$,
  which frees room $0$ and displaces nobody. Two new guests move everyone up by two, and a coach carrying $k$ guests moves
  everyone up by $k$. Countably many coaches, each carrying countably many guests, still fit: number the rooms by $NN$ and
  put guest $m$ of coach $n$ in room $2^m (2 n + 1) - 1$, which is a bijection $NN times NN -> NN$ by unique factorization
  (@ch10-lem-pairing). The room number is a code, the exponent recording the guest and the odd factor the coach.
] <ch10-ex-hilbert>

#proposition("The integers are countable")[
  There is an explicit bijection $NN -> ZZ$, namely $f (2 k) = k$ and $f (2 k + 1) = - (k + 1)$; hence
  $NN ~ ZZ$.
] <ch10-prop-nn-zz>

#proof[
  Injectivity: the two clauses have disjoint images, $NN$ and the negative integers, and each clause is injective.
  Surjectivity: $m >= 0$ is $f (2 m)$, and $m < 0$ is $f (2 (-m) - 1)$, since
  $- ((-m - 1) + 1) = m$. So $f$ is a bijection.
]

#definition("Countable sets")[
  A set $A$ is *countable* if $A prec.curly.eq NN$, that is, if there is an injection $A arrow.r.hook NN$; it is *countably infinite* if $A ~ NN$.
  The cardinality of $NN$ is written $aleph_0$, so $A ~ NN$ is $|A| = aleph_0$.
] <ch10-def-countable>

A finite set is countable, since an enumeration of its elements is an injection into $NN$, and $ZZ$ is countable by
@ch10-prop-nn-zz. The convention is that "countable" means "at most countable": the finite sets are counted among the countable
ones, and a set that is not countable is *uncountable*. The definition by injection is equivalent to the one by enumeration ---
a countable set is empty, finite, or in bijection with $NN$ --- and the equivalence uses @ch10-thm-cbs, which is the first result
of the next section.

#lemma("Pairing")[
  The map $pi : NN times NN -> NN$, $pi (m, n) = 2^m (2 n + 1) - 1$, is a bijection.
] <ch10-lem-pairing>

#proof[
  Every positive integer $k$ has a unique representation $k = 2^m q$ with $q$ odd, by unique factorization, and every odd
  positive $q$ is $2 n + 1$ for a unique $n in NN$. So $k |-> (m, n)$ is a function $NN without {0} -> NN times NN$, and it
  is inverse to $(m, n) |-> 2^m (2 n + 1)$. Shifting
  $k$ by one gives $pi$.
]

#proposition("The rationals are countable")[
  There is an injection $QQ arrow.r.hook NN$; with the inclusion $NN subset.eq QQ$ this gives $QQ prec.curly.eq NN$ and
  $NN prec.curly.eq QQ$, and @ch10-thm-cbs then gives $QQ ~ NN$.
] <ch10-prop-qq-countable>

#proof[
  Write a rational $x != 0$ uniquely as $p slash q$ with $q > 0$, $p != 0$, and $op("gcd") (|p|, q) = 1$, and write $0$ as
  $0 slash 1$. The map $x |-> (p, q)$ is injective into $ZZ times (NN without {0})$, since
  $p slash q$ determines $x$. Compose with the bijection $ZZ -> NN$ of @ch10-prop-nn-zz on the first
  coordinate, with $q |-> q - 1$ on the second, and with the pairing $pi$ of @ch10-lem-pairing. The composite is an injection
  $QQ arrow.r.hook NN$.
]

The proposition is the reason the chapter needs Cantor--Bernstein before it can say $|QQ| = aleph_0$: the two injections are
explicit, but no formula for a bijection is on the table. The equality is @ch10-cor-rationals.

#theorem("A countable union of countable sets is countable")[
  Let $(A_n)_(n in NN)$ be a sequence of sets, each countable. Assume the *countable axiom of choice*: every sequence
  $(S_n)_(n in NN)$ of nonempty sets has a choice function, a sequence with $c_n in S_n$. Then $union.big_(n in NN) A_n$ is
  countable.
] <ch10-thm-countable-union>

#proof[
  For each $n$ let $E_n$ be the set of injections $A_n arrow.r.hook NN$, which is nonempty because $A_n$ is countable. The hypothesis,
  applied to $(E_n)$, gives a sequence $(f_n)$ with $f_n in E_n$. For
  For
  $
    x in union.big_(n in NN) A_n,
  $
  let $n_x$ be the least $n$ with $x in A_n$, and define
  $ F (x) = (n_x, f_(n_x) (x)) in NN times NN $.
  If $F (x) = F (y) = (n, m)$ then $n_x = n_y = n$, so $x, y in A_n$ and $f_n (x) = f_n (y) = m$, whence
  $x = y$ by injectivity of $f_n$. Composing $F$ with the bijection $pi$ of @ch10-lem-pairing gives an injection
  $
    union.big_(n in NN) A_n arrow.r.hook NN,
  $
  so the union is countable.
]

The hypothesis is used exactly once, to pass from "each $E_n$ is nonempty" to a sequence of witnesses. A finite union needs no
choice, because finitely many witnesses can be selected by induction; the countable case does, and the end of @ch10-sec-choice
records what fails without it. If the sequence comes with the injections, so that each $A_n$ is *given* as a subset of $NN$,
no choice is used either.

== Countable and uncountable sets <ch10-sec-countability>

Two injections are usually easy to draw, and a bijection is not. The first theorem of this section removes the difficulty: if
each of two sets injects into the other, a bijection exists. The proof is not a composition of the two injections ---
@ch10-ex-two-injections explains why --- but a fixed-point argument on subsets of one of the sets, and it uses no choice, so
comparison of sizes in @ch10-sec-equinumerosity, @ch10-sec-countability and @ch10-sec-cardinal-arithmetic proceeds before ordinals are available.

#theorem("Cantor\u{2013}Bernstein\u{2013}Schr\u{00F6}der")[
  If $A prec.curly.eq B$ and $B prec.curly.eq A$ then $A ~ B$.
] <ch10-thm-cbs>

#proof[
  The idea is to partition $A$ using a fixed point $C$ of a monotone operator on $cal(P)(A)$, and then define the bijection by $f$ on $C$ and $g^(-1)$ on $A without C$.

  Let $f : A -> B$ and $g : B -> A$ be injective, and consider the map
  $ F : cal(P) (A) -> cal(P) (A), quad F (X) = A without g (B without f (X)) $.
  It is monotone. If $X subset.eq Y$, then $f (X) subset.eq f (Y)$, hence $B without f (Y) subset.eq B without f (X)$, hence
  $g (B without f (Y)) subset.eq g (B without f (X))$, and taking complements in $A$ reverses the inclusion once more,
  giving $F (X) subset.eq F (Y)$.

  Let $cal(F) = {X subset.eq A : X subset.eq F (X)}$ and set
  $
    C = union.big_(X in cal(F)) X.
  $
  Every $X in cal(F)$ satisfies $X
  subset.eq F (X) subset.eq F (C)$ by monotonicity, so $C subset.eq F (C)$. Applying monotonicity to this inclusion gives $F
  (C) subset.eq F (F (C))$, which puts $F (C)$ into $cal(F)$ and therefore gives
  $F (C) subset.eq C$. Hence $C = F (C)$, that is, $C = A without g (B without f (C))$.

  Define $h : A -> B$ by $h (x) = f (x)$ for $x in C$ and $h (x) = g^(-1) (x)$ for $x in.not C$. The second clause is
  defined, because $x in.not C = g (B without f (C))$ means that $x = g (b)$ for some
  $b in B without f (C)$.

  *Injectivity.* If $x, y in C$, then $h (x) = h (y)$ gives $f (x) = f (y)$ and $x = y$. If $x, y in.not C$, then
  $g^(-1) (x) = g^(-1) (y)$ gives $x = y$, since $g$ is a function. If $x in C$ and $y in.not C$, then
  $h (x) = f (x) in f (C)$ while $h (y) in B without f (C)$, so the two values lie on opposite sides of the split
  of $B$.

  *Surjectivity.* Let $b in B$. If $b = f (x)$ for some $x in C$ then $h (x) = b$. Otherwise
  $b in B without f (C)$, so $g (b) in g (B without f (C)) = A without C$; the point $g (b)$ is outside $C$, and
  $h (g (b)) = g^(-1) (g (b)) = b$. So $h$ is a bijection.
]

#corollary("The rationals are equinumerous with the naturals")[
  $QQ ~ NN$, that is, $|QQ| = aleph_0$.
] <ch10-cor-rationals>

#proof[
  The inclusion $NN subset.eq QQ$ is injective and @ch10-prop-qq-countable gives an injection $QQ arrow.r.hook NN$, so @ch10-thm-cbs
  applies.
]

While @ch10-thm-cbs establishes antisymmetry for $prec.curly.eq$, power sets prevent the hierarchy of cardinalities from terminating:

#theorem([Cantor])[
  For every set $A$ there is no surjection $A -> cal(P) (A)$; consequently $A prec cal(P) (A)$.
] <ch10-thm-cantor>

#proof[
  Suppose $f : A -> cal(P) (A)$ is surjective and let $D = {a in A : a in.not f (a)}$. Since $f$ is surjective,
  $D = f (b)$ for some $b in A$. Then $b in D$ holds exactly when $b in.not f (b) = D$, which is impossible. So
  no surjection exists. The map $a |-> {a}$ is an injection $A -> cal(P) (A)$, and a bijection would be a surjection, so $A
  prec.curly.eq cal(P) (A)$ holds and $A ~ cal(P) (A)$ does not: by the definition of $prec$, $A prec cal(P) (A)$.
]

The set $D$ is the *diagonal* set: it disagrees with $f (a)$ at the argument $a$ by construction. Two consequences follow.
$cal(P) (NN)$ is uncountable, since $NN$ injects into it and no surjection does. And there is no set of all cardinals, since
every size has a strictly larger power-set size.

#definition("The cardinality of the continuum")[
  For a cardinal $kappa = |K|$ put $2^kappa = |cal(P) (K)| = |{0, 1}^K|$, the cardinality of the set of maps
  $K -> {0, 1}$. The cardinal $frak(c) = 2^(aleph_0)$ is the *continuum*.
] <ch10-def-continuum>

#proposition("The real line has the cardinality of the continuum")[
  $ |RR| = 2^(aleph_0) = frak(c). $
] <ch10-prop-continuum>

#proof[
  For the first injection, send $A subset.eq NN$ to
  $
    sum_(n in A) 10^(-(n + 1)) in RR.
  $
  If $A != B$ and $n$ is the least
  element of their symmetric difference, the two sums differ by at least
  $
    10^(-(n + 1)) - sum_(k > n) 10^(-(k + 1))
    &= (8 \/ 9) 10^(-(n + 1)) \
    &> 0,
  $
  so the map is injective.

  For the second, the map $x |-> (x \/ (1 + |x|) + 1) \/ 2$ is a bijection $RR -> (0, 1)$. Expand $y in (0, 1)$ in binary,
  choosing the expansion that is eventually $0$ when there is a choice; this is the unique expansion that is not eventually
  $1$, and it is determined by the set ${n in NN : "the" n "-th binary digit of" y "is" 1}$. Distinct $y$ have distinct such
  sets, so this is an injection $RR -> cal(P) (NN)$.

  Both injections exist, so @ch10-thm-cbs gives $RR ~ cal(P) (NN)$, and $|cal(P) (NN)| = 2^(aleph_0)$ by @ch10-def-continuum.
]

#corollary("The real line is uncountable")[
  $aleph_0 < frak(c)$; in particular $RR$ is uncountable.
] <ch10-cor-continuum-uncountable>

#proof[
  $NN prec.curly.eq RR$ by inclusion and $RR ~ cal(P) (NN)$, while @ch10-thm-cantor gives $NN prec cal(P) (NN)$. Transporting the
  strict inequality along the bijection gives $aleph_0 < frak(c)$.
]

#definition("Comparison of cardinalities")[
  For cardinals $kappa = |A|$ and $lambda = |B|$, write $kappa <= lambda$ if $A prec.curly.eq B$, and $kappa < lambda$ if
  $kappa <= lambda$ and $kappa != lambda$. The definition does not depend on the representatives: a bijection
  $A -> A'$ carries injections $A -> B$ to injections $A' -> B$.
] <ch10-def-cardinal-order>

The relation $<=$ is reflexive and transitive, by @ch10-prop-equinumerosity, and antisymmetric by @ch10-thm-cbs; so the
cardinalities of sets form a partial order. That is as much as ZF provides: linearity of the order, the statement that any two
cardinals are comparable, is equivalent to a choice principle, and @ch10-sec-choice is where that is stated. The strict order
is the one Cantor's theorem makes unbounded, and the continuum sits above $aleph_0$ in it.

#example("Two injections, no visible bijection")[
  Let $A = (0, 1)$ and $B = [0, 1]$, with $i : A -> B$ the inclusion. The affine map
  $j (x) = x \/ 4 + 1 \/ 8$ sends $[0, 1]$ into $(1 \/ 8, 3 \/ 8) subset.eq (0, 1)$, so $j : B -> A$ is injective
  too. Neither map is surjective, and both composites $j compose i$ and $i compose j$ are $j$ itself, which is not the
  identity on either set. So no composition of the two injections is the bijection that @ch10-thm-cbs promises; the fixed
  point argument has to produce a different map, and it does.
] <ch10-ex-two-injections>

== Cardinal arithmetic <ch10-sec-cardinal-arithmetic>

Cardinal sum, product, and exponentiation lift disjoint union, Cartesian product, and function space to cardinalities. Because
each is defined on representative sets, @ch10-lem-cardinal-ops first verifies invariance under bijection; the algebraic laws of
@ch10-prop-cardinal-laws then follow in ZF from explicit bijections, whereas infinite cardinal absorption (@ch10-thm-absorption)
requires the well-ordering theorem and transfinite induction.

#definition("Cardinal sum, product and power")[
  Let $kappa = |A|$ and $lambda = |B|$, and let $A union.sq B = (A times {0}) union (B times {1})$ be the disjoint union. Put
  $ kappa + lambda = |A union.sq B|, quad kappa dot lambda = |A times B|, quad kappa^lambda = |A^B| $,
  where $A^B$ is the set of functions $B -> A$.
] <ch10-def-cardinal-ops>

#lemma("The operations are well defined")[
  If $A ~ A'$ and $B ~ B'$ then $A union.sq B ~ A' union.sq B'$, $A times B ~ A' times B'$ and $A^B ~ A'^(B')$.
] <ch10-lem-cardinal-ops>

#proof[
  Let $f : A -> A'$ and $g : B -> B'$ be bijections. On the disjoint union, send $(a, 0)$ to $(f (a), 0)$ and
  $(b, 1)$ to $(g (b), 1)$: this is bijective because each clause is. On the product, send $(a, b)$ to
  $(f (a), g (b))$, with inverse $(a', b') |-> (f^(-1) (a'), g^(-1) (b'))$. On the function set, send
  $phi : B -> A$ to $f compose phi compose g^(-1) : B' -> A'$, with inverse
  $psi |-> f^(-1) compose psi compose g$. None of the three constructions uses a choice principle: the maps are
  given by formulas in the given bijections.
]

#proposition("Laws of cardinal arithmetic")[
  For all cardinals $kappa$, $lambda$, $mu$: (i) $kappa + lambda = lambda + kappa$ and $kappa dot lambda = lambda dot
  kappa$; (ii) $kappa + 0 = kappa$, $kappa dot 0 = 0$, $kappa dot 1 = kappa$, $kappa^1 = kappa$, $1^kappa = 1$ and
  $kappa^0 = 1$;
  (iii) $kappa^(lambda + mu) = kappa^lambda dot kappa^mu$; (iv) $(kappa dot lambda)^mu = kappa^mu dot lambda^mu$; (v)
  $(kappa^lambda)^mu = kappa^(lambda dot mu)$; (vi)
  $
    kappa dot (lambda + mu) = kappa dot lambda + kappa dot mu.
  $
] <ch10-prop-cardinal-laws>

#proof[
  Each clause is witnessed by a bijection, and none of the bijections uses choice. (i) Swap the tags of the disjoint union,
  and swap the coordinates of the product. (ii) The disjoint union with $emptyset$ is the set itself, the product with
  $emptyset$ is empty, the product with a singleton is a copy of the set, and there is exactly one map from $emptyset$ to
  any set, and exactly one map from $emptyset$ to $emptyset$. (iii) A map
  $B union.sq C -> A$ restricts to a pair of maps $B -> A$ and $C -> A$, and every pair arises from exactly one map;
  restriction and pairing are inverse. (iv) A map $C -> A times B$ is the same thing as a pair of maps $C -> A$ and $C ->
  B$, by composing with the projections and pairing. (v) A map $C -> A^B$ is the same thing as a map
  $B times C -> A$, by $phi |-> ((b, c) |-> phi (c) (b))$ and $psi |-> (c |-> (b |-> psi (b, c)))$: this is
  currying, and the two displayed formulas are inverse. (vi) A map out of $A times (B union.sq C)$ is a map out of
  $A times B$ or a map out of $A times C$ according to the tag in the second coordinate, and conversely; the two
  directions are inverse by construction.
]

#theorem("Arithmetic at aleph_0: sum")[
  $ aleph_0 + aleph_0 = aleph_0. $
] <ch10-thm-aleph0-add>

#proof[
  By @ch10-def-cardinal-ops it suffices to exhibit a bijection $NN union.sq NN -> NN$. Send $(n, 0)$ to $2 n$ and
  $(n, 1)$ to $2 n + 1$. This is injective: $2 n = 2 m$ forces $n = m$, $2 n + 1 = 2 m + 1$ forces $n = m$, and
  the images of the two clauses are disjoint. It is surjective, because an even number is $2 n$ and an odd number is $2 n +
  1$. So $NN union.sq NN ~ NN$.
]

#theorem("Arithmetic at aleph_0: product")[
  $ aleph_0 dot aleph_0 = aleph_0. $
] <ch10-thm-aleph0-mul>

#proof[
  @ch10-lem-pairing exhibits a bijection $NN times NN -> NN$, namely $(m, n) |-> 2^m (2 n + 1) - 1$. So
  $NN times NN ~ NN$, which is the statement.
]

#theorem("Absorption of infinite cardinals")[
  Assume the well-ordering theorem (@ch10-thm-choice-equivalents). If $kappa$ and $lambda$ are infinite cardinals then
  $ kappa + lambda = kappa dot lambda = max (kappa, lambda). $
] <ch10-thm-absorption>

#proof-sketch[
  Assume $kappa <= lambda$, so that $max (kappa, lambda) = lambda$. Then $lambda <= kappa + lambda$ and
  $lambda <= kappa dot lambda$, while
  $
    kappa + lambda
    &<= lambda + lambda \
    &= 2 dot lambda \
    &<= lambda dot lambda,
  $
  and $kappa dot lambda <= lambda dot lambda$. So it is enough to know $lambda dot lambda = lambda$ for an infinite
  cardinal $lambda$. That is the missing argument: $lambda$ is an initial ordinal, and $|alpha times alpha| = |alpha|$ for
  every infinite ordinal $alpha$, proved by transfinite induction on $alpha$ using the canonical well-order of
  $alpha times alpha$. Open Logic #("\u{00A7}")15.2 proves it in full, from Lemma 15.8 to Theorem 15.11; the reduction above is
  what this chapter uses. Initial ordinals such as $omega$ (and $omega_1$ via Hartogs's theorem, @ch10-thm-hartogs) exist without choice; the well-ordering theorem is needed here so that every infinite set---and thus arbitrary infinite cardinals $kappa$ and $lambda$---has an initial-ordinal representative (@ch10-def-initial-ordinal).
]

#corollary("Arithmetic of the continuum")[
  $frak(c) + frak(c) = frak(c)$, $frak(c) dot frak(c) = frak(c)$ and $frak(c)^(aleph_0) = frak(c)$.
] <ch10-cor-continuum-arithmetic>

#proof[
  Identify $frak(c)$ with $cal(P)(NN)$. For the sum, encode the summand
  index in one bit: send $(i,A)$, for $i in {0,1}$, to
  ${n+1 : n in A}$ with $0$ adjoined exactly when $i=1$. For the product, send
  $(A,B)$ to ${2n : n in A} union {2n+1 : n in B}$. Both maps are bijections
  and need no choice. For the third identity,
  $
    frak(c)^(aleph_0)
    &= (2^(aleph_0))^(aleph_0) \
    &= 2^(aleph_0 dot aleph_0) \
    &= 2^(aleph_0),
  $
  by
  @ch10-prop-cardinal-laws (v) and @ch10-thm-aleph0-mul.
]

#example("A cardinal computation")[
  Compute $aleph_0 + frak(c)$, $aleph_0 dot frak(c)$, $frak(c) + frak(c)$ and $aleph_0^(aleph_0)$. The first two are
  $frak(c)$ by @ch10-thm-absorption, since $aleph_0 <= frak(c)$. The third is $frak(c)$ by @ch10-cor-continuum-arithmetic. For
  the last,
  $
    2^(aleph_0)
    &<= aleph_0^(aleph_0) \
    &<= (2^(aleph_0))^(aleph_0) \
    &= frak(c),
  $
  because $2 <= aleph_0$ and
  exponentiation is monotone in the base; both ends are $frak(c)$, so $aleph_0^(aleph_0) = frak(c)$. Thus the bases $2$,
  $aleph_0$, and $frak(c)$ all give $frak(c)$ at exponent $aleph_0$. Over base $frak(c)$, raising the exponent from $aleph_0$
  to $frak(c)$ changes the value, while the bases $2$, $aleph_0$, and $frak(c)$ all yield $2^(frak(c))$ at exponent $frak(c)$.
  Assume the well-ordering theorem (equivalently AC). By absorption,
  $aleph_0 dot frak(c) = frak(c)$, so the exponent law gives
  $ frak(c)^(frak(c)) = (2^(aleph_0))^(frak(c)) = 2^(aleph_0 dot frak(c)) = 2^(frak(c)) . $
  Since $2 <= aleph_0 <= frak(c)$, injections between these bases induce injections between their function sets with
  domain of size $frak(c)$; hence $2^(frak(c)) <= aleph_0^(frak(c)) <= frak(c)^(frak(c))$. Therefore
  $
    aleph_0^(frak(c))
    &= frak(c)^(frak(c)) \
    &= 2^(frak(c)) \
    &> frak(c),
  $
  where the strict inequality is Cantor's theorem.
] <ch10-ex-cardinal-computation>

The Lean module checks the definitions and the continuum's absorption facts directly; it is a companion, not a formalization.

#lean-source("/lean/Foundations/CardinalAndOrdinal.lean", "p5-card-arithmetic")
#lean-snippet("/lean/Foundations/CardinalAndOrdinal.lean", "p5-card-arithmetic")

The five declarations say the following. `cantor` is Cantor's theorem in the form $a < 2^a$ for every cardinal $a$, which is
@ch10-thm-cantor once $2^a$ is read as the cardinality of the power set. `continuum_eq_two_power_aleph0` states `continuum =
2 ^ aleph0`, the identity of @ch10-def-continuum, and `mk_real_eq_continuum` states `Cardinal.mk Real = continuum`, which is
@ch10-prop-continuum: mathlib's cardinals are a quotient of types, `Cardinal.eq` reads `#alpha = #beta` as `Nonempty (alpha ~= beta)`, and
`#alpha` is `Cardinal.mk alpha`. The last two clauses, `continuum_add_continuum` and `continuum_mul_continuum`, prove $frak(c) +
frak(c) = frak(c)$ and $frak(c) dot frak(c) = frak(c)$ by rewriting with the general lemmas.

The general lemmas carry hypotheses that the prose statement of @ch10-thm-absorption hides: `add_eq_max : \u{2135}_0 <= a -> a + b = max a
b` and `mul_eq_max : \u{2135}_0 <= a -> \u{2135}_0 <= b -> a * b = max a b`. The module discharges them with `Cardinal.aleph0_le_continuum`, so
only the instance at $frak(c)$ is checked; the general law is cited, not proved. Two substantial ingredients remain outside
the Lean companion: transfinite recursion together with the well-ordering theorem that yields initial ordinals, and
@ch10-thm-countable-union, whose countable-choice hypothesis is not isolated there.

== Well-orderings and ordinals <ch10-sec-ordinals>

Recursion past $NN$ requires replacing $(NN, <)$ with arbitrary well-orders. Representing the order types of well-orders as
canonical transitive sets --- von Neumann ordinals --- turns isomorphism classes of well-orders into comparable sets via
@ch10-thm-ordinal-representation.

#definition("Well-order")[
  A *well-order* on a set $W$ is a linear (total) order $<$ on $W$ (the strict order of a
  total order in the sense of @co3-def-total-order, specializing @co3-def-partial-order)
  such that every nonempty subset of $W$ has a least element. A
  *well-ordered set* is a set equipped with a well-order. An *initial segment* of $(W, <)$ is a set
  ${v in W : v < w}$ for some $w in W$, or $W$ itself.
] <ch10-def-wellorder>

Every finite linear order is a well-order; $(NN, <)$ is one; $(ZZ, <)$ is not, since $ZZ$ has no least element;
$(QQ, <)$ is not, since ${q in QQ : q > 0}$ has no least element. A linear order is a well-order exactly when it has no
infinite descending sequence: such a sequence has no least term, and the converse needs dependent choice, the one place in
this section where a choice principle is felt. The least-element formulation is the one used below.

#definition("Order isomorphism and order type")[
  A map $f : (W, <) -> (W', <')$ is an *order isomorphism* if it is bijective and $x < y$ exactly when
  $f (x) <' f (y)$. One writes $(W, <) tilde.equiv (W', <')$, and the *order type* of a well-ordered set is its class
  under $tilde.equiv$.
] <ch10-def-order-iso>

Order isomorphism is an equivalence relation, by the argument of @ch10-prop-equinumerosity applied to the order-preserving
structure, so "the order type of $W$" is a well-defined object of the same informal kind as "the cardinality of $A$" was in
@ch10-sec-equinumerosity. The content of the next theorem is that the order types of well-orders can be represented by canonical sets, one
per type, and those sets are the ordinals.

#theorem("Every well-order is isomorphic to a unique ordinal")[
  For every well-ordered set $(W, <)$ there is exactly one ordinal $alpha$ with $(W, <) tilde.equiv (alpha, in)$.
] <ch10-thm-ordinal-representation>

#proof-sketch[
  Define $f(w)={f(v): v<w}$ by @ch10-thm-transfinite-recursion. For $v<w$,
  we have $f(v) in f(w)$ and hence $f(v) != f(w)$ by Foundation, so $f$ is
  injective. The range is transitive, and membership on it corresponds exactly
  to $<$ by the defining equation. For uniqueness, an order isomorphism between
  two ordinals fixes each element by induction, since that element is the set
  of its predecessors. Hence the range is the unique ordinal of this type.
]

#definition("Von Neumann ordinals")[
  A set $alpha$ is *transitive* if
  $
    union.big alpha subset.eq alpha,
  $
  that is, if every element of an element of $alpha$ is an element of $alpha$. It is an *ordinal* if it is transitive and the relation $in$ well-orders it.
] <ch10-def-von-neumann>

The first ordinals are $0 = emptyset$, $1 = {0}$, $2 = {0, 1}$, $3 = {0, 1, 2}$, and so on; the finite ordinals are the
natural numbers, and $omega = {0, 1, 2, dots}$ is the set of them. An ordinal is the set of the ordinals below it, which is
the content of @ch10-prop-ordinal-basic (iii), and this is why the same symbol can serve as a position in a well-order and as a
set.

#proposition("Basic properties of ordinals")[
  (i) Every element of an ordinal is an ordinal. (ii) For ordinals $alpha$, $beta$, exactly one of
  $alpha in beta$, $alpha = beta$, $beta in alpha$ holds. (iii) $alpha = {beta : beta in alpha} = {beta : beta < alpha}$.
  (iv) Every nonempty set of ordinals has an $in$-least element, so $in$ well-orders any set of ordinals.
] <ch10-prop-ordinal-basic>

#proof[
  (i) If $beta in alpha$ then $beta subset.eq alpha$ and $in$ well-orders $beta$ as a restriction of the well-order of
  $alpha$; transitivity follows because $x in y in beta$ gives $x, y, beta in alpha$ and $x in beta$. (ii) Suppose
  $alpha$. (ii) Let $C=alpha inter beta$, a transitive subset of both. If $C$ is
  proper in $alpha$, let $a$ be the least element of $alpha without C$. Then
  all elements of $a$ are in $C$, and every element of $C$ is below $a$, since
  transitivity of $C$ would otherwise put $a$ in $C$. Thus $C=a in alpha$.
  The same applies if $C$ is proper in $beta$. It cannot be proper in both,
  since $C in alpha$ and $C in beta$ would imply $C in C$. Hence $alpha=beta$,
  $alpha in beta$, or $beta in alpha$, exclusively. (iii) Both inclusions hold because every element of $alpha$ is an
  ordinal and $beta in alpha$ is $beta < alpha$. (iv) Comparability is (ii), and the least element of a nonempty $S$ is the
  least element of $S inter gamma$ for any $gamma in S$, which is nonempty unless $gamma$ is already least.
]

#definition("Successor and limit ordinals")[
  The *successor* of an ordinal is $alpha + 1 = alpha union {alpha}$. A nonzero ordinal $lambda$ is a *limit* ordinal if
  $
    lambda = union.big lambda,
  $
  that is, if it has no greatest element and is not a successor. The least limit ordinal is
  $omega$.
] <ch10-def-successor-limit>

The notation $alpha + 1$ for the successor is the same as ordinal addition by $1$ in @ch10-def-ordinal-add; the two agree, and
the agreement is part of the arithmetic of @ch10-sec-ordinal-arithmetic. The successor of an ordinal is strictly larger than it, and there is no
ordinal between the two, so the successors and the limits exhaust the nonzero ordinals.

#definition("The first uncountable ordinal")[
  $omega_1$ is the least ordinal that does not inject into $omega$, equivalently the least uncountable ordinal. Thus
  $omega_1 = {alpha : alpha < omega_1}$ is the set of all countable ordinals: every $alpha < omega_1$ injects into $omega$,
  while no injection $omega_1 -> omega$ exists.
] <ch10-def-omega-one>

The ordinal $omega_1$ exists in ZF: Hartogs' lemma (@ch10-thm-hartogs) produces, for the set $NN$, an ordinal that does not
inject into $NN$, and the least such ordinal is $omega_1$. It is a limit ordinal; in ZFC it is the initial ordinal of
cardinality $aleph_1$ (so $|omega_1| = aleph_1$), as stated in @ch10-prop-aleph. The phrase "least ordinal not
equinumerous with $omega$" would be incorrect: finite ordinals already fail to be equinumerous with $omega$.

#remark("Burali-Forti")[
  There is no set of all ordinals. If $Omega$ were such a set, it would be transitive, since elements of ordinals are
  ordinals, and well ordered by $in$, so it would be an ordinal and hence $Omega in Omega$, which @ch10-prop-ordinal-basic
  (ii) forbids. The argument is not a contradiction in ZF: it shows that "the ordinals" is a proper class, and the
  hypothesis that it is a set is what fails. The same shape of argument gives Russell's paradox for the set of all sets
  (Open Logic #("\u{00A7}")10.9 places the two side by side). No formalization of this chapter needs the statement, because the Lean
  development works with a type of ordinals rather than a set of all of them (@ch10-sec-connections).
]

== Transfinite induction and recursion <ch10-sec-transfinite>

Both transfinite induction and transfinite recursion are theorems of ZF that rely only on well-foundedness (and Replacement
for collecting partial functions), not on totality or on anything specific to $omega$; relaxing "least element" to "minimal
element" directly yields general well-founded recursion (@ch10-thm-wellfounded-recursion).

#theorem("Transfinite induction")[
  Let $alpha$ be an ordinal and $S subset.eq alpha$. If for every $beta < alpha$ the inclusion
  ${gamma : gamma < beta} subset.eq S$ implies $beta in S$, then $S = alpha$.
] <ch10-thm-transfinite-induction>

#proof[
  If $S != alpha$, then $alpha without S$ is nonempty and, since $alpha$ is well ordered by $in$, has a least element
  $beta$. Every $gamma < beta$ lies in $S$ by minimality, so the hypothesis gives $beta in S$, which is a contradiction.
]

In practice the hypothesis is checked in three cases: at $beta = 0$ it is vacuous, so $0 in S$; at a successor
$beta = gamma + 1$, its predecessors are exactly those below $gamma$ together
with $gamma$, and at a limit $lambda$ the hypothesis is that all smaller ordinals
are in $S$. In a successor step a proof that needs only $gamma in S$ suffices.

#theorem("Transfinite recursion")[
  Let $(W,<)$ be a well-ordered set and $G$ a definable rule assigning a set
  to every function whose domain is a proper initial segment of $W$. Then there
  is exactly one function $F$ with domain $W$ such that $F(w)=G(F_w)$ for all
  $w in W$, where $F_w$ is its restriction to ${v : v<w}$. If all outputs of
  $G$ lie in a fixed set $X$, then $F:W -> X$.
] <ch10-thm-transfinite-recursion>

#proof[
  Say that a function $g$ on an initial segment of $W$ is _admissible_ if $g(w)=G(g_w)$ for every
  $w$ in its domain.

  *Uniqueness.* If $F$ and $F'$ both satisfy the recursion, let $w$ be the least point at which they differ. On the
  predecessors of $w$ they agree, so $G$ gives them the same value at $w$, a contradiction.

  *Agreement.* Two admissible functions agree on the intersection of their domains, by the same least disagreement argument
  applied to the common initial segment.

  *Existence.* For each $w$ construct the unique admissible function with domain
  ${v : v<=w}$ by induction on $w$. By Replacement, the unique admissible
  functions with these domains for all predecessors of $w$ form a set. Their
  union is a function on ${v : v<w}$ by agreement, and adjoining the value that
  $G$ assigns to it gives the desired admissible function at $w$. Finally
  Replacement over $W$ and union yield $F$ with domain $W$.
]

The proof uses only that a nonempty set of points has a least element and that the predecessors of a point form a set.
Replacing "least element of a nonempty subset" by "minimal element", which is what well-foundedness provides, gives the
general principle. That is the form in which the principle is used in programming, and it is the form Lean's `WellFounded.fix`
states.

#theorem("Well-founded recursion")[
  Let $r$ be a well-founded relation on a set $A$, $X$ a set, and $G$ a rule assigning an element of $X$ to every pair $(a,
  g)$ with $a in A$ and $g : {b in A : r b a} -> X$. Then there is exactly one $F : A -> X$ with
  $F (a) = G (a, F "on the" r "-predecessors of" a)$ for every $a in A$.
] <ch10-thm-wellfounded-recursion>

#proof[
  Use admissible partial functions with downward closed domains: a domain
  containing $a$ must include each $r$-predecessor of $a$. Two such functions
  agree on the intersection by considering an $r$-minimal point of disagreement,
  where all predecessor values already agree. Their union over all admissible
  functions (a set of subsets of $A times X$) is therefore admissible. If its
  domain omits any point, choose an $r$-minimal omitted point $a$. All its
  predecessors lie in the domain, so adding the value given by $G$ at $a$
  gives a larger admissible function, contrary to the definition of the union.
]

Ordinal addition and multiplication are defined by this principle in @ch10-sec-ordinal-arithmetic, with $W$ a well-order and
$G$ reading off the value at a successor or a limit. The general form is the one that measures termination: a recursive
definition is legitimate when the relation "the argument of this call is smaller than that of the enclosing call" is well
founded, and the ordinal-valued rank of that relation is the measure that proves it (@ch10-sec-connections).

== Well-foundedness and Zorn's lemma <ch10-sec-wellfounded>

#remark("Well-founded relation, well-order, and order type")[
  A well-founded relation need not be transitive or total; the general definition is
  @ch08-def-well-founded. A well-order is a total order whose strict part is
  well-founded, and the order-type notion is as in @ch10-def-order-iso.
] <ch10-def-wellfounded>

#remark("Well-founded induction")[
  The induction principle for any well-founded relation, and its minimal-counterexample
  proof, are given in @ch08-thm-wf-induction.
] <ch10-thm-wf-induction>

The same relation supports recursion: a rule assigning $h (x)$ from the predecessor values $h (y)$ for $r y x$
defines a function recursively. The formal existence-and-uniqueness result is the well-founded recursion theorem,
proved in @ch10-thm-wellfounded-recursion. For a well-order this is transfinite recursion. Totality is needed for
neither well-founded induction nor recursion.

#example("Well-founded and total are independent")[
  On the three-element set ${0, 1, 2}$, the strict order $0 < 1$ alone is well founded, because every nonempty
  subset has a minimal element, but it is not total: $0$ and $2$ are incomparable. On $ZZ$, the usual strict order
  is total but not well founded, since the whole set has no least element. Hence neither condition implies the
  other. A well-order is the conjunction of the two: a total well-founded order.
] <ch10-ex-wf-total>

Order types distinguish well-orders that are not isomorphic. A finite chain with $n$ elements has order type $n$;
the natural numbers with their usual order have order type $omega$. Adding a new greatest element to $NN$ gives the
order type $omega + 1$, which is not isomorphic to $omega$: the latter has no greatest element. Their arithmetic is
developed in @ch10-sec-ordinal-arithmetic; these examples show that well-orders carry more information than their
cardinality.

#theorem("Zorn's lemma")[
  Assume the axiom of choice. Let $P$ be a nonempty poset in which every nonempty chain has an upper bound in $P$.
  Then $P$ has a maximal element.
] <ch10-thm-zorn>

#reference-note[Zorn's lemma is a choice principle, not a theorem of ZF. It is equivalent to the axiom of choice
  and to the well-ordering theorem; a proof from the well-ordering theorem is in Burris--Sankappanavar,
  Preliminaries (Zorn's lemma), and the maximality principles are the subject of Davey--Priestley Ch. 10
  ("Maximality principles"). We assume it and do not derive it here.]

The nonemptiness of $P$ cannot be dropped: the empty poset satisfies the chain condition vacuously and has no
maximal element. Keeping it separate from the chain condition also separates the two roles in the argument. Zorn's
lemma is an existence statement, not an algorithm.

#remark("Maximality principles")[
  The following are equivalent to the axiom of choice: Zorn's lemma; the well-ordering theorem, that every set can
  be well ordered; the Hausdorff maximal principle, that every chain in a poset is contained in a maximal chain;
  and Tukey's lemma, that a nonempty family of finite character has a maximal member. We use only Zorn's lemma in
  the form of @ch10-thm-zorn and cite the equivalences rather than proving them.
]

Well-founded induction needs a minimal counterexample; transfinite induction on a well-order also allows passage
to limits, because every initial segment is well ordered. Zorn's lemma is the non-constructive substitute when the
poset is not assumed well ordered: assume choice, obtain a maximal element, use maximality. The exercises ask for
one such derivation.

== Ordinal arithmetic <ch10-sec-ordinal-arithmetic>

Ordinal addition concatenates two well-orders, multiplication forms lexicographic copies, and exponentiation iterates
multiplication by transfinite recursion. Unlike cardinal arithmetic (@ch10-prop-cardinal-laws), preserving order breaks
symmetry: addition absorbs finite prefixes on the left without absorbing suffixes on the right, multiplication is
noncommutative, and distributivity holds only on the left.

#definition("Ordinal addition")[
  For ordinals $alpha$, $beta$, the sum $alpha + beta$ is the order type of the well-order on
  $({0} times alpha) union ({1} times beta)$ that orders each copy as $alpha$ and $beta$ respectively and puts
  every element of the first copy below every element of the second. Equivalently it is defined by recursion on
  $beta$: $alpha + 0 = alpha$, $alpha + (beta + 1) = (alpha + beta) + 1$, and for a limit $lambda$:
  $
    alpha + lambda = op("sup")_(beta < lambda) (alpha + beta)
  $
] <ch10-def-ordinal-add>

The order-type description satisfies the three recursive clauses, so the two definitions agree by the uniqueness in
@ch10-thm-transfinite-recursion. The recursion is what computations use; the order-type description is what comparisons use,
and it is the reason the sum is not commutative.

#theorem("One plus omega")[
  $ 1 + omega = omega. $
] <ch10-thm-one-add-omega>

#proof[
  The sum $1 + omega$ is the order type of one point followed by a copy of $omega$. Send that single point, call it $star$,
  to $0$, and send $n in omega$ to $n + 1$. This map is injective, because the two clauses have disjoint images and each is
  injective, and it is surjective, because $0$ is the image of $star$ and $n + 1$ is the image of $n$. It preserves the
  order: the point $star$ lies below every element of the second copy, and
  $0$ lies below every positive natural. So it is an order isomorphism onto $omega$, and order isomorphic
  well-orders have the same type.
]

#theorem("Omega plus one")[
  $ omega + 1 != omega. $
] <ch10-thm-omega-add-one>

#proof[
  For every ordinal $alpha$ we have $alpha < alpha + 1$: the copy of $alpha$ inside $alpha + 1$ is an initial segment, and
  the adjoined point lies above all of it, so the inclusion of $alpha$ into $alpha + 1$ is an order isomorphism onto a
  proper initial segment. If $omega + 1 = omega$, then $omega < omega + 1 = omega$, which @ch10-prop-ordinal-basic (ii)
  forbids. So $omega + 1 != omega$.
]

So $1 + omega = 2 + omega = n + omega = omega$, while $omega + 1 > omega$: a finite number of points placed before a sequence
is absorbed by it, and a point placed after it is not. The same asymmetry shows that
$alpha < beta$ does not imply $alpha + gamma < beta + gamma$, since $1 < 2$ while $1 + omega = 2 + omega$.

#definition("Ordinal multiplication")[
  For ordinals $alpha$, $beta$, the product $alpha dot beta$ is the order type of $beta$ copies of $alpha$: on
  $beta times alpha$, put $(b, a) < (b', a')$ if $b < b'$, or $b = b'$ and $a < a'$. Equivalently
  $alpha dot 0 = 0$, $alpha dot (beta + 1) = alpha dot beta + alpha$, and for a limit $lambda$:
  $
    alpha dot lambda = op("sup")_(beta < lambda) (alpha dot beta)
  $
] <ch10-def-ordinal-mul>

#definition("Ordinal exponentiation")[
  Put $alpha^0=1$ for all $alpha$ and $0^beta=0$ for $beta>0$. For $alpha>0$,
  use $alpha^(beta+1)=alpha^beta dot alpha$, and at a nonzero limit $lambda$:
  $
    alpha^lambda = op("sup")_(beta < lambda) alpha^beta
  $
] <ch10-def-ordinal-exp>

The product $beta dot alpha$ is $alpha$ copies of $beta$, so the order of the factors records which argument is repeated;
@ch10-ex-ordinal-laws-fail shows that the two orders differ. In $alpha^beta$ the exponent counts the repetitions, so
$omega^2 = omega dot omega$, while
$
  2^omega = op("sup")_n 2^n = omega,
$
which is not the cardinal $2^(aleph_0) = frak(c)$ of
@ch10-sec-cardinal-arithmetic. The two exponentials share a symbol and nothing else.

#proposition("Laws of ordinal arithmetic")[
  For all ordinals $alpha$, $beta$, $gamma$: (i) $(alpha + beta) + gamma = alpha + (beta + gamma)$; (ii) $(alpha dot beta)
  dot gamma = alpha dot (beta dot gamma)$; (iii)
  $
    alpha dot (beta + gamma) = alpha dot beta + alpha dot gamma,
  $
  (iv) $beta <
  gamma$ implies $alpha + beta < alpha + gamma$, and $alpha != 0$ and $beta < gamma$ imply
  $alpha dot beta < alpha dot gamma$;
  (v) $alpha <= beta$ implies $alpha + gamma <= beta + gamma$ and $alpha dot gamma <= beta dot gamma$.
] <ch10-prop-ordinal-laws>

#proof[
  (i) Both sides are the order type of a copy of $alpha$, then a copy of $beta$, then a copy of $gamma$. (ii) The left side
  is $gamma$ copies of $beta$ copies of $alpha$, the right side is $beta dot gamma$ copies of $alpha$, and $beta dot gamma$
  is $gamma$ copies of $beta$; a lexicographic product of lexicographic products is the lexicographic product with the
  factors grouped the other way. (iii) $beta + gamma$ is $beta$ followed by
  $gamma$. Copies of $alpha$ indexed by $beta+gamma$ are therefore the $beta$
  copies of $alpha$ followed by the $gamma$ copies of $alpha$. (iv) If
  $beta < gamma$, then $alpha + beta$ is a proper initial segment of $alpha + gamma$, and for the product, the
  point $(beta, 0)$ of $alpha dot gamma$ has all of $alpha dot beta$ below it when $alpha != 0$. (v) Since
  $alpha <= beta$ means $alpha subset.eq beta$, inclusion is order-preserving. It induces order-preserving embeddings
  of the concatenated orders for $alpha + gamma$ into $beta + gamma$ (inclusion on the first block, identity on the
  second) and of the lexicographic orders for $alpha dot gamma$ into $beta dot gamma$ (inclusion within each copy
  of $alpha$). The image of an order-preserving embedding is a suborder, whose order type is at most that of the whole order.
]

#example("A computed ordinal")[
  Compute $(omega + 1) dot 2$, $(omega + 1) + omega$ and $omega dot 2 + 1$. By @ch10-def-ordinal-mul,
  $(omega + 1) dot 2 = (omega + 1) + (omega + 1)$. By associativity and $1 + omega = omega$,
  $ (omega + 1) + (omega + 1) = omega + (1 + omega) + 1 = omega + omega + 1 = omega dot 2 + 1 . $
  Similarly,
  $ (omega + 1) + omega = omega + (1 + omega) = omega + omega = omega dot 2 . $
  So $(omega + 1) dot 2 = omega dot 2 + 1$ is the successor of $(omega + 1) + omega = omega dot 2$: in both expressions
  regrouping absorbs the interior $1$ into $1 + omega = omega$, while $(omega + 1) dot 2$ carries an extra trailing $+ 1$
  that cannot be absorbed on the right.
] <ch10-ex-ordinal-computation>

#example("Where the ordinal laws fail")[
  $2 dot omega = omega$: the order type of $omega$ copies of the two-point order is $omega$, by
  $(n, i) |-> 2 n + i$. But $omega dot 2 = omega + omega != omega$, since the second copy of $omega$ lies above
  the first and $omega < omega + omega$. Hence multiplication is not commutative, and $1 < 2$ while
  $1 dot omega = 2 dot omega = omega$, so multiplication is not strictly monotone in the left argument either.
  Right distributivity fails as well: $(1 + 1) dot omega = 2 dot omega = omega$, while
  $1 dot omega + 1 dot omega = omega + omega$, which is larger. Cardinal multiplication, by contrast, is
  commutative and distributive on both sides (@ch10-prop-cardinal-laws), and $2 dot aleph_0 = aleph_0 dot 2$: the order of
  the factors is data only for ordinals.
] <ch10-ex-ordinal-laws-fail>

The Lean module checks the three facts of this section that are easiest to state exactly: the absorption on the left, its
finite version, and its failure on the right.

#lean-source("/lean/Foundations/CardinalAndOrdinal.lean", "p5-ordinal-omega")
#lean-snippet("/lean/Foundations/CardinalAndOrdinal.lean", "p5-ordinal-omega")

`one_add_omega` states `(1 : Ordinal) + omega = omega`, which is @ch10-thm-one-add-omega; `nat_add_omega` states the finite version `(n
: Ordinal) + omega = omega` for every natural number $n$, which is the paragraph after that theorem. `omega_add_one_ne_omega` states
$omega + 1 != omega$, which is @ch10-thm-omega-add-one. Its proof is three lines: from `h : omega + 1 = omega`, the generic lemma `lt_add_one`
gives $omega < omega + 1$; rewriting with `h` turns this into $omega < omega$, and `lt_irrefl` refutes it. First, `lt_add_one` is not an ordinal lemma: it is a generic ordered-additive lemma; the required order/addition assumptions are supplied by the instances for `Ordinal`.
The ordinal-specific content is that $omega + 1$ is the successor of $omega$.
Second, the noncommutativity is *derived*, not assumed: nothing in the module takes $omega + 1 != omega$ as a hypothesis, and the
module does not import any order-type description of ordinal addition. What is therefore not checked is the identification of
the `+` of the module with the order-type operation of @ch10-def-ordinal-add, and with it the whole of the recursive
definition: transfinite recursion is not formalized here, and the two absorption theorems are taken from mathlib's ordinal
library, which proves them by its own recursion.

== Cardinals versus ordinals; choice <ch10-sec-choice>

Cardinalities in @ch10-sec-equinumerosity and @ch10-sec-cardinal-arithmetic are sizes defined by bijections, while ordinals in @ch10-sec-ordinals are order types defined by
well-orders. Under the axiom of choice the two notions meet: every set can be well ordered, so every size has a least ordinal
representative, and that representative is the cardinal. Without choice they can fail to meet, and the failure is not exotic:
a set that cannot be well ordered has no ordinal representative at all.

#definition("Initial ordinals")[
  An ordinal $kappa$ is an *initial ordinal*, or a *cardinal*, if no $beta < kappa$ is equinumerous with
  $kappa$. Assume the well-ordering theorem. Then every set $A$ has a least ordinal $|A|$ equinumerous with it,
  and that ordinal is initial.
] <ch10-def-initial-ordinal>

The least representative exists as follows. By the well-ordering theorem, $A$ admits at least one well-order of some order type $alpha$, so $A ~ alpha$ (notice that not every ordinal equinumerous with $A$ is bounded by $alpha$: for $A = NN$ with order type $omega$, the larger ordinal $omega + 1$ is still equinumerous with $NN$). However, the collection $\{beta in alpha + 1 | beta ~ A\}$ of ordinals at most $alpha$ that are equinumerous with $A$ is a nonempty set containing $alpha$, so by @ch10-prop-ordinal-basic (iv) it has a least element $kappa <= alpha$. No ordinal $gamma < kappa$ can be equinumerous with $kappa$ (otherwise $gamma <= alpha$ and $gamma ~ A$, contradicting minimality of $kappa$), so $kappa$ is initial and is the least ordinal equinumerous with $A$. This is where the informal $|A|$ of
@ch10-sec-equinumerosity becomes an object: under choice it is an ordinal, and ordinal comparison gives cardinal comparison for free.

#definition("Alephs")[
  $aleph_0 = omega$, $aleph_(alpha + 1)$ is the least initial ordinal greater than $aleph_alpha$, and for a limit ordinal
  $lambda$:
  $
    aleph_lambda = op("sup")_(beta < lambda) aleph_beta
  $
] <ch10-def-aleph>

#proposition("Basic facts about alephs")[
  (i) $omega = aleph_0$ and $omega_1 = aleph_1$. (ii) $aleph_alpha < aleph_beta$ exactly when $alpha < beta$, and every
  infinite cardinal is $aleph_alpha$ for a unique $alpha$. (iii) $aleph_alpha + aleph_alpha = aleph_alpha$ and
  $aleph_alpha dot aleph_alpha = aleph_alpha$.
] <ch10-prop-aleph>

For (i), $omega$ is the least infinite ordinal, while @ch10-def-omega-one defines $omega_1$ as the least uncountable
ordinal; under choice this is the initial ordinal $aleph_1$. Part (ii) is transfinite induction, with uniqueness from
trichotomy; (iii) is @ch10-thm-absorption.

#definition("Cofinality")[
  A subset $C subset.eq lambda$ of a limit ordinal $lambda$ is *cofinal* if
  $
    op("sup") C = lambda.
  $
  The *cofinality*
  $op("cf") (lambda)$ is the least cardinality of a cofinal subset; for a cardinal $kappa$ this cardinality is taken to be
  its initial ordinal. An infinite cardinal is *regular* if $op("cf")(kappa)=kappa$ and *singular* otherwise.
] <ch10-def-cofinality>

Cofinality measures how many steps it takes to climb to a limit. Always $op("cf") (kappa) <= kappa$; the cofinality is itself
regular; $op("cf") (aleph_0) = aleph_0$, because an unbounded subset of $omega$ is infinite and every infinite subset of
$omega$ has size $aleph_0$; and $aleph_omega$ is singular, since the sequence
$aleph_0, aleph_1, aleph_2, dots$ is countable and cofinal in it, so $op("cf") (aleph_omega) = aleph_0$. Under
countable choice $op("cf") (aleph_1) = aleph_1$: a countable set of countable ordinals has a countable supremum, which is
@ch10-thm-countable-union applied to the ordinals. K#("\u{00F6}")nig's theorem, which is not proved here, gives $op("cf") (2^(aleph_0)) >
aleph_0$, so the continuum is not the supremum of countably many smaller cardinals.

#theorem("Equivalent forms of choice")[
  The following are equivalent: (AC) every family of nonempty sets has a choice function; (WOT) every set can be well
  ordered; (Zorn) every nonempty poset in which every chain has an upper bound has a maximal element.
] <ch10-thm-choice-equivalents>

#reference-note[
  Open Logic #("\u{00A7}")16.2--16.4 proves AC equivalent to WOT, and #("\u{00A7}")16.4 proves that either is equivalent to comparability of all
  sets; Zorn's lemma is the standard third form and is not reproduced here. The direction WOT implies AC is short enough to
  prove, and is Exercise 6.
]

#theorem("Consequences for sizes")[
  Assume the well-ordering theorem. Then (i) any two sets are comparable: $A prec.curly.eq B$ or $B prec.curly.eq A$; and (ii) every infinite set is
  Dedekind infinite.
] <ch10-thm-comparability>

#proof[
  (i) Well-order $A$ and $B$ and let $alpha$, $beta$ be their order types. By @ch10-prop-ordinal-basic (ii), either
  $alpha = beta$, or $alpha in beta$, or $beta in alpha$. In the first case $A ~ B$. In the second, $alpha$ is an
  initial segment of $beta$, so $A ~ alpha prec.curly.eq beta ~ B$, and the third case is symmetric. So one of the two injections
  exists. (ii) Let $A$ be infinite and well order it. Define $f : omega -> A$ by recursion, sending $n$ to the least element
  of $A$ that is not among $f (0), dots, f (n - 1)$; the set is nonempty because finitely many elements cannot exhaust an
  infinite set. Then $f$ is injective, and $g : A -> A$ with $g (f (n)) = f (n + 1)$ and
  $g (x) = x$ otherwise is a bijection onto $A without {f (0)}$, so $A$ is Dedekind infinite.
]

#theorem("Hartogs")[
  For every set $A$ there is an ordinal $alpha$ such that there is no injection $alpha -> A$.
] <ch10-thm-hartogs>

#reference-note[
  Open Logic #("\u{00A7}")16.3 (Lemma 16.3) proves this in ZF, by collecting the order types of the well-orderings of subsets of $A$
  with Replacement. Applied to $NN$ it produces $omega_1$ (@ch10-def-omega-one); it also shows that without choice some
  ordinal is incomparable with some set, so the linearity of cardinal order is not a theorem of ZF.
]

#remark("What fails without choice")[
  Four standard independence results (cited from Open Logic #("\u{00A7}")#("\u{00A7}")16.5--16.6, not proved here) isolate what fails in ZF without choice. Comparability of sizes can fail, by @ch10-thm-hartogs. A set can
  be infinite and Dedekind finite, so "not finite" and "equinumerous with a proper part" come apart. A countable union of
  countable sets need not be countable, which is why @ch10-thm-countable-union assumes its hypothesis; consistently with ZF,
  $omega_1$ itself is such a union. And a cardinal need not be an initial ordinal, since a set that cannot be well ordered
  has no ordinal representative, although it still has a size in the sense of @ch10-sec-equinumerosity. Each choice-dependent
  theorem in these notes flags its exact hypothesis.
]

#data-table(
  (
    ([Set], [a collection of elements], [they have the same elements]),
    ([Cardinality], [a size; a class of sets under $~$, or an initial ordinal under choice], [a bijection between representatives]),
    ([Ordinal], [an order type; a transitive set well ordered by $in$], [an order isomorphism between representatives]),
    ([Initial ordinal], [an ordinal not equinumerous with a smaller one], [equality of ordinals]),
  ),
  columns: (0.85fr, 1.75fr, 1.55fr),
  header: ([Object], [What it is], [When two are equal]),
  size: 9pt,
)
== Connections and foundations <ch10-sec-connections>

Applying cardinalities and ordinals to induction, first-order logic, algebra,
and Lean exposes one recurring boundary: a set-theoretic size bound (such as
countability) does not by itself yield an effective enumeration or avoid choice.

*Induction and well-founded recursion.* Transfinite induction extends ordinary
induction on $NN$ (@ch08-prop-nat-induction): instead of one predecessor, a stage
$beta$ may use every earlier stage. Its proof is again the least-counterexample
argument, now using the well-ordering of the ordinals. The general well-founded
induction and recursion principles in @ch10-sec-wellfounded subsume the structural
induction and recursion on inductive types in @ch08. In Lean, `termination_by`
names a measure into a well-founded order and `decreasing_by` proves that each
recursive call decreases it; `WellFounded.fix` licenses the definition. Recursion
on $omega$, recursion on proper subterms, and recursion on a general
well-founded relation are instances of the same theorem. An ordinal-valued rank
can measure a well-founded relation when no natural-number-valued measure is
available.

*Logic and syntax.* Part I introduces signatures, formulas and structures, and
develops the syntax and satisfaction relation. For a countable
signature, formulas are finite strings over a countable alphabet. Explicit
pairing of finite tuples and coding by length show that the formula set is
countable. Completeness for a countable language relies on this bound: the Lindenbaum
construction enumerates the formulas explicitly without using choice, whereas an arbitrary language requires
transfinite recursion or Zorn's lemma, as that proof explains.

*Computability and coding.* Countability is not the same as effective
enumerability. Computability theory turns finite strings, tuples and computation histories into
natural-number codes with effective operations; that extra coding structure is
what lets syntax be manipulated by algorithms and represented arithmetically.
The pairing bijection and countability results here provide the set-theoretic
background, but do not by themselves prove an enumeration computable. Conversely,
for a countable alphabet with an explicit enumeration, the length-by-length
listing of finite strings is an effective enumeration.

*Model theory.* Countability also controls the size of models. The downward
L#("\u{00F6}")wenheim--Skolem theorem, proved in @ch03-thm-downward-ls, gives a countably infinite model of
every satisfiable theory in a countable language that has an infinite model.
Consequently the complete first-order theory of $(RR, +, dot)$ cannot characterize
that structure up to isomorphism: it has a countable model as well. This sits
beside Part I's contrast between first-order syntax and semantics, and the
development of completeness in Part III. The set-theoretic
countability of the formulas and the model-theoretic size of a model are related,
but neither is a statement about an algorithm deciding truth.

*Cardinals in algebra.* Part IV's #part-ref(<co3-unit-modules>, [Modules and Vector Spaces chapter]) defines the dimension of a
vector space as the cardinality of a basis, well posed because any two bases have
the same cardinality. For an infinite-dimensional space over an infinite field,
$|V| = max (|K|, dim V)$; in particular $RR$ has uncountable dimension over
$QQ$, since a countable dimension over a countable field would make $RR$
countable. The existence of a basis follows from Zorn's lemma, and its
cardinality is then a theorem of cardinal arithmetic. The same pattern gives the
rank of a free abelian group and the transcendence degree.

*Cardinals and ordinals in Lean.* `Cardinal` is a quotient of types by
`Nonempty (alpha ~= beta)`, and `Ordinal` a quotient of well-orders by order
isomorphism; `Cardinal.eq` and `Cardinal.le_def` read equality and order as
bijections and injections, while `Ordinal.type` sends a well-order to its type.
Both are types in a universe, not proper classes, so Burali--Forti becomes the
statement that the order type of a well-ordering of `Ordinal.{u}` lies in
`Ordinal.{u+1}`. `Cardinal` carries a `LinearOrder` instance, which is a choice
principle (compare @ch10-thm-comparability (i)); `Ordinal` carries a `LinearOrder`
and a `WellFoundedLT`. The same symbol `+` denotes both operations, and the type
disambiguates them: $omega + 1 != omega$ in `Ordinal`, while
$aleph_0 + 1 = aleph_0$ in `Cardinal`.
== Exercises <ch10-sec-exercises>

#exercise("Equinumerosity and finite perturbations (foundational)")[
  (a) Show that a set $A$ is infinite exactly when for every $n in NN$ there is an injection $[n] -> A$. (b) Show that if
  $A ~ A'$ and $B ~ B'$ with $A inter B = emptyset = A' inter B'$, then $A union B ~ A' union B'$. (c) Show that
  $NN ~ NN without F$ for every finite $F subset.eq NN$, and explain why the corresponding statement with
  $F = NN$ is false.
] <ch10-exer-foundational>

#exercise("A calculation in two arithmetics")[
  Compute (a) $(omega + 1) dot 2$, (b) $omega dot 2 + 1$, (c) $(omega + 1) + omega$, (d) $aleph_0 + frak(c)$, (e) $frak(c)
  dot frak(c)$, (f) $2^(aleph_0) dot 2^(aleph_0)$. State for each whether the computation is ordinal or cardinal, and
  justify every step by a result of this chapter. Which of (a), (b), (c) would have a different answer if the multiplication
  were cardinal multiplication?
] <ch10-exer-calculation>

#exercise("Cantor\u{2013}Bernstein when one set is contained in the other")[
  Let $A subset.eq B$ and let $f : B -> A$ be injective. Put $D_0 = B without A$, $D_(n + 1) = f (D_n)$ and
  $
    C = union.big_(n in NN) D_n,
  $
  define $h : B -> A$ by $h (x) = f (x)$ for $x in C$ and $h (x) = x$ for
  $x in.not C$. Show that $h$ is a bijection. This is the inclusion case of @ch10-thm-cbs, and it is the step that
  the general fixed point argument reproduces without assuming the inclusion.
] <ch10-exer-cbs>

#exercise("Failures of naive laws")[
  (a) Exhibit a bijection $[0, 1] -> (0, 1)$ and check that it is neither composite of the two injections of
  @ch10-ex-two-injections. (b) Show that $(1 + 1) dot omega = omega$ while $1 dot omega + 1 dot omega = omega + omega$, so
  right distributivity fails for ordinal arithmetic. (c) Say which of these two failures is impossible for cardinal
  arithmetic and which has no cardinal analogue at all.
] <ch10-exer-counterexample>

#exercise("Cardinality and dimension (cross-Part)")[
  This exercise uses the vocabulary of Part IV's #part-ref(<co3-unit-modules>, [Modules and Vector Spaces chapter]). Let $K$ be a countable field and let $V$ be a vector
  space over $K$ with a countable spanning set $X$. (a) Show that the set of finite linear combinations of elements of $X$
  is countable. (b) Deduce that $V$ is countable. (c) Deduce that $RR$, regarded as a vector space over $QQ$, has no
  countable spanning set, so its dimension is uncountable. Explain where the countability of finite sequences is used.
] <ch10-exer-cross-part>

#exercise("From well-ordering to choice")[
  Assume that every set can be well ordered. Let $(A_i)_(i in I)$ be a family of nonempty sets and put
  $
    A = union.big_(i in I) A_i.
  $
  Well-order $A$, and for $i in I$ let $c (i)$ be the least element of $A_i$ in that
  order. Show that $c$ is a choice function for the family, and explain why this proves that (WOT) implies (AC) of
  @ch10-thm-choice-equivalents. Which step uses that the order is a well-order rather than a linear order?
] <ch10-exer-choice>

#exercise("Maximal chains from Zorn")[
  Assume Zorn's lemma. Let $P$ be a poset and let $C subset P$ be a chain. Show that $C$ is contained in a maximal
  chain of $P$. State exactly where the choice assumption is used, and explain why the result can fail without it.
] <ch10-exer-zorn>
