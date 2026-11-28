#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/lean.typ": lean-snippet

= Combinatorics <dm-c-chapter>

When counting finite collections, raw multiplication works cleanly only as long as every choice branches uniformly and produces a distinct object. As soon as counting rules overlap (as with integers divisible by $2$ or $3$), split across coupled recurrences (as with binary strings or derangements), or identify arrangements modulo symmetries (as with colored necklaces), naive products fail by double counting, missing initial states, or unequal stabilizer sizes.

How do we place finite cardinality on a bijection-invariant foundation, repair overlapping counts and recurrences systematically, and divide cleanly by symmetry? This chapter builds the toolkit from bijections and double counting through inclusion--exclusion, formal generating functions, linear recurrences, and orbit counting.

#prerequisites[
  - *Formal Part I & Part IV Core:* Sets, functions, partial orders, and the finite pigeonhole principle from Part I, #part-ref(<co3>, [Chapter 3]) and #part-ref(<co3-lem-pigeonhole>, [Chapter 4])\; natural-number induction and recursion from Part I, #part-ref(<co5-thm-induction>, [Chapter 5]) and #part-ref(<co5-thm-recursion>, [recursion])\; rings, polynomials, and finite group actions from Part IV, #part-ref(<co3-unit-groups>, [Chapter 1]) (#part-ref(<co3-def-action>, [actions]), #part-ref(<co3-thm-orbit-stabilizer>, [orbit--stabilizer])) and #part-ref(<co3-unit-rings>, [Chapter 2]).
  - *Informal intuition (for motivation only):* Decision trees, coin flips, and rotating geometric figures motivate definitions and are never used inside Core proofs.
]

#reading-guide((
  ([Strings, permutations and combinations], [Keller--Trotter #("\u{00A7}")#("\u{00A7}")2.1--2.3], [#("\u{00A7}")1--2]),
  ([Combinatorial proofs and binomial identities], [Keller--Trotter #("\u{00A7}")#("\u{00A7}")2.4--2.5], [#("\u{00A7}")3]),
  ([The binomial theorem], [Keller--Trotter #("\u{00A7}")2.6], [#("\u{00A7}")2]),
  ([Multinomial coefficients], [Keller--Trotter #("\u{00A7}")2.7], [#("\u{00A7}")2]),
  ([The pigeonhole principle], [Keller--Trotter #("\u{00A7}")4.1], [#("\u{00A7}")3]),
  ([Inclusion--exclusion and derangements], [Keller--Trotter #("\u{00A7}")#("\u{00A7}")7.1--7.4], [#("\u{00A7}")4]),
  ([Ordinary and exponential generating functions], [Keller--Trotter #("\u{00A7}")#("\u{00A7}")8.1--8.6], [#("\u{00A7}")5]),
  ([Linear recurrences and recurrence solving], [Keller--Trotter #("\u{00A7}")#("\u{00A7}")9.1--9.6], [#("\u{00A7}")6]),
  ([Burnside and P#("\u{00F3}")lya], [Keller--Trotter #("\u{00A7}")#("\u{00A7}")15.1--15.5], [#("\u{00A7}")7]),
))

== Counting principles <dm-c-sec-principles>

Defining the cardinality $|X|$ as a unique natural number requires proving first
that no injection maps $[m]$ into $[n]$ when $m > n$; without that lemma, a set
could match two distinct initial segments. Once cardinality is well defined,
disjoint partitions, fibered products, and bijections translate set constructions
into sums, products, and equalities.

For $n in NN$, write $[n] = {1, dots, n}$, so that $[0] = emptyset$.

#lemma("No injection from a larger initial segment")[
  If $m, n in NN$ and $m > n$, there is no injective map $[m] -> [n]$.
] <dm-c-lem-no-injection>

#proof[
  Induct on $n$. For $n = 0$, the condition $m > 0$ makes $[m]$ nonempty, while $[0] = emptyset$. Suppose the claim holds for $n$, and let $m > n + 1$. If an injection $f : [m] -> [n + 1]$ omits $n + 1$, it is an injection into $[n]$, contrary to induction. Otherwise, injectivity gives a unique $j in [m]$ with $f(j) = n + 1$. The map $r : [m - 1] -> [m] without {j}$ defined by $r(i) = i$ for $i < j$ and $r(i) = i + 1$ for $i >= j$ is a bijection. Then $f compose r$ is an injection into $[n]$, and $m - 1 > n$, again contrary to induction.
]

#lemma("Uniqueness of finite cardinality")[
  If $X$ is in bijection with $[m]$ and with $[n]$, then $m = n$.
] <dm-c-lem-cardinality-unique>

#proof[
  Composing one bijection with the inverse of the other gives a bijection $[m] -> [n]$. If $m > n$, this contradicts @dm-c-lem-no-injection; if $n > m$, the inverse contradicts the same lemma. Thus $m = n$.
]

Because a finite set cannot match two different initial segments $[m]$ and $[n]$, its size is a well-defined natural number rather than an arbitrary label choice.

#definition("Finite set, cardinality, equinumerosity")[
  A set $X$ is _finite_ if there is a bijection $X -> [n]$ for some $n in NN$, and two sets $X, Y$ are _equinumerous_, written $X approx Y$, if some bijection $X -> Y$ exists:
  $
    X "is finite" &<=> exists n in NN, exists f : X -> [n], space f "is a bijection", \
    X approx Y &<=> exists f : X -> Y, space f "is a bijection".
  $
  By @dm-c-lem-cardinality-unique, this $n$ is uniquely determined by $X$; it is the _cardinality_ $|X|$. Finiteness is a hypothesis of every count below.
] <dm-c-def-cardinality>

Once cardinality is well defined, disjoint unions and Cartesian products behave like ordinary arithmetic: decomposing a finite set into disjoint blocks reduces its size to a sum.

#lemma("The sum rule")[
  Let $A$ and $B$ be finite sets with $A inter B = emptyset$. Then
  $|A union B| = |A| + |B|$. More generally, if $A = A_1 union.sq dots union.sq A_k$ is a
  partition of a finite set into finitely many blocks, then
  $ |A| = |A_1| + dots + |A_k|. $
] <dm-c-lem-sum-rule>

#proof[
  Let $f : A -> [m]$ and $g : B -> [n]$ be bijections. Define
  $h : A union B -> [m + n]$ by $h (x) = f (x)$ for $x in A$ and
  $h (x) = m + g (x)$ for $x in B$. Because $A$ and $B$ are disjoint, the two
  clauses have disjoint domains, so $h$ is well defined; its inverse sends $j <= m$ to
  $f^(-1) (j)$ and $j > m$ to $g^(-1) (j - m)$. Hence $h$ is a bijection and
  $|A union B| = m + n$. The partition form follows by induction on $k$, applying
  the two-block case to $A_1$ and $A_2 union.sq dots union.sq A_k$.
]

#lemma("The product rule")[
  Let $A$ and $B$ be finite sets. Then $|A times B| = |A| dot |B|$. More generally, if $S$ is a finite set and $B_s$ is a finite set for each $s in S$, then
  $
    |{(s, b) : s in S, space b in B_s}| = sum_(s in S) |B_s|,
  $
  which equals $|S| dot q$ when $|B_s| = q$ for every $s in S$.
] <dm-c-lem-product-rule>

#proof[
  For $a in A$ the fiber ${a} times B$ has cardinality $|B|$, by the bijection
  $b mapsto (a, b)$. The fibers are the blocks of a partition of $A times B$
  indexed by $A$. The sum rule (@dm-c-lem-sum-rule) gives
  $
    |A times B| = sum_(a in A) |B| = |A| dot |B|,
  $
  multiplication being repeated addition. The general form is the same argument with the fibers indexed by $S$.
]

A decision tree represents a finite count when every leaf corresponds to a unique
object: uniform branching of depth $n$ yields a product of branching factors (for
instance, two choices per element give $2^n$ subsets of an $n$-element set).
Two obstructions break that simple product: nonuniform branching requires the
fiber sum of @dm-c-lem-product-rule, and multiple paths ending at the same object
overcount unless repaired by a canonical description or uniform division.

When cases overlap, the disjointness hypothesis of @dm-c-lem-sum-rule fails and
@dm-c-thm-ie provides the correction. Among $1, dots, 100$, the $50$ multiples of
$2$ and $33$ multiples of $3$ count the $16$ multiples of $6$ twice, leaving
$50 + 33 - 16 = 67$ integers divisible by $2$ or $3$.

#lemma("The bijection rule")[
  Let $f : X -> Y$ be a bijection. Then $X$ is finite if and only if $Y$ is, and
  in that case $|X| = |Y|$. Equinumerosity is an equivalence relation on sets.
] <dm-c-lem-bijection>

#proof[
  If $g : X -> [n]$ is a bijection, then $g compose f^(-1) : Y -> [n]$ is a
  bijection, since $f^(-1)$ is one; so $Y$ is finite with $|Y| = n = |X|$.
  Reflexivity, symmetry and transitivity of $approx$ are witnessed by identity maps,
  inverse maps and composites of bijections.
]

#example("Binary strings with no two consecutive ones")[
  How many binary strings of length $8$ have no two consecutive $1$s? Classify by
  the number $k$ of ones. For $1 <= k <= 4$, first use $k - 1$ zeros to
  separate the ones. The remaining $8 - k - (k - 1) = 9 - 2 k$ zeros are
  distributed into the $k + 1$ gaps before, between and after the ones, which
  is $binom(9 - 2 k + k, k) = binom(9 - k, k)$ ways. The case $k = 0$ gives
  just the all-zero string, and $k >= 5$ is impossible. The counts for
  $k = 0, 1, 2, 3, 4$ are $1, 8, 21, 20, 5$, so the answer is
  $ 1 + 8 + 21 + 20 + 5 = 55. $

  A recursion gives the same total: the admissible strings of length $n$ split
  into those ending in $0$, which are the admissible strings of length $n - 1$
  with $0$ appended, and those ending in $1$, which end in $01$ and are the
  admissible strings of length $n - 2$ with $01$ appended. With $a_0 = 1$ and
  $a_1 = 2$ this gives $a_8 = 55 = F_10$, matching the direct sum without placing
  zeros into gaps.
] <dm-c-ex-strings>

#key-idea[
  Count a set by giving each element a description as a sequence of independent
  choices. If two descriptions can produce the same element, the repair is a
  canonical description or a division by the number of descriptions per element.
]

== Permutations, combinations and binomial coefficients <dm-c-sec-binomial>

Four equivalent descriptions of the binomial coefficient serve distinct roles:
the ratio of factorials yields divisibility arguments (used in @dm-c-prop-frobenius),
the count of $k$-element subsets of an $n$-element set drives bijective identities,
the coefficient of $x^k$ in $(1 + x)^n$ lifts counting to commutative rings, and
monotone lattice paths encode constrained step sequences.

#definition("Permutations, falling factorial, combinations")[
  A _permutation_ of a finite set $X$ is a bijection $sigma : X -> X$; a _$k$-permutation_ of $X$ is an injection $pi : [k] -> X$, that is, an ordered list of $k$ distinct elements of $X$:
  $
    pi : [k] -> X "is a" k"-permutation" &<=> forall i, j in [k], space (pi(i) = pi(j) ==> i = j).
  $
  For $|X| = n$, the number of $k$-permutations is the _falling factorial_ $(n)_k$, obtained by the product rule:
  $
    (n)_k = n (n - 1) dots.c (n - k + 1),
  $
  which equals $n! slash (n - k)!$ for $0 <= k <= n$ (and $0$ for $k > n$).

  A _$k$-combination_ of $X$ is an element of ${S subset.eq X : |S| = k}$, and for $0 <= k <= n$ its count is the _binomial coefficient_ $binom(n, k) = (n)_k slash k! = n! slash (k! (n - k)!)$; the division by $k!$ is the division rule, because each $k$-subset has exactly $k!$ orderings.
] <dm-c-def-perm>

For example, on a $4$-element set $[4]$ with $k = 2$, there are $(4)_2 = 4 dot 3 = 12$ ordered $2$-permutations but $binom(4, 2) = 12 slash 2! = 6$ unordered $2$-element subsets, while $binom(4, 1) = 4 = binom(4, 3)$ pairs each $1$-subset with its $3$-element complement.

#lemma("Symmetry of the binomial coefficient")[
  For $0 <= k <= n$,
  $ binom(n, k) = binom(n, n - k). $
] <dm-c-lem-binom-sym>

#proof[
  The complement map $S mapsto [n] without S$ sends $k$-subsets to
  $(n - k)$-subsets and is its own inverse, hence a bijection; the bijection rule
  (@dm-c-lem-bijection) gives the identity. The algebraic proof, that
  $n! slash (k! (n - k)!)$ is symmetric in $k$ and $n - k$, proves the same
  numerical equality, but only the complement map exhibits an involution pairing
  $k$-subsets with $(n - k)$-subsets.
]

#lemma("Pascal's identity")[
  For $1 <= k <= n - 1$,
  $ binom(n, k) = binom(n - 1, k - 1) + binom(n - 1, k). $
] <dm-c-lem-pascal>

#proof[
  Partition the $k$-subsets of $[n]$ into those containing $n$ and those not
  containing $n$. Deleting $n$ from a $k$-subset that contains it leaves a
  $(k - 1)$-subset of $[n - 1]$, and adding $n$ inverts this; a $k$-subset not
  containing $n$ is a $k$-subset of $[n - 1]$. The two classes are disjoint and
  exhaustive, so the sum rule (@dm-c-lem-sum-rule) gives the identity.
]

Iterating @dm-c-lem-pascal across rows of Pascal's triangle matches the algebraic expansion of $(a + b)^n$ in any commutative ring.

#theorem("The binomial theorem")[
  Let $R$ be a commutative ring and let $a, b in R$. For every $n in NN$,
  $
    (a + b)^n
    &= sum_(k = 0)^n binom(n, k) a^k b^(n - k) .
  $
] <dm-c-thm-binomial>

*Proof strategy.* Induct on $n$: multiply $(a + b)^n$ by $a + b$, shift the index in one of the two resulting sums so powers $a^j b^(n + 1 - j)$ align, and collapse the paired coefficients via Pascal's identity (@dm-c-lem-pascal).

#proof[
  For $n = 0$ both sides are the empty product $1$. Assume the identity for $n$
  and multiply by $a + b$:
  $
    (a + b)^(n + 1)
    &= sum_(k = 0)^n binom(n, k) a^(k + 1) b^(n - k) \
    &quad + sum_(k = 0)^n binom(n, k) a^k b^(n - k + 1) .
  $
  In the first sum put $j = k + 1$ and in the second $j = k$; both sums then
  contain $a^j b^(n + 1 - j)$, with coefficient $binom(n, j - 1) + binom(n, j)$
  for $1 <= j <= n$, while the end terms are $a^(n + 1)$ and $b^(n + 1)$. Pascal's
  identity (@dm-c-lem-pascal) makes the coefficient $binom(n + 1, j)$, and the end
  terms are $binom(n + 1, n + 1) a^(n + 1)$ and $binom(n + 1, 0) b^(n + 1)$; this
  is the identity for $n + 1$, and induction gives all $n$.
]

Commutativity of $R$ is essential so that all products containing $k$ factors of
$a$ and $n - k$ factors of $b$ coincide regardless of order; the expansion fails
for noncommuting matrices. Because no division or characteristic-zero hypothesis
is used, the identity holds in prime-characteristic rings, where #("\u{00A7}")8 applies it
to prove @dm-c-prop-frobenius.

#theorem("The multinomial theorem")[
  Let $R$ be a commutative ring, let $x_1, dots, x_m in R$ and let $n in NN$.
  Then
  $
    (x_1 + dots + x_m)^n
    &= sum_(k_1 + dots + k_m = n) n! slash (k_1! dots.c k_m!) \
    &quad x_1^(k_1) dots.c x_m^(k_m) ,
  $
  the sum running over the ordered $m$-tuples of natural numbers with sum $n$.
] <dm-c-thm-multinomial>

#proof[
  Expanding the product of $n$ factors chooses one summand from each factor, so
  every monomial that occurs has the form $x_1^(k_1) dots.c x_m^(k_m)$ with
  $k_1 + dots + k_m = n$. It occurs once for each way of deciding which $k_1$
  factors contribute $x_1$, then which $k_2$ of the remaining factors contribute
  $x_2$, and so on; the product rule counts these decisions as
  $
    binom(n, k_1) binom(n - k_1, k_2) dots.c binom(k_m, k_m),
  $
  which is
  $n! slash (k_1! dots.c k_m!)$. Commutativity collects equal monomials and the
  sum rule adds their coefficients.
]

#example("Row sums and a multinomial coefficient")[
  At $x = 1$ the binomial theorem gives $1 + 5 + 10 + 10 + 5 + 1 = 32 = 2^5$,
  the subsets of a $5$-element set counted by size; at $x = -1$ it gives $0$, so a
  nonempty finite set has equally many even- and odd-sized subsets. In
  $(x + y + z)^5$ the coefficient of $x^2 y^2 z$ is $5! slash (2! 2! 1!) = 30$, and
  $binom(8, 3) = 56$ counts the lattice paths from $(0, 0)$ to $(5, 3)$.
] <dm-c-ex-rows>

#theorem("Stars and bars")[
  Let $n >= 0$ and $r >= 1$. The number of weak compositions of $n$ into $r$ parts is
  $
    |{x in NN_0^r : sum_(i=1)^r x_i = n}| \
    &= binom(n + r - 1, r - 1) .
  $
  For $n >= r$, the number of such compositions with all parts positive is
  $
    binom(n - 1, r - 1) .
  $
] <dm-c-thm-stars-bars>

#proof[
  Place $n$ stars and $r-1$ separators in a row, allowing adjacent separators and separators at either end. The numbers of stars before, between and after the separators give the $r$ parts, so choosing the separator positions among the $n+r-1$ positions is a bijection with weak compositions. For positive parts, subtract $1$ from every part; this is a bijection with weak compositions of $n-r$ into $r$ parts, giving the second formula. For example, $5$ indistinguishable objects in $3$ labeled boxes have $binom(7,2)=21$ allocations, or $binom(4,2)=6$ allocations if every box must be nonempty.
]

== Pigeonhole and double counting <dm-c-sec-double-counting>

#recall("Functions and the finite pigeonhole principle")[
  By #part-ref(<co3-lem-pigeonhole>, [Part I, Chapter 4]), no map from a larger finite set to a smaller finite set can be injective. Grouping domain elements by their image values partitions $X$ into fibers $f^(-1)(y)$.
]

The pigeonhole principle guarantees a fiber collision without identifying which fiber collides; the fiber-size bound below is the quantitative strengthening of that collision principle.

#theorem("The pigeonhole principle")[
  Let $X$ and $Y$ be finite sets with $Y != emptyset$ and let $f : X -> Y$. If
  $|X| > |Y|$, then some fiber $f^(-1) (y)$ has at least two elements. More
  generally, some fiber has at least $ceil(|X| slash |Y|)$ elements.
] <dm-c-thm-pigeonhole>

#proof[
  Suppose first that every fiber has at most one element. The fibers are disjoint
  with union $X$, so the sum rule (@dm-c-lem-sum-rule) gives
  $
    |X| = sum_(y in Y) |f^(-1) (y)| <= |Y|,
  $
  contrary to $|X| > |Y|$; this proves
  the first statement. For the second, let $M$ be the largest fiber size. The same
  computation gives $|X| <= |Y| dot M$, so $M >= |X| slash |Y|$; since $M$ is an
  integer, $M >= ceil(|X| slash |Y|)$.
]

#example("The pigeonhole bound is sharp")[
  With $7$ objects in $3$ boxes, $ceil(7 slash 3) = 3$, and the distribution
  $3, 2, 2$ attains it: some box holds three objects and none holds four. The
  bound cannot be improved to $ceil(|X| slash |Y|) + 1$, since $6$ objects in
  $3$ boxes allow $2, 2, 2$. The hypothesis $|X| > |Y|$ is needed too: with
  $|X| = |Y|$ the objects can be placed one per box. The principle is also silent
  about *which* box collides: in a group of $13$ people two share a birth month,
  but for any fixed month the claim is false.
] <dm-c-ex-pigeonhole>

A double count begins with a finite set $P$ of pairs and two partitions of $P$,
one by the first coordinate and one by the second. If the blocks of the first
partition have sizes $a_s$ and those of the second have sizes $b_t$, then
$
  sum_s a_s = |P| = sum_t b_t,
$
and every identity in this section is an instance
of that equation. The method evaluates an unknown sum when $P$ admits one
partition whose block sizes are its summands and a second partition whose total
is known directly.

#theorem("Vandermonde's identity")[
  For $m, n, k in NN$,
  $ binom(m + n, k) = sum_(i = 0)^k binom(m, i) binom(n, k - i) . $
] <dm-c-thm-vandermonde>

#proof[
  Let $A$ and $B$ be disjoint with $|A| = m$ and $|B| = n$, so that
  $|A union B| = m + n$. Count the $k$-subsets of $A union B$ by the number $i$ of
  their elements in $A$. Such a subset is the union of an $i$-subset of $A$ and a
  $(k - i)$-subset of $B$, choices that are independent, so the product rule
  counts $binom(m, i) binom(n, k - i)$ of them. The classes for different $i$ are
  disjoint and exhaustive, so the sum rule gives the total
  $
    sum_(i = 0)^k binom(m, i) binom(n, k - i)
    &= binom(m + n, k),
  $
  terms with $i > m$
  or $k - i > n$ vanish.
]

The Lean module restates this identity and one of its consequences as theorems
about natural numbers. The sum in `vandermonde` runs over
`Finset.HasAntidiagonal.antidiagonal k`, the finite set of pairs $(i, j)$ with
$i + j = k$: the antidiagonal is exactly the index set of the double count, and
the two projections of a pair are the two factors of the product. The declaration
`sum_choose` is the row-sum identity
$
  sum_(k = 0)^n binom(n, k) = 2^n,
$
the
statement that an $n$-element set has $2^n$ subsets, counted by size.

#lean-source("/lean/DiscreteMathematics/Combinatorics.lean", "p5-comb-binomial")
#lean-snippet("/lean/DiscreteMathematics/Combinatorics.lean", "p5-comb-binomial")

Both declarations are exact restatements of mathlib theorems
(`Nat.add_choose_eq` and `Nat.sum_range_choose`) and are fully proved in the module.
What is checked is the identity between natural numbers; what is not checked is
the double-counting argument, since no bijection between $k$-subsets of a
disjoint union and pairs of subsets is formalized, and no statement about finite
sets appears in the module. The Lean block is evidence that the identity is true,
not that @dm-c-thm-vandermonde has been verified.

#theorem("The hockey-stick identity")[
  For $0 <= k <= n$,
  $ sum_(i = k)^n binom(i, k) = binom(n + 1, k + 1) . $
] <dm-c-thm-hockey-stick>

#proof[
  Count the $(k + 1)$-subsets of $[n + 1]$ by their largest element. If that
  element is $j$, with $k + 1 <= j <= n + 1$, the remaining $k$ elements form a
  $k$-subset of $[j - 1]$, of which there are $binom(j - 1, k)$. Writing
  $i = j - 1$ gives $binom(i, k)$ for $i = k, dots, n$, and the classes are
  disjoint and exhaustive. So the sum is the number of $(k + 1)$-subsets of
  $[n + 1]$, which is $binom(n + 1, k + 1)$.
]

Double counting equates sums of nonnegative partition sizes and therefore requires
disjoint classes. When a count is defined by overlapping conditions that do not
partition cleanly, nonnegative sums overcount and signed cancellation (#("\u{00A7}")4) is
required instead.

== Inclusion--exclusion and M#("\u{00F6}")bius inversion <dm-c-sec-inclusion>

When sets $A_1, dots, A_n$ overlap, alternating intersection counts cancel every
element covered $r >= 1$ times through the binomial identity $(1 - 1)^r = 0$.
Replacing subset inclusion by an arbitrary finite poset replaces $(-1)^(|S|)$
with the poset's M#("\u{00F6}")bius function, specializing to the number-theoretic M#("\u{00F6}")bius
function on the divisor poset.

#theorem("Inclusion\u{2013}exclusion")[
  Let $X$ be a finite set, let $A_1, dots, A_n subset.eq X$, and for $S subset.eq [n]$ write
  $
    A_S = inter.big_(i in S) A_i,
  $
  with $A_emptyset = X$. Then
  $
    |X without union.big_(i = 1)^n A_i|
    &= sum_(S subset.eq [n]) (-1)^(|S|) |A_S| ,
  $
  and equivalently
  $
    |union.big_(i = 1)^n A_i|
    &= sum_(emptyset != S subset.eq [n]) (-1)^(|S| + 1) |A_S| .
  $
] <dm-c-thm-ie>

*Proof strategy.* Fix a single element $x in X$ lying in $r$ of the sets $A_i$, sum $(-1)^(|S|)$ over all subsets $S subset.eq [n]$ for which $x in A_S$, and recognize the alternating sum as $(1 - 1)^r$ before summing over $x in X$.

#proof[
  For $x in X$ let $I (x) = {i in [n] | x in A_i}$ and $r = |I (x)|$. The
  indicator of
  $
    x in X without union.big_i A_i
  $
  is $1$ when $r = 0$ and $0$
  otherwise, while
  $
    sum_(S subset.eq [n]) (-1)^(|S|) [x in A_S]
    &= sum_(S subset.eq I (x)) (-1)^(|S|) \
    &= (1 - 1)^r ,
  $
  which is $1$ for $r = 0$ and $0$ for $r >= 1$; here $[x in A_S]$ is $1$ when
  $x in A_S$ and $0$ otherwise, and $x in A_S$ exactly when $S subset.eq I (x)$. Summing
  over $x in X$ and exchanging the two finite sums gives the first formula. The
  second follows by applying the first to $X$ and the same sets, using
  $
    |union.big_i A_i| = |X| - |X without union.big_i A_i|
  $
  and the term
  $S = emptyset$ of the first sum, which is $|X|$.
]

Whenever a counting problem asks for configurations avoiding every one of $n$ forbidden properties $A_1, dots, A_n$, inclusion--exclusion turns intersecting forbidden sets into an alternating sum. Two classical instances are surjections (which avoid missing any target element) and fixed-point-free permutations.

#corollary("Counting surjections")[
  The number of surjections from an $n$-element set onto an $m$-element set is
  $ sum_(k = 0)^m (-1)^k binom(m, k) (m - k)^n . $
] <dm-c-cor-surjections>

#proof[
  Let $X$ be the set of all functions $[n] -> [m]$, with $|X| = m^n$, and let
  $A_i$ be the functions whose image omits $i$. A function is a surjection
  exactly when it lies in no $A_i$. For $S subset.eq [m]$ the functions in $A_S$ are the
  functions into the complement of $S$, so $|A_S| = (m - |S|)^n$; grouping the
  subsets of $[m]$ by cardinality in @dm-c-thm-ie gives the formula.
]

Replacing functions by permutations on $[n]$ and taking $A_i$ to be the permutations fixing $i$ yields the derangement count together with a one-term recurrence.

#theorem("Derangements")[
  Let $d_n$ be the number of permutations of $[n]$ without fixed points. Then
  $ d_n = n! sum_(k = 0)^n (-1)^k slash k! , $
  and consequently $d_n = n d_(n-1) + (-1)^n$ for $n >= 1$.
] <dm-c-thm-derangements>

*Proof strategy.* Apply inclusion--exclusion to the $n$ fixed-point sets $A_i = {sigma in S_n | sigma(i) = i}$, where $|A_S| = (n - |S|)!$, and simplify the binomial factor $binom(n, k)(n - k)! = n! slash k!$.

#proof[
  Let $X$ be the set of permutations of $[n]$, with $|X| = n!$, and let $A_i$ be
  the permutations with $sigma (i) = i$. A derangement lies in no $A_i$. For
  $S subset.eq [n]$ the permutations in $A_S$ fix every element of $S$ and permute the
  rest, so $|A_S| = (n - |S|)!$ and
  $
    d_n
    &= sum_(k = 0)^n (-1)^k binom(n, k) (n - k)! \
    &= n! sum_(k = 0)^n (-1)^k slash k! .
  $
  Subtracting $n d_(n-1)$ from the formula leaves the single term $(-1)^n$, which
  is the recurrence. The values begin $d_1 = 0$, $d_2 = 1$, $d_3 = 2$, $d_4 = 9$, $d_5 = 44$.
]

The module's third region, `p5-comb-derangements`, restates the alternating sum
with $n! slash k! = (k + 1)(k + 2) dots.c n$ as ascending factorials, so that each
term is an integer before the signs are applied.

#example("The Euler phi function")[
  For $n >= 1$ let $phi (n)$ count the $k$ with $1 <= k <= n$ and
  $"gcd"(k, n) = 1$. If $n = p_1^(a_1) dots.c p_r^(a_r)$ and $A_i$ is the set of
  multiples of $p_i$ in $[n]$, then $|A_i| = n slash p_i$ and
  $|A_S| = n slash product_(i in S) p_i$ for $S subset.eq [r]$. By @dm-c-thm-ie,
  $
    phi (n)
    &= n sum_(S subset.eq [r]) (-1)^(|S|) slash product_(i in S) p_i \
    &= n product_(i = 1)^r (1 - 1 slash p_i) .
  $
  For $n = 360 = 2^3 dot 3^2 dot 5$ this is
  $
    360 dot (1 slash 2) dot (2 slash 3) dot (4 slash 5) = 96,
  $
  while the sum itself
  reads $360 - (180 + 120 + 72) + (60 + 36 + 24) - 12$.
] <dm-c-ex-euler-phi>

#recall("Finite partially ordered sets and intervals")[
  By #part-ref(<co3-def-partial-order>, [Part I, Chapter 3]), a *finite partially ordered set* (*poset*) is a finite set $P$ equipped with a reflexive, antisymmetric, transitive relation $subset.eq.sq$. Write $x subset.sq y$ when $x subset.eq.sq y$ and $x != y$, and define the closed and half-open intervals $[x, y] = {z in P : x subset.eq.sq z subset.eq.sq y}$ and $[x, y) = {z in P : x subset.eq.sq z subset.sq y}$.
]

Inclusion--exclusion is the Boolean-lattice instance $P = cal(P)([n])$ of poset inversion. On any finite poset, the M#("\u{00F6}")bius function acts as the matrix inverse of the zeta matrix recording $x subset.eq.sq y$.

#definition("The M\u{00F6}bius function of a finite poset")[
  Let $P$ be a finite poset with order $subset.eq.sq$. The _M#("\u{00F6}")bius function_ $mu : P times P -> ZZ$ is defined recursively by
  $
    mu (x, y) = cases(
      1 & "if" x = y,
      - sum_(x subset.eq.sq z subset.sq y) mu (x, z) & "if" x subset.sq y,
      0 & "otherwise."
    )
  $
  The recursion is well founded because the interval $[x, y)$ is finite and its elements are strictly below $y$.
] <dm-c-def-mobius>

On the Boolean poset $cal(P)({1, 2})$, for instance, $mu(emptyset, emptyset) = 1$, $mu(emptyset, {1}) = mu(emptyset, {2}) = -1$, and $mu(emptyset, {1, 2}) = -(1 - 1 - 1) = +1$, recovering the alternating signs $(-1)^(|B without A|)$ of @dm-c-thm-ie directly from the poset recursion.

#theorem("M\u{00F6}bius inversion")[
  Let $P$ be a finite poset with M#("\u{00F6}")bius function $mu$, and let $f, g : P -> QQ$. Then
  $
    (forall y in P, space g (y) = sum_(x subset.eq.sq y) f (x)) \
    <=> (forall y in P, space f (y) = sum_(x subset.eq.sq y) mu (x, y) g (x)).
  $
] <dm-c-thm-mobius>

*Proof strategy.* Encode the order relation and $mu$ as finite square matrices $Z$ and $M$ indexed by a linear extension of $P$, deduce $Z M = I$ from $M Z = I$, and apply the resulting interval identities to exchange finite sums.

#proof[
  Enumerate the finite poset in a linear extension and form square matrices indexed
  by its elements: let $Z_(x,y) = 1$ when $x subset.eq.sq y$ and $0$ otherwise, and let
  $M_(x,y) = mu (x, y)$ when $x subset.eq.sq y$ and $0$ otherwise. The defining recursion for
  $mu$ says exactly that
  $
    (M Z)_(x,y)
    &= sum_(x subset.eq.sq z subset.eq.sq y) mu (x, z) \
    &= delta_(x y) .
  $
  Both matrices are finite square matrices over $QQ$, so a left inverse is an
  inverse; hence $Z M = I$ as well. In entries, this gives the two interval-sum
  identities
  $
    sum_(x subset.eq.sq z subset.eq.sq y) mu (x, z) = delta_(x y) \
    quad and quad sum_(x subset.eq.sq z subset.eq.sq y) mu (z, y) = delta_(x y) .
  $

  If
  $
    g (y) = sum_(x subset.eq.sq y) f (x),
  $
  finite rearrangement of sums and the second
  interval identity give
  $
    sum_(x subset.eq.sq y) mu (x, y) g (x)
    &= sum_(z subset.eq.sq y) f (z) sum_(z subset.eq.sq x subset.eq.sq y) mu (x, y) \
    &= f (y) .
  $
  Conversely, if
  $
    f (y) = sum_(x subset.eq.sq y) mu (x, y) g (x),
  $
  then the first identity
  gives
  $
    sum_(x subset.eq.sq y) f (x)
    &= sum_(z subset.eq.sq y) g (z) sum_(z subset.eq.sq x subset.eq.sq y) mu (z, x) \
    &= g (y) .
  $
  Thus each formula implies the other.
]

#remark("The divisor poset")[
  On the divisors of $n$ ordered by divisibility, $mu (d, n) = mu (n slash d)$
  with $mu$ the classical number-theoretic function: zero on multiples of a
  square, and $(-1)^r$ on products of $r$ distinct primes. M#("\u{00F6}")bius inversion for
  this poset is the equivalence of
  $
    g (n) = sum_(d | n) f (d)
  $
  with
  $
    f (n) = sum_(d | n) mu (n slash d) g (d),
  $
  and @dm-c-ex-euler-phi is the
  instance
  $
    phi (n) = sum_(d | n) mu (d) (n slash d).
  $
] <dm-c-rem-divisor-poset>

#reference-note[
  Inclusion--exclusion and derangements are developed in Keller--Trotter #("\u{00A7}")#("\u{00A7}")7.2--7.4;
  the proofs above are independent of that source. M#("\u{00F6}")bius inversion is not in the
  verified sections of Keller--Trotter and is developed here from the partial-order
  vocabulary of Part I Core and the inline interval definition above; the
  divisor-poset remark is the classical special case.
]

== Generating functions <dm-c-sec-generating>

When a sequence is specified by a convolution or linear recurrence rather than an
explicit closed sum, encoding it as a formal power series converts the relation
into an equation in a ring where partial fractions extract coefficients without
analytic convergence hypotheses.

#definition("Ordinary generating function")[
  Let $(a_n)_(n >= 0)$ be a sequence of rational numbers. Its _ordinary
  generating function_ is the formal power series
  $
    A (x) = sum_(n >= 0) a_n x^n,
  $
  and $[x^n] A (x) = a_n$ is its $n$-th
  coefficient. Formal power series over $QQ$ form a commutative ring: sums are
  coefficientwise and products are given by
  $
    [x^n] (A B) = sum_(k = 0)^n a_k b_(n - k),
  $
  with no question of convergence
  because only finitely many terms contribute to each coefficient.
] <dm-c-def-ogf>

Multiplication is the generating-function form of the product rule: a choice split
into a part of size $k$ and a part of size $n - k$ contributes $a_k b_(n - k)$.
Multiplying by $x$ shifts the sequence: $[x^n] x A (x) = a_(n - 1)$ for $n >= 1$,
with constant coefficient $0$. Differentiating gives
$[x^n] A' (x) = (n + 1) a_(n + 1)$. A series with
nonzero constant term is invertible, and $1 slash (1 - x)$ is the inverse of
$1 - x$ because
$
  (1 - x) sum_n x^n = 1
$
coefficient by coefficient; this
invertibility justifies dividing by the characteristic factor in
@dm-c-thm-fib-gf.

#theorem("The Fibonacci generating function")[
  Let $F_0 = 0$, $F_1 = 1$ and $F_n = F_(n - 1) + F_(n - 2)$ for $n >= 2$. Then
  $ sum_(n >= 0) F_n x^n = x slash (1 - x - x^2) . $
] <dm-c-thm-fib-gf>

#proof[
  Let
  $
    F (x) = sum_n F_n x^n.
  $
  Multiplying the recurrence by $x^n$ and summing
  over $n >= 2$,
  $
    sum_(n >= 2) F_n x^n
    &= x sum_(n >= 2) F_(n - 1) x^(n - 1) \
    &quad + x^2 sum_(n >= 2) F_(n - 2) x^(n - 2) ,
  $
  that is, $F (x) - F_0 - F_1 x = x (F (x) - F_0) + x^2 F (x)$. With $F_0 = 0$
  and $F_1 = 1$ this reads $F (x) - x = x F (x) + x^2 F (x)$, so
  $F (x) (1 - x - x^2) = x$. The factor $1 - x - x^2$ has constant term $1$ and
  is invertible, so $F (x) = x slash (1 - x - x^2)$.
]

Coefficient extraction from a rational function is done by partial fractions and
gives Binet's formula (@dm-c-thm-binet) for the Fibonacci series; directly,
$[x^10] x slash (1 - x - x^2) = F_10 = 55$, the count of @dm-c-ex-strings again.

Ordinary multiplication models decompositions without relabeling. When objects
carry distinct labels from $[n]$ partitioned between two substructures, an extra
factor $binom(n, k)$ enters the convolution; dividing the $n$-th term by $n!$
absorbs that binomial coefficient back into series multiplication.

#definition("Exponential generating function")[
  The _exponential generating function_ of $(a_n)$ is
  $
    hat(A) (x) = sum_(n >= 0) a_n x^n slash n!.
  $
  For labeled structures, the product rule becomes
  $
    n! [x^n] (hat(A) hat(B))
    &= sum_(k = 0)^n binom(n, k) a_k b_(n - k) ,
  $
  which says that a structure on $n$ labels splits into a part on $k$ chosen
  labels and a part on the remaining $n - k$.
] <dm-c-def-egf>

#theorem("The exponential generating function of set partitions")[
  Let $B_n$ be the number of partitions of $[n]$ into blocks, with $B_0 = 1$.
  Then
  $ sum_(n >= 0) B_n x^n slash n! = exp(e^x - 1) . $
] <dm-c-thm-bell-egf>

*Proof strategy.* Condition on the block containing $n + 1$ to derive $B_(n + 1) = sum_(k = 0)^n binom(n, k) B_(n - k)$, translate that recurrence into the formal differential equation $B'(x) = e^x B(x)$ via the EGF product rule, and solve with $B(0) = 1$.

#proof[
  Classify a partition of $[n + 1]$ by the block containing $n + 1$: if that
  block has $k$ further elements, chosen in $binom(n, k)$ ways, the remaining
  $n - k$ elements are partitioned arbitrarily, so
  $ B_(n + 1) = sum_(k = 0)^n binom(n, k) B_(n - k) . $
  Multiplying by $x^n slash n!$ and summing,
  $
    sum_(n >= 0) B_(n + 1) x^n slash n!
    &= sum_(n >= 0) sum_(k = 0)^n B_(n - k) x^n slash (k! (n - k)!) \
    &= e^x sum_(m >= 0) B_m x^m slash m! ,
  $
  by the product rule for exponential series. The left side is $B' (x)$, so
  $B' = e^x B$. Let $E(x) = exp(1 - e^x)$; this formal exponential is defined
  because $1 - e^x$ has constant term $0$. It satisfies $E(0) = 1$ and
  $E' = -e^x E$. Thus $(B E)' = E (B' - e^x B) = 0$, so $B E$ equals its
  constant term $B(0) E(0) = 1$. Since $E^(-1) = exp(e^x - 1)$,
  $ B (x) = exp(e^x - 1). $
]

#block(width: 100%, above: 0.8em, below: 1.1em)[
  #set text(size: 9pt)
  #set par(justify: false)
  #table(
    columns: (1.25fr, 1.65fr, 1.25fr),
    align: (left, left, left),
    table.header([*Sequence*], [*Generating function*], [*Coefficient*]),
    [$1, 1, 1, dots$], [$1 slash (1 - x)$], [$1$],
    [$1, 2, 3, dots$], [$1 slash (1 - x)^2$], [$n + 1$],
    [$1, q, q^2, dots$], [$1 slash (1 - q x)$], [$q^n$],
    [$binom(n, 0), binom(n, 1), dots$], [$(1 + x)^n$], [$binom(n, k)$],
    [$F_0, F_1, F_2, dots$], [$x slash (1 - x - x^2)$], [$F_n$],
    [$d_0, d_1, d_2, dots$], [$e^(-x) slash (1 - x)$], [$d_n$],
    [$B_0, B_1, B_2, dots$], [$exp(e^x - 1)$], [$B_n$],
  )
]

The last two rows are exponential series: the ordinary generating function of
$d_n$ is not $e^(-x) slash (1 - x)$, because the factor $n!$ is absorbed by the
exponential convention, so coefficient extraction uses $n! [x^n]$ rather than
$[x^n]$.

== Recurrence relations <dm-c-sec-recurrences>

#recall("Natural-number recursion and splitting fields")[
  By #part-ref(<co5-thm-recursion>, [Part I, Chapter 5, natural-number recursion]), storing the first $k$ terms as a state guarantees that an order-$k$ recurrence with initial values defines a unique sequence $(a_n)_(n >= 0)$. Distinct characteristic roots are analyzed over a splitting field $L slash QQ$ of $p(t)$ (Part IV, #part-ref(<co3-unit-rings>, [Chapter 2]) and #part-ref(<ext3B-sec-galois>, [Chapter 4])).
]

While recursion guarantees existence and uniqueness, it gives no closed form in $n$; solving the recurrence proves an explicit formula matches both the step relation and its initial values.

#definition("Linear recurrence")[
  Let $k >= 1$ and let $c_1, dots, c_k$ be rational numbers with $c_k != 0$. A sequence $(a_n)_(n >= 0)$ satisfies the _linear recurrence of order $k$_ when
  $
    forall n >= k, quad a_n = c_1 a_(n - 1) + c_2 a_(n - 2) + dots + c_k a_(n - k).
  $
  The recurrence is _homogeneous_ when the right side has no term independent of the sequence; the general nonhomogeneous form adds a prescribed sequence $b_n$. The _characteristic polynomial_ is $p (t) = t^k - c_1 t^(k - 1) - dots - c_k$, and a _solution_ is a sequence satisfying the recurrence for all $n >= k$.
] <dm-c-def-recurrence>

#theorem("Distinct characteristic roots")[
  Let $L$ be a splitting field of $p$ over $QQ$. Suppose $p$ has $k$ distinct roots $r_1, dots, r_k$ in $L$ (so all are simple, since $deg p = k$), and let $(a_n)$ be an $L$-valued solution of the homogeneous recurrence with characteristic polynomial $p$. Then there exist unique constants $A_1, dots, A_k in L$ representing $(a_n)$ at every index:
  $
    exists! (A_1, dots, A_k) in L^k, space forall n >= 0, quad a_n = A_1 r_1^n + dots + A_k r_k^n.
  $
] <dm-c-thm-distinct-roots>

*Proof strategy.* Verify that each geometric sequence $r_i^n$ solves the recurrence, observe that initial evaluation identifies the solution space with $L^k$, and invert the resulting Vandermonde matrix using distinctness of the roots.

#proof[
  Each $n mapsto r_i^n$ is a solution: multiplying $p (r_i) = 0$ by
  $r_i^(n - k)$ gives $r_i^n = c_1 r_i^(n - 1) + dots + c_k r_i^(n - k)$,
  the order-$k$ recurrence. (No root is zero, since
  $p (0) = -c_k != 0$.) The $L$-valued solutions form a vector space over $L$.
  Evaluation at $n = 0, dots, k - 1$ maps it into $L^k$ and is an isomorphism:
  the first $k$ values determine a solution by forward recursion, and every vector
  of initial values gives one. Thus the space has dimension $k$. The sequences
  $r_i^n$ are independent: a relation
  $
    sum_i A_i r_i^n = 0
  $
  for
  $n = 0, dots, k - 1$ is a linear system whose matrix has $(n, i)$ entry $r_i^n$,
  a Vandermonde matrix with determinant $product_(i < j) (r_j - r_i) != 0$.
  Independent solutions spanning a $k$-dimensional space form a basis.
]

When $p$ has a repeated root, fewer than $k$ distinct geometric sequences $r_i^n$
exist, so they cannot span the $k$-dimensional solution space; polynomial factors
provide the remaining basis elements (needed in @dm-c-exer-counterexample).

#proof-sketch[
  Let $p (t) = product_(i = 1)^s (t - r_i)^(m_i)$ with the $r_i$ distinct. Then
  the solutions are exactly the sequences $sum_(i = 1)^s P_i (n) r_i^n$ with
  $P_i$ of degree $< m_i$. The missing argument is that the advancement operator
  $E$, $(E a)_n = a_(n + 1)$, satisfies $(E - r)^m = 0$ on exactly the sequences
  $P (n) r^n$ with $deg P < m$; it is proved by induction on $m$ from
  $(E - r) (P (n) r^n) = r^(n + 1) (P (n + 1) - P (n))$, which lowers the degree
  by one. Keller--Trotter #("\u{00A7}")9.4 develops this operator calculus and is not
  reproduced here.
]

#theorem("Binet's formula")[
  Let $phi = (1 + sqrt(5)) slash 2$ and $psi = (1 - sqrt(5)) slash 2$. Then for all $n >= 0$,
  $ F_n = (phi^n - psi^n) slash sqrt(5) . $
] <dm-c-thm-binet>

#proof[
  By @dm-c-thm-fib-gf,
  $
    sum_n F_n x^n = x slash ((1 - phi x)(1 - psi x)),
  $
  since
  $1 - x - x^2 = (1 - phi x)(1 - psi x)$ and $phi + psi = 1$, $phi psi = -1$.
  Because $phi - psi = sqrt(5)$,
  $ x slash ((1 - phi x)(1 - psi x)) = 1 slash sqrt(5) (1 slash (1 - phi x) - 1 slash (1 - psi x)) . $
  Expanding both geometric series and comparing coefficients gives
  $ F_n = (phi^n - psi^n) slash sqrt(5). $
]

#example("A nonhomogeneous recurrence")[
  The number of moves in the Tower of Hanoi with $n$ discs satisfies
  $h_n = 2 h_(n - 1) + 1$ with $h_0 = 0$. Writing
  $
    H (x) = sum_n h_n x^n
  $
  and
  summing the recurrence for $n >= 1$ gives $H = 2 x H + x slash (1 - x)$, hence

  $
    H
    &= x slash ((1 - x)(1 - 2 x)) \
    &= 1 slash (1 - 2 x) - 1 slash (1 - x)
  $
  and
  $h_n = 2^n - 1$. The substitution $h_n + 1 = 2 (h_(n - 1) + 1)$ is the same
  computation without series because the forcing term is constant, whereas
  generating functions treat arbitrary rational forcing terms uniformly. At
  $n = 10$ the formula gives $1023$.
] <dm-c-ex-hanoi>

#theorem("The derangement recurrence")[
  For $n >= 2$, $d_n = (n - 1)(d_(n - 1) + d_(n - 2))$.
] <dm-c-thm-derangement-rec>

*Proof strategy.* Classify any derangement $sigma$ of $[n]$ by $j = sigma(n)$ and split into whether $n$ and $j$ form a $2$-cycle ($sigma(j) = n$) or $n$ sits inside a longer cycle ($sigma(j) != n$), removing $n$ cleanly in both cases.

#proof[
  Let $sigma$ be a derangement of $[n]$ and put $j = sigma (n)$, so $j != n$. If
  $sigma (j) = n$, then $j$ and $n$ form a two-element cycle and deleting both
  leaves a derangement of the remaining $n - 2$ elements, giving
  $(n - 1) d_(n - 2)$ derangements. Otherwise let $p$ be the element with
  $sigma (p) = n$; then $p$ is neither $j$ nor $n$. Deleting $n$ from its cycle,
  that is, setting $tau (p) = j$ and $tau (k) = sigma (k)$ for the remaining
  $k in [n - 1]$, defines a derangement $tau$ of $[n - 1]$: it is a bijection
  because $sigma$ is, $tau (p) = j != p$, and $tau (k) != k$ otherwise.
  Conversely, a derangement $tau$ of $[n - 1]$ and a choice of $j in [n - 1]$
  determine $sigma$ by $sigma (n) = j$, $sigma (p) = n$ for
  $p = tau^(-1) (j)$, and $sigma (k) = tau (k)$ otherwise; then $sigma$ is a
  derangement of $[n]$ with $sigma (n) = j$ and $sigma (j) != n$. The
  constructions are inverse, so there are $(n - 1) d_(n - 1)$ derangements of the
  second kind, and the two kinds are disjoint.
]

#key-idea[
  For an order-$k$ constant-coefficient recurrence, the characteristic polynomial
  reduces homogeneous solutions to a $k$-dimensional Vandermonde basis over a
  splitting field, while generating functions convert both homogeneous and
  nonhomogeneous recurrences into partial-fraction expansions.
]

== Symmetry and Burnside's lemma <dm-c-sec-burnside>

#recall("Group actions and orbit\u{2013}stabilizer")[
  By #part-ref(<co3-def-action>, [Part IV, Chapter 1, group actions]) and #part-ref(<co3-thm-orbit-stabilizer>, [the orbit--stabilizer theorem]), a finite group $G$ acting on a finite set $X$ partitions $X$ into orbits $"Orb"(x)$ with $|G| = |"Orb"(x)| dot |"Stab"(x)|$ for every $x in X$.
]

Counting up to symmetry is counting orbits. Points related by the group action are identified; the orbit count is not $|X| slash |G|$ in general because stabilizers vary in size, and Burnside's lemma corrects for uneven stabilizers by averaging fixed points over $G$.

#remark("The coloring action")[
  For colorings, let $X = Q^Omega$ for finite positions $Omega$ and colors $Q$; the left action used below is
  $ (g c) (omega) = c (g^(-1) omega) . $
] <dm-c-def-action>

#remark("Orbit fibers for colorings")[
  For $c in X$, the map $pi : G -> "Orb"(c)$, $g mapsto g c$, is surjective. Its
  fiber over $h c$ is the coset $h "Stab"(c)$, since $g c = h c$ exactly when
  $h^(-1) g in "Stab"(c)$. Thus $|G| = |"Orb"(c)| dot |"Stab"(c)|$, the cardinality
  calculation used in Burnside's lemma.
] <dm-c-lem-orbit-stab>

For example, rotating a square with $4$ cyclic symmetries gives an orbit of size $4$ when only one corner is colored black (stabilizer size $1$), versus an orbit of size $2$ when two opposite corners are black (stabilizer size $2$). Averaging fixed-point counts resolves all orbit sizes at once.

#theorem("Burnside's lemma")[
  Let a finite group $G$ act on a finite set $X$, and for $g in G$ let
  $"Fix"(g) = {x in X | g x = x}$. Then
  $ |X slash G| = 1 slash |G| sum_(g in G) |"Fix"(g)| . $
] <dm-c-thm-burnside>

#proof[
  Double count $P = {(g, x) in G times X | g x = x}$. Summing over $g$ gives
  $sum_(g in G) |"Fix"(g)|$. Summing over $x$ gives
  $sum_(x in X) |"Stab"(x)|$, which by @dm-c-lem-orbit-stab is
  $sum_(x in X) |G| slash |"Orb"(x)|$. Group by orbits: an orbit $O$ contributes
  $|O| dot |G| slash |O| = |G|$, and there are $|X slash G|$ orbits. The two counts
  therefore agree:
  $
    sum_(g in G) |"Fix"(g)| = |G| dot |X slash G|,
  $
  which is the lemma after dividing by $|G|$.
]

The Lean module restates the lemma for an arbitrary finite group acting on a
type, with the hypotheses explicit: `Fintype G`, a `Fintype` instance for each
fixed-point set `MulAction.fixedBy X g` --- finiteness of the sets being counted,
not of $X$ itself --- and a `Fintype` instance for the orbit quotient
`Quotient (MulAction.orbitRel G X)`, which is what makes $|X slash G|$ computable.
The conclusion is
$
  sum_g |"Fix"(g)| = |X slash G| dot |G|.
$

#lean-source("/lean/DiscreteMathematics/Combinatorics.lean", "p5-comb-burnside")
#lean-snippet("/lean/DiscreteMathematics/Combinatorics.lean", "p5-comb-burnside")

This Lean block verifies only Burnside's lemma on an abstract action, not the
cycle-index specialization to colorings (@dm-c-thm-polya) or weighted P#("\u{00F3}")lya
enumeration.

#example("Colorings of the square")[
  Let $X$ be the set of colorings of the four vertices of a square with $q$
  colors, so $|X| = q^4$. Under the rotation group $C_4$ the identity fixes
  $q^4$ colorings, each quarter turn has one $4$-cycle and fixes $q$, and the
  half turn has two $2$-cycles and fixes $q^2$; Burnside gives
  $(q^4 + q^2 + 2 q) slash 4$ classes, which is $6$ for $q = 2$. For the full
  group $D_4$ of order $8$ the two diagonal reflections fix $q^3$ colorings each
  and the two edge reflections fix $q^2$ each, so the count is
  $(q^4 + 3 q^2 + 2 q^3 + 2 q) slash 8$; at $q = 3$ this is $21$, while the
  rotation count is $24$. At $q = 2$ both counts equal $6$, an accident of the
  small numbers: every two-coloring class of the square is already stable under
  reflection.
] <dm-c-ex-square>

#theorem("P\u{00F3}lya's enumeration formula")[
  Let a finite group $G$ act on a finite set $Omega$ of positions, let $Q$ be a
  finite set of $q$ colors, and let $G$ act on $Q^Omega$ by
  $(g c) (omega) = c (g^(-1) omega)$. For $g in G$ let $c_i (g)$ be the number of
  cycles of length $i$ in the permutation of $Omega$ induced by $g$, and define
  the _cycle index_
  $
    Z_G (t_1, dots, t_n)
    &= 1 slash |G| sum_(g in G) product_(i = 1)^n t_i^(c_i (g)) ,
  $
  where $n = |Omega|$. Then the number of $G$-orbits on $Q^Omega$ is
  $Z_G (q, dots, q)$.
] <dm-c-thm-polya>

#proof[
  A coloring is fixed by $g$ exactly when it is constant on each cycle of $g$ on
  $Omega$: the condition propagates around the cycle, and cycles are independent.
  Hence $|"Fix"(g)| = q^(c (g))$, where
  $
    c (g) = sum_i c_i (g).
  $
  Substituting into @dm-c-thm-burnside,
  $
    |Q^Omega slash G|
    &= 1 slash |G| sum_(g in G) q^(c (g)) \
    &= 1 slash |G| sum_(g in G) product_(i = 1)^n q^(c_i (g)) \
    &= Z_G (q, dots, q) .
  $
]

#reference-note[
  This is the cycle-index form of P#("\u{00F3}")lya's theorem, counting colorings with a
  fixed finite set of $q$ colors. The general theorem, which assigns weights to
  colors and substitutes monomials into the cycle index, is developed in
  Keller--Trotter #("\u{00A7}")#("\u{00A7}")15.4--15.5 and is cited, not proved; the derivation above
  covers only the unweighted case. The Lean module checks Burnside's lemma and
  formalizes neither the cycle index nor P#("\u{00F3}")lya's theorem in any form.
]

#example("Necklaces of length six")[
  A necklace is a coloring of the six vertices of a regular hexagon up to
  rotation, so $G = C_6$. The rotation by $j$ steps has $"gcd"(6, j)$ cycles, so
  the six rotations have $6, 1, 2, 3, 2, 1$ cycles and the number of binary
  necklaces is
  $
    (2^6 + 2 + 2^2 + 2^3 + 2^2 + 2) slash 6
    &= 84 slash 6 \
    &= 14.
  $
  With $q$ colors
  the count is $(q^6 + q^3 + 2 q^2 + 2 q) slash 6$, which is $130$ at $q = 3$.
  Bracelets identify reflections as well: for $q = 2$ the three vertex-axis
  reflections fix $2^4$ colorings each and the three edge-axis reflections fix
  $2^3$ each, giving $(84 + 48 + 24) slash 12 = 13$.
] <dm-c-ex-necklaces>

== Connections: algebra, probability and algorithms <dm-c-sec-connections>

In a commutative ring $R$ of prime characteristic $p$, every intermediate
binomial coefficient in @dm-c-thm-binomial vanishes modulo $p$ whenever
$n = p^r$ ($r >= 1$); the proposition below proves the base case $r = 1$, from
which higher powers follow by induction on $r$.

#proposition("Frobenius")[
  Let $R$ be a commutative ring of prime characteristic $p$, and let $a, b in R$.
  Then
  $ (a + b)^p = a^p + b^p . $
] <dm-c-prop-frobenius>

#proof[
  By @dm-c-thm-binomial,
  $
    (a + b)^p
    &= a^p + b^p + sum_(k = 1)^(p - 1) binom(p, k) a^k b^(p - k) ,
  $
  so it suffices that $p$ divides $binom(p, k)$ for $1 <= k <= p - 1$. The identity
  $k binom(p, k) = p binom(p - 1, k - 1)$ holds because both sides are
  $p! slash ((k - 1)! (p - k)!)$. Since $1 <= k < p$ and $p$ is prime,
  $"gcd"(p, k) = 1$, so Euclid's lemma gives $p | binom(p, k)$. Each middle term
  is then $p$ times an element of $R$, hence zero in characteristic $p$.
]

#example("Primality is needed for Frobenius")[
  In $ZZ slash 6 ZZ$, of characteristic $6$, take $a = b = 1$. Then
  $(1 + 1)^6 = 64 equiv 4$, while $1^6 + 1^6 = 2$, and $4 != 2$. Euclid's lemma
  itself does not fail here; rather, the coprimality hypothesis needed to
  cancel $k$ in the preceding proof is lost. For $k = 3$, the identity
  $ 3 binom(6, 3) = 6 binom(5, 2) = 60 $
  is divisible by $6$, yet $binom(6, 3) = 20$ is not divisible by $6$ because
  $"gcd"(3, 6) = 3 != 1$, so the $k = 3$ middle term does not vanish modulo $6$.
] <dm-c-ex-bad-char>

Under the uniform distribution on a finite set, expectation is a normalized
count. For $n >= 1$, the expected number of fixed points of a
uniformly random permutation of $[n]$ is $1 slash n! sum_(sigma) |"Fix"(sigma)|$,
and summing instead over positions gives
$
  1 slash n! sum_(i = 1)^n (n - 1)! = 1,
$
since each position is fixed by $(n - 1)!$ permutations. This is Burnside's lemma
for $S_n$ acting on $[n]$. The average number of cycles is a different double
count: count pairs $(sigma, C)$ where $C$ is a specified cycle of $sigma$. For
cycles of length $k$, there are $binom(n, k) (k - 1)!$ choices of the cycle, and
$(n - k)!$ ways to permute the remaining elements; dividing the resulting total
  by $n!$ gives
  $
    sum_(k = 1)^n 1 slash k
    &= 1 + 1 slash 2 + dots + 1 slash n.
  $

In algorithms, a comparison sort of $n$ items is a binary tree whose leaves are the
$n!$ orderings, so its height is at least $log_2 (n!)$, which is
$n log_2 n - O (n)$ as $n -> infinity$ by Stirling's formula (Chapter 3), the
asymptotic bound merge sort meets. For all $1 <= k <= n$, the estimate
$binom(n, k) <= (e n slash k)^k$ is $O(n^k)$ as $n -> infinity$ with $k$ fixed,
and coefficient
extraction is an algorithm once polynomial multiplication is one, as the fast
Fourier transform makes it. Keller--Trotter develops this asymptotic vocabulary
in #("\u{00A7}")#("\u{00A7}")4.2--4.4.

The group actions of @dm-c-sec-burnside are those of Part IV's
#part-ref(<co3-unit-groups>, [chapter on groups]), and the orbit--stabilizer lemma
is Lagrange's theorem read as a statement about fibers.

Graph theory provides further finite classes to count. The handshake lemma
(@dm-g-thm-handshake) is a double count of vertex--edge incidences, the same method
used in @dm-c-thm-vandermonde and @dm-c-thm-burnside. For bipartite graphs, Hall's
condition (@dm-g-thm-hall) asks that every subset on one side have at least as many
neighbors; it is a structured no-collision condition related to the pigeonhole
principle (@dm-c-thm-pigeonhole). Burnside and P#("\u{00F3}")lya (@dm-c-thm-burnside,
@dm-c-thm-polya) count colorings modulo graph symmetries when automorphisms act on
vertices. The graph chapter names Cayley's formula and chromatic polynomials as
further counting problems; it does not prove them here.

The poset M#("\u{00F6}")bius inversion of #("\u{00A7}")4 relies on the finite partial-order definitions
of #part-ref(<co3-def-partial-order>, [Part I, Chapter 3]) together with the inline
interval construction above (see also #note-ref(<extF-order-theory>, [Part II Extended Note: Order Theory and Thin Categories]) for the incidence-algebra perspective).

Returning to the opening questions, finite counting reduces overlapping cases, recursive structures, and group symmetries to canonical descriptions: bijections and double counting yield binomial identities, inclusion--exclusion and M#("\u{00F6}")bius inversion repair overlaps, formal power series turn recurrences into rational partial fractions, and Burnside--P#("\u{00F3}")lya averages fixed configurations across group elements. These exact tools supply the inputs to asymptotic enumeration (@dm-a-chapter), extremal combinatorics (@dm-e-chapter), and probabilistic counting (@dm-p-chapter).

#key-idea[
  Every finite counting problem trades unstructured listing for structure: partition into disjoint cases (sum and product rules), cancel overlaps systematically (inclusion--exclusion and M#("\u{00F6}")bius inversion), encode convolutions and recurrences in formal power-series rings (OGFs and EGFs), and average fixed-point counts when dividing by a non-free group action (Burnside and P#("\u{00F3}")lya).
]

#remark("Lifting generating functions to combinatorial species")[
  Exponential generating functions and their sum, product, derivative, and composition rules are decategorifications of Joyal's *combinatorial species* (functors $op("FinSet")^(tilde.equiv) -> op("FinSet")$); see #note-ref(<p12-note-species-matroids>, [Part XII Extended Note 1]).
]

== Exercises <dm-c-sec-exercises>

#exercise("Counting from the definitions (foundational)")[
  Let $A$ have $6$ elements and $B$ have $4$. Compute each of the following from
  the definitions of @dm-c-sec-principles, justifying every count by a product or
  a sum of independent choices: (a) the number of functions $A -> B$; (b) the
  number of injections $A -> B$; (c) the number of injections $B -> A$; (d) the
  number of subsets of $A$ with $2$ or with $3$ elements; (e) an explicit
  bijection between the $2$-subsets and the $4$-subsets of $A$, and the identity
  it proves.
] <dm-c-exer-foundational>

#exercise("Derangements and necklaces")[
  (a) Using $d_1 = 0$, $d_2 = 1$ and $d_n = n d_(n - 1) + (-1)^n$, compute
  $d_3, dots, d_7$, showing each step. (b) Count the necklaces of length $6$ with
  three colors by Burnside's lemma, listing the cycle type of each of the six
  rotations, the number of colorings it fixes, and the resulting average.
] <dm-c-exer-calculate>

#exercise("Two proofs by counting")[
  (a) Prove the identity
  $
    sum_(k = 0)^n k binom(n, k) = n 2^(n - 1)
  $
  by double counting the
  pairs $(S, x)$ with $x in S subset.eq [n]$, once by the size of $S$ and once by the
  choice of $x$. (b) Prove that for $n >= 1$ a set with $n$ elements has exactly
  $2^(n - 1)$ subsets of even size, by exhibiting a bijection between the even and
  the odd subsets, and deduce
  $
    sum_k (-1)^k binom(n, k) = 0.
  $
  Say which argument
  is a bijective proof and which is a double count.
] <dm-c-exer-double-count>

#exercise("When the hypotheses fail")[
  (a) Let $a_0 = 0$, $a_1 = 1$ and $a_n = 2 a_(n - 1) - a_(n - 2)$. Compute the
  first values, identify the characteristic polynomial and its roots, and show
  that the conclusion of @dm-c-thm-distinct-roots fails, naming the hypothesis that
  is not met. (b) Let $S_3$ act on $[3]$ by permuting, and compute $|X|$, $|G|$
  and $|X slash G|$. Show that $|X slash G| = |X| slash |G|$ fails and identify a
  point whose stabilizer is nontrivial.
] <dm-c-exer-counterexample>

#exercise("Burnside and conjugacy (cross-Part)")[
  Let a finite group $G$ act on itself by conjugation, $g x = g x g^(-1)$.
  (a) Show that the orbits are the conjugacy classes and that the fixed points of
  $g$ are its centralizer $C_G (g)$, so that Burnside gives
  $
    |G slash G| = 1 slash |G| sum_(g in G) |C_G (g)|.
  $
    (b) Apply this to
  $G = S_4$: list the five cycle types, the number of elements of each type, and
  the order of the centralizer, and check that the average is $5$. The group
  theory used is that of Part IV's chapter on algebraic structures.
] <dm-c-exer-cross-part>

#exercise("A recurrence and a cube")[
  (a) Solve $a_n = 3 a_(n - 1) + 2^n$ with $a_0 = 1$ by generating functions,
  and verify the answer at $n = 1$ and $n = 2$. (b) The rotation group of the cube
  has $24$ elements and cycle index
  $
    (t_1^6 + 6 t_1^2 t_4 + 3 t_1^2 t_2^2 + 8 t_3^2 + 6 t_2^3) slash 24
  $
  on the six
  faces. Count the colorings of the faces with $q$ colors, and evaluate at
  $q = 2$; explain why the term $8 t_3^2$ has no counterpart in the square's
  cycle index.
] <dm-c-exer-further>
