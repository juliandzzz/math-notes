#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  lemma,
  prerequisites,
  proof,
  proof-sketch,
  proposition,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Class Groups and Units <ant5-unit>

In Chapter 11 (@ant3-thm-ideal-factorization), we restored unique factorization by passing from elements of
$O_K$ to ideals, collecting the failure of ideals to be principal into the ideal class group $"Cl"(K)$. Yet
two central arithmetic questions remain wide open. First, is $"Cl"(K)$ always finite, and if so, can we bound
the norms of ideal representatives sharply enough to compute class numbers like $h_(QQ(sqrt(-5))) = 2$ by
hand? Second, while $ZZ[sqrt(-5)]^times = {plus.minus 1}$ is finite, in $QQ(sqrt(5))$ the unit
$omega = (1 + sqrt(5)) / 2$ satisfies $omega(omega - 1) = 1$, and its powers give infinitely many units.
What determines whether $O_K^times$ is finite or infinite, and how many independent generators can it have?

Two classical geometry-of-numbers theorems---*Minkowski's bound* and *Dirichlet's unit theorem*---answer both
questions completely in terms of the field discriminant $D_K$ and the real and complex embeddings
$n = r_1 + 2 r_2$ of $K$. Throughout this chapter, $K slash QQ$ is a number field of degree $n = r_1 + 2 r_2$,
where $r_1$ counts real embeddings $K arrow.hook RR$ and $r_2$ counts conjugate pairs of nonreal embeddings
$K arrow.hook CC$.

#prerequisites[
  - *Formal Part X Core:* Field discriminants and quadratic rings of integers
    (@ant2-thm-quadratic-integral-basis), unique prime-ideal factorization, fractional ideal invertibility,
    multiplicative ideal norms, and the ideal class group (@ant3-def-fractional-ideal, @ant3-def-ideal-norm,
    @ant3-thm-ideal-factorization, @ant3-prop-norm-multiplicative, @ant3-thm-fractional-ideal-invertible,
    @ant3-def-class-group), and Dedekind's criterion (@ant4-thm-dedekind-criterion).
  - *Formal Part IV Core:* Finite abelian groups and finitely generated abelian groups, from
    #part-ref(<co3-unit-modules>, [Part IV, Chapter 3]).
  - *Informal intuition (for motivation only):* Lattices in $RR^n$, volume of convex bodies, and logarithms
    turning multiplication into addition.
]

#reading-guide((
  (
    [Minkowski bound and finiteness of the class group],
    [Milne, *Algebraic Number Theory* (v3.08, 2020), Ch. 4, Thm. 4.3 and Thm. 4.4, p. 71],
    [#("\u{00A7}")#("\u{00A7}")1--3],
  ),
  (
    [Dirichlet's unit theorem and fundamental units],
    [Milne, ANT, Ch. 5, Thm. 5.1, p. 86; pp. 87--90],
    [#("\u{00A7}")#("\u{00A7}")5--6],
  ),
))

== Fractional Ideals and the Class Group <ant5-class-group>

Before bounding ideal classes, let us recall the exact group structure constructed in Chapter 11 and separate
unique *ideal* factorization from unique *element* factorization.

#recall("Fractional ideals, class group, and ideal factorization")[
  By @ant3-def-fractional-ideal, @ant3-thm-ideal-factorization, @ant3-thm-fractional-ideal-invertible, and
  @ant3-def-class-group, every nonzero integral ideal factors uniquely into prime ideals, nonzero fractional
  ideals form an abelian group under multiplication, and
  $
    "Cl"(K) &= {"nonzero fractional ideals of" O_K} \
    &quad slash {"principal fractional ideals" (alpha), alpha in K^times}
  $
  is the *ideal class group*, whose order (when finite) is the *class number* $h_K$.
]

#remark("Fractional ideals and the class group")[
  Notice that every nonzero fractional ideal class $[I] in "Cl"(K)$ contains an *integral* ideal: pick
  $0 != d in O_K$ clearing denominators so $J = d I subset.eq O_K$; then $[J] = [I]$ in $"Cl"(K)$. Thus
  bounding $"Cl"(K)$ reduces to finding a small integral ideal inside every class.
] <ant5-def-class-group>

Keep in mind what $"Cl"(K)$ measures: a principal ideal $(alpha)$ always factors uniquely as an *ideal*, even
when distinct products of irreducible elements generate that same ideal.

#remark("Ideal factorization in the ring of integers")[
  Unique prime-ideal factorization (@ant3-thm-ideal-factorization) together with invertibility of fractional
  ideals makes $"Cl"(K)$ an abelian group. It is trivial ($h_K = 1$) iff every ideal of $O_K$ is principal,
  which holds iff $O_K$ has unique factorization of elements up to units and order.
] <ant5-thm-ideal-factorization>

== Minkowski's Bound and Finiteness <ant5-minkowski>

How small an integral ideal can we find in a given class $[I]$? Embedding $O_K$ as a lattice in
$RR^(r_1) times CC^(r_2) tilde.equiv RR^n$ and applying Minkowski's convex-body theorem guarantees an integral
ideal of bounded absolute norm $N(I) = |O_K slash I|$ in every ideal class.

#theorem("Minkowski ideal-class bound")[
  Every ideal class of a number field $K$ of degree $n = r_1 + 2 r_2$ contains a nonzero integral ideal $I$ such
  that
  $ N(I) <= (4 / pi)^(r_2) (n!) / (n^n) sqrt(|D_K|). $
  (Milne, *Algebraic Number Theory*, Course Notes v3.08, Thm. 4.3, p. 71.)
] <ant5-thm-minkowski>

#proof-sketch[
  Embed $K arrow.hook RR^(r_1) times CC^(r_2) tilde.equiv RR^n$ via the $r_1$ real embeddings and one
  representative from each conjugate pair of complex embeddings. For a class $C in "Cl"(K)$, choose a
  nonzero integral ideal $J$ in $C^(-1)$. Its image is a full lattice of covolume
  $2^(-r_2) N(J) sqrt(|D_K|)$. Applying Minkowski's convex-body theorem to a suitably scaled region finds
  $0 != alpha in J$ with $|N_(K slash QQ)(alpha)| <= (4 / pi)^(r_2) (n! / n^n) N(J) sqrt(|D_K|)$. Then
  $I = alpha J^(-1)$ is integral and represents $C$. Since $I J = (alpha)$, its norm is
  $N(I) = |N_(K slash QQ)(alpha)| / N(J)$, giving the bound. For the full geometry-of-numbers proof, see
  Milne, ANT, Thm. 4.3, p. 71 (and Thm. 4.19, Rem. 4.20, pp. 76--77).
]

Once every ideal class has a representative of norm at most a fixed real bound $M$, finiteness of $"Cl"(K)$
follows purely by counting finite-index subgroups of $ZZ^n tilde.equiv O_K$.

#theorem("Finiteness of the ideal class group")[
  For every number field $K$, the ideal class group $"Cl"(K)$ is finite.
] <ant5-thm-class-finite>

#proof[
  Set $M = (4 / pi)^(r_2) (n!) / (n^n) sqrt(|D_K|)$. By @ant5-thm-minkowski every class has an integral ideal
  of norm at most $M$. There are only finitely many integral ideals of bounded norm: for each integer
  $m <= M$, an ideal $I$ of norm $m$ satisfies $m O_K subset.eq I$ (since $O_K slash I$ has order $m$), so $I$
  corresponds to a subgroup of the finite group $O_K slash m O_K tilde.equiv (ZZ slash m ZZ)^n$. Only
  finitely many integers $m <= M$ and finitely many subgroups exist, hence only finitely many candidate
  ideals and therefore finitely many classes (Milne, ANT, Thm. 4.4, p. 71).
]

#example("Quadratic Minkowski bounds: trivial class groups vs. class number > 1")[
  + If $K$ is imaginary quadratic, then $n = 2$ and $r_2 = 1$, so the bound becomes
    $N(I) <= (2 / pi) sqrt(|D_K|)$. For $K = QQ(i)$ ($D_K = -4$), $(2 / pi) sqrt(4) = 4 / pi approx 1.27 < 2$;
    for $K = QQ(sqrt(-2))$ ($D_K = -8$), $(2 / pi) sqrt(8) approx 1.80 < 2$. Since the only integral ideal of
    norm $1$ is $O_K$, both $ZZ[i]$ and $ZZ[sqrt(-2)]$ have $h_K = 1$ and are principal ideal domains.
  + If $K$ is real quadratic, then $r_1 = 2$ and $r_2 = 0$, giving the smaller constant
    $N(I) <= (1 / 2) sqrt(|D_K|)$. For $K = QQ(sqrt(5))$ ($D_K = 5$), $(1 / 2) sqrt(5) approx 1.12 < 2$, so
    $O_(QQ(sqrt(5)))$ likewise has $h_K = 1$.
] <ant5-ex-quad-minkowski>

== Class Number Two: $QQ(sqrt(-5))$ <ant5-minus-five>

When the Minkowski bound reaches at least $2$, nonprincipal ideals can survive. For $K = QQ(sqrt(-5))$
($r = sqrt(-5)$, $O_K = ZZ[r]$, $D_K = -20$), the bound $(2 / pi) sqrt(20) approx 2.847$ allows norm-$2$
ideals---specifically $p = (2, 1 + r) subset O_K$.

#lemma("The prime above 2")[
  The ideal $p$ has norm $2$ and satisfies $p^2 = (2)$.
] <ant5-lem-p>

#proof[
  The quotient map $ZZ[r] -> ZZ slash 2 ZZ$, $a + b r |-> a + b mod 2$, is a surjective ring map whose kernel
  is $(2, 1 + r)$: in the quotient by this ideal, $2 = 0$ and $r = -1 = 1$, so every class is $0$ or $1$. Thus
  $O_K slash p tilde.equiv ZZ slash 2 ZZ$ and $N(p) = 2$. The square $p^2$ is generated by $4$, $2(1 + r)$,
  and $(1 + r)^2 = -4 + 2 r$. All are divisible by $2$, so $p^2 subset.eq (2)$. Conversely,
  $(1 + r)^2 - 2(1 + r) = -6$ and $2 dot 4 = 8$ both lie in $p^2$, so $2 = 8 - 6 in p^2$ and
  $(2) subset.eq p^2$.
]

#lemma("The ideal p is not principal")[
  No element of $O_K$ has absolute norm $2$, so $p$ is nonprincipal.
] <ant5-lem-p-nonprincipal>

#proof[
  For $a, b in ZZ$, the field norm is $N_(K slash QQ) (a + b r) = (a + b r)(a - b r) = a^2 + 5 b^2$. This cannot
  equal $2$: if $b != 0$ it is at least $5$, and if $b = 0$ it is a square. If $p = (alpha)$, then
  $|N_(K slash QQ) (alpha)| = N(p) = 2$, a contradiction.
]

#theorem("The class number is two")[
  For $K = QQ(sqrt(-5))$, $"Cl"(K) tilde.equiv ZZ slash 2 ZZ$ and $h_K = 2$, with nontrivial class represented by
  $p$.
] <ant5-thm-class-number-two>

*Proof strategy.* Bound every class representative below $3$ via @ant5-thm-minkowski, classify all integral
ideals of norm $1$ or $2$ via $x^2 + 5 mod 2$, and use @ant5-lem-p and @ant5-lem-p-nonprincipal to show $[p]$
has order exactly $2$.

#proof[
  The imaginary quadratic bound gives $N(I) <= (2 / pi) sqrt(20) = 2 sqrt(20) / pi approx 2.847 < 3$ for an
  integral ideal in every class. Thus every class has a representative of norm $1$ or $2$. Norm $1$ gives
  $O_K$. An ideal of norm $2$ is the kernel of a surjection $O_K -> ZZ slash 2 ZZ$. The image of $r$ must
  satisfy $r^2 = -5 = 1$ in $ZZ slash 2 ZZ$, and both possible images $r = 1$ and $r = -1$ coincide there;
  hence the kernel is exactly $(2, 1 + r) = p$ (equivalently, factor $x^2 + 5 = (x + 1)^2$ over
  $ZZ slash 2 ZZ$). Consequently the only possibilities for representatives are $O_K$ and $p$. Since $p$ is
  nonprincipal and $p^2 = (2)$ is principal, its class is nonidentity of order two. Both classes occur,
  proving $"Cl"(K) tilde.equiv ZZ slash 2 ZZ$ and $h_K = 2$.
]

== Failure of Unique Factorization of Elements <ant5-element-factorization>

Because $h_(QQ(sqrt(-5))) = 2 != 1$, unique factorization of elements must fail inside $ZZ[sqrt(-5)]$. The
element norm $N_(K slash QQ) (a + b r) = a^2 + 5 b^2$ gives an elementary irreducibility test: any unit has norm
$a^2 + 5 b^2 = 1$, forcing $O_K^times = {plus.minus 1}$.

#proposition("Two irreducible factorizations of 6")[
  In $O_K = ZZ[sqrt(-5)]$,
  $ 6 = 2 dot 3 = (1 + sqrt(-5))(1 - sqrt(-5)) $
  are factorizations into irreducibles, and the irreducible factors on the two sides are not associates.
] <ant5-prop-six>

*Proof strategy.* Use multiplicativity of $N(a + b r) = a^2 + 5 b^2$ and nonexistence of elements of norm $2$
or $3$ to prove $2$, $3$, $1 + r$, and $1 - r$ are all irreducible, then rule out associates using $O_K^times = {plus.minus 1}$.

#proof[
  The identity follows from $(1 + r)(1 - r) = 1 - r^2 = 6$. Note that if a nonunit $z$ factors as two
  nonunits, their positive integer norms are both at least $2$ and multiply to $N(z)$. The norms of $2$ and
  $3$ are $4$ and $9$, respectively; a nontrivial factorization would require an element of norm $2$ or $3$,
  but $a^2 + 5 b^2$ takes neither value (if $b != 0$ it is $>= 5$, and if $b = 0$ it is a square). Hence $2$
  and $3$ are irreducible. The norms of $1 + r$ and $1 - r$ are $6$; a nontrivial factorization would likewise
  require a factor of norm $2$ or $3$, impossible, so both are irreducible. Associates differ by a unit
  $plus.minus 1$. Neither $1 + r$ nor $1 - r$ equals $plus.minus 2$ or $plus.minus 3$, as their coefficients of
  $r$ are nonzero, nor is $1 + r = plus.minus (1 - r)$. Thus these are genuinely distinct irreducible
  factorizations, demonstrating failure of unique factorization of elements.
]

== Units and Dirichlet's Theorem <ant5-units>

Turning from ideals to units, $u in O_K$ is a unit iff $u^(-1) in O_K$---equivalently (by taking norms), iff
$N_(K slash QQ) (u) = plus.minus 1$: indeed, if
$ N_(K slash QQ) (u) = u product_(sigma != op("id")) sigma(u) = plus.minus 1, $
then $u^(-1) = plus.minus product_(sigma != op("id")) sigma(u)$ lies in $K inter O_CC = O_K$.

#definition("Unit group")[
  The *unit group* $O_K^times$ consists of the elements of $O_K$ that have multiplicative inverses in $O_K$,
  and its torsion subgroup consists of its roots of unity:
  $
    O_K^times &= {u in O_K : exists v in O_K, u v = 1}, \
    (O_K^times)_"tors" &= {u in O_K^times : exists m >= 1, u^m = 1}.
  $
] <ant5-def-unit>

For $QQ(sqrt(-5))$ ($r_1 = 0, r_2 = 1$), $r_1 + r_2 - 1 = 0$, matching $O_K^times = {plus.minus 1}$. For a real
quadratic field ($r_1 = 2, r_2 = 0$), $r_1 + r_2 - 1 = 1$, predicting an infinite cyclic part generated by one
fundamental unit!

#theorem("Dirichlet unit theorem")[
  The unit group $O_K^times$ is finitely generated of rank $r_1 + r_2 - 1$; its torsion subgroup is the finite
  group of roots of unity in $K$. (Milne, *Algebraic Number Theory*, Course Notes v3.08, Thm. 5.1, p. 86; the
  full proof is in Ch. 5, pp. 87--90, and Milne attributes the theorem to Dirichlet (1840, 1846), note 3,
  around p. 95.)
] <ant5-thm-dirichlet>

#proof-sketch[
  Let $sigma_1, dots, sigma_(r_1)$ be the real embeddings and $tau_1, dots, tau_(r_2)$ one representative from
  each complex-conjugate pair. The logarithmic map
  $ u |-> (log |sigma_1 (u)|, dots, log |sigma_(r_1) (u)|, 2 log |tau_1 (u)|, dots, 2 log |tau_(r_2) (u)|) $
  sends multiplication to addition, and $|N_(K slash QQ) (u)| = 1$ places its image inside the $(r_1 + r_2 - 1)$-dimensional
  hyperplane where coordinates sum to zero. Showing that the kernel consists precisely of the roots of unity
  (Kronecker's theorem: any $u$ in the kernel satisfies $|sigma(u)| = 1$ for every embedding $sigma$, so all
  powers $u^m$ ($m >= 1$) have conjugates uniformly bounded by $1$; their characteristic polynomials over
  $QQ$ lie in $ZZ[X]$ of fixed degree $n = [K : QQ]$ with uniformly bounded integer coefficients, leaving
  only finitely many possibilities and forcing $u^a = u^b$ for some $a > b$, hence $u^(a-b) = 1$), that the
  image is discrete, and that the image
  spans the full hyperplane via Minkowski's lattice/convex-body argument yields rank $r_1 + r_2 - 1$; for the
  complete proof, see Milne, ANT, Ch. 5, pp. 87--90.
]

#example("Finite unit groups vs. rank one: \u{211A}(i), \u{211A}(\u{221A}\u{2212}5), and \u{211A}(\u{221A}2)")[
  + For $K = QQ(i)$ ($r_1 = 0, r_2 = 1$), the rank is $0 + 1 - 1 = 0$, so $O_K^times$ is finite and equals the
    roots of unity ${plus.minus 1, plus.minus i}$ (matching $a^2 + b^2 = 1$ in $ZZ$). For $QQ(sqrt(-5))$,
    $a^2 + 5 b^2 = 1$ leaves only ${plus.minus 1}$.
  + For $K = QQ(sqrt(2))$ ($r_1 = 2, r_2 = 0$), the rank is $2 + 0 - 1 = 1$. The element $u = 1 + sqrt(2)$
    has norm $1^2 - 2 dot 1^2 = -1$; its powers $u^n$ ($n in ZZ$) give infinitely many units.
] <ant5-ex-dirichlet-examples>

== The Fundamental Unit of $QQ(sqrt(5))$ <ant5-golden>

Let $omega = (1 + sqrt(5)) / 2$. Then $O_K = ZZ[omega]$, $D_K = 5$, and $N_(K slash QQ) (omega) = -1$. Because
$r_1 = 2$ and $r_2 = 0$, Dirichlet's theorem predicts unit rank $1$; the direct trace check below rules out any
unit strictly between $1$ and $omega$, showing that $omega$ generates the infinite cyclic factor.

#theorem("Units in \u{211A}(\u{221A}5)")[
  $ O_K^times = {plus.minus omega^n : n in ZZ}, $
  where $omega = (1 + sqrt(5)) / 2$.
] <ant5-thm-golden-units>

*Proof strategy.* Verify $omega in O_K^times$ from $omega^(-1) = omega - 1$, rule out any unit $u$ with
$1 < u < omega$ by bounding its integer trace $u plus.minus u^(-1)$ between consecutive integers, and use
powers of $omega$ to divide any positive unit down into $[1, omega)$.

#proof[
  First, $omega$ is a unit because its norm is $-1$; explicitly $omega^(-1) = omega - 1 in ZZ[omega]$. Its two
  real embeddings are $omega > 1$ and $(1 - sqrt(5)) / 2 = -omega^(-1)$. To exclude any unit $u$ with
$1 < u < omega$, write its integer norm as $N_(K slash QQ) (u) = plus.minus 1$. If $N_(K slash QQ) (u) = 1$, its Galois
  conjugate is $u^(-1)$, so its trace is $u + u^(-1)$, an integer strictly between $2$ and $sqrt(5) approx 2.236$:
  the function $x + x^(-1)$ is strictly increasing for $x > 1$, and $omega + omega^(-1) = sqrt(5)$. No integer
  lies in $(2, sqrt(5))$. If $N_(K slash QQ) (u) = -1$, its conjugate is $-u^(-1)$, so its trace is $u - u^(-1)$, an
  integer strictly between $0$ and $1$, since $x - x^(-1)$ increases for $x > 1$ and $omega - omega^(-1) = 1$;
  again impossible.

  For any positive real unit $v$, choose an integer $n$ such that $1 <= v omega^(-n) < omega$ (the powers of
$omega > 1$ are unbounded above and tend to $0$ below). The quotient is still a unit; if it were greater
  than $1$, the preceding argument would rule it out, so it equals $1$. Thus every positive unit is a power of
$omega$. Any unit $u in O_K^times$ has $u > 0$ or $-u > 0$ under the identity embedding, hence $u = plus.minus omega^n$.
]

#key-idea[
  Minkowski's bound finds an integral ideal of norm at most $(4 / pi)^(r_2) (n! / n^n) sqrt(|D_K|)$ in every
  ideal class, proving finiteness of the ideal class group $"Cl"(K)$ and enabling explicit class-number
  computations such as $h_(QQ(sqrt(-5))) = 2$. Meanwhile, Dirichlet's unit theorem shows that $O_K^times$ has
  finite torsion (roots of unity) and free rank $r_1 + r_2 - 1$, explaining why imaginary quadratic fields
  have finite unit groups while real quadratic fields like $QQ(sqrt(5))$ have a single fundamental unit.
]

#reference-note[
  Minkowski's bound and finiteness of the ideal class group follow J. S. Milne, *Algebraic Number Theory*,
  Course Notes v3.08 (2020), Ch. 4, Thms. 4.3--4.4 (p. 71) and Thm. 4.19, Rem. 4.20 (pp. 76--77), building on
  Minkowski's geometry of numbers (1896). Dirichlet's unit theorem follows Milne, ANT, Ch. 5, Thm. 5.1
  (p. 86; proof in pp. 87--90), crediting Dirichlet (1840, 1846).
]

== Exercises <ant5-exercises>

#exercise("A norm-two ideal in \u{211A}(\u{221A}\u{2212}5) \u{25C6}")[
  Show directly that any ideal of norm $2$ in $ZZ[sqrt(-5)]$ is $(2, 1 + sqrt(-5))$. Explain why this uses the
  residue field $ZZ slash 2 ZZ$ and its characteristic.
] <ant5-ex-ideal-norm-two>

#exercise("A second class-group calculation")[
  Use the bound in @ant5-thm-minkowski to determine an upper bound for the norm of a representative of every
  ideal class in $QQ(sqrt(-5))$. Identify the possible integral ideals of those norms and explain where
  nonprincipality enters the class-number computation.
] <ant5-ex-minkowski>

#exercise("Norm tests for irreducibility")[
  In $ZZ[sqrt(-5)]$, prove that $2$, $3$, $1 + sqrt(-5)$, and $1 - sqrt(-5)$ are irreducible using the element
  norm. Which pairs of these elements are associates?
] <ant5-ex-irred>

#exercise("Logarithmic rank in low degree")[
  Use Dirichlet's theorem to give the ranks of the unit groups for an imaginary quadratic field, a real
  quadratic field, and a cubic field with one real embedding and one complex pair. State which of these cases
  necessarily has an infinite unit group.
] <ant5-ex-unit-ranks>

#exercise("Bounding classes in a cubic field")[
  For a number field of degree $3$ with signature $(r_1, r_2) = (1, 1)$ and discriminant $D_K$, write the
  numerical constant in Minkowski's bound and state what additional information would be needed to turn it
  into a finite list of ideal norms.
] <ant5-ex-cubic-bound>
