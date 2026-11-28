#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  lean-source,
  prerequisites,
  proof,
  proposition,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Trace, Discriminant, and Quadratic Fields <ant2-trace-discriminant>

@ant1-thm-ring-integers-free guarantees that every number field $K$ of degree $n$ has an integral
basis---a $ZZ$-basis of $n$ elements for $O_K$---yet gives no immediate recipe for recognizing when an explicit
candidate lattice $L = ZZ alpha_1 + dots + ZZ alpha_n subset.eq O_K$ already equals all of $O_K$. Inside
$QQ(sqrt(5))$, the ring $ZZ[sqrt(5)]$ has rank $2$ and misses $(1 + sqrt(5)) / 2$; inside $QQ(sqrt(-5))$, by
contrast, $ZZ[sqrt(-5)]$ is already the full ring of integers.

How can we compute an integer invariant from the trace pairing on any basis $alpha_1, dots, alpha_n$ that
detects the exact index $[O_K : L]$ by a square factor, predicts which primes $p$ collapse the quotient
$O_K slash p O_K$ into a ring with nilpotents, and classifies every quadratic ring of integers $O_(QQ(sqrt(d)))$
in one theorem? Throughout this chapter, $K slash QQ$ is a number field of degree $n$ with distinct complex
embeddings $sigma_1, dots, sigma_n : K -> CC$.

#prerequisites[
  - *Formal Part X Core:* Prime and maximal ideals (@ag-c1-def-prime-maximal, @ag-c1-thm-prime-intersection),
    number fields and algebraic integers (@ant1-def-algebraic-integer, @ant1-thm-integral-closed), field trace
    and norm via embeddings (@ant1-def-trace-norm, @ant1-prop-trace-norm-embeddings,
    @ant1-cor-trace-norm-integral), and existence of integral bases (@ant1-thm-ring-integers-free,
    @ant1-def-integral-basis).
  - *Informal intuition (for motivation only):* Gram matrices $A^T A$, determinant scaling under change of
    coordinates, and lattice indices in $RR^n$.
]

#reading-guide((
  (
    [Discriminants, basis change, and lattice index],
    [Milne, *Algebraic Number Theory* (v3.08, 2020), Ch. 2, Lemma 2.23, Prop. 2.24, Rem. 2.25, Prop. 2.26, pp. 33--34],
    [#("\u{00A7}")1],
  ),
  (
    [Field discriminant and prime-ramification test],
    [Milne, ANT, Ch. 3, Thm. 3.35, p. 61],
    [#("\u{00A7}")1],
  ),
  (
    [Classification of quadratic rings of integers],
    [Milne, ANT, Ch. 2, pp. 34--36],
    [#("\u{00A7}")2],
  ),
))

== Basis Discriminant and Change of Basis <ant2-section-basis-discriminant>

Given any $n$-tuple of elements in $K$, squaring the determinant of its embedding matrix cancels the arbitrary
ordering of $sigma_1, dots, sigma_n$ and turns the calculation into a rational determinant of traces.

#recall("Traces via complex embeddings")[
  By @ant1-prop-trace-norm-embeddings and @ant1-cor-trace-norm-integral, $"Tr"_(K slash QQ) (x) = sum_(k=1)^n sigma_k (x)$
  for every $x in K$, and lies in $ZZ$ whenever $x in O_K$.
]

#definition("Discriminant of a tuple")[
  Let $K slash QQ$ have degree $n$ and choose an ordering $sigma_1, dots, sigma_n$ of its embeddings into $CC$. For
  $alpha_1, dots, alpha_n in K$, define
  $ "disc"(alpha_1, dots, alpha_n) := det((sigma_i (alpha_j))_(1 <= i, j <= n))^2. $
  This is independent of the ordering of the embeddings. Equivalently,
  $ "disc"(alpha_1, dots, alpha_n) = det(("Tr"_(K slash QQ) (alpha_i alpha_j))_(i, j)). $
  When the tuple is a $QQ$-basis, this is its *basis discriminant*.
] <ant2-def-basis-discriminant>

#proof[
  Write $A = (sigma_i (alpha_j))$. The $(i, j)$ entry of $A^T A$ is
  $ sum_k sigma_k (alpha_i) sigma_k (alpha_j) = "Tr"_(K slash QQ) (alpha_i alpha_j), $
  by @ant1-prop-trace-norm-embeddings. Hence the trace matrix is $A^T A$ and its determinant is $det(A)^2$.
  Reordering embeddings permutes rows of $A$, changing its determinant by a sign only, so the square is
  unchanged.
]

A concrete calculation illustrates why $"disc"$ distinguishes bases and detects nondegeneracy: if
$alpha_1, dots, alpha_n$ were linearly dependent over $QQ$, the trace matrix would be singular and
$"disc"(alpha_1, dots, alpha_n) = 0$.

#example("Two quick discriminant checks")[
  + In $QQ(i)$ with basis $(1, i)$, the trace matrix is $mat("Tr"(1), "Tr"(i); "Tr"(i), "Tr"(-1)) = mat(2, 0; 0, -2)$,
    so $"disc"(1, i) = -4$.
  + In $QQ(sqrt(5))$, the basis $(1, sqrt(5))$ has trace matrix $mat(2, 0; 0, 10)$ and discriminant $20$,
    whereas $(1, (1 + sqrt(5)) / 2)$ has trace matrix $mat(2, 1; 1, 3)$ and discriminant $5$---a factor of $4 = 2^2$
    smaller.
] <ant2-ex-quick-disc>

That factor of $2^2$ is no accident: changing basis by a matrix $C$ scales the discriminant by $det(C)^2$.

#proposition("Determinant change law")[
  If $alpha_1, dots, alpha_n$ is a $QQ$-basis and $C = (c_(i, j)) in M_n (QQ)$ is the change-of-basis matrix,
  the basis-change relation is
  $ beta_j = sum_i alpha_i c_(i, j), $
  and the discriminant identity is
  $ "disc"(beta_1, dots, beta_n) = det(C)^2 "disc"(alpha_1, dots, alpha_n). $
] <ant2-prop-discriminant-change>

#proof[
  The embedding matrix of the $beta$-tuple is the embedding matrix of the $alpha$-tuple times $C$. Taking
  determinants and squaring proves the formula. Equivalently, the Gram matrix changes from $G$ to $C^T G C$,
  whose determinant is $det(C)^2 det(G)$.
]

Because any two $ZZ$-bases of $O_K$ are related by a unimodular integer matrix $C in op("GL")_n (ZZ)$ with
$det(C) = plus.minus 1$, the discriminant of an integral basis depends only on the field $K$ itself.

#definition("Field discriminant and lattice index")[
  The *field discriminant* $D_K$ is $"disc"(omega_1, dots, omega_n)$ for an integral basis
  $omega_1, dots, omega_n$ of $O_K$. It is independent of the integral basis, since a change between $ZZ$-module
  bases has determinant $plus.minus 1$. For an integral tuple that is a $QQ$-basis, its lattice is
  $ L = sum_i ZZ alpha_i, $
  a full sublattice of $O_K$; its index is the finite integer $[O_K : L]$.
] <ant2-def-field-discriminant>

#theorem("Discriminant and index")[
  For an integral $QQ$-basis $alpha_1, dots, alpha_n$ and its associated lattice $L subset.eq O_K$,
  $ "disc"(alpha_1, dots, alpha_n) = [O_K : L]^2 D_K. $
  In particular, $D_K$ is an integer.
] <ant2-thm-discriminant-index>

#proof[
  Choose an integral basis $omega_1, dots, omega_n$ and express each $alpha_j$ in that basis as
  $ alpha_j = sum_i omega_i c_(i, j). $
  The coefficient matrix $C$ has integer entries. By the Smith normal form / finite-index determinant rule for
  $ZZ^n$, the subgroup generated by its columns has index $|det C|$ in $ZZ^n$, so $[O_K : L] = |det C|$. By
  @ant2-prop-discriminant-change,
  $
    "disc"(alpha_1, dots, alpha_n) &= det(C)^2 "disc"(omega_1, dots, omega_n) \
    &= [O_K : L]^2 D_K.
  $
  For integrality, each $"Tr"_(K slash QQ) (omega_i omega_j)$ is an integer by @ant1-cor-trace-norm-integral, so their
  Gram determinant $D_K$ is an integer. Moreover, $D_K != 0$ because the trace pairing on $K$ is nondegenerate.
  Thus $"disc"(alpha_1, dots, alpha_n)$ equals $D_K$ precisely when $[O_K : L] = 1$, i.e., $L = O_K$.
]

Hence if $"disc"(alpha_1, dots, alpha_n)$ is squarefree, $[O_K : L]^2$ must equal $1$, immediately certifying
$L = O_K$. More subtly, the prime factors of $D_K$ detect exactly which rational primes $p$ cause the
reduction $O_K slash p O_K$ to acquire nilpotents (a phenomenon called *ramification* in Chapter 13).

#theorem("Ramification and the field discriminant")[
  Let $K$ be a number field and $p$ a rational prime. Say that $p$ *ramifies* in $O_K$ when the finite
  $FF_p$-algebra $O_K slash p O_K$ is not reduced (in Chapter 13 we will equate this with $p O_K$ having a
  repeated prime-ideal factor):
  $
    p "ramifies in" O_K <==> \
    quad (exists overline(x) in O_K slash p O_K, exists k >= 2, (overline(x) != 0 and overline(x)^k = 0)) \
    <==> p | D_K.
  $
] <ant2-thm-ramification-discriminant>

*Proof strategy.* Reduce the integral trace-pairing matrix modulo $p$ to obtain the trace form on
$B = O_K slash p O_K$. If $B$ has a nonzero nilpotent element $x$, then every $x b$ is nilpotent of trace $0$,
forcing $det equiv 0 mod p$; if $B$ is reduced, it splits as a finite product of finite field extensions of
$FF_p$, each separable with nondegenerate trace form.

#proof[
  Let $B = O_K slash p O_K$, an $n$-dimensional $FF_p$-vector space with basis the reductions of an integral
  basis $omega_1, dots, omega_n$. Reducing the matrix $( "Tr"_(K slash QQ) (omega_i omega_j) )$ modulo $p$ produces
  the trace-pairing matrix of multiplication maps on the finite $FF_p$-algebra $B$. Hence $p | D_K$ iff this
  trace pairing on $B$ is degenerate.

  Suppose $B$ has a nonzero nilpotent element $x$. For every $b in B$, $x b$ is also nilpotent, so
  multiplication by $x b$ on $B$ is a nilpotent $FF_p$-linear operator and therefore has trace $0$. Thus $x$
  pairs to $0$ with every $b in B$, making the trace pairing degenerate and forcing $p | D_K$.

  Conversely, suppose $B$ is reduced (no nonzero nilpotents). Because $B$ is a finite ring, every prime ideal
  $q$ gives a finite domain $B slash q$, hence a field, so every prime ideal of $B$ is maximal; moreover, $B$
  has only finitely many maximal ideals $m_1, dots, m_r$. By @ag-c1-thm-prime-intersection, their
  intersection is the nilradical $sqrt((0)) = (0)$, and since distinct maximal ideals are pairwise comaximal,
  the Chinese remainder theorem gives $B tilde.equiv product_(j=1)^r B slash m_j$. Each factor $E = B slash m_j$ is
  a finite field extension of $FF_p$ of degree $d_j$, hence separable (every finite field is perfect) and
  primitive: $E = FF_p (theta)$ for an element $theta$ whose minimal polynomial has $d_j$ distinct conjugates
  $theta_1, dots, theta_(d_j)$ in $overline(FF)_p$, giving $d_j$ distinct $FF_p$-embeddings
  $sigma_i : E -> overline(FF)_p$. By the scalar-extension and Chinese remainder calculation of
  @ant1-prop-trace-norm-embeddings over $overline(FF)_p$, $"Tr"_(E slash FF_p)(x) = sum_(i=1)^(d_j) sigma_i (x)$.
  On the power basis $1, theta, dots, theta^(d_j - 1)$, the embedding matrix $A = (sigma_i (theta^r)) = (theta_i^r)$
  is a Vandermonde matrix with determinant $product_(1 <= r < s <= d_j) (theta_s - theta_r) != 0$. By the
  Gram-matrix identity $G = A^T A$ of @ant2-def-basis-discriminant, the trace matrix on this basis has
  determinant $det(A)^2 != 0$ in $FF_p$ (unlike the characteristic-$0$ shortcut $"Tr"(x dot x^(-1)) = d_j != 0$,
  which fails whenever $p | d_j$, as in $FF_4 slash FF_2$). Thus the trace pairing is nondegenerate on each
  factor $B slash m_j$---and hence on $B$---giving $p divides.not D_K$.
  (For the full ramification equivalence once ideal factorization is established, see Milne, ANT, Thm. 3.35,
  p. 61.)
]

Let us check this invariant on our running examples: for $K = QQ(sqrt(5))$, $D_K = 5$, so
$5$ ramifies ($O_K slash 5 O_K tilde.equiv FF_5 [x] slash (x^2 - x - 1) tilde.equiv FF_5 [u] slash (u^2)$)
while $2$ does not. The polynomial $x^2 - 5$ has discriminant $20$, but $[O_K : ZZ[sqrt(5)]] = 2$; the factor
$2$ in that order's discriminant comes from the index $2$, not from ramification! For $K = QQ(sqrt(-5))$,
$D_K = -20$, so $2$ and $5$ ramify while $3$ does not.

#remark("Discriminant does not imply monogenicity")[
  A discriminant records the trace pairing on a lattice. Even when an integral basis exists, it need not be a
  power basis. The identity $O_K = ZZ[theta]$ is the separate monogenicity condition; it is not a consequence
  of knowing $D_K$.
] <ant2-rem-monogenicity>

== Quadratic Fields: Complete Integral-Basis Criterion <ant2-section-quadratic>

In degree $2$, the trace and norm integrality tests compute $O_K$ and $D_K$ completely for every squarefree
integer $d != 1$, splitting neatly by the remainder of $d$ modulo $4$.

#theorem("Integers and discriminant in a quadratic field")[
  Let $d$ be a squarefree integer with $d != 1$, and let $K = QQ(sqrt(d))$. Then
  $ O_K = cases(ZZ + ZZ sqrt(d) & "if" d eq.triple 2, 3 (mod 4), ZZ + ZZ (1 + sqrt(d)) / 2 & "if" d eq.triple 1 (mod 4)) $
  Consequently, for the displayed integral basis,
  $ D_K = cases(4 d & "if" d eq.triple 2, 3 (mod 4), d & "if" d eq.triple 1 (mod 4)) $
] <ant2-thm-quadratic-integral-basis>

*Proof strategy.* Write $alpha = x + y sqrt(d) in O_K$ ($x, y in QQ$). Requiring its trace $2 x$ and norm
$x^2 - d y^2$ to be integers---combined with squarefreeness of $d$---forces $x = m / 2$ and $y = n / 2$ with
$m, n in ZZ$ satisfying $m^2 - d n^2 eq.triple 0 (mod 4)$, which is then solved by testing squares mod $4$.

#proof[
  Every element of $K$ has a unique form $alpha = x + y sqrt(d)$ with $x, y in QQ$. Its conjugate is
  $x - y sqrt(d)$, so its trace and norm are $2 x$ and $x^2 - d y^2$. First suppose $alpha$ is integral. By
  @ant1-cor-trace-norm-integral, its trace and norm lie in $ZZ$. Write $m = 2 x in ZZ$ and
  $N = x^2 - d y^2 in ZZ$. Then
  $ d (2 y)^2 = m^2 - 4 N in ZZ. $
  If $2 y = r / s$ in lowest terms with $s > 0$, then $s^2$ divides $d r^2$. Since $(r, s) = 1$, $s^2 | d$;
  squarefreeness of $d$ forces $s = 1$. Thus $n = 2 y in ZZ$ and
  $ alpha = (m + n sqrt(d)) / 2. $
  Its norm being an integer says exactly $m^2 - d n^2 eq.triple 0 (mod 4)$. Squares modulo $4$ are $0$ or $1$.
  If $n$ is even this congruence forces $m$ even, giving $alpha in ZZ[sqrt(d)]$. If $n$ is odd, it forces $m$
  odd and $d eq.triple 1 (mod 4)$; in that case
  $ alpha = (m - n) / 2 + n (1 + sqrt(d)) / 2 in ZZ + ZZ (1 + sqrt(d)) / 2. $
  Conversely, for any integers $m, n$ with $m^2 - d n^2$ divisible by $4$, the element $(m + n sqrt(d)) / 2$ is
  a root of the monic polynomial
  $ X^2 - m X + (m^2 - d n^2) / 4 in ZZ[X], $
  hence is integral. For $d eq.triple 2, 3 (mod 4)$ the congruence allows exactly $m, n$ both even, and for
  $d eq.triple 1 (mod 4)$ it allows $m, n$ of the same parity, establishing the stated descriptions of $O_K$.

  For the basis $(1, sqrt(d))$ the embedding matrix is $mat(1, sqrt(d); 1, -sqrt(d))$, whose determinant is
  $-2 sqrt(d)$, so its discriminant is $4 d$. This is an integral basis exactly for $d eq.triple 2, 3 (mod 4)$.
  In the remaining case put $omega = (1 + sqrt(d)) / 2$. The change from $(1, sqrt(d))$ to $(1, omega)$ has
  matrix $mat(1, 1 / 2; 0, 1 / 2)$ of determinant $1 / 2$, so @ant2-prop-discriminant-change gives
  $"disc"(1, omega) = (1 / 2)^2 (4 d) = d$. The proven description of $O_K$ shows $(1, omega)$ is an integral
  basis, and therefore this is the field discriminant.
]

#example("The field \u{211A}(\u{221A}5)")[
  Since $5 eq.triple 1 (mod 4)$, $O_(QQ(sqrt(5))) = ZZ[(1 + sqrt(5)) / 2]$ has integral basis
  $1, (1 + sqrt(5)) / 2$ and field discriminant $5$. The basis $1, sqrt(5)$ spans a sublattice of index $2$ and
  has basis discriminant $20 = 2^2 dot 5$; it is not an integral basis. In fact the integral basis is a power
  basis here, so this field is monogenic.
] <ant2-ex-q-sqrt5>

By contrast, when $d eq.triple 2, 3 (mod 4)$, a factor of $4$ remains inside $D_K$ itself, reflecting the
ramification of $2$ rather than a missing half-integer:

#example("The field \u{211A}(\u{221A}\u{2212}5)")[
  Here $-5 eq.triple 3 (mod 4)$, so $O_(QQ(sqrt(-5))) = ZZ[sqrt(-5)]$ has integral basis $1, sqrt(-5)$ and
  field discriminant $-20$. Although $2^2$ divides $-20$, @ant2-thm-quadratic-integral-basis shows that
  $(1 + sqrt(-5)) / 2$ is not integral, so a square factor in a discriminant does not by itself force
  $[O_K : L] > 1$; instead $2 | D_K$ records that $2$ ramifies (indeed $(1 + sqrt(-5))^2 = -4 + 2 sqrt(-5) in 2 O_K$,
  so $1 + sqrt(-5)$ is nilpotent modulo $2$).
] <ant2-ex-q-sqrt-minus5>

The norm formula used in the proof above can also be checked in its coordinate model. Writing
$alpha = a + b sqrt(d)$ as the pair $(a, b)$, the quadratic norm $N(a, b) = a^2 - d b^2$ is multiplicative, and
the element $1 + sqrt(-5)$ of $ZZ[sqrt(-5)]$ has norm $6$. The Lean declarations below verify both
statements in that explicit coordinate model (matching the algebraic norm formula on $ZZ[sqrt(d)]$ without
constructing $O_K$ abstractly).

#lean-source("/lean/AlgebraicGeometryAndNumberTheory/TraceAndDiscriminant.lean", "ant-quadratic-norm")
#lean-snippet("/lean/AlgebraicGeometryAndNumberTheory/TraceAndDiscriminant.lean", "ant-quadratic-norm")

#remark("Scope of the formalization")[
  The checked identities concern only the explicitly defined coordinate model. They do not prove that the
  model is the full ring of integers, do not construct ideals, and do not formalize prime decomposition, the
  class group, the Minkowski bound, or Dirichlet's unit theorem.
]

#key-idea[
  The discriminant $"disc"(alpha_1, dots, alpha_n) = det("Tr"_(K slash QQ) (alpha_i alpha_j))$ scales as
  $[O_K : L]^2 D_K$ for every full sublattice $L subset.eq O_K$, giving a clean test for integral bases, and a
  rational prime $p$ causes nilpotents in $O_K slash p O_K$ iff $p | D_K$. Together with the trace-and-norm
  congruence mod $4$, this classifies every quadratic ring of integers $O_(QQ(sqrt(d)))$ completely.
]

With $O_K$ and $D_K$ firmly in hand, @ant3-unit03 turns from elements to *ideals* in $O_K$,
recovering unique factorization into prime ideals even when element factorization fails (as it famously does
in $ZZ[sqrt(-5)]$).

#reference-note[
  Discriminants, basis-change formulas, and the lattice-index law follow J. S. Milne, *Algebraic Number Theory*,
  Course Notes v3.08 (2020), Ch. 2, Lemma 2.23, Prop. 2.24, Rem. 2.25, and Prop. 2.26 (pp. 33--34). The
  field-discriminant ramification equivalence corresponds to Milne, ANT, Ch. 3, Thm. 3.35 (p. 61).
]

== Exercises <ant2-sec-exercises>

#exercise("Index from a discriminant \u{25C6}")[
  In $QQ(sqrt(5))$, compute the index of $ZZ[sqrt(5)]$ in $O_K$ from the two basis discriminants. Verify
  directly that $(1 + sqrt(5)) / 2$ is integral and does not belong to $ZZ[sqrt(5)]$.
] <ant2-ex-index-sqrt5>

#exercise("Quadratic congruence test")[
  Apply the proof's trace-and-norm criterion to $K = QQ(sqrt(13))$. Determine $O_K$, an integral basis, the
  basis discriminant of $1, sqrt(13)$, and the field discriminant. Explain the index relation.
] <ant2-ex-quadratic-13>

#exercise("When is a quadratic field monogenic?")[
  For squarefree $d != 1$, use the integral bases in the theorem to show that the quadratic field
  $QQ(sqrt(d))$ is monogenic. Distinguish this fact from the assertion that the particular basis $1, sqrt(d)$
  is an integral basis.
] <ant2-ex-quadratic-monogenic>