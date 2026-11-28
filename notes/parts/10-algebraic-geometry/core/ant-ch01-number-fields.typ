#import "/notes/common/template.typ": (
  corollary,
  definition,
  example,
  exercise,
  key-idea,
  prerequisites,
  proof,
  proposition,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Number Fields and Algebraic Integers <ant1-number-fields>

Classical Diophantine questions---such as deciding which primes equal $x^2 + y^2$ or $x^2 + 5 y^2$---become
multiplicative factorization problems once we enlarge $QQ$ to a finite extension field $K subset.eq CC$ such as
$QQ(i)$ or $QQ(sqrt(-5))$. Yet inside a general number field, naive polynomial subrings can miss honest
integers: the golden ratio $(1 + sqrt(5)) / 2$ carries a denominator $2$, yet satisfies $X^2 - X - 1 = 0$ and
behaves arithmetically like a whole integer inside $QQ(sqrt(5))$.

How do we single out the true *ring of integers* $O_K$ inside any finite extension $K slash QQ$, prove that sums
and products of algebraic integers remain algebraic integers, and show that $O_K$ is always a free $ZZ$-module
of rank $[K : QQ]$---even when no single element $theta$ generates $O_K = ZZ[theta]$? Throughout this chapter,
subfields of $CC$ inherit characteristic $0$, and rings are commutative and unital.

#prerequisites[
  - *Formal Part IV Core:* Finite field extensions, minimal polynomials, vector-space bases, and finite
    abelian groups/free $ZZ$-modules, from #part-ref(<co3-unit-rings>, [Part IV, Chapter 2]) and
    #part-ref(<co3-unit-modules>, [Part IV, Chapter 3]).
  - *Formal Part X Core:* Noetherian modules (@ag-c3-lem-finite-module), integral elements and the equivalence
    between integral finite generation and monic equations via the determinant trick (@ag-c5-def-integral,
    @ag-c5-prop-finite-generators, @ag-c5-thm-det-trick).
  - *Informal intuition (for motivation only):* Linear transformations on $RR^n$, traces and determinants of
    matrices, and Gaussian integers $ZZ[i]$.
]

#reading-guide((
  (
    [Number fields, integrality, and closure under +, #("\u{00D7}")],
    [Milne, *Algebraic Number Theory* (v3.08, 2020), Ch. 2, Thm. 2.1, p. 25; pp. 28--30],
    [#("\u{00A7}")1],
  ),
  (
    [Field trace, norm, and embedding formulas],
    [Milne, ANT, Prop. 2.19 and Cor. 2.20--2.21, pp. 31--32],
    [#("\u{00A7}")2],
  ),
  (
    [Freeness of $O_K$ and integral bases],
    [Milne, ANT, Prop. 2.29, pp. 35--36],
    [#("\u{00A7}")3],
  ),
))

== Algebraic Numbers and Number Fields <ant1-section-number-fields>

To study integers inside $CC$ systematically, we begin with finite extensions of $QQ$ and the minimal
polynomials that govern their elements.

#definition("Algebraic number and number field")[
  A complex number $alpha$ is *algebraic over* $QQ$ if it is a root of a nonzero polynomial in $QQ[X]$, and
  a *number field* is a subfield $K subset.eq CC$ of finite degree $[K : QQ] = n$ over $QQ$:
  $
    alpha "algebraic over" QQ &<==> exists f in QQ[X] without {0}, quad f(alpha) = 0, \
    K subset.eq CC "number field" &<==> K "subfield and" [K : QQ] = dim_QQ (K) < infinity.
  $
  Every element of a number field is algebraic over $QQ$, and conversely a single algebraic number $alpha$
  generates the number field $QQ(alpha)$.
] <ant1-def-number-field>

Indeed, if $[K : QQ] = n$, then for any $alpha in K$ the $n + 1$ powers $1, alpha, dots, alpha^n$ are
$QQ$-linearly dependent, giving a nonzero polynomial in $QQ[X]$ annihilating $alpha$. Conversely, the quotient
$QQ[X] slash (m_(alpha, QQ)(X))$ is a field of degree $deg(m_(alpha, QQ))$ isomorphic to $QQ(alpha)$.

#definition("Minimal polynomial and degree")[
  For an algebraic number $alpha$, its *minimal polynomial* $m_(alpha, QQ) (X)$ is the unique monic irreducible
  polynomial in $QQ[X]$ having $alpha$ as a root:
  $
    m_(alpha, QQ) "monic irreducible in" QQ[X], quad m_(alpha, QQ) (alpha) = 0, \
    [QQ(alpha) : QQ] = deg(m_(alpha, QQ)).
  $
  If $K$ is a number field, $[K : QQ]$ is its vector-space dimension over $QQ$; the primitive element
  theorem gives some $alpha in K$ with $K = QQ(alpha)$ and $[K : QQ] = deg(m_(alpha, QQ))$, though a
  prescribed element need not generate $K$.
] <ant1-def-minimal-polynomial>

Why is $ZZ[alpha]$ not always the full ring of integers? Look at which rational-coefficient minimal polynomials
can satisfy a *monic integer* equation.

#example("Halves that are integral and halves that are not")[
  + The golden ratio $omega = (1 + sqrt(5)) / 2$ has minimal polynomial $X^2 - X - 1 in ZZ[X]$, which is monic
    with integer coefficients. Hence $omega$ behaves integrally even though it lies outside $ZZ[sqrt(5)]$.
  + By contrast, $(1 + i) / 2 in QQ(i)$ has minimal polynomial $X^2 - X + 1 / 2$, whose constant term is not an
    integer; if it satisfied any monic polynomial in $ZZ[X]$, that polynomial would be divisible by $X^2 - X + 1 / 2$
    in $QQ[X]$, impossible by Gauss's lemma.
] <ant1-ex-halves>

Checking directly whether the sum or product of two roots of monic integer polynomials still satisfies a monic
integer polynomial is awkward by explicit polynomial elimination. Instead, Chapter 5's equivalence between
integrality and finite module generation solves this cleanly.

#recall("Integrality and the determinant trick")[
  By @ag-c5-prop-finite-generators and @ag-c5-thm-det-trick, for a ring inclusion $A subset.eq B$, an element
  $b in B$ is integral over $A$ iff $A[b]$ is contained in a subring of $B$ that is a finitely generated
  $A$-module.
]

#remark("The integral equation criterion")[
  An element $alpha$ of a field extension of $A$ is *integral over* a subring $A$ if it satisfies a monic
  polynomial with coefficients in $A$. We need the finite-module criterion only for $A = ZZ$: if $alpha$ is
  integral, then $ZZ[alpha]$ is generated as a $ZZ$-module by $1, alpha, dots, alpha^(r-1)$, where $r$ is the
  degree of a monic equation. Conversely, if a commutative $ZZ$-algebra $M$ is a finitely generated $ZZ$-module
  and contains $1$, then every element $x in M$ is integral: multiplication by $x$ on a finite list of module
  generators gives a matrix relation, and the adjugate identity yields a monic polynomial annihilating all
  generators, hence $1$. This is the determinant trick (Milne, ANT, #("\u{00A7}")2, pp. 28--30).
] <ant1-rem-finite-module-criterion>

#definition("Algebraic integer and ring of integers")[
  An *algebraic integer* is a complex number integral over $ZZ$, and for a number field $K$, its *ring of
  integers* is $O_K := {alpha in K : alpha "is integral over" ZZ}$:
  $
    alpha "algebraic integer" &<==> exists n >= 1, exists a_0, dots, a_(n-1) in ZZ, \
    &quad quad quad alpha^n + a_(n-1) alpha^(n-1) + dots + a_1 alpha + a_0 = 0, \
    O_K &= {alpha in K : alpha "is an algebraic integer"}.
  $
] <ant1-def-algebraic-integer>

Even though $sqrt(2)$ satisfies $X^2 - 2 = 0$ and $sqrt(3)$ satisfies $X^2 - 3 = 0$, finding the monic equation
for $sqrt(2) + sqrt(3)$ by hand already takes degree $4$; the finite-module criterion gives closure under
addition and multiplication in one stroke.

#theorem("Algebraic integers are closed under addition and multiplication")[
  The algebraic integers in $CC$ form a subring of $CC$. In particular, $O_K$ is a subring of $K$.
] <ant1-thm-integral-closed>

#proof[
  Let $alpha, beta$ be integral. The powers of $alpha$ below the degree of a monic equation generate
  $ZZ[alpha]$ as a $ZZ$-module; adjoining $beta$ gives $B = ZZ[alpha, beta]$, generated by finitely many
  products $alpha^i beta^j$. Thus $B$ is a finite $ZZ$-module. It contains $alpha + beta$, $alpha beta$, and
  $-alpha$, and multiplication by any of these elements preserves $B$. By the determinant trick in
  @ag-c5-thm-det-trick, each is integral over $ZZ$. Also $0, 1$ are integral. Thus algebraic integers form a
  subring of $CC$, and intersecting with $K$ makes $O_K$ a subring of $K$.
]

The same finite-module argument yields transitivity of integrality: if $A subset.eq B$ are commutative rings,
$B$ is finite as an $A$-module, and $x$ is integral over $B$, then $B[x]$ is finite over $B$ and hence over
$A$; when $A = ZZ$, its submodule $A[x]$ is finite because $ZZ$ is Noetherian (@ag-c3-lem-finite-module), so
the determinant trick makes $x$ integral over $A$ (in full generality, Milne, ANT, Thm. 2.1, p. 25). Applied
to $ZZ subset.eq O_K$, any element of $K$ integral over $O_K$ lies in $O_K$ (which establishes the integrally
closed hypothesis we will invoke in Chapter 11 at @ant3-thm-ring-integers-dedekind).

== Trace and Norm <ant1-section-trace-norm>

To prove that $O_K$ is a finitely generated free $ZZ$-module of rank $n = [K : QQ]$, we need a bilinear form
that takes integer values on $O_K times O_K$ and remains nondegenerate on $K times K$. Multiplication maps
provide both the field trace and the field norm.

#definition("Trace and norm as determinants")[
  Let $K slash QQ$ be a number field of degree $n$ and $alpha in K$. Multiplication by $alpha$ is the $QQ$-linear
  map $m_alpha : K -> K$, $x |-> alpha x$. Define
  $
    "Tr"_(K slash QQ) (alpha) &:= "tr"(m_alpha), \
    N_(K slash QQ) (alpha) &:= "det"(m_alpha).
  $
  These are the *field trace* and *field norm* of $alpha$ from $K$ to $QQ$. These definitions use the full
  extension $K$ and do not require a power basis.
] <ant1-def-trace-norm>

#example("Trace and norm on a quadratic field")[
  In $K = QQ(sqrt(d))$ ($d$ a nonsquare integer) with $QQ$-basis $(1, sqrt(d))$, multiplication by
  $alpha = a + b sqrt(d)$ acts as $1 |-> a + b sqrt(d)$ and $sqrt(d) |-> d b + a sqrt(d)$, giving matrix
  $mat(a, d b; b, a)$. Hence $"Tr"_(K slash QQ) (alpha) = 2 a$ and $N_(K slash QQ) (alpha) = a^2 - d b^2$---precisely the sum
  and product of the two conjugates $a plus.minus b sqrt(d)$.
] <ant1-ex-quad-trace-norm>

Because every finite extension of a characteristic-$0$ field is separable, trace and norm always match the
sum and product over all complex embeddings $K arrow.hook CC$.

#proposition("Embedding formulas for trace and norm")[
  A number field is separable over $QQ$. If $sigma_1, dots, sigma_n : K -> CC$ are its distinct $QQ$-embeddings,
  then
  $
    "Tr"_(K slash QQ) (alpha) &= sum_(i=1)^n sigma_i (alpha), \
    N_(K slash QQ) (alpha) &= product_(i=1)^n sigma_i (alpha).
  $
] <ant1-prop-trace-norm-embeddings>

*Proof strategy.* Write $K tilde.equiv QQ[X] slash (f)$ via a primitive element $theta$; extending scalars from
$QQ$ to $CC$ splits the separable polynomial $f$ into $n$ distinct linear factors, turning $K times.o_(QQ) CC$
into $CC^n$ indexed by the embeddings $sigma_i$, where $m_alpha$ becomes diagonal.

#proof[
  By the primitive element theorem, $K = QQ(theta)$ with irreducible minimal polynomial $f(X) in QQ[X]$ of
  degree $n$. In characteristic $0$, $f$ has $n$ distinct roots $theta_1, dots, theta_n in CC$, defining the $n$
  distinct $QQ$-embeddings $sigma_i : K -> CC$ via $theta |-> theta_i$. Extending scalars along
  $QQ arrow.hook CC$ and applying the Chinese remainder theorem yields
  $ K times.o_(QQ) CC tilde.equiv CC[X] slash (f(X)) tilde.equiv product_(i=1)^n CC[X] slash (X - theta_i) tilde.equiv CC^n, $
  under which $alpha times.o z |-> (sigma_1 (alpha) z, dots, sigma_n (alpha) z)$. Multiplication by $alpha$ on $K$
  extends $CC$-linearly to multiplication by $(sigma_1 (alpha), dots, sigma_n (alpha))$ on $CC^n$---a diagonal
  matrix with entries $sigma_i (alpha)$. Extending scalars leaves trace and determinant unchanged, yielding the
  stated sum and product formulas (Milne, ANT, Prop. 2.19 and Cor. 2.20--2.21, pp. 31--32).
]

Each embedding $sigma_i$ sends an algebraic integer to a complex root of the same monic integer polynomial,
and since algebraic integers form a subring, their sums and products stay algebraic integers---and if rational,
must be honest integers.

#corollary("Trace and norm of an algebraic integer")[
  If $alpha in O_K$, then $"Tr"_(K slash QQ) (alpha), N_(K slash QQ) (alpha) in ZZ$.
] <ant1-cor-trace-norm-integral>

#proof[
  Each conjugate $sigma_i (alpha)$ satisfies the same monic $ZZ$-polynomial as $alpha$, so it is an algebraic
  integer; sums and products of algebraic integers are algebraic integers by @ant1-thm-integral-closed. On the
  other hand, trace and norm are computed from a $QQ$-linear map $m_alpha$ on $K$, so they lie in $QQ$. A
  rational algebraic integer is in $ZZ$: if $a / b in QQ$ in lowest terms satisfies
  $(a / b)^d + c_(d-1)(a / b)^(d-1) + dots + c_0 = 0$ with $c_j in ZZ$, multiplying by $b^d$ shows
  $b | a^d$, forcing $b = plus.minus 1$. Thus both lie in $ZZ$.
]

== The Ring of Integers and Integral Bases <ant1-section-integers>

We can now equip $K$ with the symmetric $QQ$-bilinear *trace pairing* $(x, y) |-> "Tr"_(K slash QQ) (x y)$. Crucially,
this pairing is *nondegenerate*: if $x != 0$ in $K$, then $x^(-1) in K$ satisfies
$"Tr"_(K slash QQ) (x dot x^(-1)) = "Tr"_(K slash QQ) (1) = n != 0$ (since $op("char")(QQ) = 0$). Bounding $O_K$ between
two full lattices under this pairing forces $O_K$ to be free of rank $n$.

#theorem("The ring of integers is a full lattice")[
  For a number field $K$, $O_K$ is a free $ZZ$-module of rank $[K : QQ]$.
] <ant1-thm-ring-integers-free>

*Proof strategy.* Scale any $QQ$-basis of $K$ to a $QQ$-basis $e_1, dots, e_n in O_K$ consisting of algebraic
integers, spanning a lattice
$L subset.eq O_K$. Because the trace pairing is nondegenerate, the dual $QQ$-basis $e_1^*, dots, e_n^*$ generates
the trace-dual lattice $L^* tilde.equiv ZZ^n$; @ant1-cor-trace-norm-integral puts $O_K$ inside $L^*$, squeezing
$L subset.eq O_K subset.eq L^*$.

#proof[
  Choose a $QQ$-basis $v_1, dots, v_n$ of $K$. Each $v_i$ satisfies a polynomial $c_d X^d + dots + c_0 = 0$ in
  $ZZ[X]$ with $c_d != 0$; multiplying by $c_d^(d-1)$ makes $e_i = c_d v_i$ satisfy a monic integer equation,
  so $e_1, dots, e_n in O_K$ form a $QQ$-basis of $K$. Their $ZZ$-span $L = sum_(i=1)^n ZZ e_i tilde.equiv ZZ^n$
  lies inside $O_K$.

  Because the trace pairing $(x, y) |-> "Tr"_(K slash QQ) (x y)$ is nondegenerate on $K$ (since $x != 0$ pairs with
  $x^(-1)$ to $n != 0$), the $QQ$-linear map $K -> op("Hom")_(QQ)(K, QQ)$ sending $y |-> (x |-> "Tr"_(K slash QQ) (x y))$
  is an isomorphism of $n$-dimensional $QQ$-vector spaces. Let $e_1^*, dots, e_n^* in K$ be the dual $QQ$-basis
  satisfying $"Tr"_(K slash QQ) (e_i e_j^*) = delta_(i j)$. Writing any $x in K$ as $x = sum_(j=1)^n c_j e_j^*$ gives
  $c_i = "Tr"_(K slash QQ) (x e_i)$. By @ant1-cor-trace-norm-integral, if $x in O_K$, then $x e_i in O_K$ and hence
  $"Tr"_(K slash QQ) (x e_i) in ZZ$ for every $i$. Therefore $O_K$ lies inside the trace-dual lattice
  $ L^* := {x in K : "Tr"_(K slash QQ) (x e_i) in ZZ "for each" i} = sum_(j=1)^n ZZ e_j^* tilde.equiv ZZ^n. $
  Since $ZZ$ is a Noetherian principal ideal domain, every submodule of $ZZ^n$ is free of rank at most $n$ (by
  @ag-c3-lem-finite-module, $O_K$ is finitely generated, and being torsion-free over a PID it is free); since
  $L subset.eq O_K subset.eq L^*$ and $L$ has rank $n$, $O_K$ is free of rank $n$ (Milne, ANT, Prop. 2.29,
  pp. 35--36).
]

#definition("Integral basis")[
  An *integral basis* of $K$ is a $ZZ$-module basis of $O_K$. For $omega_1, dots, omega_n in O_K$:
  $
    (omega_1, dots, omega_n) "integral basis" <==> \
    quad forall alpha in O_K, exists! (c_1, dots, c_n) in ZZ^n, quad alpha = sum_(i=1)^n c_i omega_i.
  $
  @ant1-thm-ring-integers-free ensures one exists and has exactly $n = [K : QQ]$ elements. It is not in
  general a power basis $1, theta, dots, theta^(n-1)$; such a basis exists precisely when
  $exists theta in O_K, O_K = ZZ[theta]$, in which case $K$ is called *monogenic*.
] <ant1-def-integral-basis>

#example("A non-power-basis warning")[
  In $QQ(sqrt(5))$, the pair $1, sqrt(5)$ is a $QQ$-basis consisting of algebraic integers, yet it is *not*
  an integral basis: it spans a subring of index $2$ in $O_(QQ(sqrt(5)))$, whereas $1, (1 + sqrt(5)) / 2$
  generates all of $O_(QQ(sqrt(5)))$ (@ant2-ex-q-sqrt5). More subtly, in degree $3$ Dedekind exhibited cubic fields
  such as $QQ(alpha)$ with $alpha^3 - alpha^2 - 2 alpha - 8 = 0$ where $O_K$ is *not* equal to $ZZ[theta]$ for
  *any* single element $theta in O_K$ (so $K$ is non-monogenic); an integral basis always exists even when no
  power basis does.
] <ant1-ex-integral-basis-warning>

#key-idea[
  The ring of integers $O_K$ of a number field $K slash QQ$ is the integral closure of $ZZ$ in $K$. By the
  determinant trick, $O_K$ is closed under addition and multiplication; by nondegeneracy of the trace pairing
  $"Tr"_(K slash QQ) (x y)$ and the integrality of traces of algebraic integers, $O_K$ sits trapped between two full
  rank-$n$ lattices $L subset.eq O_K subset.eq L^*$, guaranteeing an integral basis of $[K : QQ]$ elements.
]

In @ant2-trace-discriminant, we measure the index $[O_K : L]$ of any candidate sublattice
$L subset.eq O_K$ directly via its trace determinant---producing the *discriminant* that classifies all quadratic
rings of integers.

#reference-note[
  Integrality, transitivity, trace/norm embedding formulas, and the existence of an integral basis follow
  J. S. Milne, *Algebraic Number Theory*, Course Notes v3.08 (2020), Ch. 2: Thm. 2.1 (p. 25), #("\u{00A7}")2 (pp. 28--30),
  Prop. 2.19 and Cor. 2.20--2.21 (pp. 31--32), and Prop. 2.29 (pp. 35--36).
]

== Exercises <ant1-sec-exercises>

As in Chapters 1--8, exercises here and in Chapters 10--14 marked with #("\u{25C6}") have worked solutions in *Selected Solutions*.

#exercise("Minimal polynomials and integrality")[
  Prove that an algebraic number is an algebraic integer exactly when its monic minimal polynomial over $QQ$
  has coefficients in $ZZ$. (You may use Gauss's lemma.)
] <ant1-ex-minpoly-integrality>

#exercise("Trace from a quadratic extension \u{25C6}")[
  Let $K = QQ(sqrt(d))$ with $d$ a nonsquare integer and $alpha = a + b sqrt(d)$ for $a, b in QQ$. Compute the
  multiplication matrix, trace, and norm of $alpha$ in the basis $1, sqrt(d)$, and explain why the resulting
  expressions are independent of the chosen $QQ$-basis.
] <ant1-ex-quadratic-trace>

#exercise("Integral closure in a tower \u{25C6}")[
  Let $A subset.eq B subset.eq C$ be commutative rings, with $B$ finite as an $A$-module. Use the finite-module
  criterion to prove that an element of $C$ integral over $B$ is integral over $A$. Identify where Noetherianity
  is needed if the conclusion is formulated using $A[x]$.
] <ant1-ex-transitivity>
