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
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Integral Dependence, Dimension, and Primary Decomposition <ag-unit-dimension>

How do we measure the "dimension" of an algebraic space using only its ring of functions, when there are no
calculus coordinates or vector-space bases to count? Even more concretely, why does $k[x, y]$ behave like a
$2$-dimensional plane while $k[x, y] slash (x y)$ behaves like a $1$-dimensional pair of lines, and how can we
extend unique prime-power factorization from $ZZ$ to ideals like $(x^2, x y) subset.eq k[x, y]$---which mixes a
$1$-dimensional line $(x)$ with an extra thickened point at the origin?

Three algebraic tools resolve these questions together: *integral extensions* compare complicated rings against
simpler polynomial subalgebras, *Krull dimension* measures strict chains of prime ideals, and *primary
decomposition* breaks any ideal of a Noetherian ring into finitely many components whose radicals are prime.
Throughout this chapter, rings are commutative and unital, and ring inclusions preserve the identity.

#prerequisites[
  - *Formal Part IV Core:* Polynomial rings, field extensions, transcendence bases, and finitely generated
    modules, from #part-ref(<co3-unit-rings>, [Part IV, Chapter 2]) and
    #part-ref(<co3-unit-modules>, [Part IV, Chapter 3]).
  - *Formal Part X Core:* Prime and maximal ideals (@ag-c1-def-prime-maximal), localization and local rings
    (@ag-c2-def-localization, @ag-c2-thm-prime-correspondence, @ag-c2-thm-prime-local), Noetherian rings and
    ACC (@ag-c3-def-noetherian, @ag-c3-thm-acc, @ag-c3-thm-noeth-permanence), and flatness of localization
    (@ag-c4-prop-localization-flat).
  - *Informal intuition (for motivation only):* Dimension of curves and surfaces in $RR^3$, characteristic
    polynomials of linear operators, and prime-power factorization of integers.
]

#reading-guide((
  (
    [Integral extensions, lying-over and going-up],
    [Stacks Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")36 and 41 (chapter tag 00AO; version ed88ff78, 2026-07-14)],
    [#("\u{00A7}")1],
  ),
  (
    [Dimension and Noether normalization],
    [Vakil, *The Rising Sea*, #("\u{00A7}")#("\u{00A7}")12.1--12.3 (21 October 2025 draft); Stacks Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")60--68 (chapter tag 00AO; version ed88ff78, 2026-07-14)],
    [#("\u{00A7}")2],
  ),
  (
    [Primary decomposition and prime structure],
    [Stacks Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")60--68 (chapter tag 00AO; version ed88ff78, 2026-07-14)],
    [#("\u{00A7}")3],
  ),
))

== Integral elements and prime lifting <ag-c5-sec-integral>

Over an inclusion $A subset.eq B$, monic equations for finitely many algebra
generators force $A[b_1, dots, b_r]$ to be a finitely generated $A$-module
(@ag-c5-prop-finite-generators); conversely, finite generation of $B$ as an
$A$-module forces every element to satisfy a monic equation via the determinant
of multiplication (@ag-c5-thm-det-trick). This equivalence bridges module
finiteness and integrality in Noether normalization.

#definition("Integral element and integral extension")[
  Let $A subset.eq B$ be a unital inclusion of commutative rings. An element $b in B$ is
  _integral over $A$_ if it satisfies a monic polynomial equation over $A$, and $A subset.eq B$ is
  _integral_ if every element of $B$ is integral over $A$:
  $
    b "integral over" A &<==> exists n >= 1, exists a_0, dots, a_(n-1) in A, \
    &quad quad quad b^n + a_(n-1) b^(n-1) + dots + a_1 b + a_0 = 0, \
    A subset.eq B "integral" &<==> forall b in B, b "is integral over" A.
  $
] <ag-c5-def-integral>

#proposition("Integral algebra generators give a finite module")[
  If $b_1, dots, b_r$ are integral over $A$, then the $A$-algebra
  $A[b_1, dots, b_r]$ is a finitely generated $A$-module.
] <ag-c5-prop-finite-generators>

#proof[
  For each $i$, choose a monic equation of degree $d_i >= 1$ for $b_i$. Its
  equation expresses $b_i^(d_i)$ as an $A$-linear combination of lower powers.
  Repeated substitution reduces every monomial in the $b_i$ to an $A$-linear
  combination of the finitely many monomials
  $b_1^(e_1) dots b_r^(e_r)$ with $0 <= e_i < d_i$. These monomials span
  $A[b_1, dots, b_r]$ as an $A$-module.
]

#theorem("Finite algebra modules force integrality")[
  Let $A subset.eq B$ be a unital inclusion, and suppose $B$ is finitely generated as an
  $A$-module. Then every $b in B$ is integral over $A$.
] <ag-c5-thm-det-trick>

#proof[
  Fix $b in B$ and choose $A$-module generators $m_1, dots, m_s$ of $B$. Write
  the relations
  $
    b m_i = sum_(j=1)^s a_(i j)m_j
  $
  with $a_(i j) in A$. The column vector of
  generators is therefore killed by the matrix $b I-C$, where
  $C=(a_(i j))$; here its entries act on $B$ through $A subset.eq B$. Multiplication by
  the adjugate matrix shows that $det(b I-C) m_i=0$ for every $i$. Since the
  generators span $1 in B$, it follows that $det(b I-C)=0$ in $B$. The polynomial
  $det(T I-C) in A[T]$ is monic, so this is a monic equation for $b$ over $A$.
]

#example("A finite integral extension and a nonintegral element")[
  Every Gaussian integer $a+b i in ZZ[i]$ satisfies
  $T^2 - 2 a T + (a^2 + b^2)=0$, so $ZZ[i]$ is integral over $ZZ$; it is also generated
  as a $ZZ$-module by $1,i$. By contrast, $1/2 in QQ$ is not integral over $ZZ$:
  if a monic integer polynomial of degree $n$ vanished at $1/2$, multiplying by
  $2^n$ would give $1$ plus a sum of terms divisible by $2$, an impossibility.
] <ag-c5-ex-integral>

#recall("Localization and prime correspondence")[
  By @ag-c2-thm-prime-correspondence and @ag-c2-thm-prime-local, for any prime $p subset.eq A$ with
  $S = A without p$, primes of $S^(-1)B$ correspond to primes of $B$ disjoint from $S$, and $A_p = S^(-1)A$ is
  a local ring with unique maximal ideal $p A_p$.
]

#theorem("Lying-over and going-up for integral extensions")[
  Let $A subset.eq B$ be an injective integral extension of commutative rings.
  (a) *(Lying-over)* For every prime ideal $p subset.eq A$, there is a prime ideal $q subset.eq B$ with
  $q inter A = p$:
  $ forall p in upright("Spec")(A), exists q in upright("Spec")(B), quad q inter A = p. $
  (b) *(Going-up)* If $p subset.eq p'$ are prime ideals of $A$ and $q$ is a prime of $B$ with
  $q inter A = p$, then there is a prime $q' supset.eq q$ of $B$ with $q' inter A = p'$:
  $
    forall p subset.eq p' in upright("Spec")(A), forall q in upright("Spec")(B), \
    quad (q inter A = p ==> exists q' in upright("Spec")(B), (q subset.eq q' and q' inter A = p')).
  $
] <ag-c5-thm-going-up>

*Proof strategy.* For (a), localize at $S = A without p$ so $A_p$ becomes local with maximal ideal $p A_p$; any
maximal ideal $m$ of $S^(-1)B$ forces $m inter A_p$ to be maximal (hence equal to $p A_p$) because an integral
domain over which a field is integral must itself be a field. Part (b) reduces to (a) inside the quotient
inclusion $A slash p subset.eq B slash q$.

#proof[
  (a) Let $S=A without p$ and localize the inclusion to
  $A_p=S^(-1)A subset.eq S^(-1)B$. The latter ring is nonzero: if its identity were zero,
  some element of $S$ would become zero in $B$, contrary to injectivity. It is
  integral over $A_p$, since the same monic equations hold after localization.
  Choose a maximal ideal $m$ of $S^(-1)B$. The field $S^(-1)B slash m$ is integral
  over the domain $A_p slash (m inter A_p)$. A domain over which an integral field
  extension is taken must itself be a field: for nonzero $a$ in that domain,
  the inverse $a^(-1)$ in the larger field is integral, and multiplying its
  monic equation by a suitable power of $a$ expresses $a^(-1)$ in the domain.
  Thus $m inter A_p$ is maximal. Since $A_p$ is local, $m inter A_p=p A_p$. Pulling
  $m$ back to $B$ gives a prime $q$ contracting to $p$.

  (b) Pass to the injective integral extension $A slash p subset.eq B slash q$. The prime
  $p' slash p$ of $A slash p$ has, by (a), a prime above it in $B slash q$. Its inverse image in
  $B$ is a prime $q'$ containing $q$ and contracting to $p'$.
]

Injectivity of $A subset.eq B$ is used in (a) so that $S^(-1)B$ remains nonzero
after localizing at $S = A without p$. Lying-over and going-up lift strict prime
chains from $A$ to $B$, yielding $dim(A) <= dim(B)$; bounding $dim(B)$ from
above requires ruling out strict inclusions in $B$ over the same prime of $A$,
which is @ag-c5-lem-incomparability below.

#lemma("Incomparability for integral extensions")[
  Let $A subset.eq B$ be an injective integral extension, and let $q subset.eq q'$ be prime
  ideals of $B$. If $q inter A = q' inter A$, then $q = q'$:
  $
    forall q, q' in upright("Spec")(B), quad ((q subset.eq q' and q inter A = q' inter A) ==> q = q').
  $
] <ag-c5-lem-incomparability>

#proof[
  Put $p=q inter A$ and pass to the injective integral extension of domains
  $A slash p subset.eq B slash q$. The prime $q' slash q$ contracts to zero. If it were nonzero, choose
  $0 != b in q' slash q$. Since $b$ is integral over $A slash p$, choose a monic equation
  $b^n+a_(n-1)b^(n-1)+dots+a_1b+a_0=0$ of least degree. Its constant term
  cannot be zero: otherwise, since $B slash q$ is a domain and $b != 0$, division by
  $b$ gives a lower-degree monic equation. Rearranging the equation shows
  $a_0 in q' slash q$, while contraction to $A slash p$ is zero; hence $a_0=0$, a
  contradiction to minimality. Thus $q' slash q=0$ and $q=q'$.
]

In particular, contraction sends every strict prime chain in $B$ to a strict
prime chain in $A$: if two consecutive contractions were equal, the lemma
would force the corresponding primes in $B$ equal. Therefore $dim(B)<=dim(A)$;
incomparability gives the upper bound in the dimension comparison for
integral extensions.

== Krull dimension <ag-c5-sec-dimension>

Because Krull dimension is defined as a supremum over strict prime chains,
establishing $dim(A) = n$ requires both an explicit chain of length $n$ and a
uniform upper bound on all chains. For finitely generated $k$-domains, Noether
normalization (@ag-c5-thm-noether-normalization) reduces both bounds to the
polynomial case (@ag-c5-thm-dimension-polynomial).

#definition("Krull dimension")[
  For a commutative ring $A$, its _Krull dimension_ $dim(A)$ is the supremum of
  the lengths $n$ of finite strict chains of prime ideals
  $p_0 subset.neq p_1 subset.neq dots subset.neq p_n$ in $A$:
  $ dim(A) = sup { n >= 0 : exists p_0, dots, p_n in upright("Spec")(A), quad p_0 subset.neq p_1 subset.neq dots subset.neq p_n }. $
  The length is the number $n$ of strict inclusions, not the number of primes in the chain.
] <ag-c5-def-dimension>

#theorem("Noether normalization")[
  Let $k$ be a field and let $A$ be a nonzero commutative $k$-algebra generated
  by finitely many elements as a $k$-algebra. Then there are algebraically
  independent elements $y_1, dots, y_d in A$ such that the polynomial
  subalgebra $R=k[y_1, dots, y_d]$ is contained in $A$ and $A$ is finite as an
  $R$-module. Thus every nonzero finitely generated $k$-algebra is a finite (hence
  integral) extension of a polynomial subalgebra.
] <ag-c5-thm-noether-normalization>

*Proof strategy.* Induct on the number of algebra generators: whenever a polynomial relation holds among the
generators, perform a shear change of variables (linear when $k$ is infinite, weighted monomial when $k$ is
finite) so that the highest-degree terms yield a nonzero scalar coefficient, making one generator integral over
a subalgebra with one fewer generator.

#proof[
  Write $A=k[a_1, dots, a_n]$ and induct on the number $n$ of algebra
  generators. If $n=0$, then $A=k$ and we take $d=0$. If the $a_i$ are
  algebraically independent, take $y_i=a_i$; then $A=k[y_1, dots, y_n]$.
  Otherwise choose a nonzero relation $F(a_1, dots, a_n)=0$, and let $H$ be
  the nonzero homogeneous part of highest total degree $D$ in $F$. The relation
  cannot be a nonzero constant, since $k$ embeds in the nonzero ring $A$.

  First suppose $k$ is infinite. The polynomial
  $H(C_1, dots, C_(n-1), 1)$ is nonzero: specialization at the last variable
  equal to $1$ is injective on homogeneous forms of degree $D$. Since a
  nonzero polynomial over an infinite field cannot vanish at every point, choose
  $c_1, dots, c_(n-1) in k$ with $lambda=H(c_1, dots, c_(n-1), 1) != 0$.
  Make the invertible linear change $X_i=Y_i+c_i Z$ for $i<n$ and $X_n=Z$.
  The transformed relation
  $F(Y_1+c_1 Z, dots, Y_(n-1)+c_(n-1)Z, Z)$, viewed as a polynomial in
  $Z$, has degree $D$ and leading coefficient $lambda$: its degree-$D$
  coefficient is precisely the value of the top homogeneous part $H$ at
  $(c_1, dots, c_(n-1),1)$. Put $b_i=a_i-c_i a_n$ for $i<n$ and $z=a_n$.
  Evaluating the transformed relation at $Y_i=b_i$ gives a monic equation for
  $z$ over $B=k[b_1, dots, b_(n-1)]$ after division by $lambda$.

  If $k$ is finite, the same induction uses a weighted substitution instead.
  Write $F$ as
  $
    F = sum_(nu) c_nu X^nu
  $
  with finite support. Choose an integer $M>D$,
  and set $e_i=M^(n-i)$ for $i<n$ and $e_n=1$. Distinct exponent vectors in
  the support have distinct weights of the form $sum_i e_i nu_i$, by uniqueness of base-$M$
  expansions. Substitute $X_i=Y_i+Z^(e_i)$ for $i<n$ and $X_n=Z$. The unique
  monomial of largest weight contributes the highest power of $Z$ with its
  nonzero coefficient $c_nu in k$; no other term can cancel that coefficient.
  With $b_i=a_i-a_n^(e_i)$ and $z=a_n$, evaluation at $Y_i=b_i$ therefore
  gives, after scaling by a nonzero element of $k$, a monic equation for $z$
  over $B=k[b_1, dots, b_(n-1)]$.

  In either case $A=B[z]$. The monic equation and
  @ag-c5-prop-finite-generators show that $A$ is finite as a $B$-module.
  By induction, $B$ is finite over a polynomial subalgebra
  $R=k[y_1, dots, y_d]$ with algebraically independent generators. Finiteness
  is transitive, so $A$ is finite over $R$ as well. The finite-module
  determinant trick @ag-c5-thm-det-trick shows that $A$ is integral over $R$.
]

The leading homogeneous part produces a nonzero leading coefficient
after the generic linear change; infinitude of $k$ guarantees a vector outside
the zero locus. For finite fields the weighted substitution gives the same
monic relation without that choice. This is the finite-type form of Noether
normalization in the Stacks Project, Algebra, #("\u{00A7}")10.115, tag 00OW (Lemma
10.115.4): there $A$ is presented as $k[x_1, dots, x_n] slash I$ with $I$ proper,
equivalently as a nonzero finitely generated $k$-algebra, and no infinitude
hypothesis on $k$ is imposed.

#theorem("Dimension of a polynomial ring")[
  For every field $k$ and integer $n >= 0$, the polynomial ring
  $k[x_1, dots, x_n]$ has Krull dimension $n$.
] <ag-c5-thm-dimension-polynomial>

*Proof strategy.* Exhibit an explicit prime chain of length $n$ for the lower bound, and prove for the upper
bound that passing to a nonzero prime quotient $C slash q$ of a finitely generated $k$-domain strictly drops
the transcendence degree of its fraction field.

#proof[
  The ideals
  $(0) subset.neq (x_1) subset.neq (x_1, x_2) subset.neq dots subset.neq (x_1, dots, x_n)$
  are prime, since each successive quotient is a polynomial ring over $k$ and
  hence a domain. This gives a chain of length $n$ (the single prime $(0)$ when $n=0$).

  For the upper bound, let $C$ be any finitely generated $k$-domain and let
  $q$ be a nonzero prime of $C$. Then
  $"trdeg"_k "Frac"(C slash q) < "trdeg"_k "Frac"(C)$.
  Indeed, choose a maximal algebraically independent subset of a finite set of
  algebra generators of $C slash q$, and lift it to $b_1, dots, b_s in C$.
  Its images are a transcendence basis, and the lifts remain algebraically
  independent. If the two transcendence degrees were equal, then
  $"Frac"(C)$ would be algebraic over $k(b_1, dots, b_s)$. The finite set of
  algebra generators of $C$ is then algebraic over this field, so localizing
  $C$ at the nonzero elements of $k[b_1, dots, b_s]$ gives a finite-
  dimensional domain over $k(b_1, dots, b_s)$, hence a field.
  But the independence of the images of the $b_i$ makes $q$ disjoint from
  this multiplicative set, while $q$ remains nonzero after localization, a
  contradiction.

  Consequently, along every strict chain of primes in $C$, the transcendence
  degrees of the fraction fields of the successive quotients strictly drop.
  The first quotient has transcendence degree at most that of $C$, since
  algebraically independent elements in a quotient lift to algebraically
  independent elements in $C$. Thus every such chain has length at most
  $"trdeg"_k "Frac"(C)$. For $C=k[x_1, dots, x_n]$ this bound is $n$.
  Together with the displayed chain, this proves the result.
]

#theorem("Dimension of a finitely generated domain")[
  Let $k$ be a field and let $A$ be a finitely generated $k$-algebra that is an
  integral domain. Then
  $ dim(A)="trdeg"_k "Frac"(A). $
] <ag-c5-thm-dimension-formula>

#proof[
  Apply @ag-c5-thm-noether-normalization to obtain a finite injective
  inclusion $R=k[y_1, dots, y_r] subset.eq A$ with the $y_i$ algebraically
  independent. Since $A$ is a domain and finite over $R$, localizing at the
  nonzero elements of $R$ gives a finite-dimensional domain over $"Frac"(R)$,
  hence a field equal to $"Frac"(A)$. Thus $"Frac"(A)$ is algebraic over
  $"Frac"(R)$ and $r="trdeg"_k "Frac"(A)$.

  @ag-c5-thm-dimension-polynomial gives $dim(R)=r$. The chain
  $(0) subset.neq (y_1) subset.neq dots subset.neq (y_1, dots, y_r)$ in $R$ lifts to a chain of the
  same length in $A$: its initial zero prime is already a prime of $A$ lying
  over $(0)$, and repeated going-up @ag-c5-thm-going-up supplies the rest.
  Hence $dim(A)>=r$. Conversely, contraction of any strict prime chain in $A$
  to $R$ remains strict by incomparability @ag-c5-lem-incomparability, so its
  length is at most $dim(R)=r$. Therefore $dim(A)=r$.
]

#theorem("Krull's principal ideal theorem")[
  Let $R$ be a Noetherian commutative ring. The height $op("ht")(P)$ of a prime ideal $P$ is the supremum of
  lengths of strict chains of prime ideals ending at $P$:
  $ op("ht")(P) = sup { n >= 0 : exists p_0, dots, p_n in upright("Spec")(R), quad p_0 subset.neq dots subset.neq p_n = P }. $
  If $P$ is minimal among the prime ideals containing $(a)$ for some $a in R$, then
  $ op("ht")(P) <= 1. $
] <ag-c5-thm-principal-ideal>

*Proof strategy.* Localize at $P$ so $m = P R_P$ is the radical of $(a)$, compare lengths of $B slash m^n$ and
$B slash (a^n)$, and invoke the Hilbert--Samuel growth degree bound.

#proof-sketch[
  Localize at $P$, writing $B=R_P$ and $m=P R_P$. Minimality gives $sqrt(a B)=m$, so $B slash (a)$ has finite
  length and $m^N subset.eq (a)$ for some $N$. Since $a in m$, $(a^n) subset.eq m^n$, and the quotient map
  $B slash (a^n) -> B slash m^n$ is onto. The filtration of $B slash (a^n)$ by powers of $a$ has $n$ factors,
  each a quotient of $B slash (a)$; hence the length of $B slash m^n$ is at most $n$ times the length of
  $B slash (a)$. The omitted steps---comparing Jordan--H#("\u{00F6}")lder lengths and applying the Hilbert--Samuel theorem
  that the length of $B slash m^n$ grows as a polynomial of degree $dim(B)$ with positive leading coefficient---are
  proved in Stacks Project, *Commutative Algebra*, Ch. 10, #("\u{00A7}")60 (tag `00AO`, version `ed88ff78`). A linear
  upper bound forces $dim(B) <= 1$, and $dim(B) = op("ht")(P)$.
]

For a nonzero $f$ in a finitely generated domain $A$ over a field, a prime $P$ minimal over $(f)$ is nonzero
and hence has height $1$ by the principal ideal theorem. The dimension formula for a prime of an affine domain
gives $dim(A slash P) = dim(A) - op("ht")(P)$: see Stacks Project, *Commutative Algebra*, Lemma 10.116.3
(tag `00P1`), using that $upright("Spec")(A)$ is irreducible and that $dim(A slash P) = "trdeg"_k kappa(P)$
by @ag-c5-thm-dimension-formula. Thus each irreducible component of the zero locus of $f$ has dimension
$dim(A)-1$.

For example, in $k[x,y]$ the minimal primes over $(x y)$ are $(x)$ and $(y)$, both of height $1$, so the zero locus has two codimension-one components. A repeated factor does not change the underlying set: $V(x^2)=V(x)$, although the quotient rings retain different nilpotent structure. The principal ideal theorem bounds component height, not multiplicity.

The maximal ideal $(x,y)$ also contains $(x y)$ and has height $2$, but it is not minimal over $(x y)$: it is the intersection point of the two components, not a generic point of either one. The theorem constrains the minimal primes of a principal ideal, not every prime containing it. The domain assumption in the height-one conclusion is also essential: in $k[x,y]/(x y)$, the nonzero principal ideal generated by the class of $x$ has a minimal prime of height $0$.

For example, the irreducible hypersurface $x z-y^2=0$ in affine $3$-space has coordinate ring $k[x,y,z]/(x z-y^2)$ of dimension $2$: its generic prime has height $1$, so one equation cuts the dimension by one even though the surface is singular at the origin. The principal ideal theorem is a codimension statement and does not assume that the hypersurface is smooth.

#proposition("Dimension under finite integral extensions")[
  Let $A subset.eq B$ be an injective extension of commutative rings, and suppose
  $B$ is finite as an $A$-module. Then $dim(A)=dim(B)$; such an extension is
  integral by the finite-module determinant trick.
] <ag-c5-prop-dimension-finite-integral>

#proof[
  Lying-over and going-up lift each finite prime chain in $A$ to one of the
  same length in $B$, so $dim(A)<=dim(B)$. Conversely, incomparability says
  that contraction takes every strict prime chain in $B$ to a strict prime
  chain in $A$, so $dim(B)<=dim(A)$. Taking suprema gives equality, including
  when a dimension is infinite.
]

#proposition("Dimension of a prime quotient")[
  If $p$ is a prime ideal of a commutative ring $A$, then
  $dim(A slash p)<=dim(A)$.
] <ag-c5-prop-dimension-quotient>

#proof[
  Prime ideals of $A slash p$ correspond by inverse image to prime ideals of
  $A$ containing $p$, and this correspondence preserves strict inclusion.
  Thus every finite prime chain in $A slash p$ gives a chain of the same length
  in $A$, proving the inequality.
]

#proposition("Dimension of an irreducible affine variety")[
  Let $X$ be an irreducible closed affine variety over a field $k$, so its
  coordinate ring $k[X]$ is a finitely generated $k$-domain. Define
  $dim(X)=dim(k[X])$ and its function field $k(X)="Frac"(k[X])$. Then
  $dim(X)="trdeg"_k k(X)$.
] <ag-c5-prop-affine-variety-dimension>

#proof[
  This is @ag-c5-thm-dimension-formula applied to the coordinate ring $k[X]$.
]

#example("The integers have dimension one")[
  In $ZZ$, $(0) subset.neq (p)$ is a strict prime chain for any prime integer $p$,
  so $dim(ZZ) >= 1$. Every nonzero prime ideal of $ZZ$ is maximal, since $ZZ$ is
  a principal ideal domain and its nonzero prime ideals are generated by prime
  integers. No prime chain can therefore have length more than one, and
  $dim(ZZ)=1$.
] <ag-c5-ex-dim-integers>

Moving from arithmetic to geometry, transcendence degree computes the Krull dimension of polynomial rings
directly.

#example("The affine plane has dimension two")[
  For any field $k$, $k[x,y]$ is a finitely generated $k$-domain and
  $"Frac"(k[x,y])=k(x,y)$ has transcendence degree $2$ over $k$. The dimension
  formula @ag-c5-thm-dimension-formula gives $dim(k[x,y])=2$, using all three of
  its hypotheses ($k$ a field, finite generation, and the domain condition); the
  next example drops the domain hypothesis.
] <ag-c5-ex-dim-plane>

When the coordinate ring has zero divisors, transcendence degree no longer applies directly, and we track
prime chains component by component.

#example("The nodal union of two affine lines")[
  Let $k$ be a field and $A=k[x,y] slash (x y)$, with $x,y$ also denoting their images
  in $A$. The primes $(x)$ and $(y)$ are incomparable minimal primes, and every
  prime of $A$ contains at least one of them because $x y=0$. Primes containing
  $(x)$ correspond to primes of $A slash (x) tilde.equiv k[y]$, whose chains have length at most
  one; the same holds for $(y)$ and $A slash (y) tilde.equiv k[x]$. A chain begins with a prime
  containing one of these minimal primes, and all later primes contain that same
  one, so every chain has length at most one. The chain $(x) subset.neq (x,y)$ has
  length one. Hence $dim(A)=1$. This reducible ring is the union of two affine
  lines meeting at their origin; the domain hypothesis in
  @ag-c5-thm-dimension-formula does not apply to it.
] <ag-c5-ex-nodal>

== Primary ideals and finite decomposition <ag-c5-sec-primary>

A primary ideal generalizes a prime power by requiring every zero divisor in
$A slash Q$ to be nilpotent, which forces its radical $sqrt(Q)$ to be prime
(@ag-c5-prop-radical-prime). Over a Noetherian ring, every proper ideal admits a
finite intersection decomposition into primary ideals, yielding finitely many
intrinsic minimal primes without guaranteeing uniqueness of embedded components.

#definition("Primary ideal")[
  A proper ideal $Q$ of a commutative ring $A$ is _primary_ if
  $ forall a,b in A, ((a b in Q and a in.not Q) ==> \
    exists n in ZZ, (n >= 1 and b^n in Q)). $
  Equivalently, every zero divisor in $A slash Q$ is nilpotent.
] <ag-c5-def-primary>

#proposition("The radical of a primary ideal is prime")[
  If $Q$ is a primary ideal of $A$, then $sqrt(Q)$ is a prime ideal.
] <ag-c5-prop-radical-prime>

#proof[
  The radical is proper because $Q$ is proper. Suppose $a b in sqrt(Q)$ and
  $a in.not sqrt(Q)$. There is an $r >= 1$ such that $(a b)^r in Q$, so
  $a^r b^r in Q$. Since $a in.not sqrt(Q)$, we have $a^r in.not Q$; primaryness then
  gives $(b^r)^s in Q$ for some $s >= 1$. Thus $b in sqrt(Q)$. This is the prime
  ideal test for $sqrt(Q)$.
]

#recall("The ascending-chain condition")[
  By @ag-c3-thm-acc, in a Noetherian ring every ascending chain of ideals stabilizes, and every nonempty
  collection of ideals has a maximal element.
]

#lemma("An irreducible ideal in a Noetherian ring is primary")[
  Let $A$ be Noetherian and let $Q$ be a proper ideal that is irreducible under
  intersection:
  $ forall I, J subset.eq A "ideals", quad (Q = I inter J ==> (Q = I or Q = J)). $
  Then $Q$ is primary.
] <ag-c5-lem-irreducible-primary>

#proof[
  Work in the Noetherian quotient $C=A slash Q$. Its zero ideal is irreducible. Let
  $a,b in C$ satisfy $a b=0$ with $a != 0$. We show $b$ is nilpotent. The chain
  $"ann"_C (b) subset.eq "ann"_C (b^2) subset.eq dots$ stabilizes by the ascending chain condition;
  choose $n >= 1$ so that $"ann"_C (b^n)="ann"_C (b^(2n))$. We claim
  $(b^n) inter "ann"_C (b^n)=(0)$. Indeed, if $z=c b^n$ lies in this intersection,
  then $c b^(2n)=0$, so $c in "ann"_C (b^(2n))="ann"_C (b^n)$ and therefore $z=0$.
  Since $(0)$ is irreducible, one of $(b^n)$ and $"ann"_C (b^n)$ is zero. If $b$
  were not nilpotent, $(b^n) != (0)$, forcing $"ann"_C (b^n)=(0)$. But $a b=0$
  implies $a b^n=0$, so $a in "ann"_C (b^n)$, contradicting $a != 0$. Hence
  $b^n=0$. Translating back to $A$, whenever $x y in Q$ and $x in.not Q$, the
  class of $x$ is nonzero and its product with the class of $y$ is zero, so the
  class of $y$ is nilpotent; equivalently, $y^m in Q$ for some $m >= 1$.
]

#theorem("Existence of finite primary decomposition")[
  Let $A$ be a commutative Noetherian ring. Every proper ideal $I subset.neq A$ is a
  finite intersection of primary ideals.
] <ag-c5-thm-primary-existence>

#proof[
  First every proper ideal is a finite intersection of proper irreducible ideals.
  If not, the ascending chain condition gives a maximal ideal $I$ among the
  counterexamples. It cannot itself be irreducible, so write $I=J inter K$ with
  $J,K$ both strictly larger than $I$. By maximality neither $J$ nor $K$ is a
  counterexample; each is a finite intersection of irreducible ideals. Combining
  these two finite intersections expresses $I$ that way, a contradiction.
  (The one-term intersection is allowed when an ideal is already irreducible.)

  By @ag-c5-lem-irreducible-primary, each proper irreducible ideal in that
  finite intersection is primary, giving a finite primary decomposition of $I$.
]

#proposition("Minimal primes are finite and intrinsic")[
  If $I$ is a proper ideal in a commutative Noetherian ring $A$, there are only
  finitely many prime ideals minimal among those containing $I$. This finite set
  depends only on $I$, not on a chosen primary decomposition.
] <ag-c5-prop-minimal-primes>

#proof[
  By @ag-c5-thm-primary-existence, write $I=Q_1 inter dots inter Q_r$, and put
  $p_i=sqrt(Q_i)$, which is prime by @ag-c5-prop-radical-prime. If $p$ is any
  prime containing $I$, then $Q_1 dots Q_r subset.eq I subset.eq p$. Primality implies
  $Q_i subset.eq p$ for some $i$, hence $p_i subset.eq p$. It follows that every prime minimal
  over $I$ is one of the finitely many $p_i$ (specifically, a minimal member
  among them). The set of all primes minimal over $I$ is defined by $I$ alone,
  so it is intrinsic even though this proof uses a decomposition.
]

#definition("Associated primes")[
  For an $A$-module $M$ and $m in M$, the annihilator is $op("ann")_A (m) = {a in A : a m = 0}$. A prime
  ideal is *associated to* $M$ if it is $op("ann")_A (m)$ for some nonzero $m$; the set is
  $ op("Ass")_A (M) = {p in upright("Spec")(A) : exists m in M, (m != 0 and p = op("ann")_A (m))}. $
  The zero divisors on $M$ form the set
  $ op("ZDiv")_A (M) = {a in A : exists m in M, (m != 0 and a m = 0)}. $
] <ag-c5-def-associated-primes>

#theorem("Associated primes and primary components")[
  Let $A$ be Noetherian and $M$ a finite $A$-module. Then $op("Ass")_A (M)$ is finite and
  $ op("ZDiv")_A (M)=union_(p in op("Ass")_A (M)) p. $
  If $I$ is a proper ideal with minimal irredundant primary decomposition
  $ I=inter_(i=1)^r Q_i, $
  then
  $ op("Ass")_A (A slash I)={sqrt(Q_i) : 1<=i<=r}. $
] <ag-c5-thm-associated-primes>

*Proof strategy.* Extract a prime annihilator $op("ann")_A (m)$ from a maximal annihilator element of $M$, build
a finite prime filtration of $M$, and match associated primes of $A slash I$ against the radicals of an
irredundant primary decomposition.

#proof-sketch[
  Since $A$ is Noetherian and $M$ is finite, $M$ is Noetherian. Choose $m != 0$ with maximal annihilator among
  nonzero elements. If $b c m = 0$ and $c m != 0$, then $op("ann")_A (m) subset.eq op("ann")_A (c m)$; maximality
  gives equality, so $b m = 0$. Thus $op("ann")_A (m)$ is prime and $A m tilde.equiv A slash op("ann")_A (m)$.
  Repeating in quotient modules gives a finite prime filtration of $M$.

  If $a$ is a zero divisor, choose $m != 0$ in the kernel of multiplication by $a$ with maximal annihilator among
  such elements; the same argument shows $op("ann")_A (m)$ is prime and contains $a$, giving the zero-divisor
  union formula. The diagonal map $A slash I -> product_(i=1)^r A slash Q_i$ is injective.

  The omitted routine steps---the exact-sequence inclusion $op("Ass")_A (M) subset.eq op("Ass")_A (M') union
  op("Ass")_A (M'')$ that turns the prime filtration into finiteness of $op("Ass")_A (M)$, the fact that each
  primary quotient $A slash Q_i$ has single associated prime $sqrt(Q_i)$, and the localization check showing every
  component radical in an irredundant decomposition actually occurs---are proved in Stacks Project, *Commutative
  Algebra*, Ch. 10, #("\u{00A7}")#("\u{00A7}")63--68 (tag `00AO`, version `ed88ff78`).
]

The minimal members of $op("Ass")_A (A slash I)$ are the minimal primes already isolated above; the nonminimal
associated primes are embedded. The example below shows that these primes are intrinsic even when their primary
ideals vary.

#example("Primary components need not be unique")[
  Over any field $k$, let $I=(x^2,x y) subset.eq k[x,y]$. Then
  $ I=(x) inter (x^2,y)=(x) inter (x^2,x y,y^2) . $
  Each equality follows by intersecting the displayed monomial ideals with
  $(x)$. The ideal $(x)$ is prime. The quotients by $(x^2,y)$ and
  $(x^2,x y,y^2)=(x,y)^2$ have nilpotent maximal ideals and are Artinian local
  rings, so their zero ideals are primary; thus all displayed components are
  primary. The two embedded components differ, although both decompositions
  define the same $I$. By @ag-c5-thm-associated-primes, both have associated primes $(x)$ and $(x,y)$: the
  embedded prime is intrinsic even though its primary component varies. The existence theorem asserts
  finiteness and existence, not uniqueness of primary components. In $A slash I$, the nonzero classes $y+I$ and
  $x+I$ have annihilators
  $ op("ann")_A (y+I)=(x), quad op("ann")_A (x+I)=(x,y). $
  The first is a minimal associated prime; the second is the embedded associated prime.
] <ag-c5-ex-nonunique>

In the displayed example, the zero-divisor formula specializes to
$op("ZDiv")_A (A slash I)=(x) union (x,y)=(x,y)$. The embedded prime is detected by $op("ann")_A (x+I)$, while
the minimal prime is $op("ann")_A (y+I)$. Thus the full associated-prime set records zero divisors that cannot be
recovered by listing only the minimal primes of $I$.

#key-idea[
  Integral extensions preserve Krull dimension via lying-over, going-up, and incomparability, allowing Noether
  normalization to reduce the dimension of any finitely generated $k$-domain to the transcendence degree of its
  fraction field. Independently, the ascending-chain condition decomposes every proper ideal of a Noetherian
  ring into finitely many primary components---making the minimal and associated primes finite and intrinsic even
  when embedded components are not unique.
]

#reference-note[
  Integral dependence, lying-over, going-up, Noether normalization, Krull dimension, Krull's principal ideal
  theorem, and primary decomposition follow Stacks Project, *Commutative Algebra*, Ch. 10, #("\u{00A7}")#("\u{00A7}")36, 41, 60--68
  (tag `00AO`, version `ed88ff78`), and Vakil, *The Rising Sea* (21 October 2025 draft), #("\u{00A7}")#("\u{00A7}")12.1--12.3 (see also
  Atiyah--Macdonald, *Introduction to Commutative Algebra*, Chs. 4, 5, 11). The two proof sketches above defer
  the Hilbert--Samuel length argument and the exact-sequence/localization lemmas for associated primes to Stacks
  Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")60, 63--68.
]

== Exercises <ag-c5-sec-exercises>

#exercise("\u{25C6} Integral elements and finite generation (foundational)")[
  Let $A subset.eq B$ be a unital inclusion and suppose $b_1,b_2 in B$ satisfy monic
  equations of degrees $3$ and $2$ over $A$. List an explicit finite set of
  monomials that spans $A[b_1,b_2]$ as an $A$-module, and explain how the
  equations reduce every higher power. Then verify that $1/2$ is not integral
  over $ZZ$.
] <ag-c5-ex-foundational>

#exercise("Lifting a chain of primes")[
  Apply lying-over and going-up to an integral inclusion $A subset.eq B$ and a chain
  $p_0 subset.eq p_1 subset.eq p_2$ in $A$. Starting with a chosen prime $q_0$ above $p_0$,
  construct a chain $q_0 subset.eq q_1 subset.eq q_2$ above it. Identify exactly which part of
  the theorem supplies each prime.
] <ag-c5-ex-going-up>

#exercise("A dimension calculation")[
  Let $k$ be a field. Use the dimension formula, with every hypothesis checked,
  to compute $dim(k[t_1,t_2,t_3])$. Then give a strict prime chain of that length.
] <ag-c5-ex-dimension>

#exercise("Primary ideals and radicals")[
  (a) Verify directly from the definition that $(x^2,y) subset k[x,y]$ is primary and
  compute its radical. (b) Give an example of a primary ideal that is not prime,
  and explain how this is consistent with @ag-c5-prop-radical-prime.
] <ag-c5-ex-primary>

#exercise("\u{25C6} Where the Noetherian hypothesis enters")[
  Identify the two uses of the ascending chain condition in the proofs of
  @ag-c5-lem-irreducible-primary and @ag-c5-thm-primary-existence. Explain which
  conclusion would no longer follow from those proofs if the ring were not
  Noetherian; do not assume that a counterexample to the theorem has been
  constructed merely by observing that a proof step fails.
] <ag-c5-ex-acc>
