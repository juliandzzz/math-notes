#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Rings, Fields, and Algebraic Constructions <co3-unit-rings>

In Chapter 1, we saw that $(ZZ, +)$ is an abelian group while $(ZZ, dot)$ is only a monoid: $2$ has no multiplicative inverse. Similarly, in the polynomial algebra $RR[x]$, the equation $x^2 + 1 = 0$ has no real solution. How can we enlarge a domain such as $ZZ$ into a field where every nonzero element is invertible, or systematically build a new field containing a root of $x^2 + 1$ without taking the complex numbers for granted?

Quotients solved the analogous structural problem for groups, yet quotienting a ring hits two sharper obstructions. First, an additive subgroup like the constants $ZZ subset ZZ[x]$ cannot support a well-defined multiplication on cosets because multiplying by $x$ carries $1$ out of $ZZ$; the subgroup must absorb multiplication by arbitrary ring elements---an *ideal*. Second, even when a quotient ring $R slash I$ is well defined, it can collapse into zero divisors ($ZZ slash 6 ZZ$ has $2 dot 3 = 0$) instead of a field. Pinning down which ideals produce domains and fields, together with polynomial division in $K[x]$ and the fraction construction, gives us the exact machinery to construct fields from rings.

#prerequisites[
  - *Formal Part IV Core:* Groups, subgroups, normal subgroups, quotient groups, and the first isomorphism theorem from Chapter 1 (@co3-unit-groups, @co3-def-quotient-group, @co3-thm-first-iso).
  - *Formal Part I Core:* Equivalence relations and quotient sets (#part-ref(<co3-def-equivalence>, [Part I C3])); induction and division with remainder on $ZZ$ (#part-ref(<co5>, [Part I C5])).
  - *Formal Part II Core (used in @co3-sec-rings-categorical):* Products, universal properties, and forgetful functors (#part-ref(<co2-unit-categories>, [Part II C1]), #part-ref(<co2-unit-limits>, [Part II C4])).
  - *Informal intuition (for motivation only):* Arithmetic in $QQ$, complex numbers $a + b i$, $2 times 2$ real matrices, and elementary polynomial long division motivate examples and never enter Core proofs.
]

#reading-guide((
  ([Rings, integral domains, division rings], [#("\u{00A7}")16.1--16.2], [---], [---]),
  ([Ring homomorphisms, kernels and ideals], [#("\u{00A7}")16.3], [---], [---]),
  ([Quotient rings, maximal and prime ideals], [#("\u{00A7}")16.4], [---], [---]),
  ([Polynomial rings and factorization], [#("\u{00A7}")17.1--17.3], [#("\u{00A7}")4], [---]),
  ([Fields of fractions], [#("\u{00A7}")18.1--18.2], [---], [---]),
))

== Rings: A Second Operation <co3-sec-ring-ladder>

#recall("Abelian groups and multiplicative monoids (Chapter 1)")[
  A ring couples two Chapter 1 structures on the same underlying set $R$: an abelian group $(R, +, 0)$ for addition, and a monoid $(R, dot, 1)$ for multiplication, linked by left and right distributivity.
]

Adding commutativity of multiplication, cancellation of nonzero products, and multiplicative inverses refines rings along the chain
$
  "rng" &-> "ring" \
  &-> "commutative ring" \
  &-> "integral domain" \
  &-> "field".
$
Division rings keep multiplicative inverses while dropping commutativity; @co3-ex-ring-rungs separates each adjacent pair along this ladder.

#definition("Ring")[
  A *ring* is a set $R$ equipped with binary operations $+$ and $dot$ and elements $0, 1 in R$ such that
  $(R, +, 0)$ is an abelian group, $(R, dot, 1)$ is a monoid, and multiplication distributes over addition:
  for all $a, b, c in R$,
  $
    (a b) c &= a (b c), & quad 1 a &= a = a 1, \
    a (b + c) &= a b + a c, & quad (a + b) c &= a c + b c.
  $
  The ring is *commutative* when $forall a, b in R, thin a b = b a$. An element $a in R$ is a *unit*
  if it has a two-sided multiplicative inverse:
  $
    a in R^times quad <=> quad exists b in R, quad (a b = 1 and b a = 1).
  $
  The units form a group $(R^times, dot, 1)$.
] <co3-def-ring>

Notice two features of @co3-def-ring. First, distributivity forces $a dot 0 = 0 = 0 dot a$ for every $a$ (since $a dot 0 = a(0 + 0) = a dot 0 + a dot 0$) and $(-1)a = -a$. Second, the definition permits $0 = 1$, in which case $R = {0}$ is the *zero ring*; every other ring has $0 != 1$, since $1 = 0$ gives $a = a dot 1 = a dot 0 = 0$ for all $a$. Keeping the zero ring makes the quotient construction total: $R slash R$ is always a ring, and the isomorphism theorems need no exception.

In ordinary arithmetic, $a b = a c$ with $a != 0$ allows us to cancel $a$ and conclude $b = c$. Rewriting that equation as $a(b - c) = 0$ reveals the exact obstruction to cancellation: nonzero elements whose product is zero.

#definition("Zero divisor, integral domain")[
  Let $R$ be a commutative ring. A nonzero element $a in R$ is a *zero divisor* if it multiplies
  some nonzero element to $0$, and $R$ is an *integral domain* if $1 != 0$ and $R$ has no zero divisors:
  $
    a "is a zero divisor" &<=> (a != 0 and exists b in R, thin (b != 0 and a b = 0)), \
    R "is an integral domain" &<=> (1 != 0 and forall a, b in R, \
      &quad quad (a b = 0 ==> (a = 0 or b = 0))).
  $
] <co3-def-domain>

Requiring every nonzero element to be invertible---rather than merely cancellable---strengthens an integral domain to a field.

#definition("Field, division ring")[
  A commutative ring $R$ is a *field* if $1 != 0$ and every nonzero element is a unit:
  $
    R "is a field" quad <=> quad (1 != 0 and forall a in R, thin (a != 0 ==> a in R^times)).
  $
  A ring (not assumed commutative) satisfying $1 != 0$ and $forall a in R, thin (a != 0 ==> a in R^times)$
  is a *division ring*, or skew field.
] <co3-def-field>

#example("One rung at a time")[
  (a) $M_2 (RR)$ is a ring that is not commutative: $E_(1 2) E_(2 1) = E_(1 1)$ while
  $E_(2 1) E_(1 2) = E_(2 2)$. It has nonzero elements whose product vanishes too, since $E_(1 1) E_(2 2) = 0$.

  (b) $ZZ slash 6 ZZ$ is commutative with $1 != 0$ and is not a domain, since $2 dot 3 = 0$ with
  $2, 3 != 0$; the same computation shows that $ZZ slash n ZZ$ is not a domain for composite $n$.

  (c) $ZZ$ is an integral domain that is not a field, since $2 b = 1$ has no integer solution.

  (d) The quaternions $HH = {a + b i + c j + d k : a, b, c, d in RR}$ with $i^2 = j^2 = k^2 = i j k = -1$ form a ring.
  For $x = a + b i + c j + d k$ put $overline(x) = a - b i - c j - d k$; the cross terms in
  $x overline(x)$ cancel in pairs, leaving $x overline(x) = a^2 + b^2 + c^2 + d^2 = N(x) > 0$ for
  $x != 0$. Hence $x^(-1) = overline(x) slash N(x)$ is a two-sided inverse whenever $x != 0$, so $HH$ is
  a division ring, yet not a field, since $i j = k$ while $j i = -k$.
] <co3-ex-ring-rungs>

In general, every field is an integral domain, and when the ring is finite the two notions coincide.

#proposition("A field is an integral domain")[
  Let $R$ be a field. Then $R$ is an integral domain.
] <co3-prop-field-domain>

#proof[
  Let $a b = 0$ with $a != 0$ and choose $c$ with $c a = 1$. Then
  $b = 1 b = (c a) b = c (a b) = c dot 0 = 0$, so a product of nonzero elements is nonzero; with
  $1 != 0$ this is the definition of a domain.
]

Over an infinite domain like $ZZ$, cancellation $a x = a y ==> x = y$ does not force $a x = 1$ to have a solution because the multiplication map $x |-> a x$ can be injective without being surjective. On a finite set, injectivity forces surjectivity.

#proposition("A finite integral domain is a field")[
  Let $R$ be an integral domain with finitely many elements. Then $R$ is a field.
] <co3-prop-finite-domain>

#proof[
  Let $a != 0$ and consider $m_a : R -> R$, $x |-> a x$. It is injective, since $a x = a y$ gives
  $a (x - y) = 0$ and a domain forces $x = y$. An injective self-map of a finite set is bijective,
  so some $b$ satisfies $a b = 1$.
]

#example([Cancellation fails in $ZZ slash 6 ZZ$])[
  In $ZZ slash 6 ZZ$, the map $m_2 (x) = 2 x$ sends $1 |-> 2$ and $4 |-> 2$, so it is not injective
  and cannot hit $1$; indeed $2$ is a zero divisor ($2 dot 3 = 0$) and not a unit. By contrast, in
  $ZZ slash 5 ZZ$, $m_a$ is injective for every $a != 0$, making $ZZ slash 5 ZZ$ a field.
] <co3-ex-cancellation-fails>

#remark("Unital rings, and what dropping the identity changes")[
  Here every ring has a multiplicative identity $1$ and every ring homomorphism preserves it.
  Without a $1$ --- a *rng* --- the even integers $2 ZZ$ have no
  identity, a rng-homomorphism can have the whole source as kernel, so "proper ideal" is not
  automatic, and maximal ideals can fail: put the zero multiplication $a b = 0$ on the additive group
  $QQ$. Every additive subgroup is then an ideal, so a maximal ideal would be a maximal subgroup of
  $(QQ, +)$, and $QQ slash H$ would be a simple abelian group, hence finite of prime order; but a
  quotient of the divisible group $QQ$ is divisible, and $ZZ slash p ZZ$ is not. With a $1$,
  proper ideals stay bounded away from $1$, and @co3-thm-quotient-field relates maximal ideals to fields.
] <co3-rem-unital>

== Homomorphisms, Ideals and Quotients <co3-sec-ideals>

Structure-preserving maps between rings must respect both operations as well as the multiplicative identity.

#definition("Ring homomorphism")[
  A *ring homomorphism* $phi : R -> S$ between rings preserves addition, multiplication, and the unit:
  for all $a, b in R$,
  $
    phi(a + b) = phi(a) + phi(b), quad phi(a b) = phi(a) phi(b), quad phi(1_R) = 1_S.
  $
  It is a *ring isomorphism* if it is bijective, and then $phi^(-1)$ is automatically a ring homomorphism.
  Its *kernel* and *image* are
  $
    "ker" phi = {a in R : phi(a) = 0_S}, quad "im" phi = {phi(a) : a in R}.
  $
] <co3-def-ring-hom>

Why is the kernel of a ring homomorphism stronger than an ordinary additive subgroup? If $phi(a) = 0$, then for any $r in R$ we have $phi(r a) = phi(r) dot 0 = 0$ and $phi(a r) = 0 dot phi(r) = 0$: the kernel absorbs multiplication by *all* elements of $R$ on both sides, whereas a bare additive subgroup such as $ZZ subset ZZ[x]$ fails to absorb multiplication by $x$.

#definition("Ideal")[
  An *ideal* of a ring $R$ is a subset $I subset.eq R$ that is an additive subgroup of $(R, +)$
  and absorbs multiplication on both sides:
  $
    &0 in I and forall a, b in I, thin (a - b in I), \
    &forall a in I, forall r in R, thin (r a in I and a r in I).
  $
  The ideal generated by $a_1, dots, a_n$ is written $(a_1, dots, a_n)$; in a commutative ring
  $(a) = {a r : r in R}$ is *principal*. An ideal is *proper* if $I != R$.
] <co3-def-ideal>

Notice that an ideal $I$ contains $1$ if and only if $I = R$ (since $r = r dot 1 in I$ for all $r$), and more generally $I = R$ whenever $I$ contains any unit $u$ (since $1 = u^(-1) u in I$). Now we verify that kernels of ring homomorphisms are always ideals.

#lemma("The kernel is an ideal")[
  Let $phi : R -> S$ be a ring homomorphism. Then $"ker" phi$ is an ideal of $R$, proper when $S != {0}$,
  and $"im" phi$ is a subring of $S$.
] <co3-lem-kernel-ideal>

#proof[
  $phi(0) = 0$; if $phi(a) = phi(b) = 0$ then $phi(a - b) = 0$ and
  $phi(r a) = phi(r) phi(a) = 0 = phi(a) phi(r)$, so the kernel is an additive subgroup closed under
  multiplication by elements of $R$. If $S != {0}$ then $phi(1) = 1 != 0$, so $1 in.not "ker" phi$ and the kernel is proper.
  The image is closed under $+$, $-$ and $dot$ and contains $1$.
]

#example("Ring homomorphisms and kernels: reduction modulo n and evaluation")[
  (a) For each $n >= 1$, the reduction map $pi : ZZ -> ZZ slash n ZZ$ is a surjective ring
  homomorphism with kernel $n ZZ = (n)$.

  (b) Evaluation at $0$, $"ev"_0 : RR[x] -> RR$ sending $f(x) |-> f(0)$, is a ring homomorphism
  whose kernel is the principal ideal $(x)$ of polynomials with zero constant term.

  (c) Evaluation at $i$, $"ev"_i : RR[x] -> CC$ sending $f(x) |-> f(i)$, has kernel $(x^2 + 1)$,
  because $i^2 + 1 = 0$ and any polynomial vanishing at $i$ is divisible by $x^2 + 1$ in $RR[x]$.
] <co3-ex-ring-homs>

#example("The ideals of the integers")[
  Every ideal of $ZZ$ is principal: if $I != (0)$ and $n$ is the least positive element of $I$, then
  for $m in I$ division with remainder gives $m = q n + r$ with $0 <= r < n$, and $r = m - q n in I$, so
  $r = 0$. Hence the ideals of $ZZ$ are the sets $n ZZ = (n)$, one for each $n >= 0$.
] <co3-ex-ideals-z>

Conversely, every ideal $I$ of a ring $R$ acts just like a normal subgroup in Chapter 1: cosets $a + I$ form a ring.

#definition("Quotient ring")[
  Let $I$ be an ideal of $R$. The *quotient ring* $R slash I$ is the set of additive cosets
  ${a + I : a in R}$, with $(a + I) + (b + I) = (a + b) + I$, $(a + I)(b + I) = a b + I$, zero $0 + I$
  and identity $1 + I$.
] <co3-def-quotient-ring>

Expanding $(a + x)(b + y) = a b + a y + x b + x y$ shows why *both* left and right absorption in @co3-def-ideal are mandatory: $x in I$ needs $x b in I$ (right absorption), while $y in I$ needs $a y in I$ (left absorption).

#lemma("The quotient operations are well defined")[
  With the notation of @co3-def-quotient-ring, the operations are independent of the representatives
  and make $R slash I$ a ring; moreover $R slash I$ is the zero ring exactly when $I = R$.
] <co3-lem-quotient-ring-wd>

#proof[
  If $a' = a + x$ and $b' = b + y$ with $x, y in I$, then $a' + b' = a + b + (x + y)$ with
  $x + y in I$, so addition is well defined. For multiplication,
  $a' b' = a b + (a y + x b + x y)$, and the bracket lies in $I$ because $I$ is an ideal. The ring
  axioms are inherited from $R$, representative-wise. Finally $1 + I = 0 + I$ exactly when $1 in I$,
  that is, exactly when $I = R$.
]

#example([Arithmetic in $RR[x] slash (x^2 + 1)$])[
  In $R = RR[x] slash (x^2 + 1)$, write $alpha = x + (x^2 + 1)$. Because $x^2 + 1 in (x^2 + 1)$, we have
  $alpha^2 + 1 = 0$, so $alpha^2 = -1$. Every coset $f(x) + (x^2 + 1)$ reduces via polynomial division
  to a unique representative $a + b alpha$ with $a, b in RR$, and coset multiplication obeys
  $(a + b alpha)(c + d alpha) = (a c - b d) + (a d + b c) alpha$---constructing the arithmetic of $CC$ purely
  from $RR[x]$ and an ideal quotient.
] <co3-ex-quotient-rx>

Just as for quotient groups (@co3-thm-quotient-group-universal), the projection $pi : R -> R slash I$ is universal among ring homomorphisms that kill $I$.

#theorem("Universal property of the quotient ring")[
  Let $I$ be an ideal of $R$ and $pi : R -> R slash I$ the quotient map. If $phi : R -> S$ is a ring
  homomorphism with $I subset.eq "ker" phi$, there is a unique ring homomorphism
  $overline(phi) : R slash I -> S$ with
  $ overline(phi) compose pi = phi. $
] <co3-thm-quotient-ring-universal>

#dgm-img("part3-core-unit02-rings-fields-168")

#proof[
  *Proof strategy.* Define $overline(phi)(a + I) = phi(a)$ and verify independence of the representative $a$ from $I subset.eq "ker" phi$; homomorphism laws and uniqueness then follow directly from $pi(a) = a + I$.

  If $a + I = b + I$ then $a - b in I subset.eq "ker" phi$, so $phi(a) = phi(b)$ and
  $overline(phi)(a + I) := phi(a)$ is a well-defined function. It is a ring homomorphism because $phi$ is, and
  $overline(phi)(1 + I) = phi(1) = 1$. It satisfies $overline(phi) compose pi = phi$ by construction, and any
  $psi$ with $psi compose pi = phi$ has $psi(a + I) = phi(a) = overline(phi)(a + I)$ on every coset.
]

Specializing $I = "ker" phi$ in @co3-thm-quotient-ring-universal turns any ring homomorphism into a quotient isomorphism onto its image.

#theorem("First isomorphism theorem for rings")[
  Let $phi : R -> S$ be a ring homomorphism. Then $a + "ker" phi |-> phi(a)$ is an isomorphism of
  rings
  $ R slash "ker" phi tilde.equiv "im" phi. $
] <co3-thm-first-iso-ring>

#proof[
  By @co3-thm-quotient-ring-universal with $I = "ker" phi$ there is a ring homomorphism
  $overline(phi)$ with $overline(phi) compose pi = phi$, whose image is $"im" phi$. If
  $overline(phi)(a + "ker" phi) = 0$ then $phi(a) = 0$, so the coset is zero. Thus $overline(phi)$
  is injective, and corestricting it to $"im" phi$ gives a bijective ring homomorphism, hence
  a ring isomorphism.
]

When a ring is quotiented by an intersection of pairwise *comaximal* ideals ($I_i + I_j = R$, generalizing coprime integers $a ZZ + b ZZ = ZZ$), the first isomorphism theorem splits the quotient into a direct product of smaller quotients.

#theorem("Chinese remainder theorem")[
  Let $R$ be a commutative ring, $n >= 1$, and $I_1, dots, I_n$ ideals with $I_i + I_j = R$ for $i != j$. The canonical quotient map sends
  $ r + (I_1 inter dots inter I_n) |-> (r + I_i)_(i = 1)^n. $
  Thus
  $ R slash (I_1 inter dots inter I_n) tilde.equiv product_(i = 1)^n (R slash I_i). $
  The ideals also satisfy
  $ I_1 inter dots inter I_n = product_(i = 1)^n I_i. $
] <co3-thm-chinese-remainder>

#proof[
  *Proof strategy.* Evaluate the canonical ring map $r |-> (r + I_i)_(i=1)^n$ into the product ring: its kernel is evidently $I_1 inter dots inter I_n$, so @co3-thm-first-iso-ring reduces the theorem to proving surjectivity. For two ideals $a + b = 1$ builds $b x + a y$ explicitly; for $n$ ideals, multiplying comaximal relations gives $I_i + product_(j != i) I_j = R$ and constructs idempotent-like elements $e_i$ that are $1$ mod $I_i$ and $0$ mod $I_j$ ($j != i$).

  For $n = 1$ the map is the identity. For two ideals $I, J$ with $I + J = R$, choose $a in I$ and $b in J$ with $a + b = 1$. The map $R -> R slash I times R slash J$, $r |-> (r + I, r + J)$, has kernel $I inter J$. It is onto: for representatives $x, y in R$, the element $b x + a y$ maps to $(x + I, y + J)$, because $b x = (1 - a)x equiv x (mod I)$ while $a y in I$, and similarly modulo $J$. If $z in I inter J$, then $z = z a + z b in I J$ (since $z in J$ gives $z a in J I = I J$ and $z in I$ gives $z b in I J$), so $I inter J = I J$. The first isomorphism theorem now gives the result for two ideals.

  For $n > 2$, pairwise comaximality implies $I_1 + product_(j = 2)^n I_j = R$. Indeed, choose $a_j in I_1$ and $b_j in I_j$ with $a_j + b_j = 1$ for each $j > 1$; then
  $ 1 - product_(j = 2)^n b_j = 1 - product_(j = 2)^n (1 - a_j) in I_1 $
  while $product_(j = 2)^n b_j in product_(j = 2)^n I_j$. Apply the two-ideal case and induct on the remaining ideals to get both the ring isomorphism and the intersection-product identity. More explicitly, for each $i$ put $J_i = product_(j != i) I_j$. The same product argument gives $I_i + J_i = R$, so choose $a_i in I_i$ and $e_i in J_i$ with $a_i + e_i = 1$. Then $e_i$ is $1$ modulo $I_i$ and $0$ modulo every $I_j$ with $j != i$. For any tuple of residue classes represented by $x_1, dots, x_n$, the element $sum_i x_i e_i$ maps to that tuple, making surjectivity explicit.
]

#example("Polynomial and prime-power quotients by CRT")[
  In $CC[x]$, the ideals $(x - i)$ and $(x + i)$ are comaximal because $(x + i) - (x - i) = 2 i$ is a unit. Hence
  $
    CC[x] slash (x^2 + 1) &tilde.equiv CC[x] slash (x - i) times CC[x] slash (x + i) \
      &tilde.equiv CC times CC.
  $
  Under this isomorphism a polynomial class is sent to its values at $i$ and $-i$: the quotient map is evaluation $h(x) |-> (h(i), h(-i))$. Its kernel consists of polynomials divisible by both distinct linear factors, hence by $x^2 + 1$. This is the concrete evaluation form of the canonical CRT map.

  For distinct primes $p_1, dots, p_r$ and positive integers $e_1, dots, e_r$, the ideals $(p_j^(e_j))$ are pairwise comaximal. Thus
  $
    ZZ slash (product_(j = 1)^r p_j^(e_j)) tilde.equiv product_(j = 1)^r (ZZ slash p_j^(e_j)).
  $
  This is the prime-power decomposition used in #part-ref(<ext3C-cor-finite-abelian>, [the finite-abelian classification]). For instance, $60 = 4 dot 3 dot 5$ gives
  $ ZZ slash 60 ZZ tilde.equiv ZZ slash 4 ZZ times ZZ slash 3 ZZ times ZZ slash 5 ZZ. $
  The factor moduli are pairwise coprime even though $4$ is a prime power rather than a prime; the theorem applies to comaximal ideals, not only to prime ideals. For this example the inverse can be written explicitly: the tuple of residues $(a mod 4, b mod 3, c mod 5)$ comes from $45a + 40b + 36c$ modulo $60$, because the three coefficients are $1$ in their own modulus and $0$ in the other two.
] <co3-ex-crt-applications>

== Prime and Maximal Ideals <co3-sec-prime-maximal>

Comparing @co3-ex-quotient-rx ($RR[x] slash (x^2 + 1) tilde.equiv CC$, a field) with @co3-ex-crt-applications ($CC[x] slash (x^2 + 1) tilde.equiv CC times CC$, which has zero divisors $(1, 0)(0, 1) = (0, 0)$) shows that whether $R slash I$ is a domain or a field depends delicately on $I$ inside $R$. Two structural properties of an ideal $I$ exactly match those two ring classes.

#definition("Prime and maximal ideals")[
  Let $R$ be a commutative ring and let $I$ be a proper ideal of $R$ ($I != R$). Then $I$ is *prime*
  if a product lies in $I$ only when at least one factor does, and *maximal* if no ideal lies strictly
  between $I$ and $R$:
  $
    I "is prime" &<=> forall a, b in R, thin (a b in I ==> (a in I or b in I)), \
    I "is maximal" &<=> forall "ideal" J subset.eq R, thin (I subset.eq J ==> (J = I or J = R)).
  $
] <co3-def-prime-maximal>

Notice why *proper* is required in both clauses: $R slash R$ is the zero ring, which satisfies $1 = 0$ and is neither an integral domain nor a field. Excluding $I = R$ gives an exact correspondence with quotients.

#theorem("The quotient is a domain iff the ideal is prime")[
  Let $R$ be a commutative ring and $I$ a proper ideal. Then $R slash I$ is a domain if and only if
  $I$ is prime.
] <co3-thm-quotient-domain>

#proof[
  Suppose $R slash I$ is a domain; it is nonzero, so $1 != 0$ there. If $a b in I$ then
  $(a + I)(b + I) = 0$, so one factor is zero, that is, $a in I$ or $b in I$. Conversely, let $I$ be
  prime; then $I != R$, so $R slash I != 0$, and $(a + I)(b + I) = 0$ means $a b in I$, so one factor
  is zero and $R slash I$ has no zero divisors.
]

For maximality, the absence of any intermediate ideal $I subset J subset R$ translates directly into every nonzero coset generating the unit ideal $I + (a) = R$, which produces an inverse.

#theorem("The quotient is a field iff the ideal is maximal")[
  Let $R$ be a commutative ring and $I$ a proper ideal. Then $R slash I$ is a field if and only if
  $I$ is maximal.
] <co3-thm-quotient-field>

#proof[
  Suppose $R slash I$ is a field and $I subset.eq J subset.eq R$ with $J != I$; choose $a in J$ with
  $a in.not I$. Then $a + I != 0$, so it is a unit: $(a + I)(b + I) = 1 + I$ for some $b$, that is,
  $a b - 1 in I subset.eq J$. Since $a in J$ gives $a b in J$, also $1 in J$ and $J = R$; so $I$ is
  maximal.

  Conversely, let $I$ be maximal and let $a + I != 0$, so $a in.not I$. The ideal
  $I + (a) = {i + r a : i in I, r in R}$ properly contains $I$, hence equals $R$, so $1 = i + r a$
  with $i in I$. Then $(a + I)(r + I) = 1 + I$: every nonzero element of $R slash I$ is a unit, and
  the quotient is a field.
]

Combining @co3-thm-quotient-domain and @co3-thm-quotient-field with @co3-prop-field-domain makes the implication maximal $==>$ prime immediate.

#corollary("Maximal implies prime")[
  In a commutative ring every maximal ideal is prime.
] <co3-cor-maximal-prime>

#proof[
  If $I$ is maximal, $R slash I$ is a field, hence a domain by @co3-prop-field-domain, hence $I$ is
  prime by @co3-thm-quotient-domain.
]

#example([Prime versus maximal ideals in $ZZ$ and $ZZ[x]$])[
  (a) In $ZZ$, $(0)$ is prime (since $ZZ slash (0) tilde.equiv ZZ$ is a domain) but not maximal (since
  $(0) subset (2) subset ZZ$); every nonzero prime ideal $(p)$ ($p$ prime) is maximal, because
  $(p) subset.eq (n)$ forces $n | p$, so $n = 1$ or $n = p$. Meanwhile $(4)$ is neither prime nor
  maximal, because $2 dot 2 in (4)$ with $2 in.not (4)$.

  (b) In $ZZ[x]$, $(x)$ is prime without being maximal: evaluation at $0$ gives
  $ZZ[x] slash (x) tilde.equiv ZZ$, which is an integral domain (@co3-thm-quotient-domain) but not a field
  (@co3-thm-quotient-field). By contrast, $(2, x) = {2 f(x) + x g(x) : f, g in ZZ[x]}$ consists of all
  polynomials with even constant term, so $ZZ[x] slash (2, x) tilde.equiv FF_2$ is a field and $(2, x)$
  is maximal (and non-principal).
] <co3-ex-prime-vs-maximal>

== Polynomial Rings <co3-sec-polynomials>

Polynomial rings supply our richest source of concrete ideals and quotient fields.

#definition("Polynomial ring")[
  Let $R$ be a commutative ring. The *polynomial ring* $R[x]$ is the set of formal sums
  $a_0 + a_1 x + dots + a_n x^n$ with $a_i in R$, added coefficientwise and multiplied using
  $x^i x^j = x^(i + j)$ and distributivity. For a nonzero polynomial $f$, its *degree* $"deg" f$ is the largest $i$ with $a_i != 0$; the zero polynomial has no degree.
] <co3-def-polynomials>

#example([Degree behavior in $ZZ[x]$ versus $(ZZ slash 4 ZZ)[x]$])[
  Over $ZZ$, $(2 x + 1)(3 x + 2) = 6 x^2 + 7 x + 2$ has degree $1 + 1 = 2$. Over $ZZ slash 4 ZZ$,
  however, $(2 x + 1)(2 x + 3) = 4 x^2 + 8 x + 3 = 3$ has degree $0 < 1 + 1$, because the leading
  coefficients multiply to zero ($2 dot 2 = 0$). Degree additivity requires the base ring to have
  no zero divisors.
] <co3-ex-poly-degree-drop>

Equality in $R[x]$ means equality of coefficient sequences, with no algebraic relations imposed on
$x$; consequently, sending $x$ to an arbitrary element $s in S$ cannot conflict with any relation
in $R[x]$ and uniquely determines a ring homomorphism.

#theorem("Universal property of the polynomial ring")[
  Let $R, S$ be commutative rings, $phi : R -> S$ a ring homomorphism and $s in S$. Then there is a
  unique ring homomorphism $psi : R[x] -> S$ with $psi compose iota = phi$ for $iota : R -> R[x]$ the
  inclusion of constants, and $psi(x) = s$.
] <co3-thm-poly-universal>

#dgm-img("part3-core-unit02-rings-fields-265")

#proof[
  Define $psi$ by
  $
    psi(sum_(i = 0)^n a_i x^i) = sum_(i = 0)^n phi(a_i) s^i.
  $
  One coefficient sequence gives one
  value, so it is well defined, additive because addition is coefficientwise, multiplicative because
  $s^i s^j = s^(i + j)$, and unital because $phi(1) = 1$. It restricts to $phi$ on constants and sends
  $x$ to $s$. Any $psi'$ with these properties satisfies
  $
    psi'(sum a_i x^i) = sum phi(a_i) s^i,
  $
  so $psi' = psi$.
]

Over an integral domain, leading coefficients cannot annihilate each other, restoring degree additivity.

#lemma("Degree is additive over a domain")[
  Let $R$ be an integral domain and $f, g in R[x]$ nonzero. Then
  $ "deg"(f g) = "deg" f + "deg" g. $
] <co3-lem-degree-multiplicative>

#proof[
  The coefficient of $x^("deg" f + "deg" g)$ in $f g$ is the product of the leading coefficients,
  nonzero in a domain, and all higher coefficients vanish.
]

Long division in $K[x]$ goes one step further and requires inverting the leading coefficient $b$ of the divisor $g$. That fails in $ZZ[x]$ (one cannot divide $x$ by $2 x$ with integer quotient and remainder of degree $< 1$), which is why the division algorithm assumes a field $K$.

#theorem("Division algorithm")[
  Let $K$ be a field, $f, g in K[x]$ with $g != 0$. Then there are unique $q, r in K[x]$ with
  $f = q g + r$ and $r = 0$ or $"deg" r < "deg" g$.
] <co3-thm-division-algorithm>

#proof[
  Let $m = "deg" g$ and $b$ its leading coefficient. If $f = 0$, take $q = r = 0$. Otherwise let
  $n = "deg" f$ and induct on $n$, the case $n < m$ being $q = 0$, $r = f$. If $a$ is the leading coefficient of $f$, then
  $f_1 = f - a b^(-1) x^(n - m) g$ is zero or has degree less than $n$. The zero case or induction
  gives $f_1 = q_1 g + r_1$ with $r_1 = 0$ or $"deg" r_1 < m$, and
  $f = (q_1 + a b^(-1) x^(n - m)) g + r_1$. For uniqueness, if
  $q g + r = q' g + r'$ with each remainder zero or of degree below $m$, then $(q - q') g = r' - r$, whose
  left side has degree at least $m$ unless $q = q'$, by @co3-lem-degree-multiplicative.
]

Repeated division computes greatest common divisors and yields polynomial Bezout coefficients.

#theorem("Euclidean algorithm and Bezout identity")[
  Let $K$ be a field and $f, g in K[x]$ not both zero. The Euclidean algorithm computes the unique monic greatest common divisor $d$ of $f$ and $g$, and there are $u, v in K[x]$ such that
  $ d = u f + v g. $
  The polynomial $d$ divides both $f$ and $g$, and every common divisor of $f$ and $g$ divides $d$.
] <co3-thm-euclidean-algorithm>

#proof[
  *Proof strategy.* Repeatedly apply @co3-thm-division-algorithm to replace $(r_(j-1), r_j)$ by $(r_j, r_(j+1))$ until the remainder vanishes; strict drop in degree guarantees termination, invariance of common divisors identifies the last nonzero remainder as the gcd, and carrying linear combinations $r_j = u_j f + v_j g$ forward produces the Bezout identity.

  If $g = 0$, the nonzero polynomial $f$ has a monic associate and the claim follows. Otherwise set $r_0 = f$ and $r_1 = g$. Repeated division gives
  $
    r_(j - 1) = q_j r_j + r_(j + 1), quad
    r_(j + 1) = 0 "or" "deg" r_(j + 1) < "deg" r_j.
  $
  The nonzero remainder degrees strictly decrease in the nonnegative integers, so the algorithm terminates. At each step, the common divisors of $r_(j - 1)$ and $r_j$ are exactly the common divisors of $r_j$ and $r_(j + 1)$. Thus the last nonzero remainder divides $f$ and $g$, and every common divisor divides it. Back-substitution expresses that remainder as $u_0 f + v_0 g$; dividing by its leading coefficient gives the monic $d$ and rescales $u_0, v_0$ to $u, v$. One may also compute the Bezout coefficients during the forward pass: start with $r_0 = 1 f + 0 g$ and $r_1 = 0 f + 1 g$, and whenever $r_(j + 1) = r_(j - 1) - q_j r_j$, set $u_(j + 1) = u_(j - 1) - q_j u_j$ and $v_(j + 1) = v_(j - 1) - q_j v_j$. Induction gives $r_j = u_j f + v_j g$ at every stage, so the coefficients attached to the last nonzero remainder are already the desired ones, up to its leading-coefficient normalization.
]

#example([Extended Euclidean algorithm for $x^3 - 1$ and $x^2 - 1$])[
  Take $f = x^3 - 1$ and $g = x^2 - 1$ in $QQ[x]$. Dividing gives
  $
    x^3 - 1 = x (x^2 - 1) + (x - 1), quad
    x^2 - 1 = (x + 1)(x - 1).
  $
  Thus the monic gcd is $d = x - 1$, and the first division already reads $d = f - x g$ (so $u = 1$ and
  $v = -x$). In Chapter 4, the criterion $gcd(f, f') = 1$ detects whether $f$ has repeated roots; in
  Chapter 5, the Euclidean algorithm produces the Bezout projections in @co3-thm-minimal-polynomial-criterion.
] <co3-ex-euclidean-domain>

A direct consequence of @co3-thm-division-algorithm is that roots correspond bijectively to monic linear factors---and hence a nonzero polynomial of degree $n$ over a field has at most $n$ roots.

#corollary("Roots and linear factors")[
  Let $K$ be a field, $f in K[x]$ and $alpha in K$. Then $alpha$ is a root of $f$ if and only if
  $(x - alpha)$ divides $f$.
] <co3-cor-root-factor>

#proof[
  Divide: $f = q (x - alpha) + r$ with $r$ constant. Evaluating at $alpha$ gives $f(alpha) = r$, so
  $f(alpha) = 0$ exactly when $r = 0$.
]

When coefficients are integers, testing for rational roots restricts the denominator and numerator to divisors of the leading and constant terms.

#proposition("Rational root test")[
  Let $f = a_n x^n + dots + a_0 in ZZ[x]$ with $a_n != 0 != a_0$, and let $p slash q$ be a root of $f$
  in lowest terms with $q > 0$. Then $p$ divides $a_0$ and $q$ divides $a_n$.
] <co3-prop-rational-root>

#proof[
  Since $a_0 != 0$, $p != 0$: otherwise $0$ would be a root. Substituting and multiplying by $q^n$ gives
  $a_n p^n + a_(n - 1) p^(n - 1) q + dots + a_0 q^n = 0$. Modulo $p$, every term but the last is
  divisible by $p$, so $p$ divides $a_0 q^n$, and $gcd(p, q) = 1$ gives $p | a_0$. Modulo $q$, every
  term but the first is divisible by $q$, so $q$ divides $a_n p^n$, and $gcd(p, q) = 1$ gives
  $q | a_n$.
]

Over $QQ[x]$, checking higher-degree irreducibility also needs a bridge back to $ZZ[x]$, supplied by Gauss's lemma.

#lemma("Gauss's lemma for primitive polynomials")[
  Let $f in ZZ[x]$ be primitive, that is, its coefficients have gcd $1$. If $f = g h$ with
  $g, h in QQ[x]$ of positive degree, then $f = G H$ with $G, H in ZZ[x]$ of the same positive
  degrees.
] <co3-lem-gauss>

#proof[
  *Proof strategy.* Clear denominators in $g$ and $h$ into primitive integer polynomials $g_0, h_0$ scaled by rational constants, then show that the product of two primitive polynomials stays primitive by reducing modulo any prime $p$ into the integral domain $FF_p [x]$.

  The content $c(F)$ of $F in ZZ[x]$ is the gcd of its coefficients; $F$ is primitive exactly when
  $c(F) = 1$, and contents multiply: if primitive $F, G$ had a prime $p$ dividing every coefficient
  of $F G$, then reducing modulo $p$ would give $overline(F) overline(G) = 0$ in the domain $FF_p [x]$
  (an integral domain by @co3-lem-degree-multiplicative) with $overline(F), overline(G) != 0$ there, a contradiction. Write
  $g = (a slash b) g_0$, $h = (c slash d) h_0$ with positive integers $a, b, c, d$ and
  primitive $g_0, h_0$, absorbing signs into $g_0$ and $h_0$. Then $b d f = a c g_0 h_0$, and
  taking contents gives $b d = a c$, so $f = g_0 h_0$, with the degrees unchanged.
]

Combining Gauss's lemma with reduction modulo a prime $p$ gives Eisenstein's quick irreducibility criterion.

#theorem("Eisenstein's criterion")[
  Let $f = a_n x^n + dots + a_0 in ZZ[x]$ be primitive with $n >= 1$, and let $p$ be a prime with
  $p divides.not a_n$, $p | a_i$ for $0 <= i < n$ and $p^2 divides.not a_0$. Then $f$ is irreducible in $QQ[x]$.
] <co3-thm-eisenstein>

#proof[
  *Proof strategy.* Assume $f$ factors in $QQ[x]$, pass to $ZZ[x]$ via @co3-lem-gauss, and reduce modulo $p$: the image $overline(a_n) x^n$ forces both factors to have zero constant term mod $p$, contradicting $p^2 divides.not a_0$.

  Suppose $f = g h$ with $g, h in QQ[x]$ of positive degree; by @co3-lem-gauss take them in $ZZ[x]$.
  Reducing modulo $p$ gives $overline(f) = overline(a_n) x^n$ with $overline(a_n) != 0$, so $overline(g) overline(h) =
  overline(a_n) x^n$ in the domain $FF_p [x]$; hence $overline(g) = b x^k$ and
  $overline(h) = c x^l$ with $k + l = n$. Neither $k$ nor $l$ is $0$: if $k = 0$ then
  $"deg" h >= n = "deg" f$, so $"deg" g = 0$. Thus $k, l >= 1$, the constant terms of
  $overline(g)$ and $overline(h)$ vanish, so $p$ divides $g(0)$ and $h(0)$ and $p^2$
  divides $a_0$, a contradiction.
]

#example([Irreducibility of $x^4 - 2$ and rational roots])[
  The polynomial $x^4 - 2$ is Eisenstein at $p = 2$: the leading coefficient is $1$, the middle
  coefficients are $0$, and $4 divides.not 2$. So $x^4 - 2$ is irreducible over $QQ$, even though
  it factors over $RR$ as $(x^2 - sqrt(2))(x^2 + sqrt(2))$. On the other hand, @co3-prop-rational-root
  checks linear factors directly: for $2 x^3 - 3 x + 1$, the only possible rational roots are
  $plus.minus 1, plus.minus 1 slash 2$, and testing $1$ immediately finds the factor $x - 1$.
] <co3-ex-eisenstein>

Returning to the problem of building fields from $K[x]$: because $K[x]$ enjoys the division algorithm, its ideal structure mirrors $ZZ$ (@co3-ex-ideals-z).

#lemma("The polynomial ring is a principal ideal domain")[
  Let $K$ be a field. Every ideal of $K[x]$ is principal.
] <co3-lem-kx-pid>

#proof[
  If $I = (0)$, it is principal, generated by $0$. Otherwise choose $g in I$ nonzero of minimal degree. For $f in I$ divide:
  $f = q g + r$ with $"deg" r < "deg" g$ or $r = 0$. Since $r = f - q g in I$, minimality forces
  $r = 0$, so $I = (g)$.
]

Putting @co3-lem-kx-pid together with @co3-thm-quotient-field gives a clean algebraic machine for constructing fields containing roots of irreducible polynomials.

#theorem("The quotient by (p) is a field iff p is irreducible")[
  Let $K$ be a field and $p in K[x]$ nonconstant. Then $(p)$ is maximal if and only if $p$ is
  irreducible, and then $K[x] slash (p)$ is a field.
] <co3-thm-poly-quotient-field>

#proof[
  If $p = f g$ with $"deg" f, "deg" g >= 1$, then $(p) subset (f) subset K[x]$ because nonconstant
  polynomials are nonunits, so $(p)$ is not maximal. Conversely let $p$ be irreducible and
  $(p) subset.eq I$. By @co3-lem-kx-pid, $I = (f)$; since $p = f g$ and $p$ is irreducible, $f$ or
  $g$ is a unit. If $f$ is a unit then $I = K[x]$; if $g$ is a unit then $f = p g^(-1)$ and
  $I = (p)$. So $(p)$ is maximal and @co3-thm-quotient-field applies.
]

== Field of Fractions <co3-sec-fractions>

Quotienting $K[x]$ builds extension fields such as $CC tilde.equiv RR[x] slash (x^2 + 1)$; the second field-building construction starts from an integral domain $R$---such as $ZZ$ or $K[x]$---and adjoins inverses of all nonzero elements. Notice why an integral domain is essential: in $ZZ slash 6 ZZ$, forcing $2$ to have an inverse $b$ would yield $3 = 3(2 b) = (3 dot 2) b = 0$, collapsing the ring. Without zero divisors, cross-multiplication $a slash b = c slash d <==> a d = b c$ stays transitive.

#theorem("Field of fractions")[
  Let $R$ be an integral domain. The fractions $a slash b$ with $a, b in R$, $b != 0$, modulo
  $a slash b = c slash d$ iff $a d = b c$, form a field $"Frac" R$ containing $R$ as
  ${a slash 1 : a in R}$. Every injective ring homomorphism $phi : R -> K$ into a field extends to
  a unique ring homomorphism $overline(phi) : "Frac" R -> K$ with $overline(phi)(a slash 1) = phi(a)$.
] <co3-thm-field-of-fractions>

#proof[
  *Proof strategy.* Check that cross-multiplication defines an equivalence relation on $R times (R minus {0})$ using domain cancellation for transitivity, verify that fraction addition and multiplication preserve equivalence classes and satisfy the field axioms, embed $R$ via $a |-> a slash 1$, and extend any injective $phi : R -> K$ by $overline(phi)(a slash b) = phi(a) phi(b)^(-1)$.

  *Equivalence relation.* Reflexivity ($a b = b a$) and symmetry ($a d = b c ==> c b = d a$) follow from commutativity. For transitivity, if $a d = b c$ and $c f = d e$ with $b, d, f != 0$, then
  $ a f d = (a d) f = (b c) f = b (c f) = b (d e) = (b e) d. $
  Since $d != 0$ and $R$ is an integral domain, cancelling $d$ gives $a f = b e$.

  *Operations and field laws.* Define $(a slash b) + (c slash d) = (a d + b c) slash b d$ and $(a slash b)(c slash d) = (a c) slash (b d)$; since $b, d != 0$ in a domain, $b d != 0$. If $a slash b = a' slash b'$, then $a b' = b a'$ gives
  $ (a d + b c) b' d = (a b') d^2 + b b' c d = (b a') d^2 + b b' c d = (a' d + b' c) b d, $
  and $(a c)(b' d) = (a b')(c d) = (b a')(c d) = (a' c)(b d)$, so both operations are well defined on the left (and symmetrically on the right). Commutativity, associativity, and distributivity follow directly from those of $R$, with additive identity $0 slash 1$, additive inverse $(-a) slash b$, and multiplicative identity $1 slash 1 != 0 slash 1$ (since $1 != 0$ in $R$). Every nonzero element $a slash b$ has $a != 0$, hence inverse $b slash a$.

  *Embedding and universal property.* The map $iota : R -> "Frac" R$, $a |-> a slash 1$, is a ring homomorphism, and is injective since $a slash 1 = 0 slash 1$ implies $a dot 1 = 1 dot 0 = 0$. Given an injective ring homomorphism $phi : R -> K$ into a field, any extension $overline(phi)$ must satisfy $overline(phi)(a slash b) = overline(phi)(a slash 1) overline(phi)(b slash 1)^(-1) = phi(a) phi(b)^(-1)$ (note $phi(b) != 0$ because $b != 0$ and $phi$ is injective), proving uniqueness. Conversely, setting $overline(phi)(a slash b) = phi(a) phi(b)^(-1)$ is well defined (if $a d = b c$ then $phi(a) phi(d) = phi(b) phi(c)$, so $phi(a) phi(b)^(-1) = phi(c) phi(d)^(-1)$) and is a ring homomorphism extending $phi$.
]

#example("Fractions of the integers and of a polynomial ring")[
  For $R = ZZ$ the construction gives $"Frac" ZZ = QQ$, and a field containing a copy of
  $ZZ$ contains a copy of $QQ$ by the universal property. For $R = K[x]$ with $K$ a field the
  field of fractions is the field $K(x)$ of rational functions, which strictly contains the
  polynomial ring.
] <ext3B-ex-fractions>

== Products, Quotients and Free Objects <co3-sec-rings-categorical>

To organize how rings interact via homomorphisms, we compare three universal constructions side by side: product rings, quotient rings, and polynomial rings.

#definition("Product ring")[
  Let $R$ and $S$ be rings. The *product ring* $R times S$ is the cartesian product, with componentwise
  operations and identity $(1, 1)$.
] <co3-def-product-ring>

#theorem("Universal property of the product ring")[
  Let $R, S, T$ be rings and $f : T -> R$, $g : T -> S$ ring homomorphisms, and let
  $pi_1 : R times S -> R$, $pi_2 : R times S -> S$ be the projections. Then there is a unique ring
  homomorphism $h : T -> R times S$ with $pi_1 compose h = f$ and $pi_2 compose h = g$.
] <co3-thm-product-ring>

#proof[
  Set $h(t) = (f(t), g(t))$; it is a ring homomorphism because $f$ and $g$ are, and the two equations
  hold by construction. Any such $h$ must have $h(t) = (pi_1 h(t), pi_2 h(t)) = (f(t), g(t))$.
]

Three constructions now sit side by side, each characterized by a universal property rather than by
its elements: the product $R times S$ maps *into* its factors, the quotient $R slash I$ maps *out* of
$R$ and is universal among maps killing $I$, and the polynomial ring is free, since
$"Hom"_(R "-" op("Alg")) (R[x], S) tilde.equiv S$ naturally in $S$. As an abelian group, $R slash I$ is the cokernel of the inclusion $I -> R$; its ring
universal property is the corresponding factorization property restricted to unital ring homomorphisms.

#dgm-img("part3-core-unit02-rings-fields-488")

The forgetful functors forget in stages: $U_1$ forgets multiplication and keeps the additive group,
so ideal stability is forgotten; $U_2$ forgets the group structure and keeps the
underlying set. Neither is full: an additive homomorphism need not preserve multiplication, and an
arbitrary function between underlying sets need not be an additive homomorphism. The composite $U$ forgets both operations, as in Chapter 1 for
$op("Grp") -> op("Mon") -> op("Set")$. What $U_1$ keeps is addition, which is why the kernel of a
ring homomorphism is an additive subgroup and not merely a set.

Replacing conjugation invariance in groups by two-sided absorption by $R$ gives an exact parallel at
the level of quotient statements:

#table(
  columns: (1.55fr, 1.75fr, 2.5fr),
  inset: 4.5pt,
  align: (left, left, left),
  table.header([*Groups*], [*Rings*], [*Comment*]),
  [subgroup $H <= G$], [additive subgroup $I$], [the additive group of a ring is abelian],
  [normal subgroup $N lt.closed.eq G$], [ideal $I subset.eq R$], [closed under multiplication by $R$ on both sides],
  [kernel of a homomorphism], [kernel of a ring homomorphism], [preimages of $e_H$ and $0_S$, respectively],
  [quotient $G slash N$], [quotient $R slash I$], [both are universal for maps killing $N$ or $I$],
  [first isomorphism theorem], [first isomorphism theorem], [proved in #part-ref(<co3-thm-first-iso-ring>, [the first isomorphism theorem for rings])],
)

The structural parallel breaks down in three respects governed by the multiplicative identity and
distributivity.

*A unital homomorphism into a nonzero ring has proper kernel.* In $op("Grp")$ the zero homomorphism has kernel $G$
and $G slash G$ is the trivial group, still a group. In $op("Ring")$ a unital homomorphism into a
nonzero ring has proper kernel, and $R slash R$ is the zero ring, which is a ring but neither a field
nor a domain. So the class "field" is not
preserved by quotients, and @co3-thm-quotient-field singles out the ideals that preserve it.

*Not every additive subgroup is an ideal.* In an abelian group every subgroup is normal, so every
subgroup gives a quotient; the additive group of a ring is abelian, but the constants $ZZ$ in $ZZ[x]$
form an additive subgroup not closed under multiplication by $x$, so it has no quotient ring.
Normality is not inherited from the additive group.

*The lattice of ideals is not the lattice of subgroups.* $ZZ$ is a principal ideal domain, so every
ideal is $(n)$ and every maximal ideal $(p)$; but $k[x, y]$ is not, and $(x, y)$ is maximal with two
generators. There is no ring-theoretic counterpart of "every subgroup of an abelian group is normal":
what replaces it is the ideal generated by a set, which need not be principal.

Both questions from the opening are now resolved: integral domains embed canonically into their fields of fractions ($ZZ arrow.r.hook QQ$ and $K[x] arrow.r.hook K(x)$), while quotienting a commutative ring $R$ by a maximal ideal yields a field---and in $K[x]$, every ideal is principal and $(p)$ is maximal precisely when $p$ is irreducible. Chapter 3 moves from rings acting on themselves to rings acting on modules, and Chapter 4 uses $K[x] slash (p)$ directly to construct extension and splitting fields.

#key-idea[
  In a ring $R$, additive subgroups must absorb multiplication by $R$ to become *ideals* and support a quotient ring $R slash I$. Over a commutative ring, the ideal's structure controls the quotient's arithmetic: $R slash I$ is an integral domain iff $I$ is prime, and a field iff $I$ is maximal. Over a field $K$, division with remainder makes every ideal of $K[x]$ principal, so $K[x] slash (p)$ builds a field containing a root of $p$ whenever $p$ is irreducible, while $"Frac" R$ supplies inverses for any integral domain.
]

#reference-note[
  Rings, integral domains, division rings, ideals, quotient rings, prime and maximal ideals, polynomial rings, and fields of fractions correspond to Judson, *Abstract Algebra: Theory and Applications* (2026 ed.), #("\u{00A7}")#("\u{00A7}")16.1--16.4, #("\u{00A7}")#("\u{00A7}")17.1--17.3, and #("\u{00A7}")#("\u{00A7}")18.1--18.2; see also Axler, *Linear Algebra Done Right* (4th ed.), Chapter 4 for polynomial factorization over $RR$ and $CC$.
]

== In Lean <co3-sec-rings-lean>

Two regions of `lean/AlgebraAndRepresentation/AlgebraicStructures.lean` formalize the quotient-ring and ideal criteria
above.

#block(breakable: false)[#lean-source("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-rings")
  #lean-snippet("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-rings")]

`ideal_quotient_mk_surjective` and `ideal_quotient_mk_eq_zero` are the two computations that make
the quotient usable, and they say exactly what @co3-lem-quotient-ring-wd says. `evalRingHom_comp_C`
is only the retraction half of @co3-thm-poly-universal --- evaluating a constant returns it --- and not
the universal property for a general target, which mathlib states separately as `Polynomial.lift`.
`zmod_equiv_int_quotient` is the isomorphism $ZZ slash (n) tilde.equiv$ `ZMod n` of @co3-ex-ideals-z.

#block(breakable: false)[#lean-source("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-ideals")
  #lean-snippet("/lean/AlgebraAndRepresentation/AlgebraicStructures.lean", "co3-ideals")]

`quotient_isField_iff_maximal` is @co3-thm-quotient-field as a biconditional, so neither direction is
lost; `IsField` for a `CommRing` in mathlib already requires the ring to be nontrivial, which is why
the hypothesis "proper" does not appear separately. `quotient_isDomain_iff_prime` is
@co3-thm-quotient-domain, and `maximal_isPrime` is @co3-cor-maximal-prime.

Three things are deliberately not formalized: that $(x, y)$ is a non-principal maximal ideal of
$k[x, y]$ (it would need a proof of non-principality); Eisenstein's criterion in the form proved here
(mathlib's version is a content-based statement); and the analogy table of
@co3-sec-rings-categorical, which is prose and no declaration asserts it.

== Exercises <co3-sec-rings-exercises>

#exercise("Fields and primes in the integers modulo n (foundational) \u{25C6}")[
  Let $n >= 2$. (a) Show that $ZZ slash n ZZ$ is a field if and only if $n$ is prime, using
  @co3-thm-quotient-field and the ideals of $ZZ$. (b) In $ZZ slash 4 ZZ$ say which elements are units
  and which are zero divisors, and why the ring is not a domain. (c) List the ideals of $ZZ slash 12 ZZ$.
] <co3-exer-zn-field>

#exercise("Ideals in a product ring")[
  Let $R$ and $S$ be nonzero commutative rings. (a) Show that every ideal of $R times S$ is
  $I times J$ for ideals $I, J$. (b) Show that $R times S$ is never a domain. (c) Determine, with
  proof, when $R times S$ is a field.
] <co3-exer-product-ideals>

#exercise("The quotient that gives the complex numbers \u{25C6}")[
  Let $"ev"_i : RR[x] -> CC$ be evaluation at the imaginary unit. (a) Show that it is a surjective
  ring homomorphism and compute its kernel. (b) Deduce $RR[x] slash (x^2 + 1) tilde.equiv CC$ and conclude
  that $x^2 + 1$ is irreducible over $RR$. (c) Show that $(x^2 + 1)$ is maximal in $RR[x]$ and not
  maximal in $CC[x]$, and say what each quotient is.
] <co3-exer-rx-quotient>

#exercise("The cube root of two \u{25C6}")[
  Let $alpha = root(3, 2) in RR$, and let $QQ(alpha)$ denote the smallest subfield of $RR$
  containing $QQ$ and $alpha$. (a) Use the rational root test to show that $x^3 - 2$ is
  irreducible over $QQ$. (b) Show that evaluation at $alpha$, $"ev"_alpha : QQ[x] -> RR$, has
  kernel $(x^3 - 2)$, deduce from @co3-thm-poly-quotient-field that its image
  $QQ[alpha] tilde.equiv QQ[x] slash (x^3 - 2)$ is a field (hence equals $QQ(alpha)$), and use
  @co3-thm-division-algorithm to show that every element of $QQ(alpha)$ has a unique
  representation $a + b alpha + c alpha^2$ with $a, b, c in QQ$. (c) Factor
  $x^3 - 2 = (x - alpha)(x^2 + alpha x + alpha^2)$ in $QQ(alpha)[x]$ and show that neither of
  the two non-real roots of $x^3 - 2$ lies in $QQ(alpha)$, so $x^3 - 2$ does not factor into
  linear polynomials over $QQ(alpha)$. _(Forward signpost: @ext3B translates this
  representation into the degree $[QQ(alpha) : QQ] = 3$ and determines the degree-$6$
  splitting field of $x^3 - 2$ in @ext3B-exer-cube-root-splitting.)_
] <co3-exer-cube-root>

#exercise("Nilpotents and units")[
  Let $R$ be a commutative ring and $x in R$. (a) Show that if $x^n = 0$ for some $n >= 1$ then
  $1 + x$ is a unit, exhibiting the inverse as a finite geometric sum. (b) Show that a domain has no
  nonzero nilpotent element. (c) Check (a) explicitly in $ZZ slash 8 ZZ$ for $x = 2$.
] <co3-exer-nilpotent-units>

#exercise("Maximal ideals in a polynomial ring in two variables")[
  Let $k$ be a field. (a) Show that $(x, y)$ is maximal in $k[x, y]$ with
  $k[x, y] slash (x, y) tilde.equiv k$, and that it is not principal. (b) Show that $(x)$ is prime but not
  maximal in $k[x, y]$, and relate both facts to @co3-sec-rings-categorical.
] <co3-exer-kxy-maximal>
