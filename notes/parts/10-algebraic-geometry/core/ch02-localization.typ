#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  lemma,
  prerequisites,
  proof,
  proposition,
  recall,
  reference-note,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Localization and Local Rings <ag-unit-localization>

In an integral domain such as $ZZ$ or $k[t]$, embedding into a field of fractions makes *every* nonzero element
invertible---which is too blunt when we only want to study behavior near one prime or away from one zero locus.
Near $t = 0$ on the affine line, $1 slash (t - 1)$ is well-defined while $1 slash t$ blows up, so we want to
invert polynomials with $g(0) != 0$ without inverting $t$. Even more subtly, if a ring has zero divisors, naive
cross-multiplication need not be transitive. In $ZZ slash 6 ZZ$, the pairs $(3, 1)$ and $(0, 2)$ cross-multiply
equally, as do $(0, 2)$ and $(0, 1)$, but $(3, 1)$ and $(0, 1)$ do not. Inverting $2$ instead identifies
$3 slash 1$ with $0 slash 1$.

How do we formally invert a chosen subset $S subset.eq R$ in an arbitrary commutative unital ring, track which
prime ideals of $R$ survive, and isolate the algebraic behavior at a single point $p in upright("Spec")(R)$?
Throughout this chapter, rings are commutative with identity and homomorphisms preserve identity.

#prerequisites[
  - *Formal Part X Core:* Ideals, prime and maximal ideals, quotient domains and fields, and $upright("Spec")(R)$
    (@ag-c1-def-prime-maximal, @ag-c1-thm-domain-quotient, @ag-c1-thm-field-quotient, @ag-c1-def-spectrum).
  - *Formal Part IV Core:* Ring homomorphisms, kernels, and quotient rings, from
    #part-ref(<co3-unit-rings>, [Part IV, Chapter 2]).
  - *Informal intuition (for motivation only):* Rational functions $f(t)/g(t)$ defined wherever $g(a) != 0$, and
    rational numbers $a/b$ with denominator prime to $p$.
]

#reading-guide((
  (
    [Multiplicative sets, fractions, and universal property],
    [Stacks Project, Ch. 10, #("\u{00A7}")9],
    [#("\u{00A7}")1],
  ),
  (
    [Prime correspondence and quotient compatibility],
    [Stacks Project, Ch. 10, #("\u{00A7}")9],
    [#("\u{00A7}")2],
  ),
  (
    [Local rings, localization at a prime, and residue fields],
    [Stacks Project, Ch. 10, #("\u{00A7}")18; Vakil, *The Rising Sea* (21 October 2025 draft), #("\u{00A7}")#("\u{00A7}")4.1, 4.3],
    [#("\u{00A7}")3],
  ),
))

== Fractions and the Universal Property <ag-c2-sec-fractions>

If we invert elements of a subset $S subset.eq R$, products of invertible elements must stay invertible, and $1$ is
already invertible. Moreover, if $0 in S$, inverting $0$ forces $1 = 0$ and collapses the ring to ${0}$.
The fraction construction also allows this case, though we normally assume $0 in.not S$. An extra witness
factor $u in S$ in fraction equivalence handles zero divisors.

#definition("Multiplicative set and localization")[
  A *multiplicative set* in a commutative ring $R$ is a subset $S subset.eq R$ containing $1$ and closed under multiplication:
  $ 1 in S, quad forall s, t in S, s t in S. $
  On $R times S$ define
  $ (r, s) ~ (r', s') <==> exists u in S, u (r s' - r' s) = 0. $
  The equivalence class of $(r, s)$ is written $r slash s$, and the set of classes equipped with
  $ r slash s + r' slash s' = (r s' + r' s) slash (s s'), quad (r slash s)(r' slash s') = (r r') slash (s s') $
  is the *localization* $S^(-1)R$. The canonical map is $lambda : R -> S^(-1)R$, $r |-> r slash 1$. If $0 in S$,
  the witness $u = 0$ identifies every fraction, giving the zero ring. For example, $S = {1, f, f^2, dots}$
  contains $0$ when $f$ is nilpotent, so $R_f = {0}$ in that case.
] <ag-c2-def-localization>

Before trusting the fraction formulas, we must check that $~$ really is an equivalence relation---this is where the
witness $u in S$ earns its keep---and that addition and multiplication do not depend on chosen numerators and
denominators.

#lemma("Fractions and their operations are well defined")[
  The relation in @ag-c2-def-localization is an equivalence relation, and its addition and multiplication formulas
  do not depend on representatives. They make $S^(-1)R$ a commutative unital ring, and $lambda : R -> S^(-1)R$ is
  a unital ring homomorphism.
] <ag-c2-lem-fraction-relation>

*Proof strategy.* Transitivity fails under naive cross-multiplication when $S$ contains zero divisors (as in
@ag-c2-ex-zero-divisors below), because canceling a common denominator $s'$ requires multiplying by $s' in S$.
Incorporating $s'$ into the new witness $u v s' in S$ restores transitivity, and multiplying witnesses
$alpha, beta in S$ resolves representative independence for $+$ and $dot$.

#proof[
  Reflexivity follows by taking the witness $u = 1 in S$, and symmetry follows by negating $u(r s' - r' s) = 0$.
  For transitivity, suppose $u(r s' - r' s) = 0$ and $v(r' s'' - r'' s') = 0$ for $u, v in S$. Multiplying the
  first equality by $v s''$, the second by $u s$, and adding eliminates $r'$:
  $ u v s' (r s'' - r'' s) = v s'' dot u(r s' - r' s) + u s dot v(r' s'' - r'' s') = 0. $
  Since $S$ is closed under multiplication, $u v s' in S$, proving transitivity.

  To verify the operations, suppose $alpha(r s' - r' s) = 0$ and $beta(t u' - t' u) = 0$ with
  $alpha, beta in S$. The cross-product difference between $(r u + t s) slash (s u)$ and
  $(r' u' + t' s') slash (s' u')$ is
  $ u u' (r s' - r' s) + s s' (t u' - t' u), $
  which is annihilated by $alpha beta in S$. Similarly, the cross-product difference between $(r t) slash (s u)$ and
  $(r' t') slash (s' u')$ is
  $ t u' (r s' - r' s) + r' s (t u' - t' u), $
  also annihilated by $alpha beta in S$. Thus both operations are well defined. The commutative ring axioms follow
  from those in $R$ after putting denominators over a common product, with $0 slash 1$ as zero and $1 slash 1$ as
  identity; the formulas show $lambda$ preserves $1$, sums, and products.
]

Look closely at what the witness $u in S$ achieves when $R$ has zero divisors: first, it rescues transitivity
of fraction equivalence; second, $lambda : R -> S^(-1)R$ need not be injective! Its kernel is
${r in R : exists u in S, u r = 0}$, consisting precisely of elements killed by some element of $S$.

#example("Localizing a ring with zero divisors")[
  In $R = ZZ slash 6 ZZ$, let $S = {1, 2, 4, dots}$ be the powers of $2$ (computed modulo $6$, so $S = {1, 2, 4}$).
  First, observe why @ag-c2-def-localization needs the witness $u in S$: under naive cross-multiplication
  $r s' = r' s$, the pair $(3, 1)$ would be equated with $(0, 2)$ (since $3 dot 2 - 0 dot 1 = 6 = 0$ in
  $ZZ slash 6 ZZ$) and $(0, 2)$ with $(0, 1)$ (since $0 dot 1 - 0 dot 2 = 0$), yet $(3, 1)$ and $(0, 1)$
  fail cross-multiplication because $3 dot 1 - 0 dot 1 = 3 != 0$. Multiplying by the witness $u = 2 in S$ gives
  $2(3 dot 1 - 0 dot 1) = 6 = 0$, restoring transitivity and identifying $3 slash 1 = 0 slash 1$ in $S^(-1)R$.

  Equivalently, $3$ is killed by $2 in S$, so $lambda(3) = 3 slash 1 = 0 slash 1$ and $lambda$ is not
  injective. In fact, $S^(-1)(ZZ slash 6 ZZ) tilde.equiv ZZ slash 3 ZZ$: inverting $2$ kills the $2$-torsion
  factor and leaves $ZZ slash 3 ZZ$, where $2$ is already invertible. Notice that $1 slash 1 != 0 slash 1$
  because $0 in.not S$.
] <ag-c2-ex-zero-divisors>

In $S^(-1)R$, every $lambda(s) = s slash 1$ ($s in S$) has inverse $1 slash s$. Remarkably, $S^(-1)R$ is
characterized completely by being the most general ring receiving a homomorphism from $R$ that turns every
element of $S$ into a unit.

#theorem("Universal property of localization")[
  Let $S$ be a multiplicative set in $R$ and let $phi : R -> A$ be a unital ring homomorphism to a commutative
  ring $A$. If $phi(s)$ is a unit for every $s in S$, there is a unique unital homomorphism
  $overline(phi) : S^(-1)R -> A$ satisfying $overline(phi) compose lambda = phi$:
  $ (forall s in S, phi(s) in A^times) ==> exists! overline(phi) : S^(-1)R -> A, quad overline(phi) compose lambda = phi. $
] <ag-c2-thm-localization-universal>

#proof[
  Any such homomorphism $overline(phi)$ must satisfy $overline(phi)(r slash 1) = phi(r)$ and
  $overline(phi)(1 slash s) = overline(phi)(s slash 1)^(-1) = phi(s)^(-1)$, forcing
  $overline(phi)(r slash s) = phi(r) phi(s)^(-1)$; this gives uniqueness. For existence, define
  $overline(phi)(r slash s) = phi(r) phi(s)^(-1)$. If $r slash s = r' slash s'$, choose $u in S$ with
  $u(r s' - r' s) = 0$; applying $phi$ and canceling the unit $phi(u)$ yields $phi(r) phi(s') = phi(r') phi(s)$,
  so $phi(r) phi(s)^(-1) = phi(r') phi(s')^(-1)$. The fraction formulas show $overline(phi)$ preserves sums,
  products, and $1$, and $overline(phi)(lambda(r)) = phi(r) dot 1 = phi(r)$.
]

#example("The fraction field")[
  If $R$ is an integral domain, $S = R without {0}$ is multiplicative and $S^(-1)R$ is a field: every nonzero
  fraction $r slash s$ has inverse $s slash r$. This is the *fraction field* $upright("Frac")(R)$; here $lambda$
  is injective because no nonzero element is killed by a nonzero denominator.
] <ag-c2-ex-fraction-field>

== Prime Ideals Under Localization <ag-c2-sec-primes>

How does inverting $S$ alter the prime spectrum $upright("Spec")(R)$? Any prime ideal $p$ containing an element
$s in S$ cannot survive in $S^(-1)R$, because $s$ becomes a unit and proper ideals cannot contain units. Every
prime disjoint from $S$, on the other hand, survives intact.

#recall("Prime ideals and quotient domains")[
  By @ag-c1-thm-domain-quotient and #part-ref(<co3-thm-quotient-domain>, [Part IV, Chapter 2]), an ideal $p$ is
  prime iff $R slash p$ is a domain, and preimages of prime ideals under any ring homomorphism are prime.
]

#theorem("Prime correspondence for a localization")[
  Let $S$ be a multiplicative set in $R$. Contraction $q |-> lambda^(-1)(q)$ gives a bijection from prime ideals
  of $S^(-1)R$ to prime ideals $p$ of $R$ satisfying $p inter S = emptyset$. Its inverse sends $p$ to the extended
  ideal
  $ S^(-1)p = {a slash s : a in p, s in S}. $
] <ag-c2-thm-prime-correspondence>

*Proof strategy.* Show first that any prime $q$ of $S^(-1)R$ contracts to a prime disjoint from $S$ whose
extension recovers $q$, and conversely that for $p$ disjoint from $S$, $S^(-1)p$ is a proper prime whose
contraction back to $R$ catches no elements outside $p$.

#proof[
  If $q$ is prime in $S^(-1)R$, its contraction $p = {a in R : a slash 1 in q}$ is prime by
  @ag-c1-thm-domain-quotient. No $s in S$ lies in $p$, because $s slash 1$ is a unit and $q$ is proper.
  Moreover, $a slash s in q$ iff $(s slash 1)(a slash s) = a slash 1 in q$, so $q = S^(-1)p$.

  Conversely, let $p$ be prime with $p inter S = emptyset$. Its extension $S^(-1)p$ is proper: if
  $1 slash 1 = a slash s$ with $a in p, s in S$, some $u in S$ satisfies $u(s - a) = 0$, giving
  $u s = u a in p inter S$, a contradiction. If $(a slash s)(b slash t) in S^(-1)p$, say
  $a b slash (s t) = c slash u$ with $c in p, u in S$, then $v(u a b - c s t) = 0$ for some $v in S$, whence
  $v u a b = v c s t in p$. Since $v u in S$ lies outside $p$, primality of $p$ forces $a in p$ or $b in p$, so
  $a slash s in S^(-1)p$ or $b slash t in S^(-1)p$. Finally, if $a slash 1 = b slash s$ with $b in p$, then
  $u(s a - b) = 0$ gives $u s a = u b in p$; as $u s in.not p$, we get $a in p$, showing contraction recovers $p$.
]

Geometrically, @ag-c2-thm-prime-correspondence says $upright("Spec")(S^(-1)R)$ embeds canonically as the subset
${p in upright("Spec")(R) : p inter S = emptyset}$. For instance, when $S = {1, f, f^2, dots}$,
$p inter S = emptyset <==> f in.not p$, so $upright("Spec")(R_f)$ identifies with the principal open $D(f)$. Next
we check that localizing commutes with taking quotients.

#theorem("Localization commutes with quotients")[
  Let $S$ be a multiplicative set in $R$, $I$ an ideal of $R$, and $S'$ the image of $S$ in $R slash I$. If
  $S inter I != emptyset$, both rings below are zero; in all cases,
  $ S'^(-1)(R slash I) tilde.equiv (S^(-1)R) slash (S^(-1)I). $
] <ag-c2-thm-localization-quotient>

*Proof strategy.* When $S inter I = emptyset$, apply the universal property (@ag-c2-thm-localization-universal) to
the composite $R -> R slash I -> S'^(-1)(R slash I)$, check surjectivity directly on fractions, and identify the
kernel as $S^(-1)I$.

#proof[
  If $s in S inter I$, then $s slash 1$ is a unit inside $S^(-1)I$, so $(S^(-1)R) slash (S^(-1)I) = {0}$, and
  $0 in S'$ collapses $S'^(-1)(R slash I)$ to ${0}$ as well. Suppose $S inter I = emptyset$. The composite
  $R -> R slash I -> S'^(-1)(R slash I)$ sends each $s in S$ to the unit $(s + I) slash 1$, so
  @ag-c2-thm-localization-universal induces a unital map $Phi : S^(-1)R -> S'^(-1)(R slash I)$,
  $r slash s |-> (r + I) slash (s + I)$. Every element $(r + I) slash (s + I)$ is $Phi(r slash s)$, so $Phi$ is
  surjective. Moreover, $Phi(r slash s) = 0$ iff $(t + I)(r + I) = 0$ in $R slash I$ for some $t in S$, iff
  $t r in I$, iff $r slash s = (t r) slash (t s) in S^(-1)I$. Thus $ker(Phi) = S^(-1)I$ and $Phi$ induces the
  claimed isomorphism.
]

#example("Inverting before or after imposing relations")[
  + For $R = ZZ$, $S = {2^n : n >= 0}$, and $I = (6)$, $ZZ slash 6 ZZ tilde.equiv FF_2 times FF_3$; inverting $2$
    kills the $FF_2$ factor and leaves $FF_3$, matching
    $ZZ[1 slash 2] slash 6 ZZ[1 slash 2] = ZZ[1 slash 2] slash 3 ZZ[1 slash 2] tilde.equiv FF_3$. If $I = (2)$
    instead, $2 in S inter I$ collapses both sides to ${0}$.
  + For $R = k[x, y]$, $S = {1, x, x^2, dots}$, and $I = (x y - 1)$, $R slash I$ already makes $x$ a unit with
    inverse $y$, giving $S'^(-1)(R slash I) tilde.equiv k[x, x^(-1)]$; on the other side,
    $S^(-1)R = k[x, x^(-1), y]$ modulo $(x y - 1)$ again sets $y = x^(-1)$ and returns $k[x, x^(-1)]$.
] <ag-c2-ex-quotient-commute>

== Local Rings and Residue Fields <ag-c2-sec-local-rings>

The single most important multiplicative set in geometry is $S = R without p$, the complement of a prime ideal
$p$. Because $R without p$ is closed under multiplication precisely because $p$ is prime, the resulting
localization $R_p = (R without p)^(-1) R$ admits primes $q subset.eq R$ satisfying $q inter (R without p) = emptyset$,
i.e., $q subset.eq p$. Thus $p R_p$ contains every prime of $R_p$---producing a ring with a unique maximal ideal.

#definition("Local ring")[
  A *local ring* is a nonzero commutative unital ring $(R, m)$ with exactly one maximal ideal $m$:
  $
    1 != 0, quad m subset.neq R "ideal", quad forall I subset.neq R "ideal", quad I subset.eq m.
  $
  Its *residue field* is $R slash m$. Equivalently, $R$ is local iff its non-units form a proper ideal:
  $ m = R without R^times = {x in R : forall y in R, x y != 1}. $
] <ag-c2-def-local-ring>

Think of a local ring $(R, m)$ geometrically as the ring of functions defined in an arbitrarily small neighborhood
of a single point $p$: the maximal ideal $m$ consists of functions that vanish at $p$, while every function outside
$m$ is nonzero at $p$ and therefore invertible near $p$.

#theorem("Localization at a prime is local")[
  If $p$ is a prime ideal of $R$, then $R_p = (R without p)^(-1)R$ is a local ring with unique maximal ideal
  $p R_p$. Its residue field $kappa(p) = R_p slash (p R_p)$ is canonically isomorphic to $upright("Frac")(R slash p)$.
] <ag-c2-thm-prime-local>

#proof[
  By @ag-c2-thm-prime-correspondence, the primes of $R_p$ correspond to primes $q$ of $R$ disjoint from
  $R without p$, meaning $q subset.eq p$. Since $p subset.eq p$, $p R_p$ is a proper prime ideal of $R_p$
  containing every prime ideal of $R_p$. Every proper ideal lies in a maximal ideal (which is prime), so every
  maximal ideal lies in $p R_p$; hence $p R_p$ is the unique maximal ideal of $R_p$.

  Applying @ag-c2-thm-localization-quotient to $S = R without p$ and $I = p$ gives
  $R_p slash (p R_p) tilde.equiv S'^(-1)(R slash p)$, where $S' = (R slash p) without {0}$ consists of all nonzero
  elements of the domain $R slash p$. Inverting all nonzero elements of a domain yields
  $upright("Frac")(R slash p)$, explicitly sending $r slash s + p R_p |-> (r + p) slash (s + p)$.
]

#example("Two familiar local rings")[
  For a prime integer $p$, $ZZ_((p))$ consists of rationals $a slash b$ with $p$ not dividing $b$; its maximal
  ideal is $p ZZ_((p))$ and its residue field is $FF_p$. For $a in k$, $k[t]_((t-a))$ consists of rational
  functions $f slash g$ with $g(a) != 0$; its maximal ideal is $(t - a) k[t]_((t-a))$ and its residue field is $k$.
  Thus $ZZ_((p))$ isolates divisibility at the single prime $p$, while $k[t]_((t-a))$ isolates rational functions
  regular at $t = a$.
] <ag-c2-ex-local-rings>

A localization at a single element need not be local: it can leave several maximal ideals untouched.

#example("An arbitrary localization need not be local")[
  In $ZZ[1 slash 2]$, the ideals generated by $3$ and by $5$ are distinct maximal ideals: their quotients are
  $FF_3$ and $FF_5$, since $2$ is invertible in both. Thus localizing $ZZ$ at the powers of $2$ produces infinitely
  many maximal ideals (one for every odd prime) rather than a local ring.
] <ag-c2-ex-nonlocalization>

Conversely, being local does not force a ring to be an integral domain: local rings can carry zero divisors and
nilpotents.

#example("A local ring need not be a domain")[
  The ring $ZZ slash 4 ZZ$ is local: its units are $1$ and $3$, while its non-units ${0, 2}$ form the unique
  maximal ideal $(2)$ with residue field $FF_2$. Yet $2 dot 2 = 0$ shows $ZZ slash 4 ZZ$ has zero divisors and is
  not a domain.
] <ag-c2-ex-local-nondomain>

#key-idea[
  Localization $S^(-1)R$ formally inverts a multiplicative set $S$ via the universal property of turning $S$ into
  units, restricting $upright("Spec")(R)$ to the primes disjoint from $S$. Taking $S = R without p$ zooms in on a
  single prime $p$, creating the local ring $R_p$ whose non-units are precisely $p R_p$ and whose residue field
  $R_p slash p R_p tilde.equiv upright("Frac")(R slash p)$ gives the values of functions at $p$.
]

In @ag-unit-noetherian, we turn from localizing rings to finiteness conditions---Noetherianity and Nakayama's
lemma---that let finite lists of generators control ideals and modules over local and polynomial rings.

#reference-note[
  Localization, its universal property, prime correspondence, and local rings follow Stacks Project,
  *Commutative Algebra*, Ch. 10, #("\u{00A7}")#("\u{00A7}")9, 18 (tag `00AO`, version `ed88ff78`), and Vakil, *The Rising Sea* (21 October
  2025 draft), #("\u{00A7}")#("\u{00A7}")4.1, 4.3.
]

== Exercises <ag-c2-sec-exercises>

#exercise("Localizing a domain (foundational) \u{25C6}")[
  Let $R$ be a domain and $S=R without {0}$. Use the universal property to show that every injective homomorphism
  from $R$ to a field extends uniquely to a homomorphism from $S^(-1)R$ to that field. Deduce that any two fields
  of fractions of $R$ are uniquely isomorphic over $R$.
] <ag-c2-exer-frac-universal>

#exercise("Primes that survive localization \u{25C6}")[
  Let $S={2^n:n>=0} subset ZZ$. Describe all prime ideals of $ZZ[1 slash 2]$ and determine which of them are
  maximal. Explain why $(2)$ disappears.
] <ag-c2-exer-prime-correspondence>

#exercise("A polynomial local ring")[
  Let $k$ be a field and $p=(t-a)$ in $k[t]$. Describe the elements, units, and unique maximal ideal of $k[t]_p$.
  Identify its residue field $k[t]_p slash p k[t]_p$.
] <ag-c2-exer-polynomial-local>

#exercise("A localization with several maximal ideals")[
  Exhibit two distinct maximal ideals in $ZZ[1 slash 2]$ and prove that both are maximal. Explain why this shows
  that localizing at a multiplicative set need not yield a local ring.
] <ag-c2-exer-localization-not-local>

#exercise("A local ring with nilpotents \u{25C6}")[
  In $R=k[t] slash (t^3)$, determine the unique maximal ideal, the residue field, and all units. Exhibit a nonzero
  nilpotent and explain why $R$ is local but not a domain.
] <ag-c2-exer-nilpotent-local>
