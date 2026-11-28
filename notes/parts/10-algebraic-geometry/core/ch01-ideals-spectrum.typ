#import "/notes/common/template.typ": (
  corollary,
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
  remark,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Ideals, Prime Ideals, and the Spectrum <ag-unit-ideals>

In undergraduate algebra and calculus, a system of polynomial equations such as $x^2 + y^2 - 1 = 0$ is studied
through its solution set in $RR^2$ or $CC^2$. Yet raw solution sets break down quickly as geometric objects.
Over $RR$, the equation $x^2 + 1 = 0$ has no solutions at all, even though $RR[x] slash (x^2 + 1) tilde.equiv CC$
is a perfectly good field; over $CC$, $x = 0$ and $x^2 = 0$ cut out the same point $0$, erasing the difference
between a simple root and a double root; and for the integers $ZZ$, there is no ambient $k^n$ in which to plot
divisibility by $2$ or $3$.

To put polynomial algebra and integer arithmetic on a common geometric footing, we turn the ring itself into a
topological space whose points are its *prime ideals* rather than tuples of coordinates. How do prime and maximal
ideals distinguish "points" from "higher-dimensional subvarieties," why does the topology built from zero sets
collapse $x^2 = 0$ onto $x = 0$, and how much of a ring survives in this topological picture? Throughout this
chapter, a *ring* means a commutative ring with identity, and ring homomorphisms preserve $1$. The zero ring is
permitted, though prime and maximal ideals are always proper.

#prerequisites[
  - *Formal Part IV Core:* Commutative rings, ideals, quotient rings $R slash I$, prime and maximal ideals, and
    the quotient criteria for domains and fields, from #part-ref(<co3-unit-rings>, [Part IV, Chapter 2]).
  - *Formal Part V Core:* Topological spaces, closed-set axioms, bases, closures, and continuous maps, from
    #part-ref(<co3-unit-topology>, [Part V, Chapter 1]).
  - *Informal intuition (for motivation only):* Graphs and zero sets of polynomials in $RR^2$ or $CC^2$, roots
    with multiplicity, and prime factorization in $ZZ$.
]

#reading-guide((
  (
    [Ideals, generated ideals, radicals, and quotients],
    [Stacks Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")3, 27],
    [#("\u{00A7}")#("\u{00A7}")1--2],
  ),
  ([Prime and maximal ideals], [Stacks Project, Ch. 10, #("\u{00A7}")3], [#("\u{00A7}")2]),
  (
    [Spectrum and the Zariski topology],
    [Stacks Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")17, 21; Vakil, *The Rising Sea* (21 October 2025 draft), #("\u{00A7}")#("\u{00A7}")3.2--3.5],
    [#("\u{00A7}")#("\u{00A7}")3--4],
  ),
))

== Ideals, Radicals, and Quotients <ag-c1-sec-ideals>

An *integral domain* is a nonzero ring with no zero divisors, and a *field* is a nonzero ring in which every
nonzero element is a unit. Two rings of polynomials modulo ideals---such as $k[x] slash (x)$ and
$k[x] slash (x^2)$---can have identical sets of solutions while differing algebraically because one carries a nonzero
element whose square vanishes. To track when two ideals define the same vanishing locus, we introduce the radical
of an ideal.

#recall("Ideals, generated ideals, and quotients")[
  By #part-ref(<co3-def-ideal>, [Part IV, Chapter 2]), an ideal $I subset.eq R$ is an additive subgroup closed under
  multiplication by $R$, and #part-ref(<co3-def-quotient-ring>, [the quotient construction]) builds the ring
  $R slash I$.
]

#remark("Ideals and generated ideals")[
  For a subset $A subset.eq R$, $(A)$ denotes the ideal it generates, consisting of finite sums
  $sum_(i=1)^n r_i a_i$ with $r_i in R$ and $a_i in A$; the empty sum is $0$, so $(emptyset) = (0)$.
] <ag-c1-def-ideal>

If $f^n = 0$ in a quotient $R slash I$ (equivalently $f^n in I$), then at every point where all elements of $I$
vanish---meaning $I$ maps to zero in some field---the element $f$ must also vanish because fields have no nonzero
nilpotents. Collecting all elements with a power in $I$ produces the radical of $I$.

#definition("Radical ideal")[
  For an ideal $I subset.eq R$, its *radical* is
  $ sqrt(I) = {r in R : exists n >= 1, r^n in I}. $
  An ideal $I$ is *radical* if $sqrt(I) = I$, equivalently
  $ forall r in R, forall n >= 1, quad (r^n in I ==> r in I). $
  The *nilradical* of $R$ is $sqrt((0)) = {r in R : exists n >= 1, r^n = 0}$, the set of all nilpotent
  elements of $R$.
] <ag-c1-def-radical>

Taking radicals is not merely a set operation: it always yields a new ideal, and in fact the smallest radical
ideal containing $I$.

#lemma("The radical is an ideal")[
  For every ideal $I$ of a commutative ring $R$, $sqrt(I)$ is a radical ideal containing $I$; it is contained in
  every radical ideal that contains $I$.
] <ag-c1-lem-radical>

#proof[
  If $x^m in I$ and $y^n in I$, then every term in the binomial expansion of $(x + y)^(m + n)$ contains either
  $x^m$ or $y^n$, so $(x + y)^(m + n) in I$ and $x + y in sqrt(I)$. If $x^m in I$ and $r in R$, then
  $(r x)^m = r^m x^m in I$, so $r x in sqrt(I)$. Taking $n = 1$ shows $I subset.eq sqrt(I)$.

  If $z^k in sqrt(I)$, then $(z^k)^l = z^(k l) in I$ for some $l >= 1$, so $z in sqrt(I)$ and
  $sqrt(sqrt(I)) = sqrt(I)$. Finally, if $J$ is a radical ideal with $I subset.eq J$, then $x^n in I subset.eq J$
  forces $x in sqrt(J) = J$, proving minimality.
]

#example("Radicals in the integers and polynomial rings")[
  + In $ZZ$, an integer has a power divisible by $12 = 2^2 dot 3$ precisely when it is divisible by
    $2 dot 3 = 6$, so $sqrt((12)) = (6)$ and $sqrt((4)) = (2)$. Taking radicals strips away prime exponents.
  + In $k[x, y]$ over a field $k$, the ideal $I = (x^2, x y)$ has radical $sqrt(I) = (x)$: clearly $x^2 in I$
    puts $x in sqrt(I)$, and $(x)$ is prime so any $f$ with $f^n in (x^2, x y) subset.eq (x)$ already lies in
    $(x)$. Yet $x in.not I$, so $I$ is not radical.
] <ag-c1-ex-radical-integers>

To convert ideals into points of a space, we single out prime and maximal ideals. Every prime ideal $p$
determines a quotient $R slash p$ in which zero divisors vanish, letting us think of $p$ as an irreducible locus;
maximal ideals give quotients that are fields, corresponding to single closed points.

#remark("Prime and maximal ideals")[
  We use the definitions in #part-ref(<co3-def-prime-maximal>, [Part IV, Chapter 2]): a proper ideal $I subset.neq R$ is *prime*
  if $a b in I$ implies $a in I$ or $b in I$, and *maximal* if no ideal lies strictly between $I$ and $R$
  (equivalently, $I subset.eq J subset.eq R$ forces $J = I$ or $J = R$). Requiring a prime ideal to be proper
  ensures $R slash I$ is nonzero and $upright("Spec")(0) = emptyset$. For instance, along the chain
  $(0) subset.neq (2) subset.neq ZZ$, the ideal $(2)$ is both maximal and prime, whereas $(0)$ is prime
  ($a b = 0$ in $ZZ$ forces $a = 0$ or $b = 0$) yet not maximal because $(2)$ sits strictly between $(0)$ and $ZZ$.
] <ag-c1-def-prime-maximal>

In concrete calculations, testing primality or maximality directly from elements can be tedious; computing the
quotient ring $R slash I$ is almost always faster, and also explains why preimages of prime ideals remain prime
under ring maps.

#remark("Prime ideals and quotient domains")[
  By #part-ref(<co3-thm-quotient-domain>, [Part IV, Chapter 2]), $R slash I$ is an integral domain if and only if
  $I$ is prime. For any ring homomorphism $phi : R -> S$ and any prime ideal $q subset.eq S$, the induced injection
  $R slash phi^(-1)(q) arrow.hook S slash q$ embeds $R slash phi^(-1)(q)$ into a domain, proving that the
  preimage $phi^(-1)(q)$ is prime.
] <ag-c1-thm-domain-quotient>

Maximal ideals satisfy an even stronger quotient criterion. Because every field is an integral domain, passing to
quotients immediately places maximal ideals inside the set of prime ideals.

#remark("Maximal ideals and quotient fields")[
  By #part-ref(<co3-thm-quotient-field>, [Part IV, Chapter 2]), $R slash I$ is a field if and only if $I$ is
  maximal. Once we define the Zariski topology below, the closure of a point $p in upright("Spec")(R)$ will be
  $V(p)$, so $p$ is a closed point precisely when $p$ is maximal, hence precisely when $R slash p$ is a field.
] <ag-c1-thm-field-quotient>

Combining #part-ref(<co3-thm-quotient-field>, [the quotient-field criterion]) and
#part-ref(<co3-thm-quotient-domain>, [the quotient-domain criterion]) therefore shows every maximal ideal is
prime: a field quotient is always a domain quotient.

#remark("Maximal ideals are prime")[
  Every maximal ideal of a commutative unital ring is prime, because $R slash m$ being a field implies
  $R slash m$ is an integral domain.
] <ag-c1-cor-maximal-prime>

The converse fails as soon as a ring has dimension greater than zero, and the gap between prime and maximal
ideals is where non-closed points live.

#example("Prime ideals that are not maximal")[
  + In $k[x, y]$ over a field $k$, evaluation at $x = 0$ gives $k[x, y] slash (x) tilde.equiv k[y]$, a domain
    that is not a field; thus $(x)$ is prime but not maximal (contained properly in $(x, y)$). Geometrically,
    $(x)$ represents the entire line $x = 0$, whereas $(x, y)$ represents the point $(0, 0)$ on it.
  + In $ZZ$, the zero ideal $(0)$ is prime because $ZZ$ is a domain, yet $(0) subset.neq (p)$ for every prime
    integer $p$.
] <ag-c1-ex-prime-not-max>

== The Spectrum and Its Topology <ag-c1-sec-spectrum>

In classical geometry over $CC$, a point $a = (a_1, dots, a_n) in CC^n$ corresponds to the maximal ideal
$(x_1 - a_1, dots, x_n - a_n)$ of functions vanishing at $a$, and the zero set of an ideal $I$ is the set of
maximal ideals containing $I$. Allowing *all* prime ideals as points solves both problems from the introduction
at once: we no longer need an algebraically closed field to guarantee roots, and non-maximal primes such as
$(x) subset k[x, y]$ or $(0) subset ZZ$ become points in their own right.

#recall("Closed-set axioms and open bases")[
  From #part-ref(<co3-unit-topology>, [Part V, Chapter 1]), a collection of *closed sets* defines a topology
  provided it contains the empty set and the whole space, is closed under finite unions, and is closed under
  arbitrary intersections. An *open basis* is a collection of open sets whose arbitrary unions yield all open
  sets.
]

#definition("Spectrum and Zariski closed sets")[
  The *spectrum* of $R$ is the set of proper prime ideals
  $ upright("Spec")(R) = {p subset.neq R : p "is a prime ideal"}. $
  For any ideal $I subset.eq R$, set
  $ V(I) = {p in upright("Spec")(R) : I subset.eq p}; $
  these sets are the *Zariski closed sets* of $upright("Spec")(R)$. For $f in R$, write
  $ D(f) = {p in upright("Spec")(R) : f in.not p} = upright("Spec")(R) without V((f)), $
  called a *principal open set* (or *basic open set*); more generally,
  $ D(I) = upright("Spec")(R) without V(I) = {p in upright("Spec")(R) : I subset.eq.not p}. $
] <ag-c1-def-spectrum>

Intuitively, think of an element $f in R$ as a function on $upright("Spec")(R)$ whose value at $p$ is its residue
class $f mod p in R slash p$. Then "vanishing at $p$" means $f mod p = 0$, i.e., $f in p$. Under this
dictionary, $V(I)$ is the set of points where every element of $I$ vanishes, and $D(f)$ is the open locus where
$f$ does *not* vanish. Note that $V$ reverses inclusions: $I subset.eq J$ implies $V(J) subset.eq V(I)$.

#proposition("Basic facts about the Zariski topology")[
  The sets $V(I)$ are the closed sets of a topology on $upright("Spec")(R)$, called the *Zariski topology*.
  Moreover, $V(I) = V(sqrt(I))$, and the principal opens $D(f)$ ($f in R$) form an open basis closed under
  finite intersections, with $D(1) = upright("Spec")(R)$ and $D(f) inter D(g) = D(f g)$.
] <ag-c1-prop-zariski-basics>

*Proof strategy.* Verify the closed-set axioms directly from primality and ideal sums/products; then check
complementarity for $V(I)$ via unions of $D(f)$ for $f in I$.

#proof[
  Since every prime is proper and contains $0$, we have $V((0)) = upright("Spec")(R)$ and $V(R) = emptyset$. For
  ideals $I, J$, a prime $p$ satisfies $I J subset.eq p$ iff $I subset.eq p$ or $J subset.eq p$ (if
  $I subset.eq.not p$ and $J subset.eq.not p$, choose $a in I without p$ and $b in J without p$; then
  $a b in I J without p$), giving $V(I) union V(J) = V(I J)$. For any family $(I_alpha)_(alpha in A)$, a prime
  contains every $I_alpha$ iff it contains their sum, so
  $ inter.big_(alpha in A) V(I_alpha) = V(sum_(alpha in A) I_alpha). $
  Thus the sets $V(I)$ satisfy the closed-set axioms.

  If $f in sqrt(I)$, some $f^n$ lies in $I$, and primality forces every prime containing $I$ to contain $f$; hence
  $V(I) = V(sqrt(I))$. Every open set is $upright("Spec")(R) without V(I) = union.big_(f in I) D(f)$, so the
  $D(f)$ form a basis. Finally, $1 in.not p$ for every proper prime gives $D(1) = upright("Spec")(R)$, and
  $f g in.not p$ iff $f in.not p$ and $g in.not p$ gives $D(f) inter D(g) = D(f g)$.
]

Unlike metric topologies on $RR^n$, the Zariski topology is typically *not* Hausdorff: nonzero open sets are huge
and overlap heavily. Before proving the general correspondence between ideals and closed sets, let us inspect
$upright("Spec")(k[t])$ directly.

#example("The Zariski topology on the affine line")[
  Let $k$ be a field and $R = k[t]$. Because $k[t]$ is a principal ideal domain, its prime ideals are $(0)$ and
  $(f(t))$ for monic irreducible polynomials $f(t) in k[t]$ (when $k$ is algebraically closed, simply $(t - a)$
  for $a in k$). For any nonzero polynomial $g(t)$, $V((g))$ consists of the finitely many irreducibles dividing
  $g$. Thus the nonempty Zariski open sets $D(g)$ are exactly the *cofinite* subsets containing $(0)$. In
  particular, every nonempty open set contains $(0)$, so the closure of ${(0)}$ is
  $V((0)) = upright("Spec")(k[t])$: $(0)$ is dense, and $upright("Spec")(k[t])$ is far from Hausdorff.
] <ag-c1-ex-affine-line>

The identity $V(I) = V(sqrt(I))$ shows that $V$ cannot distinguish an ideal from its radical. Remarkably, no
further collapse occurs: primes detect the entire radical.

#theorem("Prime ideals detect radicals")[
  For any ideal $I$ of $R$,
  $ sqrt(I) = inter.big_(p in V(I)) p, $
  where the empty intersection is interpreted as $R$.
] <ag-c1-thm-prime-intersection>

*Proof strategy.* One inclusion is immediate because primes are radical. For the converse, given
$x in.not sqrt(I)$, we apply Zorn's lemma to choose an ideal containing $I$ that is maximal among ideals disjoint
from the powers $S = {1, x, x^2, dots}$, and verify that maximality forces it to be prime.

#proof[
  If $x in sqrt(I)$, then $x^n in I subset.eq p$ for every $p in V(I)$, so primality gives $x in p$; thus
  $sqrt(I) subset.eq inter.big_(p in V(I)) p$. Conversely, suppose $x in.not sqrt(I)$. Then $I$ is disjoint from
  $S = {1, x, x^2, dots}$ (in particular $1 = x^0 in.not I$, so $I$ is proper; in Chapter 2 we will package
  inverting $S$ algebraically as localization). Consider the collection of ideals of $R$ containing $I$ and
  disjoint from $S$. This collection is nonempty (it contains $I$) and closed under unions of chains, so Zorn's
  lemma yields an ideal $p$ containing $I$ that is maximal among ideals disjoint from $S$.

  We verify that $p$ is prime: $1 in.not p$ since $1 in S$, so $p$ is proper. If $a, b in.not p$, then both
  $p + (a)$ and $p + (b)$ strictly contain $p$ and hence meet $S$, giving $x^m in p + (a)$ and
  $x^n in p + (b)$ for some $m, n >= 0$. Multiplying yields $x^(m + n) in p + (a b)$; since
  $x^(m + n) in.not p$, we must have $a b in.not p$. Thus $p in V(I)$ and $x in.not p$, proving
  $x in.not inter.big_(p in V(I)) p$.
]

Combining @ag-c1-prop-zariski-basics and @ag-c1-thm-prime-intersection yields $V(I) = V(J)$ if and only if
$sqrt(I) = sqrt(J)$. Taking $I = (0)$ shows that the intersection of all prime ideals of $R$ is the nilradical
$sqrt((0))$, so $R$ is *reduced* (has no nonzero nilpotents) precisely when its primes intersect to $(0)$. For any
$p in upright("Spec")(R)$, the closure of ${p}$ is $V(p)$, because
$p in V(I) <==> I subset.eq p <==> V(p) subset.eq V(I)$; thus $p$ is the *generic point* of the closed set
$V(p)$. (As an optional forward signpost, in a Noetherian ring the primes minimal over $I$ yield the generic
points of the irreducible components of $V(I)$; see @ag-c5-prop-minimal-primes.)

Quotient rings correspond geometrically to closed subsets of the spectrum.

#theorem("The spectrum of a quotient")[
  For any ideal $I$ of $R$, let $pi : R -> R slash I$ be the quotient map. The map $q |-> pi^(-1)(q)$ is a
  canonical homeomorphism from $upright("Spec")(R slash I)$ onto $V(I)$ equipped with the subspace topology from
  $upright("Spec")(R)$.
] <ag-c1-thm-spectrum-quotient>

*Proof strategy.* Prime ideals of $R slash I$ correspond bijectively via $pi^(-1)$ to prime ideals of $R$
containing $I$, and checking preimages and images on basic opens $D(f)$ shows both the bijection and its inverse
are continuous.

#proof[
  If $q$ is prime in $R slash I$, then $pi^(-1)(q)$ is prime in $R$ by @ag-c1-thm-domain-quotient and contains
  $ker(pi) = I$. Conversely, if $p in V(I)$, then $(R slash I) slash (p slash I) tilde.equiv R slash p$ is a
  domain, so $p slash I$ is prime in $R slash I$. These two maps are mutually inverse bijections onto $V(I)$. For
  any $f in R$ with class $overline(f) = f + I$, a prime $q subset.eq R slash I$ omits $overline(f)$ iff
  $pi^(-1)(q)$ omits $f$, so the bijection identifies $D(overline(f))$ with $D(f) inter V(I)$. Because basic opens
  determine both topologies, this bijection is a homeomorphism.
]

Notice that @ag-c1-thm-spectrum-quotient is purely a statement about *topological spaces*: replacing $I$ by
$sqrt(I)$ produces the same topological subset $V(I) = V(sqrt(I))$ even though $R slash I$ and
$R slash sqrt(I)$ can be non-isomorphic rings. Preserving that distinction requires adding a sheaf of rings in
Chapter 7.

== Two Spectra to Keep in View <ag-c1-sec-examples>

Two concrete examples---one arithmetic, one infinitesimal---illustrate the full power and limitation of
$upright("Spec")(R)$ as a topological space.

#example("The spectrum of the integers")[
  Every nonzero ideal of $ZZ$ has a least positive element $n$; by Euclidean division, the ideal equals $n ZZ$. For
  $n = 0$, $ZZ slash (0) tilde.equiv ZZ$ is a domain; for $n > 1$ composite, $ZZ slash (n)$ has zero divisors;
  and for prime $p$, $ZZ slash p ZZ tilde.equiv FF_p$ is a field. Thus the points of $upright("Spec")(ZZ)$ are the
  generic point $(0)$ and one closed point $(p)$ for each prime integer $p$.

  Closed sets are $upright("Spec")(ZZ) = V((0))$, $emptyset = V(ZZ)$, and finite sets of closed points
  $V((n)) = {(p) : p | n}$ for $n >= 1$. In particular, $V((0)) = upright("Spec")(ZZ)$ makes $(0)$ dense, while
  $V((p)) = {(p)}$ makes every $(p)$ closed.
] <ag-c1-ex-spec-z>

While $upright("Spec")(ZZ)$ enriches classical geometry with arithmetic closed points and a dense generic point,
our second example highlights what topology alone leaves behind.

#example("A one-point spectrum with nilpotents")[
  Let $R = k[epsilon] slash (epsilon^2)$ for a field $k$. Every prime ideal contains the nilpotent element
  $epsilon$, and $R slash (epsilon) tilde.equiv k$ has only the zero prime; hence $upright("Spec")(R)$ consists
  of the single point $(epsilon)$. Its underlying topological space is therefore homeomorphic to the one-point
  space $upright("Spec")(k)$, even though $R$ contains the nonzero nilpotent $epsilon$ while $k$ does not.
  Likewise, in $k[x, y]$, $I = (x^2, x y)$ has radical $(x)$, so $V(I) = V((x))$ is a single affine line even
  though $k[x, y] slash I$ retains a nonzero nilpotent class of $x$ supported at the origin (an embedded phenomenon
  studied in @ag-c5-ex-nonunique).
] <ag-c1-ex-dual-numbers>

#key-idea[
  Passing from tuples in $k^n$ to prime ideals in $upright("Spec")(R)$ gives a Zariski topological space for
  every commutative unital ring, separating generic points ($R slash p$ a domain) from closed points ($R slash m$
  a field). However, $V(I) = V(sqrt(I))$ depends only on the radical of $I$, so topology alone forgets nilpotent
  elements---recovering them requires the localizations and sheaves built in later chapters.
]

In @ag-unit-localization, we invert selected elements of $R$ to localize around a prime or open subset $D(f)$---the
algebraic engine that will attach functions to open sets of $upright("Spec")(R)$.

#reference-note[
  Ideals, radicals, prime/maximal ideals, and the Zariski topology on $upright("Spec")(R)$ follow Stacks Project,
  *Commutative Algebra*, Ch. 10, #("\u{00A7}")#("\u{00A7}")3, 17, 21, 27 (tag `00AO`, version `ed88ff78`), and Vakil, *The Rising Sea*
  (21 October 2025 draft), #("\u{00A7}")#("\u{00A7}")3.2--3.5.
]

== Exercises <ag-c1-sec-exercises>

#exercise("Ideals and points of the integer spectrum (foundational) \u{25C6}")[
  Prove that every ideal of $ZZ$ is $(n)$ for a unique integer $n >= 0$. Deduce that the prime ideals are $(0)$ and
  $(p)$ for prime $p$, identify the maximal ideals, and verify that $(0)$ is a generic point of $upright("Spec") ZZ$.
] <ag-c1-exer-integers>

#exercise("Radicals and closed sets \u{25C6}")[
  Let $I$ be an ideal of $R$. Prove directly that $V(I)=V(sqrt(I))$. Then show that
  $sqrt(I J)=sqrt(I inter J)=sqrt(I) inter sqrt(J)$ for ideals $I,J$.
] <ag-c1-exer-radicals>

#exercise("A prime that is not maximal")[
  For a field $k$, prove that $(x)$ is prime but not maximal in $k[x,y]$. Identify the quotient and explain which
  of the two quotient criteria distinguishes these properties.
] <ag-c1-exer-prime-not-maximal>

#exercise("Basic opens")[
  Prove that $D(f) inter D(g)=D(f g)$ and that $D(f) union D(g)=D((f,g))$. Show that the $D(f)$ form a basis by
  writing the complement of $V(I)$ as a union of basic opens.
] <ag-c1-exer-basic-opens>

#exercise("Nilpotents and the spectrum \u{25C6}")[
  For $R=k[epsilon] slash (epsilon^n)$ with $n >= 2$, determine all prime ideals and show that the underlying
  spectrum is a single point. Explain why the nilpotent structure is not captured by this topological space.
] <ag-c1-exer-nilpotent-spectrum>
