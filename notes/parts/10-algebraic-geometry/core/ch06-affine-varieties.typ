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
  remark,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Affine Algebraic Sets and the Nullstellensatz <ag-unit-affine>

In Chapter 1, we replaced point coordinates with prime ideals of a ring $R$ in order to avoid requiring an
algebraically closed ground field. Now let us turn back to classical geometry inside $k^n$: given a collection
of polynomials $S subset.eq k[x_1, dots, x_n]$ over a field $k$, when does the system $f(a) = 0$ ($f in S$) have
a common solution $a in k^n$, and which polynomials vanish on every common solution of $S$?

Already over $RR$, the polynomial $x^2 + 1$ has no real roots even though $(x^2 + 1) != RR[x]$; and over any
field, $x$ vanishes at every root of $x^2 = 0$ without belonging to $(x^2)$. Fixing an *algebraically closed*
field $k$ restores a clean dictionary between zero sets in $k^n$ and radical ideals of $k[x_1, dots, x_n]$,
turning polynomial maps $X -> Y$ into ring homomorphisms in the reverse direction. Throughout this chapter,
fix an algebraically closed field $k$; every classical point set below lies in $k^n$ over this field.

#prerequisites[
  - *Formal Part IV Core:* Polynomial rings $k[x_1, dots, x_n]$, field extensions, and $k$-algebra homomorphisms,
    from #part-ref(<co3-unit-rings>, [Part IV, Chapter 2]).
  - *Formal Part X Core:* Radical, prime, and maximal ideals and $upright("Spec")(R)$ (@ag-c1-def-radical,
    @ag-c1-def-prime-maximal, @ag-c1-def-spectrum); localization $R_f$ (@ag-c2-def-localization); Hilbert's basis
    theorem (@ag-c3-thm-hilbert); and integral extensions (@ag-c5-def-integral, @ag-c5-thm-det-trick).
  - *Informal intuition (for motivation only):* Curves and surfaces cut out by polynomial equations in $RR^2$ or
    $CC^2$, and coordinate changes such as parameterizing a parabola.
]

#reading-guide((
  (
    [Affine algebraic sets and the Zariski topology],
    [Stacks Project, *Varieties*, Ch. 33, #("\u{00A7}")3, Tag 0209; *Commutative Algebra*, Ch. 10, #("\u{00A7}")34, Tag 00AO; Vakil, *The Rising Sea* (21 October 2025), #("\u{00A7}")#("\u{00A7}")3.2--3.3],
    [@ag-c6-def-affine],
  ),
  (
    [Weak Nullstellensatz and maximal ideals],
    [Stacks Project, Ch. 10, #("\u{00A7}")34, Tag 00AO; Vakil, #("\u{00A7}")#("\u{00A7}")3.3--3.5],
    [@ag-c6-thm-weak],
  ),
  (
    [Strong Nullstellensatz and radical ideals],
    [Stacks Project, Ch. 10, #("\u{00A7}")#("\u{00A7}")34--35, Tag 00AO; Vakil, #("\u{00A7}")#("\u{00A7}")3.4--3.5],
    [@ag-c6-thm-strong],
  ),
  (
    [Coordinate rings and polynomial maps],
    [Stacks Project, *Varieties*, Ch. 33, #("\u{00A7}")#("\u{00A7}")3--4, Tag 0209; Vakil, #("\u{00A7}")#("\u{00A7}")3.2--3.5],
    [@ag-c6-def-map],
  ),
))

== Algebraic Sets and Their Functions <ag-c6-sec-closed>

By Hilbert's basis theorem (@ag-c3-thm-hilbert), every ideal in $k[x_1, dots, x_n]$ has finitely many generators,
so the common zero locus of *any* collection of polynomials $S$ equals the zero locus of finitely many
equations $f_1 = dots = f_r = 0$. Comparing subsets of $k^n$ with ideals of polynomials leads to the two
fundamental operations $V(-)$ and $I(-)$.

#definition("Affine algebraic set, vanishing ideal, and coordinate ring")[
  Let $S$ be a set of polynomials in $k[x_1, dots, x_n]$. Its common zero set is
  $ V(S) = {a in k^n : forall f in S, f(a) = 0}. $
  A subset $Z subset.eq k^n$ is an *affine algebraic set* if $exists S subset.eq k[x_1, dots, x_n], Z = V(S)$.
  The *Zariski topology* on $k^n$ is the topology whose closed sets are exactly these algebraic sets.

  For $X subset.eq k^n$, its *vanishing ideal* is
  $ I(X) = {f in k[x_1, dots, x_n] : forall a in X, f(a) = 0}. $
  If $X$ is algebraic, its *coordinate ring* is
  $ k[X] = k[x_1, dots, x_n] slash I(X). $
] <ag-c6-def-affine>

Notice two immediate facts. First, for any field $k$, $V(I(X))$ is the Zariski closure of $X subset.eq k^n$
(so $X = V(I(X))$ precisely when $X$ is closed), and $I(X)$ is always a radical ideal because $f^N (a) = 0$ in a
field forces $f(a) = 0$. Thus $sqrt(J) subset.eq I(V(J))$ holds unconditionally; proving the reverse
inclusion $I(V(J)) subset.eq sqrt(J)$ requires algebraic closure of $k$ and is the heart of the
Nullstellensatz.

#example("A line, a reducible union, and a double point")[
  + The line $V(y)$ in $k^2$ has coordinate ring $k[x, y] slash (y) tilde.equiv k[t]$ via $x |-> t$.
  + The set $V(x y)$ is the union of the two coordinate axes $V(x) union V(y)$ and is reducible; its coordinate
    ring $k[x, y] slash (x y)$ has nonzero zero divisors $[x]$ and $[y]$.
  + In $k^2$, $J = (x^2, y)$ is not radical ($x in.not J$), yet $V(J) = {(0, 0)}$ and $I(V(J)) = (x, y) = sqrt(J)$.
    Passing to classical zero sets erases the multiplicity recorded by $x^2 = 0$.
] <ag-c6-ex-axes>

Since $I(X)$ is always radical, $k[X]$ is a reduced finitely generated $k$-algebra of polynomial functions on
$X$. To show that $V$ and $I$ give inverse bijections between radical ideals and Zariski closed subsets of
$k^n$, we first show that every maximal ideal of $k[x_1, dots, x_n]$ comes from a single point of $k^n$.

== The Weak Nullstellensatz <ag-c6-sec-weak>

Why must a maximal ideal $m subset.eq k[x_1, dots, x_n]$ correspond to a point $a in k^n$? The quotient
$L = k[x_1, dots, x_n] slash m$ is a field generated as a $k$-algebra by the images of $x_1, dots, x_n$. If we
can prove that $L$ is a *finite* algebraic extension of $k$, then algebraic closure of $k$ forces $L = k$.

#recall("Integral extensions and the determinant trick")[
  By @ag-c5-def-integral and @ag-c5-thm-det-trick, an element $b$ is integral over $A$ iff it satisfies a monic
  polynomial over $A$; if $B$ is a finitely generated $A$-module, every element of $B$ is integral over $A$.
]

Crucially, Zariski's lemma below holds over an *arbitrary* field $k$---algebraic closure enters only afterwards.

#lemma("Zariski\u{2019}s lemma")[
  Let $L$ be a field that is finitely generated as a $k$-algebra, where $k$ is any field. Then $L$ is a finite
  algebraic extension of $k$.
] <ag-c6-lem-zariski>

*Proof strategy.* Pick a maximal algebraically independent subset $t_1, dots, t_r$ among the generators of $L$.
Clearing denominators from monic equations for the remaining generators makes $L$ integral over a localized
polynomial ring $A = k[t_1, dots, t_r][1 slash g]$; if $r > 0$, integrality forces $A$ to be a field, which
contradicts the existence of infinitely many primes in $k[t_1]$ not dividing $g$.

#proof[
  Write $L = k[a_1, dots, a_n]$ and choose a maximal algebraically independent subcollection $t_1, dots, t_r$
  among the generators. Every remaining generator $b_j$ is algebraic over $K = k(t_1, dots, t_r)$. Clearing the
  finitely many denominators in monic equations for the $b_j$, choose a nonzero $g in A_0 = k[t_1, dots, t_r]$
  such that each $b_j$ is integral over $A = A_0 [1 slash g]$. Since $L$ is a field and is generated by these
  elements, $L = A[b_1, dots, b_m]$: adjoining $1 slash g$ changes nothing because $1 slash g in L$. Thus $L$
  is integral over $A$.

  If a field $L$ is integral over a subring $A$, then $A$ is a field: for $0 != a in A$, the element $a^(-1)$ is
  integral over $A$, and multiplying a monic equation $(a^(-1))^d + c_(d-1)(a^(-1))^(d-1) + dots + c_0 = 0$ by
  $a^(d-1)$ expresses $a^(-1) = -(c_(d-1) + c_(d-2) a + dots + c_0 a^(d-1)) in A$. If $r > 0$, however,
  $A = A_0 [1 slash g]$ is not a field. Every polynomial $h(t_1)$ that is irreducible in $k[t_1]$ is prime in
  $A_0$, since $A_0 slash (h) tilde.equiv (k[t_1] slash (h))[t_2, dots, t_r]$ is a domain; the linear
  polynomials $t_1 - c$ are included when $k$ is infinite. Only finitely many distinct such factors can divide
  $g$, since their total degree in $t_1$ is bounded by $deg_(t_1)(g)$. Thus, if $k$ is infinite choose $c in k$
  with $t_1 - c$ not dividing $g$, and if $k$ is finite choose an irreducible $h(t_1)$ not dividing $g$ (there
  are infinitely many irreducibles in $k[t_1]$). Call this chosen prime element $h$. It remains a nonunit in
  $A$: if it were a unit, then $h a = g^N$ for some $a in A_0$ and $N >= 0$, forcing the prime $h$ to divide
  $g$, a contradiction. Thus $A$ is not a field, so $r = 0$: all generators are algebraic over $k$, and
  finitely many algebraic generators form a finite extension.
]

Specializing @ag-c6-lem-zariski to $L = k[x_1, dots, x_n] slash m$ when $k$ is algebraically closed produces a
point $a in k^n$ immediately.

#theorem("Weak Nullstellensatz and maximal ideals")[
  Let $k$ be algebraically closed. Every proper ideal $J$ of $k[x_1, dots, x_n]$ has a common zero in $k^n$,
  and maximal ideals correspond bijectively to points of $k^n$:
  $
    J subset.neq k[x_1, dots, x_n] &==> V(J) != emptyset, \
    m subset.eq k[x_1, dots, x_n] "maximal" &<==> exists! a in k^n, quad m = (x_1 - a_1, dots, x_n - a_n).
  $
] <ag-c6-thm-weak>

#proof[
  A proper ideal lies in a maximal ideal $m$. The quotient $L = k[x_1, dots, x_n] slash m$ is a field and a
  finitely generated $k$-algebra, so @ag-c6-lem-zariski makes it finite algebraic over $k$. Since $k$ is
  algebraically closed, the structure map identifies $L$ with $k$. If $a_i$ is the image of $x_i$ in this
  quotient, the quotient map is evaluation at $a = (a_1, dots, a_n)$; hence
  $m = (x_1 - a_1, dots, x_n - a_n)$. In particular, every polynomial in $J subset.eq m$ vanishes at $a$,
  proving the common-zero assertion.

  Conversely, evaluation at any $a in k^n$ is a surjective $k$-algebra map to $k$, with kernel
  $(x_1 - a_1, dots, x_n - a_n)$, which is therefore maximal. Its quotient images recover the coordinates, so
  distinct points give distinct maximal ideals.
]

== The Strong Nullstellensatz <ag-c6-sec-strong>

@ag-c6-thm-weak extracts points from proper ideals, leaving open which polynomials vanish on $V(J)$.
Adjoining one extra variable $y$ (Rabinowitsch's trick) turns the vanishing condition $f in I(V(J))$ into the
emptiness of $V(J, 1 - y f)$ in $k^(n+1)$, reducing @ag-c6-thm-strong directly to @ag-c6-thm-weak.

#theorem("Strong Nullstellensatz")[
  Let $k$ be algebraically closed and $J$ an ideal of $k[x_1, dots, x_n]$. Then
  $ I(V(J)) = sqrt(J). $
] <ag-c6-thm-strong>

*Proof strategy.* One inclusion $sqrt(J) subset.eq I(V(J))$ is immediate. For the converse, suppose
$f in I(V(J))$ is nonzero; then $(J, 1 - y f)$ has no common zeros in $k^(n+1)$, so @ag-c6-thm-weak makes it
the unit ideal. Setting $y = 1 slash f$ in the localized ring $k[x_1, dots, x_n]_f$ forces $1 in J R_f$, which
clears to $f^N in J$.

#proof[
  If $f in sqrt(J)$, then $f^N in J$ for some $N >= 1$, so $f$ vanishes at every common zero of $J$. This proves
  $sqrt(J) subset.eq I(V(J))$.

  Conversely, suppose $f in I(V(J))$. If $f = 0$, the claim is immediate. Otherwise consider the ideal
  $(J, 1 - y f)$ in $k[x_1, dots, x_n, y]$. It cannot be proper: if it were, @ag-c6-thm-weak would give a common
  zero $(a, b) in k^(n+1)$, with every element of $J$ vanishing at $a$ and $1 - b f(a) = 0$. The assumption
  $f in I(V(J))$ forces $f(a) = 0$, contradicting $1 - b dot 0 = 0$. Thus $(J, 1 - y f) = (1)$. Write
  $ 1 = g_0 (x, y)(1 - y f) + sum_(i=1)^r g_i (x, y) h_i (x) $
  with $h_i in J$. Mapping into the localization $k[x_1, dots, x_n]_f$ by substituting $y |-> 1 slash f$ kills
  the first term and leaves $1 = sum_(i=1)^r g_i (x, 1 slash f) h_i (x)$. Clearing the highest power $f^N$ in
  the denominators yields $f^N in J$, proving $f in sqrt(J)$.
]

#example("Rabinowitsch\u{2019}s trick on a concrete ideal")[
  In $k[x, y]$, take $J = (x^2, y)$. We saw in @ag-c6-ex-axes that $x in I(V(J))$. Indeed, in $k[x, y, z]$ the
  polynomial identity $1 = (1 + z x)(1 - z x) + z^2 dot x^2$ places $1$ in $(x^2, y, 1 - z x)$; substituting
  $z = 1 slash x$ and clearing $x^2$ returns $x^2 in J$.
] <ag-c6-ex-rabinowitsch>

Together with @ag-c6-def-affine, the Strong Nullstellensatz pairs two complementary round-trip identities---one
starting from an ideal $J subset.eq k[x_1, dots, x_n]$ (whose zero locus $V(J)$ is automatically Zariski closed
over any field, while the radical identity $I(V(J)) = sqrt(J)$ requires $k$ algebraically closed) and the other
starting from an arbitrary subset $X subset.eq k^n$ (valid over any field $k$):
$ I(V(J)) = sqrt(J) quad "and" quad V(I(X)) = overline(X), $
where $overline(X)$ is the Zariski closure of $X$. Turning these into the exact recovery identities
$I(V(J)) = sqrt(J)$ and $V(I(X)) = X$ requires distinct hypotheses.

#remark("What the Nullstellensatz does not say")[
  The identity $I(V(J)) = sqrt(J)$ in @ag-c6-thm-strong takes an arbitrary ideal $J$ and requires $k$ to be
  algebraically closed: over $k = RR$, the proper ideal $(x^2 + 1) subset RR[x]$ has empty zero set
  $V(x^2 + 1) = emptyset$, so $I(V(x^2 + 1)) = RR[x] != sqrt((x^2 + 1)) = (x^2 + 1)$. By contrast, the
  closure formula $V(I(X)) = overline(X)$ holds over *every* field; Zariski closedness is what decides whether
  it recovers $X$ itself ($V(I(X)) = X$). For instance, in the affine line $A^1_k = k$ over any infinite field,
  removing one point leaves a nonclosed subset $X = k without {0}$ whose vanishing ideal is still $(0)$, so
  $V(I(X)) = k = overline(X) != X$. Even over algebraically closed fields, $I(V(J)) = sqrt(J)$ forgets
  nilpotent multiplicity, collapsing $(x)$ and $(x^2)$ in $k[x]$ onto the same zero set ${0}$.
] <ag-c6-rem-scope>

== Irreducible Sets and Contravariance <ag-c6-sec-maps>

Recall from Part V that a topological space $X$ is *irreducible* if $X != emptyset$ and it cannot be written as
$X = Y union Z$ with $Y, Z$ proper closed subsets. Under the Strong Nullstellensatz, irreducible closed subsets
correspond exactly to prime ideals.

#theorem("Irreducibility and prime ideals")[
  Let $X$ be an affine algebraic set in $k^n$, with $k$ algebraically closed. Then $X$ is irreducible as a
  topological space if and only if $I(X)$ is a prime ideal. The prime ideals of $k[X]$ correspond to
  irreducible closed subsets of $X$. In the spectrum $upright("Spec")(k[X])$ (equipped with its scheme structure
  in Chapter 7), a prime $p$ is the generic point of the irreducible closed subset $V(p)$; it need not be a
  $k$-valued classical point.
] <ag-c6-thm-prime>

*Proof strategy.* Translate a decomposition $X = Y union Z$ into an ideal intersection $I(X) = I(Y) inter I(Z)$
via the bijection of @ag-c6-thm-strong, and test primality directly on witness polynomials vanishing on $Y$ or
$Z$ alone.

#proof[
  Note first that $X = emptyset$ iff $I(X) = k[x_1, dots, x_n]$, which is neither irreducible nor prime. Now
  assume $X != emptyset$. If $I(X)$ is not prime, choose $f, g in.not I(X)$ with $f g in I(X)$. Then
  $X = (X inter V(f)) union (X inter V(g))$, and both pieces are proper closed subsets, so $X$ is reducible.
  Conversely, if $X = Y union Z$ with $Y, Z$ proper closed subsets of $X$, then $I(X) = I(Y) inter I(Z)$ and
  both $I(Y)$ and $I(Z)$ strictly contain $I(X)$ (since $V(I(Y)) = Y != X$). Choose $f in I(Y) without I(X)$
  and $g in I(Z) without I(X)$; then $f g in I(Y) inter I(Z) = I(X)$, so $I(X)$ is not prime. The strong
  Nullstellensatz identifies radical ideals of $k[X]$ with closed subsets of $X$, restricting to prime ideals
  and irreducible closed subsets. In $upright("Spec")(k[X])$, a prime $p$ is itself a point whose closure is
  $V(p)$, giving a generic point even when it is not a closed $k$-point.
]

Terminology varies across texts: some authors use *variety* for any algebraic set, while others require
irreducibility. Here *algebraic set* permits reducible sets and *irreducible variety* requires irreducibility;
thus $V(x y)$ is an algebraic set rather than an irreducible variety, matching the zero divisors in
$k[x, y] slash (x y)$.

Finally, how do morphisms between affine algebraic sets correspond to ring homomorphisms between their
coordinate rings? Evaluating a polynomial function $h$ on $Y$ along a map $phi : X -> Y$ reverses direction to
give a $k$-algebra map $phi^* : k[Y] -> k[X]$.

#definition("Polynomial map and pullback")[
  Let $X subset.eq k^m$ and $Y subset.eq k^n$ be affine algebraic sets. A *polynomial map* $phi : X -> Y$ is
  given by coordinate polynomials $q_1, dots, q_n in k[x_1, dots, x_m]$ such that
  $phi(a) = (q_1 (a), dots, q_n (a))$ belongs to $Y$ for every $a in X$. Substitution defines a $k$-algebra
  homomorphism
  $
    phi^* : k[Y] & -> k[X], \
    [h] & |-> [h(q_1, dots, q_n)].
  $
] <ag-c6-def-map>

#proposition("Polynomial maps induce contravariant ring maps")[
  With the hypotheses and notation of @ag-c6-def-map, substitution defines a well-defined unital $k$-algebra
  homomorphism $phi^* : k[Y] -> k[X]$. For composable polynomial maps $phi : X -> Y$ and $psi : Y -> Z$, it
  satisfies $(psi compose phi)^* = phi^* compose psi^*$, and the identity map pulls back to the identity.
] <ag-c6-prop-pullback>

#proof[
  If $h in I(Y)$, then $h(q_1 (a), dots, q_n (a)) = 0$ for every $a in X$. Hence substitution takes $I(Y)$ into
  $I(X)$ and descends to the quotient rings. It preserves addition, multiplication, and the identity, so the
  induced map is a unital $k$-algebra homomorphism. Substituting the coordinate polynomials in succession is
  the same as substituting those of the composite map, which gives the stated composition rule; the identity
  coordinate tuple pulls back identically. Thus coordinate rings reverse the direction of polynomial maps.
]

#example("The parabola is an affine line")[
  Let $C = V(y - x^2) subset.eq k^2$. The map $phi : A^1 (k) -> C$, $t |-> (t, t^2)$, is polynomial. On
  coordinate rings it induces
  $
    phi^* : k[C] = k[x, y] slash (y - x^2) & -> k[t], \
    [x] & |-> t, \
    [y] & |-> t^2.
  $
  The relation $y - x^2$ maps to zero, so this is well-defined; the inverse homomorphism sends $t$ to $[x]$,
  corresponding to the projection $(x, y) |-> x$. Thus $k[C] tilde.equiv k[t]$, so the parabola $C$ is
  isomorphic to $A^1 (k)$ even though it is curved in $k^2$.
] <ag-c6-ex-parabola>

#key-idea[
  Over an algebraically closed field $k$, Hilbert's Nullstellensatz sets up a complete contravariant dictionary
  between classical geometry in $k^n$ and reduced finitely generated $k$-algebras: maximal ideals correspond to
  points, radical ideals to algebraic sets, prime ideals to irreducible varieties, and polynomial maps $X -> Y$
  to unital $k$-algebra maps $k[Y] -> k[X]$. Because $I(V(J)) = sqrt(J)$ discards nilpotents and $k$ must be
  algebraically closed, extending geometry to arbitrary rings and infinitesimal tangency requires the sheaves and
  schemes of @ag-unit-schemes.
]

#reference-note[
  The Nullstellensatz discussion is aligned with Stacks Project, *Commutative Algebra*, Ch. 10, #("\u{00A7}")#("\u{00A7}")34--35, Tag
  00AO, and the classical variety/map language with *Varieties*, Ch. 33, #("\u{00A7}")#("\u{00A7}")3--4, Tag 0209; both local Stacks
  PDFs are version `ed88ff78` (compiled 14 July 2026), including
  `textbook/part10/Stacks-Project-Ch33-Varieties.pdf`. Vakil, *The Rising Sea*, official author
  notes, 21 October 2025, #("\u{00A7}")#("\u{00A7}")3.2--3.5 is a complementary narrative reference.
]

== Exercises <ag-c6-sec-exercises>

#exercise("(foundational) Compute a vanishing ideal")[
  For $X=V(y) subset.eq k^2$, prove directly that $I(X)=(y)$ and identify $k[X]$. Explain where the infinitude
  of the algebraically closed field is used, if at all.
] <ag-c6-ex-foundational>

#exercise("\u{25C6} A finite-point algebraic set")[
  Let $a_1, dots, a_r$ be distinct elements of $k$. Prove that the vanishing ideal of
  $X={(a_1,0), dots, (a_r,0)} subset.eq k^2$ is $(y, product_(i=1)^r (x-a_i))$ and determine $k[X]$ up to
  isomorphism.
] <ag-c6-ex-finite>

#exercise("Radicals and zero sets")[
  In $k[x,y]$, compare $I(V(x^2,y))$ with $(x^2,y)$ and with its radical. Explain why the equality in
  @ag-c6-thm-strong is consistent with the fact that $V(x^2,y)$ is a single point.
] <ag-c6-ex-radical>

#exercise("\u{25C6} Prime ideals and components")[
  Prove $(x y)=(x) inter (y)$ in $k[x,y]$, and use this equality to identify the irreducible components of
  $V(x y)$. State which prime ideals of $k[x,y] slash (x y)$ correspond to the two components.
] <ag-c6-ex-components>

#exercise("Maps reverse direction")[
  Let $phi:A^1 (k) -> A^1 (k)$ be the polynomial map $t |-> t^3+t$. Write its pullback on coordinate rings. If
  $psi:A^1 (k) -> A^1 (k)$ is $t |-> t^2$, compute $(phi compose psi)^*$ and compare it with $psi^* compose phi^*$.
] <ag-c6-ex-contravariance>