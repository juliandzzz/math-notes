#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  lean-source,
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
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Prime Splitting in Number Fields <ant4-unit04>

Inside the ordinary integers $ZZ$, $2, 3, 5$ are prime. Yet inside the Gaussian integers $ZZ[i] = O_(QQ(i))$,
only $3$ stays prime: $2 = -i (1 + i)^2$ becomes a unit times a square, while $5 = (2 + i)(2 - i)$ splits
into two distinct prime factors. How does a prime ideal $p$ of $O_K$ break up inside a larger ring of
integers $O_L$, what constrains the exponents $e_i$ and residue-field degrees $f_i$ of its prime factors,
and when can we read off the entire prime factorization just by factoring a single defining polynomial
modulo $p$?

Even better, when $L slash K$ is a Galois extension, the symmetry group $"Gal"(L slash K)$ acts transitively on the
primes above $p$, forcing all $e_i$ and $f_i$ to be equal and isolating a canonical *Frobenius element* at
every unramified prime. Throughout this chapter, $L slash K$ is a finite extension of number fields with rings of
integers $O_L$ and $O_K$.

#prerequisites[
  - *Formal Part IV Core:* Finite Galois extensions, Galois groups, and the Fundamental Theorem of Galois
    Theory, from #part-ref(<ext3B-def-galois>, [Part IV, Chapter 4]),
    #part-ref(<ext3B-def-galois-group>, [Galois groups]), and
    #part-ref(<ext3B-thm-ftgt>, [the Fundamental Theorem]).
  - *Formal Part X Core:* Field discriminants and the non-reduced discriminant test
    (@ant2-thm-ramification-discriminant), unique prime-ideal factorization and ideal norms in Dedekind
    domains (@ant3-thm-ideal-factorization, @ant3-prop-norm-multiplicative), and local fields with
    $K times.o_(QQ) QQ_p tilde.equiv product_(P | p) K_P$ and $[L_P : K_p] = e f$ (@ant6-thm-local-degree,
    @ant6-thm-global-local-decomposition).
  - *Informal intuition (for motivation only):* Factoring integers in $ZZ[i]$ and reducing polynomials modulo a
    prime $p$.
]

#reading-guide((
  (
    [Prime-ideal factorization and degree identity],
    [Milne, *Algebraic Number Theory* (v3.08, 2020), Ch. 3, Thm. 3.34, p. 60],
    [#("\u{00A7}")1],
  ),
  (
    [Decomposition, inertia, and Frobenius elements],
    [Milne, ANT, Ch. 8, Props. 8.10--8.11, pp. 140--141; Frobenius section, pp. 141--143],
    [#("\u{00A7}")2],
  ),
  (
    [Dedekind's polynomial criterion and discriminant test],
    [Milne, ANT, Ch. 3, Thm. 3.7, pp. 50--52; Thm. 3.35, p. 61],
    [#("\u{00A7}")#("\u{00A7}")3--4],
  ),
))

== Factorization, Ramification, and Residue Degree <ant4-prime-factorization>

Given any nonzero prime ideal $p$ of $O_K$, its extension $p O_L$ is a nonzero proper ideal of the Dedekind
domain $O_L$ (proper because $O_L$ is integral over $O_K$, by @ag-c5-thm-going-up). Applying
@ant3-thm-ideal-factorization produces a unique list of prime factors $P_i$ with multiplicities $e_i$ and
finite residue-field degrees $f_i$.

#definition("Prime-ideal factorization data")[
  Let $L slash K$ be a finite extension of number fields, with rings of integers $O_L$ and $O_K$, and let $p$ be a
  nonzero prime ideal of $O_K$. The factorization in the Dedekind domain $O_L$ is
  $ p O_L = P_1^(e_1) dots P_g^(e_g), $
  with distinct nonzero prime ideals $P_i$ of $O_L$. The positive exponent $e_i$ is the *ramification index*
  of $P_i$ over $p$. The integer $f_i = [O_L slash P_i : O_K slash p]$ is its *residue degree*. The norm
  identity is $N(P_i) = N(p)^(f_i)$ (when $K = QQ$ and $p = (ell)$, $O_K slash p tilde.equiv FF_ell$ and
  $N(P_i) = ell^(f_i)$).
] <ant4-def-factorization-data>

Why must the invariants $e_i$ and $f_i$ always add up via $sum_(i=1)^g e_i f_i = [L : K]$? Measuring the
dimension of $O_L slash p O_L$ over $O_K slash p$---or summing the local degrees from Chapter 12
(@ant6-thm-local-degree and @ant6-thm-global-local-decomposition)---gives the exact identity, with no Galois
assumption needed.

#theorem("Degree identity for prime factorization")[
  For every finite extension of number fields $L slash K$ and every nonzero prime ideal $p$ of $O_K$, with notation
  as above,
  $ sum_(i=1)^g e_i f_i = [L : K]. $
] <ant4-thm-degree-identity>

*Proof strategy.* Localize at $p$ (or complete at $p$) so $O_L slash p O_L$ splits by the Chinese remainder
theorem as $product_(i=1)^g O_L slash P_i^(e_i)$; filter each factor by powers of $P_i$ to get $O_K slash p$-dimension
$e_i f_i$, matching the rank $[L : K]$ of the localized module $(O_L)_p$ over the DVR $(O_K)_p$.

#proof-sketch[
  Localizing at $p$ turns $O_(K, p)$ into a discrete valuation ring (@ant3-lem-local-dvr), over which the
  finitely generated torsion-free module $(O_K without p)^(-1) O_L$ is free of rank $[L : K]$. Modulo $p$,
  this quotient $(O_L) slash p O_L$ therefore has dimension $[L : K]$ over $k = O_K slash p$. By the Chinese
  remainder theorem, $O_L slash p O_L tilde.equiv product_(i=1)^g O_L slash P_i^(e_i)$, and filtering each
  factor by $P_i^j slash P_i^(j+1) tilde.equiv O_L slash P_i$ yields $k$-dimension $e_i f_i$ (equivalently,
  for $K = QQ$, summing $[L_(P_i) : QQ_p] = e_i f_i$ via @ant6-thm-local-degree and
  @ant6-thm-global-local-decomposition). The omitted freeness/localization verification over arbitrary
  Dedekind bases is proved in Milne, *Algebraic Number Theory*, Course Notes v3.08, Ch. 3, Thm. 3.34, p. 60.
]

#definition("Split, inert, and ramified primes")[
  In a quadratic extension $L slash K$, a prime $p$ is *split* if $p O_L$ is a product of two distinct prime
  ideals, *inert* if $p O_L$ remains prime, and *ramified* if $p O_L = P^2$ for one prime ideal $P$. More
  generally, in any finite extension $L slash K$ with $p O_L = P_1^(e_1) dots P_g^(e_g)$, a prime $p$
  *ramifies* if some $e_i >= 2$ and is *unramified* if every $e_i = 1$:
  $
    p "ramifies in" L &<==> exists i in {1, dots, g}, quad e_i >= 2, \
    p "is unramified in" L &<==> forall i in {1, dots, g}, quad e_i = 1
  $
  The Chinese remainder theorem gives $O_L slash p O_L tilde.equiv product_i O_L slash P_i^(e_i)$. Each factor
  is reduced exactly when $e_i = 1$, so $p$ ramifies precisely when $O_L slash p O_L$ is not reduced. For
  $K = QQ$ this is the criterion in @ant2-thm-ramification-discriminant.
] <ant4-def-split-inert-ramified>

Notice why the quadratic trichotomy works: when $[L : K] = 2$, $sum e_i f_i = 2$ allows only $(g, e, f) = (2, 1, 1)$,
$(1, 1, 2)$, or $(1, 2, 1)$. In degree $>= 3$, however, a prime can simultaneously factor and ramify---or factor
into primes of *different* residue degrees when $L slash K$ is not Galois!

#example("Gaussian primes and non-Galois asymmetry")[
  + In $ZZ[i] = O_(QQ(i))$ ($[QQ(i) : QQ] = 2$): $(2) = (1 + i)^2$ is ramified ($g = 1, e = 2, f = 1$),
    $(3)$ stays prime and is inert ($g = 1, e = 1, f = 2$), and $(5) = (2 + i)(2 - i)$ splits ($g = 2, e = 1,$
    $f = 1$).
  + In the non-Galois cubic field $K = QQ(root(3, 2))$ ($O_K = ZZ[root(3, 2)]$), reducing $X^3 - 2$ mod $5$
    gives $(X - 3)(X^2 + 3 X + 4)$, which produces $5 O_K = P_1 P_2$ with $(e_1, f_1) = (1, 1)$ and
    $(e_2, f_2) = (1, 2)$ ($1 + 2 = 3$). Here the residue degrees are unequal because $K slash QQ$ is not Galois.
] <ant4-ex-quad-cubic-split>

== Decomposition, Inertia, and Frobenius <ant4-galois-primes>

Building on #part-ref(<ext3B-def-galois-group>, [Part IV, Chapter 4's Galois-group definition]) and
#part-ref(<ext3B-def-galois>, [Part IV, Chapter 4's Galois-extension definition]), every
$sigma in "Gal"(L slash K)$ fixes $K$ and preserves algebraic integers, so $sigma(O_L) = O_L$ and $sigma$ permutes
the prime ideals of $O_L$ lying above $p$. Isolating the stabilizer of a chosen prime $P$ and the kernel of
its residue action produces the decomposition and inertia groups below.

#recall("Galois extensions and transitive action")[
  By #part-ref(<ext3B-thm-ftgt>, [Part IV, Chapter 4]), a finite extension $L slash K$ of characteristic-$0$
  fields is Galois iff it is normal, with $|"Gal"(L slash K)| = [L : K]$. Moreover, in any finite extension of
  Dedekind rings $O_K subset.eq O_L$ with $L slash K$ Galois, $"Gal"(L slash K)$ acts transitively on the primes $P$
  above $p$ (if $P' != sigma(P)$ for all $sigma$, Chinese remainder picks $x in P'$ outside every $sigma(P)$,
  making $N_(L slash K) (x) in P' inter O_K = p subset.eq P$, contradiction).
]

#definition("Decomposition and inertia groups")[
  Suppose $L slash K$ is a finite Galois extension of number fields, and choose a prime ideal $P$ of $O_L$ above
  $p$ of $O_K$. Its *decomposition group* and *inertia group* (the kernel of its action on the residue
  field $k(P) = O_L slash P$) are
  $
    D(P slash p) &= {sigma in "Gal"(L slash K) : sigma(P) = P}, \
    I(P slash p) &= {sigma in D(P slash p) : forall x in O_L, sigma(x) - x in P}.
  $
  The residue field extension $k(P) slash (O_K slash p)$ is finite Galois, and the residue action gives the
  natural surjection $D(P slash p) -> "Gal"(k(P) slash (O_K slash p))$ with kernel $I(P slash p)$.
] <ant4-def-decomposition-inertia>

The decomposition group bridges global Galois theory with the local fields of Chapter 12: every
$sigma in D(P slash p)$ preserves $P$, hence preserves the valuation $v_P$ and extends continuously to an
automorphism of the completion $L_P$ over $K_p$.

#proposition("Decomposition groups and completions")[
  Let $L slash K$ be a finite Galois extension of number fields and $P | p$ a prime. The decomposition group
  $D(P slash p)$ is naturally identified with the Galois group $"Gal"(L_P slash K_p)$ of the corresponding extension
  of completions. The inertia group $I(P slash p)$ is the kernel of its action on the residue field, and the
  quotient $D(P slash p) slash I(P slash p)$ is the Galois group of the residue-field extension.
] <ant4-prop-decomp-completion>

#proof-sketch[
  Continuity with respect to $abs(-)_P$ extends each $sigma in D(P slash p)$ uniquely to $L_P$, giving an injection
  $D(P slash p) arrow.hook "Gal"(L_P slash K_p)$. Surjectivity and the surjection $D(P slash p) -> "Gal"(k(P) slash
  (O_K slash p))$ (comparing cardinalities via the primitive element of $k(P)$ and Hensel's lemma) are proved
  in Milne, *Algebraic Number Theory*, Course Notes v3.08, Ch. 8, Props. 8.10--8.11, pp. 140--141.
]

When $p$ is unramified, the inertia group $I(P slash p)$ shrinks to the identity, making
$D(P slash p) -> "Gal"(k(P) slash (O_K slash p))$ an isomorphism! Since the Galois group of a finite field
extension over $FF_q$ is cyclic and canonically generated by the $q$-th power Frobenius map, it pulls back to
a distinguished element of $"Gal"(L slash K)$.

#definition("Frobenius at an unramified prime")[
  Let $L slash K$ be a finite Galois extension of number fields and let $p$ be unramified in $L$. For a prime $P$
  above $p$, the *Frobenius element* $"Frob"_(P slash p)$ is the unique element of $D(P slash p)$ acting on
  $O_L slash P$ by $x |-> x^q$ ($q = |O_K slash p|$):
  $ exists! sigma in D(P slash p), forall x in O_L, quad sigma(x) - x^q in P. $
  The Frobenius conjugacy class is independent of the choice of $P$ above $p$. Frobenius is defined here only
  for unramified primes; at a ramified prime the residue action does not specify a unique element of the
  decomposition group.
] <ant4-def-frobenius>

Why does $"Frob"_(P slash p)$ exist and why is it unique when $p$ is unramified? As proved in
@ant4-thm-galois-prime-decomposition below, transitivity of $"Gal"(L slash K)$ on the $g$ primes above
$p$ together with the degree identity $g e f = [L : K]$ yields $|D(P slash p)| = e f$, and the surjection
$D(P slash p) -> "Gal"(k(P) slash (O_K slash p))$ onto a Galois group of order $f$ with kernel $I(P slash p)$
then forces $|I(P slash p)| = e$. When $e = 1$, $I(P slash p) = {1}$, so
$D(P slash p) -> "Gal"(k(P) slash (O_K slash p))$ is an isomorphism lifting $x |-> x^q$ uniquely (Milne, ANT, #("\u{00A7}")8, pp. 141--143).

#theorem("Galois prime-decomposition refinement")[
  Suppose $L slash K$ is a finite Galois extension of number fields and $p$ a nonzero prime ideal of $O_K$. The
  primes above $p$ are conjugate. If $g$ is their number, their ramification indices and residue degrees have
  common values $e$ and $f$, and
  $ g e f = [L : K]. $
  For any prime $P$ above $p$,
  $ |D(P slash p)| = e f, quad |I(P slash p)| = e. $
  If $p$ is unramified, its Frobenius element satisfies
  $ |"Frob"_(P slash p)| = f. $
] <ant4-thm-galois-prime-decomposition>

*Proof strategy.* Combine transitivity of $G = "Gal"(L slash K)$ on the $g$ primes above $p$ (orbit--stabilizer)
with @ant4-prop-decomp-completion and the local degree formula $[L_P : K_p] = e f$ (@ant6-thm-local-degree)
to lock down $|D(P slash p)| = e f$ and $|I(P slash p)| = e$.

#proof[
  Because $G = "Gal"(L slash K)$ acts transitively on the primes above $p$, any two primes $P, P' = sigma(P)$ have
  the same ramification index $e$ and residue degree $f$, so @ant4-thm-degree-identity becomes $g e f = [L : K]$.
  By the orbit--stabilizer theorem, $g = [G : D(P slash p)]$, whence $|D(P slash p)| = [L : K] / g = e f$ (which
  also matches $[L_P : K_p] = e f$ under @ant4-prop-decomp-completion and @ant6-thm-local-degree).

  From @ant4-prop-decomp-completion, we have the short exact sequence
  $ 1 -> I(P slash p) -> D(P slash p) -> "Gal"(k(P) slash (O_K slash p)) -> 1. $
  The finite-field extension $k(P) slash (O_K slash p)$ has degree $f$, so its Galois group $"Gal"(k(P) slash (O_K slash p))$ has order $f$, giving
  $|I(P slash p)| = |D(P slash p)| / f = e$. When $p$ is unramified ($e = 1$), $I(P slash p) = {1}$, so
  $D(P slash p) tilde.equiv "Gal"(k(P) slash (O_K slash p))$ is cyclic of order $f$ generated by the $q$-th power
  Frobenius automorphism, giving $|"Frob"_(P slash p)| = f$.
]

For an extension of degree $n$, complete splitting has $(g, e, f) = (n, 1, 1)$, inertness has $(1, 1, n)$, and
total ramification has $(1, n, 1)$. Replacing $P$ by $sigma(P)$ conjugates $D(P slash p)$ and $"Frob"_(P slash p)$ by
$sigma$, so when $G$ is abelian $"Frob"_p$ depends only on $p$ itself. At a ramified prime, $I(P slash p) != 1$ and
any lift of residue Frobenius is only defined modulo inertia.

#example([Splitting, inertness, and ramification in $QQ(zeta_3)$])[
  Take $L = QQ(zeta_3) = QQ(sqrt(-3))$ ($O_L = ZZ[zeta_3]$, $D_L = -3$). The rational prime $7$ splits with
  $(g, e, f) = (2, 1, 1)$, so its Frobenius is the identity and $|D| = |I| = 1$; $2$ is inert with $(1, 1, 2)$,
  $|D| = 2$, $|I| = 1$, and Frobenius of order $2$; and $3$ is totally ramified with $(1, 2, 1)$,
  $|D| = |I| = 2$. These three cases show how the degree identity and subgroup orders distinguish splitting,
  inertness, and ramification in a single quadratic Galois extension.
] <ant4-ex-zeta3>

In a quadratic Galois extension, Frobenius gives a sharp splitting criterion for every unramified prime:

#proposition("Quadratic splitting and Frobenius")[
  Let $L slash K$ be a quadratic Galois extension and $p$ a prime of $O_K$. If $p$ is unramified, then it splits
  if and only if its Frobenius is the identity, and it is inert if and only if its Frobenius is the nontrivial
  element of $"Gal"(L slash K)$. If $p$ is ramified, it has no unramified Frobenius element, so the preceding
  Frobenius test does not apply.
] <ant4-prop-quadratic-frobenius>

#proof[
  By @ant4-thm-galois-prime-decomposition, an unramified prime in a quadratic extension has either $(g, f) = (2, 1)$
  (split) or $(g, f) = (1, 2)$ (inert). Thus $|"Frob"_(P slash p)| = f$ is $1$ in the split case and $2$ in the
  inert case, matching the identity or nontrivial element of $"Gal"(L slash K) tilde.equiv ZZ slash 2 ZZ$. At a
  ramified prime ($e = 2$), inertia is nontrivial and @ant4-def-frobenius does not apply.
]

== Factoring Primes from a Defining Polynomial <ant4-polynomial-criterion>

How do we compute the prime factorization of $ell O_K$ in practice? Whenever $ell$ does not divide the index
$[O_K : ZZ[alpha]]$ of a monogenic order $ZZ[alpha] subset.eq O_K$, factoring the minimal polynomial $f(x)$ of
$alpha$ modulo $ell$ immediately produces both the prime ideals $P_i$ and their exponents $e_i$ and degrees
$f_i$.

#theorem("Dedekind\u{2019}s polynomial factorization criterion")[
  Let $K = QQ(alpha)$ be a number field with $alpha$ an algebraic integer and minimal polynomial
  $f(x) in ZZ[x]$. For a rational prime $ell$ such that $ell$ does not divide the index $[O_K : ZZ[alpha]]$,
  write the factorization into distinct monic irreducibles over $FF_ell$ as
  $ overline(f) = product_(i=1)^g g_i^(e_i). $
  Then the prime ideals factor as
  $
    ell O_K &= product_(i=1)^g P_i^(e_i), \
    P_i &= (ell, tilde(g)_i (alpha)),
  $
  where $tilde(g)_i in ZZ[x]$ is any lift of $g_i in FF_ell [x]$. The ideals $P_i$ are distinct primes, and
  their residue degrees are $f_i = deg(g_i)$. In particular, if $O_K = ZZ[alpha]$, the criterion applies to
  every rational prime $ell$; otherwise, it is asserted only for primes not dividing the index.
] <ant4-thm-dedekind-criterion>

*Proof strategy.* When $ell divides.not [O_K : ZZ[alpha]]$, the index-coprime inclusion $A = ZZ[alpha] arrow.hook O_K$
induces a ring isomorphism $A slash ell A tilde.equiv O_K slash ell O_K$. Identifying $A slash ell A$ with
$FF_ell [x] slash (overline(f))$ maps the maximal ideals $(g_i)$ of $FF_ell [x]$ to $(ell, tilde(g)_i (alpha))$
and matches local quotient lengths with prime exponents.

#proof[
  Set $A = ZZ[alpha] subset.eq O_K$ and let $N = [O_K : A]$. Because $gcd(ell, N) = 1$, choose integers $u, v$
  with $u ell + v N = 1$. Every $x in O_K$ satisfies $N x in A$, so $x = u ell x + v (N x) in ell O_K + A$;
  moreover, if $a in A inter ell O_K$, writing $a = ell y$ ($y in O_K$) gives $N a = ell (N y) in ell A$, whence
  $a = u ell a + v (N a) in ell A$. Hence $A arrow.hook O_K$ induces a ring isomorphism
  $ A slash ell A tilde.equiv O_K slash ell O_K. $
  On the other hand, $A tilde.equiv ZZ[x] slash (f)$ gives $A slash ell A tilde.equiv FF_ell [x] slash (overline(f))$.
  By the Chinese remainder theorem over the PID $FF_ell [x]$,
  $ O_K slash ell O_K tilde.equiv FF_ell [x] slash (overline(f)) tilde.equiv product_(i=1)^g FF_ell [x] slash (g_i^(e_i)). $
  Under this isomorphism, the maximal ideals of $O_K slash ell O_K$ lift to $P_i = (ell, tilde(g)_i (alpha))$,
  with residue fields $O_K slash P_i tilde.equiv FF_ell [x] slash (g_i)$ of degree $f_i = deg(g_i)$ over
$FF_ell$. Writing $ell O_K = product_(i=1)^g P_i^(e'_i)$ by @ant3-thm-ideal-factorization, each factor
$O_K slash P_i^(e'_i)$ has $FF_ell$-dimension $e'_i f_i$, while $FF_ell [x] slash (g_i^(e_i))$ has
$FF_ell$-dimension $e_i deg(g_i) = e_i f_i$. Comparing components forces $e'_i = e_i$ for every $i$. (If
$ell | [O_K : A]$, $A slash ell A -> O_K slash ell O_K$ fails to be an isomorphism and the criterion need
not hold.)
]

The local ideal factorization used here is Milne, *Algebraic Number Theory*, Course Notes v3.08, Thm. 3.7,
pp. 50--52, and the degree identity is Milne, Thm. 3.34, p. 60.

#reference-note[
  The field-discriminant criterion is proved in @ant2-thm-ramification-discriminant (and linked to repeated
  prime factors via $O_K slash p O_K tilde.equiv product_i O_K slash P_i^(e_i)$); it does not make the
  discriminant of an arbitrary defining polynomial a ramification test. A discriminant test must be applied to
  the field discriminant, or under a freeness hypothesis that identifies it with the discriminant of a chosen
  integral basis. We use Milne's ramification/discriminant criterion only with its stated freeness hypothesis:
  Thm. 3.35, p. 61. A prime dividing the discriminant of an arbitrary defining polynomial is not, on that fact
  alone, concluded to ramify.
]

== Three Computations in $QQ(sqrt(-5))$ <ant4-examples>

Let us put @ant4-thm-dedekind-criterion and @ant4-prop-quadratic-frobenius to work on our running quadratic
field $QQ(sqrt(-5))$, realizing all three quadratic behaviors---ramified, split, and inert---from $x^2 + 5$.

#example("The ring of integers and index")[
  Put $K = QQ(r)$ with $r^2 = -5$. By @ant2-thm-quadratic-integral-basis, we have $O_K = ZZ[r]$ and
  $D_K = -20$, so the index $[O_K : ZZ[r]] = 1$. Thus for every rational prime $ell$, Dedekind's polynomial
  criterion applies to $f(x) = x^2 + 5$; the discriminant criterion for ramification can likewise be applied
  using the field discriminant (equivalently here the discriminant of the integral basis $1, r$).
] <ant4-ex-ring-index>

Because the index is $1$, reducing $x^2 + 5$ modulo $2$, $3$, and $11$ yields three completely different prime
splittings.

#example("The prime 2 ramifies")[
  Modulo $2$, $x^2 + 5 = (x + 1)^2$. Since the index is $1$, the polynomial factorization criterion applies at
  $2$ and gives
  $ (2) = p^2, quad p = (2, 1 + r). $
  The quotient $O_K slash p$ has two elements, so $N(p) = 2$. Thus $2$ is ramified, consistent with
  $2 | D_K = -20$ because $[O_K : ZZ[r]] = 1$ identifies the polynomial discriminant with the field
  discriminant.
] <ant4-ex-prime-2>

#example("The prime 3 splits")[
  Modulo $3$, $x^2 + 5 = (x - 1)(x + 1)$ with distinct roots. The index is $1$, so
  $ (3) = q_1 q_(-1), quad q_(plus.minus 1) = (3, r minus.plus 1). $
  Both residue fields have order $3$, hence both ideals have norm $3$; this is a split, unramified prime.
] <ant4-ex-prime-3>

The Lean declarations below verify the two roots of $X^2 + 5$ in the finite ring $ZZ slash 3 ZZ$ (checking
the finite polynomial arithmetic modulo $3$ without constructing ideals or ideal factorizations).

#lean-source("/lean/AlgebraicGeometryAndNumberTheory/TraceAndDiscriminant.lean", "ant-residue-roots")
#lean-snippet("/lean/AlgebraicGeometryAndNumberTheory/TraceAndDiscriminant.lean", "ant-residue-roots")

#remark("Scope of the formalization")[
  The checked identities concern only the finite ring `"ZMod" 3`. They do not construct ideals and do not
  formalize prime decomposition.
]

#example("The prime 11 is inert")[
  Modulo $11$, $x^2 + 5 = x^2 - 6$ is irreducible because $6$ is not a square modulo $11$. Again the index is
  $1$, so the criterion gives that $(11)$ remains prime, with residue degree $2$ and norm $11^2$. Since $11$
  does not divide the field discriminant $-20$, the prime is unramified. For $L = K$ over $QQ$, the Frobenius
  element is complex conjugation: on the residue of $r$,
  $ r^11 = r (r^2)^5 = r dot 6^5 = -r mod 11, $
  so it acts nontrivially on the quadratic residue field.
] <ant4-ex-prime-11>

Together, the primes $3$, $11$, and $2$ in $QQ(sqrt(-5))$ realize all three quadratic splitting patterns,
satisfying the degree identity $sum e_i f_i = 2$: split ($g = 2, e = f = 1$), inert ($g = 1, e = 1, f = 2$),
and ramified ($g = 1, e = 2, f = 1$).

#key-idea[
  Every nonzero prime $p subset O_K$ factors in $O_L$ as $product_(i=1)^g P_i^(e_i)$ with
  $sum_(i=1)^g e_i f_i = [L : K]$; when $L slash K$ is Galois, all $(e_i, f_i)$ agree ($g e f = [L : K]$), and
  unramified primes carry a canonical Frobenius element $"Frob"_(P slash p)$ of order $f$. Whenever a rational
  prime $ell$ avoids the index $[O_K : ZZ[alpha]]$, Dedekind's criterion reads the prime factorization of
  $ell O_K$ straight from factoring the minimal polynomial of $alpha$ over $FF_ell$.
]

In our final chapter (@ant5-unit), we step back from individual primes to resolve the two global finiteness
questions for $O_K$: finiteness of the ideal class group $"Cl"(K)$ via Minkowski's bound, and the finite-rank
structure of the unit group $O_K^times$ via Dirichlet's unit theorem.

== Exercises <ant4-exercises>

#exercise("Apply the index condition \u{25C6}")[
  Let $K = QQ(sqrt(5))$ with $alpha = sqrt(5)$. Determine $[O_K : ZZ[alpha]]$ and use it to decide for which
  rational primes the polynomial $x^2 - 5$ can be used directly in Dedekind's factorization criterion. Then
  factor the primes $2$, $3$, and $5$ in $O_K$, stating where the index hypothesis applies and independently
  identifying ramification from the field discriminant.
] <ant4-exer-index-condition>

#exercise("Degree identity in a cubic extension")[
  Suppose a prime $p$ in a cubic number field factors as $p O_K = P_1^2 P_2$, with residue degrees $f_1, f_2$.
  Use the degree identity to determine $f_1$ and $f_2$. What does this tell you about the residue fields and
  the norm of $p O_K$?
] <ant4-exer-degree-identity>

#exercise("Frobenius in a quadratic field")[
  In $K = QQ(sqrt(-5))$, determine the splitting behavior of each odd prime $ell$ not dividing $20$ from
  whether $-5$ is a square modulo $ell$. Relate the result to the Frobenius element in $"Gal"(K slash QQ)$, and
  explain why the ramified prime $2$ is outside the unramified Frobenius test.
] <ant4-exer-quadratic-frobenius>
