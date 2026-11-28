#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  prerequisites,
  proof,
  proof-sketch,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Valuations and Local Fields <ant6-unit06>

In Chapter 11, unique ideal factorization (@ant3-thm-ideal-factorization) turned every nonzero ideal of $O_K$
into a product of prime ideals $P_1^(e_1) dots P_g^(e_g)$, much as rational numbers factor into prime powers
$plus.minus product_p p^(v_p (x))$. Meanwhile, in real analysis---built in #part-ref(<co3-unit-topology>, [Part V, Chapter 1])---completing $QQ$ with respect to the usual absolute value produces $RR$, where Newton's method
turns approximate roots into exact solutions.

What happens if we measure elements of $K$ not by Euclidean size, but by *divisibility at a single prime
ideal $P$*---measuring how high a power of $P$ divides $x$? Completing $K$ with respect to this nonarchimedean
distance discards every prime except $P$ and produces a *local field* $K_P$, where global polynomial
factorizations break into local pieces and simple roots modulo $P$ lift uniquely by Hensel's lemma.

#prerequisites[
  - *Formal Part V Core:* Metric spaces, Cauchy sequences, and completeness, from
    #part-ref(<co3-unit-topology>, [Part V, Chapter 1]).
  - *Formal Part X Core:* Localization and DVRs (@ag-c2-thm-prime-local, @ant3-lem-local-dvr), unique
    factorization of ideals in $O_K$ (@ant3-thm-ideal-factorization), fractional ideals
    (@ant3-def-fractional-ideal, @ant3-thm-fractional-ideal-invertible), and tensor products
    (@ag-c4-def-tensor).
  - *Informal intuition (for motivation only):* Constructing $RR$ from $QQ$ via Cauchy sequences, and Newton's
    iterative tangent-line root-finding method.
]

#reading-guide((
  (
    [Absolute values, prime-ideal valuations, and completions],
    [Milne, *Algebraic Number Theory* (v3.08, 2020), Ch. 3, pp. 46--56; Ch. 7, Thm. 7.23 and Lemma 7.25, pp. 115--117],
    [#("\u{00A7}")#("\u{00A7}")1--2],
  ),
  (
    [Local fields, local degree formula, and global-local tensor product],
    [Milne, ANT, Ch. 3, Thm. 3.34, p. 60; Ch. 7, pp. 105--134],
    [#("\u{00A7}")#("\u{00A7}")3--4],
  ),
  (
    [Hensel's simple-root lemma],
    [Milne, ANT, Ch. 7, pp. 105--134],
    [#("\u{00A7}")3],
  ),
))

== Absolute Values and Discrete Valuations <ant6-valuations>

Ordinary Euclidean distance satisfies the triangle inequality $|x + y| <= |x| + |y|$. A divisibility metric
satisfies a much stronger *ultrametric* inequality: adding two multiples of $p^n$ never produces a number
less divisible by $p$, so $|x + y| <= max(|x|, |y|)$.

#definition("Nonarchimedean absolute value")[
  An *absolute value* on a field $K$ is a function $abs(-) : K -> RR_(>= 0)$ satisfying, for all $x, y in K$,
  $
    abs(x) = 0 <==> x = 0, quad abs(x y) = abs(x) abs(y), quad abs(x + y) <= abs(x) + abs(y).
  $
  It is *nonarchimedean* if it satisfies the stronger ultrametric inequality
  $ forall x, y in K, quad abs(x + y) <= max(abs(x), abs(y)). $
  Two absolute values $abs(-)_1, abs(-)_2$ are *equivalent* if they define the same notion of convergence,
  equivalently $exists s > 0, forall x in K, abs(x)_2 = abs(x)_1^s$. An *integer-valued valuation* is a map
  $v : K^times -> ZZ$ satisfying, for all $x, y in K^times$,
  $
    v(x y) = v(x) + v(y), quad x + y != 0 ==> v(x + y) >= min(v(x), v(y)),
  $
  and is a *normalized discrete valuation* if $v(K^times) = ZZ$. Any integer-valued valuation gives a
  nonarchimedean absolute value by $abs(x)_v = c^(v(x))$ for any fixed $0 < c < 1$, with $abs(0)_v = 0$;
  equivalent choices of $c$ give equivalent absolute values.
] <ant6-def-absolute-value>

A striking geometric quirk of nonarchimedean absolute values is that if $abs(x) != abs(y)$, then
$abs(x + y) = max(abs(x), abs(y))$ ("every triangle is isosceles"): indeed, if $abs(x) > abs(y)$, then
$abs(x) = abs((x + y) - y) <= max(abs(x + y), abs(y))$ forces $abs(x + y) >= abs(x)$.

#example("Two valuations on \u{211A}")[
  Take $x = 12 / 35 = 2^2 dot 3 dot 5^(-1) dot 7^(-1)$ in $QQ^times$. Its $2$-adic valuation is $v_2 (x) = 2$
  (so $|x|_2 = 2^(-2) = 1 / 4$, making $x$ small $2$-adically), whereas $v_5 (x) = -1$ (so $|x|_5 = 5$, making
  $x$ large $5$-adically). Notice $|3 + 4|_2 = |7|_2 = 1 = max(|3|_2, |4|_2) = max(1, 1 / 4)$.
] <ant6-ex-q-valuations>

Inside any number field $K$, unique prime-ideal factorization (@ant3-thm-ideal-factorization) produces one
normalized discrete valuation $v_P$ for every nonzero prime ideal $P$ of $O_K$.

#recall("Ideal factorization and DVR localizations")[
  By @ant3-thm-ideal-factorization and @ant3-lem-local-dvr, every nonzero fractional ideal of $O_K$ factors
  uniquely as $product_P P^(n_P)$ ($n_P in ZZ$, finitely many nonzero), and each localization $O_(K, P)$ is a
  discrete valuation ring with principal maximal ideal $P O_(K, P)$.
]

For a nonzero prime ideal $P$ of $O_K$, let $p$ be the unique rational prime in $P inter ZZ$ (existence and
uniqueness follow from @ant3-thm-ring-integers-dedekind). The normalized prime-ideal valuation $v_P$ assigns
to $x in K^times$ the exponent of $P$ in the fractional ideal $(x) = x O_K$. Thus $v_P (x y) = v_P (x) + v_P (y)$;
when $x + y != 0$, $v_P (x + y) >= min(v_P (x), v_P (y))$ (since $(x + y) subset.eq (x) + (y)$). In particular, if
$ p O_K = product_(P | p) P^(e(P | p)) $
is the prime factorization of $p O_K$ (whose exponent $e(P | p)$ we will study as the ramification index in
Chapter 13), then
$ v_P (p) = e(P | p). $
Notice this normalization makes $v_P$ surjective onto $ZZ$ ($v_P (pi) = 1$ for a uniformizer of $O_(K, P)$),
rather than rescaling to force $v_P (p) = 1$.

#theorem("Ideal exponents are valuations")[
  If $a$ is a nonzero integral ideal of $O_K$ with prime factorization
  $ a = product_P P^(n_P), $
  then for every nonzero prime ideal $P$ the exponent $n_P$ is $v_P (a)$, where
  $v_P (a) = min_(x in a, x != 0) v_P (x)$.
  In particular, for a principal ideal $(x)$, this exponent is $v_P (x)$.
] <ant6-thm-ideal-valuations>

*Proof strategy.* Localizing at $P$ collapses every prime ideal $Q != P$ to the unit ideal $O_(K, P)$, leaving
$a O_(K, P) = P^(n_P) O_(K, P)$ in the discrete valuation ring $O_(K, P)$, where valuation measures divisibility
by the uniformizer.

#proof[
  Write $a = product_Q Q^(n_Q)$. By @ant3-lem-local-dvr, the localization $O_(K, P)$ is a discrete valuation
  ring whose maximal ideal is $P O_(K, P) = (pi)$; every prime $Q != P$ becomes the unit ideal in $O_(K, P)$.
  Hence $a O_(K, P) = P^(n_P) O_(K, P) = (pi^(n_P))$. Every $0 != x in a$ therefore satisfies $v_P (x) >= n_P$.
  Conversely, choosing $x in a without P^(n_P + 1)$ (possible by unique ideal factorization, since
  $a subset.eq.not P^(n_P + 1)$) gives $x O_(K, P) = (pi^(n_P))$ and hence $v_P (x) = n_P$. Thus
  $min_(x in a, x != 0) v_P (x) = n_P$. For $a = (x)$, this equals the exponent of $P$ in $(x)$ by
  definition (Milne, ANT, Ch. 3, pp. 46--52).
]

Because $v_P$ depends only on the localization $O_(K, P)$, distinct primes $P != Q$ induce inequivalent
nonarchimedean absolute values on $K$. Completing $K$ at one prime $P$ discards all other primes and replaces
global ideal factorization with arithmetic in a single discrete valuation ring.

== Completion and the $p$-adic Numbers <ant6-completion>

The Cauchy-sequence quotient used to construct $RR$ from $QQ$ also completes a field with respect to any
absolute value. Here the distance is ultrametric because the absolute value is nonarchimedean.

#definition("Completion")[
  Given an absolute value on $K$, Cauchyness and Cauchy equivalence of sequences $(x_n), (y_n)$ are given by
  $
    (x_n) "Cauchy" &<==> forall epsilon > 0, exists N, forall m, n >= N, abs(x_m - x_n) < epsilon, \
    (x_n) ~ (y_n) &<==> forall epsilon > 0, exists N, forall n >= N, abs(x_n - y_n) < epsilon.
  $
  The *completion* $hat(K)$ is the field of Cauchy sequences modulo $~$, with operations induced term by
  term. The constant sequences embed $K$ densely in $hat(K)$.
] <ant6-def-completion>

Because the absolute value is nonarchimedean, $(x_n)$ is Cauchy iff consecutive differences $x_(n+1) - x_n -> 0$,
and an infinite series $sum_(k=0)^infinity a_k$ converges in $hat(K)$ iff its terms satisfy $a_k -> 0$. The
completion satisfies a universal property: any isometric embedding of $K$ into a complete valued field extends
uniquely to $hat(K)$ (Milne, Theorem 7.23, pp. 115--116).

Applying @ant6-def-completion to $QQ$ with the $p$-adic absolute value builds the field $QQ_p$ of $p$-adic
numbers.

#definition("p-adic absolute value")[
  For a nonzero rational number $x$, write $x = p^n a / b$ with integers $a, b$ not divisible by $p$. Define
  $v_p (x) = n$ and $abs(x)_p = p^(-v_p (x))$, with $abs(0)_p = 0$. The completion of $QQ$ for this absolute
  value is $QQ_p$.
] <ant6-def-padic>

Inside $QQ_p$, the closed unit ball $ZZ_p = {x in QQ_p : abs(x)_p <= 1}$ is the ring of *$p$-adic integers*.
Every $x in ZZ_p$ can be approximated modulo arbitrarily high powers of $p$ by a rational $a / b$ with
$p divides.not b$. The reduction of such an approximation modulo $p$ gives the residue of $x$. The reduction
map $ZZ_p -> FF_p$ has kernel $p ZZ_p$, so $ZZ_p slash p ZZ_p tilde.equiv FF_p$; more generally, completion
preserves the residue rings $O_K slash P^m$ (Milne, Lemma 7.25, p. 117).

#example("An exact 3-adic approximation")[
  The rational number $1 / 4$ is a unit in $ZZ_3$, since $v_3 (1 / 4) = 0$. Because $4 = 1 + 3$, its $3$-adic
  expansion in $ZZ_3$ is
  $
    1 / 4 &= 1 - 3 + 3^2 - 3^3 + dots \
    &= sum_(k=0)^infinity (-3)^k.
  $
  The finite sum through degree $N$ is $(1 - (-3)^(N+1)) / 4$, and its difference from $1 / 4$ is
  $-(-3)^(N+1) / 4$, of $3$-adic valuation exactly $N + 1$. Thus these partial sums converge to $1 / 4$ in
  $QQ_3$.
] <ant6-ex-3adic>

#remark([Profinite and solid structure of $ZZ_p$])[
  Because $ZZ_p tilde.equiv limits(lim)_(arrow.l.long_n) ZZ slash p^n ZZ$ is a countable inverse limit of finite discrete rings, $ZZ_p$ is compact, Hausdorff, totally disconnected, and metrizable---a *light profinite (Stone) space*. In Clausen and Scholze's condensed mathematics (#note-ref(<p5-note-condensed>, [Part V's Extended Note on condensed mathematics])), this makes $ZZ_p$ both a fundamental test probe and the prototypical *solid* module: because every integer $a_k in ZZ$ has $|a_k|_p <= 1$, null sequences pair cleanly with arbitrary integer sequences, and the solid tensor product automatically recovers the $p$-adic completion ($underline(ZZ_p) times.o^square.filled underline(ZZ_p) tilde.equiv underline(ZZ_p)$) without hand-crafted seminorm estimates.
] <ant6-rem-profinite-solid>

#remark("Archimedean places")[
  Real embeddings give the real absolute value, and pairs of complex-conjugate embeddings give the complex
  modulus. The product formula uses the square of the complex modulus, which is not itself a metric absolute
  value. The archimedean completions are $RR$ and $CC$, not nonarchimedean local fields.
] <ant6-rem-archimedean>

== Local Fields and Hensel's Lemma <ant6-local-fields>

Completing at a discrete valuation gives a complete DVR with the same residue field. At a nonzero prime of
a number field this field is finite, and series in the completion converge whenever their terms tend to zero.

#definition("Valuation ring, residue field and uniformizer")[
  Let $v : K^times -> ZZ$ be a *normalized discrete valuation*, so $v(K^times) = ZZ$. Its *valuation ring* is
  $O = {0} union {x in K^times : v(x) >= 0}$; its unique maximal ideal is $m = {0} union {x in K^times : v(x) > 0}$,
  and the quotient $k = O slash m$ is its *residue field*. Surjectivity gives an element $pi in O$ with
  $v(pi) = 1$, called a *uniformizer*. An element of $O$ is a unit exactly when its valuation is $0$, so every
  nonzero $x in O$ is $u pi^(v(x))$ for a unit $u$. Indeed, $u = x pi^(-v(x))$ has valuation $0$. This also
  verifies the discrete valuation ring property: any nonzero ideal has an element $x$ of least valuation, and
  every other element $y$ of the ideal satisfies $v(y / x) >= 0$, so the ideal is $x O$.
] <ant6-def-val-ring>

Adding completeness and finiteness of the residue field $O slash m$ isolates the class of nonarchimedean
local fields.

#definition("Nonarchimedean local field")[
  A *nonarchimedean local field* is a field complete with respect to a normalized discrete valuation and with
  finite residue field. Standard examples are finite extensions of $QQ_p$ and finite extensions of the
  Laurent-series field $FF_q ((T))$, where $FF_q$ is a finite field. These examples have different
  characteristics: $QQ_p$ has characteristic zero, while $FF_q ((T))$ has characteristic equal to the
  characteristic of $FF_q$. Completeness and a discrete valuation alone do not imply characteristic zero.
] <ant6-def-local-field>

For a finite extension $L slash K$ of nonarchimedean local fields, the valuation on $K$ extends uniquely to one on
$L$. Write $O_L$ and $O_K$ for their valuation rings and $k_L$, $k_K$ for their residue fields. With the
valuations normalized to have value group $ZZ$, the *ramification index* $e(L slash K)$ is the index of value
groups, and the *residue degree* is $f(L slash K) = [k_L : k_K]$. Equivalently, if $pi_K$ is a uniformizer of
$K$, then its valuation in $L$ is $e(L slash K)$ under the normalized valuation of $L$.

#theorem("Degree of a finite local extension")[
  For a finite extension of local fields $L slash K$,
  $ [L : K] = e(L slash K) f(L slash K). $
] <ant6-thm-local-degree>

*Proof strategy.* Using the unique extension of $v_K$ to $L$, lift a $k_K$-basis of $k_L$ to
$u_1, dots, u_f in O_L$ and pick a uniformizer $pi_L$ of $L$ ($v_L (pi_K) = e$). Distinct valuations modulo
$e$ make the products $u_i pi_L^j$ ($0 <= j < e$) linearly independent over $K$ (so $e f <= [L : K]$), and
$pi_K$-adic completeness of $O_K$ forces them to span $O_L$ over $O_K$---valid in every characteristic, even
for inseparable extensions where the trace pairing vanishes identically.

#proof-sketch[
  Let $e = e(L slash K)$ and $f = f(L slash K)$, and assume the unique extension of $v_K$ to a discrete
  valuation $v_L$ on $L$ (Milne, *Algebraic Number Theory*, Course Notes v3.08, Ch. 7, pp. 105--134). Note
  that the trace-pairing proof of finiteness from Chapter 9 requires separability and fails in positive
  characteristic for inseparable extensions such as $FF_p ((t)) subset FF_p ((u))$ with $u^p = t$, where
  $"Tr"_(L slash K) equiv 0$ identically even though $O_L = FF_p [[u]]$ is free of rank $p = e f$ over
  $O_K = FF_p [[t]]$.

  Instead, argue directly by valuations and completeness. Choose $u_1, dots, u_r in O_L$ with
  $k_K$-linearly independent reductions in $k_L$ and a uniformizer $pi_L$ of $O_L$ (so $v_L (pi_K) = e$). For
  any $K$-linear combination $sum_(j=0)^(e-1) (sum_(i=1)^r c_(i, j) u_i) pi_L^j = 0$ with not all
  $c_(i, j) = 0$, the nonzero $j$-th bracket has $v_L (sum_i c_(i, j) u_i) equiv 0 mod e$ by
  $k_K$-independence of the residues $overline(u)_i$, so the nonzero summands have pairwise distinct
  valuations modulo $e$, contradicting the ultrametric inequality. Hence $r e <= [L : K]$, proving both
  $e$ and $f$ are finite and the $e f$ elements $u_i pi_L^j$ ($1 <= i <= f$, $0 <= j < e$, for a $k_K$-basis
  of $k_L$) are $K$-linearly independent.

  Let $M = sum_(i=1)^f sum_(j=0)^(e-1) O_K u_i pi_L^j subset.eq O_L$. Expanding any $x in O_L$ modulo
  $pi_L, dots, pi_L^e O_L = pi_K O_L$ yields $O_L = M + pi_K O_L$. Iterating gives
  $x - sum_(i, j) (sum_(r=0)^N c_(i, j)^((r)) pi_K^r) u_i pi_L^j in pi_K^(N+1) O_L$; by $pi_K$-adic
  completeness of $O_K$, the series $c_(i, j) = sum_(r >= 0) c_(i, j)^((r)) pi_K^r$ converge in $O_K$ and
  represent $x$ in $M$. Thus $O_L = M tilde.equiv O_K^(e f)$ is free of rank $e f$ over $O_K$ (and $L = M K$
  has $K$-dimension $[L : K] = e f$), matching the $e$-step $m_L$-filtration of $O_L slash pi_K O_L$ whose
  quotients $m_L^j slash m_L^(j+1) tilde.equiv k_L$ each have $k_K$-dimension $f$.
]

#example([The prime $5$ in $QQ(sqrt(5))$])[
  Let $K = QQ(sqrt(5))$, $omega = (1 + sqrt(5)) / 2$, and $O_K = ZZ[omega]$, as in @ant2-ex-q-sqrt5. The ideal
  $P = (sqrt(5)) = (5, sqrt(5))$ is prime: reduction $omega |-> 3$ identifies $O_K slash P$ with $FF_5$. Since
  $(5) = P^2$, this is the global factorization and the unique prime over $5$, with $v_P (sqrt(5)) = 1$ and
  $v_P (5) = 2$.

  The completion is $L = K_P tilde.equiv QQ_5 (sqrt(5))$. Indeed, $K times.o_(QQ) QQ_5 tilde.equiv
  QQ_5 [X] slash (X^2 - 5)$ is a field because every square in $QQ_5^times$ has even $5$-adic valuation,
  whereas $v_5 (5) = 1$; hence there is just one prime above $5$ and this tensor product is its completion.
  The residue field remains $k_L = O_K slash P tilde.equiv FF_5$. The normalized extension $v_L$ of $v_P$ to
  $L$ restricts to $2 v_5$ on $QQ_5$, so the local ramification index is $e(L slash QQ_5) = [ZZ : 2 ZZ] = 2$, and
  the residue degree is $f(L slash QQ_5) = [FF_5 : FF_5] = 1$. Thus $[L : QQ_5] = 2 = e f$, in agreement with
  @ant6-thm-local-degree.
] <ant6-ex-prime-five-sqrt-five>

== Hensel's Lemma and Local Decomposition <ant6-hensel>

Before factoring $K times.o_(QQ) QQ_p$ in general, we state the $p$-adic analogue of Newton's root-finding
method: any simple root modulo $m$ lifts uniquely to an exact root in $O$.

#theorem("Hensel\u{2019}s simple-root lemma")[
  Let $K$ be complete for a normalized discrete nonarchimedean valuation $v$, with valuation ring $O$, maximal
  ideal $m$, and residue field $k$. Let $f in O[x]$ and suppose $a_0 in O$ satisfies $f(a_0) = 0 mod m$ and
  $f'(a_0) != 0 mod m$. Then there is a unique lift of $a_0$ to a root of $f$ in $O$:
  $ exists! a in O, quad (f(a) = 0 and a - a_0 in m). $
] <ant6-thm-hensel>

*Proof strategy.* Use the formal Taylor expansion modulo $m^(n+2)$ to adjust $a_n$ by a multiple of
$pi^(n+1)$. The derivative is a unit, so the next digit is unique, and completeness supplies the limit.

#proof-sketch[
  Pick a uniformizer $pi$ generating $m$. Starting from the given $a_0$, maintain $f(a_n) in m^(n+1)$
  for $n >= 0$. Set $a_(n+1) = a_n + h_n pi^(n+1)$ and use the expansion
  $ f(a_n + h_n pi^(n+1)) eq.triple f(a_n) + f'(a_n) h_n pi^(n+1) mod m^(n+2). $
  Since $a_n eq.triple a_0 mod m$, the derivative $f'(a_n)$ remains a unit. Hence a unique residue
  $h_n mod m$ cancels $f(a_n) / pi^(n+1) mod m$ and gives $f(a_(n+1)) in m^(n+2)$. The increments
  tend to zero, so the sequence converges in the closed ball $O$, with limit $a$ satisfying $f(a)=0$.
  Any root congruent to $a_0$ must have these same digits by induction, proving uniqueness. For the
  complete proof and stronger forms, see Milne, *Algebraic Number Theory*, Course Notes v3.08, Ch. 7, pp. 105--134.
]

Completeness and simplicity of the residue root play distinct roles: completeness guarantees convergence of the
modulo-$m^n$ lifts in $O$, while $f'(a_0) != 0 mod m$ ensures uniqueness of the lift. The criterion is
sufficient rather than necessary: when $f'(a_0) = 0 mod m$, a root modulo $m$ may fail to lift (e.g.,
$x^2 - 5$ mod $5$) or may lift to more than one root in $O$ (e.g., $x^2 - 1$ mod $2$ has root $1$ lifting to
$plus.minus 1$ in $ZZ_2$).

#example([Lifting a square root in $ZZ_5$ and factoring $X^2 - 5$ in $QQ_11$])[
  + In $ZZ_5$, take $f(x) = x^2 + 1$. Modulo $5$, $a_0 = 2$ satisfies $f(2) = 5 eq.triple 0 mod 5$ and
    $f'(2) = 4 != 0 mod 5$. By @ant6-thm-hensel, $2$ lifts uniquely to a root $i in ZZ_5$ with
    $i eq.triple 2 mod 5$ (the first Newton step gives $a_1 = 2 + 1 dot 5 = 7$, checking $7^2 + 1 = 50 in 25 ZZ_5$).
  + In $ZZ_11$, $f(x) = x^2 - 5$ has two distinct simple roots $4$ and $7$ modulo $11$ ($4^2 = 16 eq.triple 5$,
    $f'(4) = 8 != 0 mod 11$). Hensel's lemma lifts both to roots $plus.minus alpha in ZZ_11$, so $x^2 - 5$
    splits into two linear factors over $QQ_11$.
] <ant6-ex-hensel-lift>

Putting completions and Hensel's lemma together explains how a global number field $K$ decomposes locally at
every rational prime $p$.

#theorem("Global-to-local decomposition")[
  Let $K$ be a number field and $p$ a rational prime. For each prime ideal $P$ of $O_K$ above $p$, let $K_P$
  be the completion. Then
  $ K times.o_(QQ) QQ_p tilde.equiv product_(P | p) K_P. $
  Thus the $p$-adic algebra has one field factor for each prime above $p$, and completing at one such prime
  selects that factor.
] <ant6-thm-global-local-decomposition>

*Proof strategy.* Write $K = QQ(alpha)$ with separable minimal polynomial $f(X) in QQ[X]$, factor $f$ into
irreducibles $f_i$ over $QQ_p$, apply the Chinese remainder theorem to $QQ_p [X] slash (f)$, and match each
local field factor $QQ_p [X] slash (f_i)$ to the valuation $v_P$ induced by embedding $K$ into that factor.

#proof-sketch[
  By the primitive element theorem, write $K = QQ(alpha)$ with separable minimal polynomial $f$. Then
  $K times.o_(QQ) QQ_p tilde.equiv QQ_p [X] slash (f)$. Factor $f$ over $QQ_p$ as a product of distinct
  monic irreducible polynomials $f_i$. The Chinese remainder theorem gives a product of fields
  $product_i QQ_p [X] slash (f_i)$. The omitted bijection---verifying that restricting the unique extension of
  $abs(-)_p$ on each complete factor $L_i = QQ_p [X] slash (f_i)$ to $K$ induces distinct prime-ideal
  valuations $v_(P_i)$ exhausting all primes $P | p$ with $K_(P_i) tilde.equiv L_i$---is proved in Milne,
  *Algebraic Number Theory*, Course Notes v3.08, Ch. 7, pp. 105--134 (and Thm. 7.23, pp. 115--116).
]

In $K = QQ(sqrt(5))$, three primes $p = 3, 11, 5$ display all three behaviors of $K times.o_(QQ) QQ_p$ from
$X^2 - 5$. Modulo $3$, $X^2 - 5$ is irreducible, so $K times.o_(QQ) QQ_3 tilde.equiv QQ_3 (sqrt(5))$ is one
quadratic field with residue degree $2$ (a prime that stays *inert* in Chapter 13). Modulo $11$,
@ant6-ex-hensel-lift showed $X^2 - 5$ factors over $QQ_11$, so $K times.o_(QQ) QQ_11 tilde.equiv QQ_11 times QQ_11$
splits into two copies of $QQ_11$ corresponding to two primes above $11$. At $p = 5$, $X^2 - 5$ is
Eisenstein, giving the single ramified factor $QQ_5 (sqrt(5))$ of @ant6-ex-prime-five-sqrt-five with
$e = 2, f = 1$. In every case the sum of the local degrees equals $[QQ(sqrt(5)) : QQ] = 2$.

#key-idea[
  Each nonzero prime ideal $P$ of $O_K$ defines a normalized discrete valuation $v_P$ measuring prime-ideal
  divisibility, whose completion $K_P$ is a nonarchimedean local field satisfying $[L : K] = e(L slash K) f(L slash K)$
  and Hensel's simple-root lifting lemma. Tensoring $K times.o_(QQ) QQ_p tilde.equiv product_(P | p) K_P$
  splits global arithmetic at $p$ into independent local fields---one for each prime $P | p$.
]

In @ant4-unit04, we return globally to $O_K$ and $O_L$ to connect this prime-splitting
behavior---split, inert, and ramified primes---with Galois groups, Frobenius elements, and Dedekind's polynomial
factorization test modulo $p$.

#reference-note[
  Ideal valuations follow J. S. Milne, *Algebraic Number Theory*, Course Notes v3.08 (2020), Ch. 3, pp. 46--56;
  completions, universal property, local fields, local degree formula, and Hensel's lemma follow Milne, ANT,
  Ch. 7, pp. 105--134 (specifically Thm. 7.23, pp. 115--116, and Lemma 7.25, p. 117), alongside the degree
  identity in Ch. 3, Thm. 3.34, p. 60.
]

== Exercises <ant6-exercises>

#exercise("Valuations and a principal ideal")[
  In a number field $K$, suppose $(x) = P^3 Q^2 R$ for distinct prime ideals $P, Q, R$. Compute $v_P (x)$,
  $v_Q (x)$, and $v_R (x)$. If $p dot O_K = P^2 S$ for a rational prime $p$ and another prime ideal $S$, what is
  $v_P (p)$? State explicitly which normalization of $v_P$ is being used.
] <ant6-exer-ideal-valuation>

#exercise("A simple root modulo a prime \u{25C6}")[
  Let $p$ be an odd prime and consider $f(x) = x^2 - 1$ over $ZZ_p$. For each of the residue classes $1$ and
  $-1$ modulo $p$, verify the hypotheses of Hensel's simple-root lemma and identify the lifted root in $ZZ_p$.
  Explain why the derivative condition matters to the stated lemma.
] <ant6-exer-hensel>
