#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide

= Fields: Extensions and Galois Theory <ext3B>

In Chapter 2, we constructed $CC tilde.equiv RR[x] slash (x^2 + 1)$ by adjoining a single root of an irreducible polynomial. Try the same step over $QQ$ for $x^3 - 2$: adjoining its real root $root(3, 2)$ builds the cubic field $QQ(root(3, 2)) tilde.equiv QQ[x] slash (x^3 - 2)$, yet $x^3 - 2$ still does not factor completely there because its other two roots $root(3, 2) omega$ and $root(3, 2) omega^2$ are non-real. Why does adjoining one root of $x^2 - 2$ capture every root, whereas $x^3 - 2$ forces us to climb further to a field of degree $6$?

Even harder is tracking the *symmetries* of such fields---permutations of the roots that leave the base field $QQ$ untouched. While $QQ(sqrt(2))$ has two symmetries ($sqrt(2) |-> plus.minus sqrt(2)$) and $QQ(root(3, 2), omega)$ has six (matching $S_3$), the subfield $QQ(root(3, 2))$ has only the identity symmetry, and in characteristic $p$ a polynomial like $x^p - t$ over $FF_p (t)$ collapses all $p$ of its roots onto one repeated value so symmetries vanish altogether. How can we measure field extensions by dimension, build splitting fields systematically, and pinpoint the exact symmetry condition---*Galois* extensions---that turns intermediate subfields into subgroups of a finite group?

#prerequisites[
  - *Formal Part IV Core:* Finite groups, Lagrange's theorem, normal subgroups, quotient groups, and the first isomorphism theorem from Chapter 1 (@co3-unit-groups, @co3-thm-lagrange, @co3-thm-first-iso); polynomial rings $K[x]$, the Euclidean algorithm, the PID property of $K[x]$, maximal ideals $(p)$ for irreducible $p$, Eisenstein's criterion, and fields of fractions from Chapter 2 (@co3-unit-rings, @co3-lem-kx-pid, @co3-thm-poly-quotient-field, @co3-thm-eisenstein, @co3-thm-field-of-fractions); bases, dimension, linear independence, and rank--nullity for finite-dimensional vector spaces from Chapter 3 (@co3-unit-modules, @co3-def-dimension, @co3-thm-rank-nullity).
  - *Informal intuition (for motivation only):* Real cube roots, complex roots of unity $omega = e^(2 pi i slash 3)$, and solving quadratic or cubic equations motivate examples and never enter Core proofs.
]

#reading-guide((
  ([Fields of fractions and factorization], [#("\u{00A7}")18.1--18.2], [---], [---]),
  ([Extension fields and splitting fields], [#("\u{00A7}")21.1--21.2], [---], [---]),
  ([Separability and characteristic], [#("\u{00A7}")21.1--21.2], [---], [---]),
  ([The Galois correspondence], [#("\u{00A7}")23.1--23.3], [---], [---]),
  ([Finite fields], [#("\u{00A7}")22.1], [---], [---]),
))

== Field Extensions <co3-sec-extensions.fields>

#recall("Polynomial quotients as fields (Chapter 2) and dimension (Chapter 3)")[
  By @co3-thm-poly-quotient-field, if $p in K[x]$ is irreducible over a field $K$, then $(p)$ is maximal and $K[x] slash (p)$ is a field containing $K$ and a root of $p$. By @co3-def-dimension, any two bases of a finite-dimensional $K$-vector space have the same cardinality.
]

Whenever a field $L$ contains $K$ as a subfield (or receives a ring homomorphism $K -> L$, which is automatically injective because $K$ has no nonzero proper ideals), scalar multiplication restricts from $L times L -> L$ to $K times L -> L$, turning $L$ into a $K$-vector space.

#definition("Field extension, degree")[
  A *field extension* $L slash K$ is a field $L$ with a ring homomorphism $K -> L$, so $L$ is a
  $K$-vector space. The *degree* $[L : K]$ is its dimension $dim_K L$. For $alpha in L$, $K(alpha)$ is the
  smallest subfield of $L$ containing $K$ and $alpha$, and $K[alpha]$ the smallest such subring.
] <co3-def-extension>

#example([Degree and inverses in $QQ(sqrt(2))$ and $QQ(root(3, 2))$])[
  (a) In $QQ(sqrt(2)) subset.eq RR$, every element has the form $a + b sqrt(2)$ with $a, b in QQ$:
  this subset contains $QQ$ and $sqrt(2)$, is closed under $+$ and $dot$, and every nonzero
  $a + b sqrt(2)$ has a rationalized inverse
  $ (a + b sqrt(2))^(-1) = (a - b sqrt(2)) slash (a^2 - 2 b^2), $
  where $a^2 - 2 b^2 != 0$ because $sqrt(2) in.not QQ$. Moreover $1$ and $sqrt(2)$ are $QQ$-linearly
  independent, so $[QQ(sqrt(2)) : QQ] = 2$ with basis $(1, sqrt(2))$.

  (b) For $alpha = root(3, 2) in RR$, the polynomial $x^3 - 2$ is irreducible over $QQ$ by
  @co3-thm-eisenstein ($p = 2$). Using $alpha^3 = 2$, every polynomial in $alpha$ reduces to
  $a + b alpha + c alpha^2$ ($a, b, c in QQ$). Even $1 + alpha$ is invertible inside this span:
  since $(1 + alpha)(1 - alpha + alpha^2) = 1 + alpha^3 = 3$, we have $(1 + alpha)^(-1) = (1 - alpha + alpha^2) slash 3$.
  We confirm below in @co3-thm-simple-extension that $(1, alpha, alpha^2)$ is a $QQ$-basis, so $[QQ(root(3, 2)) : QQ] = 3$.
] <ext3B-ex-simple-degrees>

When fields sit in a chain $K subset.eq L subset.eq M$, multiplying a $K$-basis of $L$ against an $L$-basis of $M$ builds a $K$-basis of $M$, reducing composite extension degrees to multiplication.

#theorem("Tower law")[
  Let $K subset.eq L subset.eq M$ be fields with $[L : K]$ and $[M : L]$ finite. Then $[M : K]$ is finite and
  $ [M : K] = [M : L] dot [L : K]. $
] <co3-thm-tower-law>

#proof[
  Let $u_1, dots, u_m$ be a $K$-basis of $L$ and $v_1, dots, v_n$ an $L$-basis of $M$. The products
  $u_i v_j$ span $M$ over $K$: for any $z in M$, write $z = sum_j (l_j v_j)$ with $l_j in L$, and expand each $l_j = sum_i (a_(i j) u_i)$ with $a_(i j) in K$. Thus $z$ is the finite sum $sum_(i, j) (a_(i j) u_i v_j)$. They are $K$-independent: from
  $
    sum_j (sum_i a_(i j) u_i) v_j = 0,
  $
  $L$-independence of the $v_j$ makes every inner sum $sum_i (a_(i j) u_i)$ vanish,
  and $K$-independence of the $u_i$ makes every $a_(i j)$ vanish. Since the $m n$ products $u_i v_j$ are distinct (otherwise a pair would fail independence), $[M : K] = m n$.
]

#example([A biquadratic tower: $QQ(sqrt(2), sqrt(3))$])[
  Consider $QQ subset.eq QQ(sqrt(2)) subset.eq QQ(sqrt(2), sqrt(3))$. We claim $sqrt(3) in.not QQ(sqrt(2))$:
  if $sqrt(3) = a + b sqrt(2)$ with $a, b in QQ$, squaring gives $3 = (a^2 + 2 b^2) + 2 a b sqrt(2)$.
  Because $(1, sqrt(2))$ is a $QQ$-basis, $2 a b = 0$, so either $b = 0$ ($3 = a^2$, impossible in $QQ$)
  or $a = 0$ ($3 = 2 b^2$, impossible by even parity of powers of $2$ in numerator and denominator).
  Hence $x^2 - 3$ has no root in $QQ(sqrt(2))$, so $[QQ(sqrt(2), sqrt(3)) : QQ(sqrt(2))] = 2$ with basis $(1, sqrt(3))$.
  By @co3-thm-tower-law, $[QQ(sqrt(2), sqrt(3)) : QQ] = 2 dot 2 = 4$, and the proof supplies the explicit
  $QQ$-basis $(1, sqrt(2), sqrt(3), sqrt(6))$.
] <ext3B-ex-biquadratic-tower>

Next we formalize the sharp divide between elements like $sqrt(2)$ or $root(3, 2)$, which satisfy a polynomial equation over $K$, and elements like an indeterminate $t$, which satisfy none.

#definition("Algebraic and transcendental elements")[
  For a field extension $L slash K$ and $alpha in L$, $alpha$ is *algebraic* over $K$ if it is a root
  of a nonzero polynomial over $K$, and *transcendental* otherwise:
  $
    alpha "is algebraic over" K &<=> exists f in K[x], thin (f != 0 and f(alpha) = 0), \
    alpha "is transcendental over" K &<=> forall f in K[x], thin (f(alpha) = 0 ==> f = 0).
  $
  For algebraic $alpha$, the *minimal polynomial* $m_alpha in K[x]$ is the monic polynomial of least degree
  with $m_alpha (alpha) = 0$:
  $
    m_alpha "monic", quad m_alpha (alpha) = 0, \
    forall f in K[x], thin ((f != 0 and f(alpha) = 0) ==> "deg" m_alpha <= "deg" f).
  $
] <co3-def-algebraic>

Notice why $m_alpha$ is unique: if two monic polynomials $f$ and $g$ both have minimal degree $d$ and vanish at $alpha$, then $f - g$ has degree $< d$ and vanishes at $alpha$, forcing $f - g = 0$. Even better, the evaluation homomorphism $K[x] -> L$ identifies $K(alpha)$ as an explicit quotient of $K[x]$.

#theorem("A simple extension is a quotient of the polynomial ring")[
  Let $L slash K$ be a field extension and $alpha in L$ algebraic over $K$ with minimal polynomial
  $m_alpha$. Then $m_alpha$ is irreducible and
  $ K(alpha) tilde.equiv K[x] slash (m_alpha), $
  so
  $ [K(alpha) : K] = "deg" m_alpha $
  with $K$-basis $(1, alpha, dots, alpha^(d - 1))$ where $d = "deg" m_alpha$.
] <co3-thm-simple-extension>

#proof[
  The evaluation map $"ev"_alpha : K[x] -> L$, $f |-> f(alpha)$, has a nonzero kernel because
  $alpha$ is algebraic; by @co3-lem-kx-pid the kernel is $(m)$ for a monic $m$, and minimality forces
  $m = m_alpha$. The polynomial $m_alpha$ is irreducible: if $m_alpha = f g$ with positive degrees,
  then $0 = f(alpha) g(alpha)$ in the field $L$, so one factor vanishes at $alpha$, contradicting
  minimality. So $(m_alpha)$ is maximal by @co3-thm-poly-quotient-field, the image $K[alpha]$ is a
  field, and it contains $K$ and $alpha$ and is contained in $K(alpha)$, hence equals $K(alpha)$.
  Then #part-ref(<co3-thm-first-iso-ring>, [the first isomorphism theorem for rings]) gives $K[x] slash (m_alpha) tilde.equiv K(alpha)$, and the classes of
  $1, x, dots, x^(d - 1)$ with $d = "deg" m_alpha$ form a $K$-basis by the division algorithm (@co3-thm-division-algorithm).
]

#example([Algebraic versus transcendental simple extensions])[
  (a) For $alpha = root(3, 2) in RR$, $x^3 - 2$ is monic, vanishes at $alpha$, and is irreducible over $QQ$,
  so $m_alpha (x) = x^3 - 2$. By @co3-thm-simple-extension, $QQ(root(3, 2)) tilde.equiv QQ[x] slash (x^3 - 2)$
  has degree $3$ and basis $(1, root(3, 2), root(3, 4))$, justifying the inverse calculation in @ext3B-ex-simple-degrees.

  (b) By contrast, in the rational-function field $QQ(t) = "Frac"(QQ[t])$ (@co3-sec-fractions), no nonzero
  polynomial $f(x) in QQ[x]$ satisfies $f(t) = 0$ (equality in $QQ[t]$ is coefficientwise), so $t$ is
  transcendental over $QQ$. The subring $QQ[t]$ is not a field ($t^(-1) in.not QQ[t]$), and $QQ(t)$
  is infinite-dimensional over $QQ$ because $1, t, t^2, dots$ are $QQ$-linearly independent.
] <ext3B-ex-alg-vs-trans>

== Fields of Fractions <ext3B-sec-fractions>

The field of fractions $"Frac" R$ of an integral domain, its universal property,
and the examples $QQ = "Frac" ZZ$ and $K(x) = "Frac" K[x]$ are established in
@co3-sec-fractions (@co3-thm-field-of-fractions). Notice what happens when $K = FF_p$ is the finite
field $ZZ slash p ZZ$: forming $"Frac"(FF_p [t])$ produces the infinite field $FF_p (t)$ of rational
functions in $t$ with characteristic $p$.

#example([The rational-function field $FF_p (t)$])[
  Elements of $FF_p (t)$ are ratios $u(t) slash v(t)$ with $u, v in FF_p [t]$ and $v != 0$. Unlike
  $FF_p$ itself, $FF_p (t)$ is infinite and contains elements like $t$ that have no $p$-th root in
  $FF_p (t)$: if $(u(t) slash v(t))^p = t$, then $u(t)^p = t v(t)^p$, whose left side has degree $p "deg" u$
  divisible by $p$ while the right side has degree $1 + p "deg" v equiv 1 (mod p)$. This non-$p$-th-power
  element $t$ generates the inseparable polynomial $x^p - t$ in @ext3B-sec-separable.
] <ext3B-ex-fpt>

== Splitting Fields <ext3B-sec-splitting>

Adjoining one root via $K[x] slash (p)$ can leave remaining nonlinear factors behind---as $x^3 - 2 = (x - root(3, 2))(x^2 + root(3, 2) x + root(3, 4))$ over $QQ(root(3, 2))$ illustrates. A *splitting field* is the smallest extension in which $f$ decomposes completely into linear factors.

#definition("Splitting field")[
  Let $K$ be a field and $f in K[x]$ nonconstant of degree $n >= 1$. An extension $L slash K$ is a
  *splitting field* of $f$ over $K$ if $f$ factors into linear factors in $L[x]$ and $L$ is generated
  over $K$ by all roots of $f$: there exist $c in K^times$ and $alpha_1, dots, alpha_n in L$ such that
  $
    f(x) = c product_(i=1)^n (x - alpha_i) "in" L[x] quad "and" quad L = K(alpha_1, dots, alpha_n).
  $
] <ext3B-def-splitting>

#example([Splitting fields of $x^2 - 2$ and $x^3 - 2$ over $QQ$])[
  (a) Over $QQ$, $x^2 - 2 = (x - sqrt(2))(x + sqrt(2))$ splits completely inside $QQ(sqrt(2))$, so
  $QQ(sqrt(2))$ is already its splitting field, of degree $2$.

  (b) For $f(x) = x^3 - 2$, let $alpha = root(3, 2) in RR$ and $omega = (-1 + i sqrt(3)) slash 2 in CC$,
  so $omega^2 + omega + 1 = 0$ and $omega^3 = 1$. In $CC[x]$,
  $ x^3 - 2 = (x - alpha)(x - alpha omega)(x - alpha omega^2). $
  Hence the splitting field is $L = QQ(alpha, alpha omega, alpha omega^2) = QQ(alpha, omega)$ (since
  $omega = (alpha omega) slash alpha$). As $QQ(alpha) subset.eq RR$ while $omega in.not RR$, the quadratic
  $x^2 + x + 1$ has no root in $QQ(alpha)$, so $[L : QQ(alpha)] = 2$ and by @co3-thm-tower-law,
  $[L : QQ] = 2 dot 3 = 6$.
] <ext3B-ex-splitting-cubic>

To prove that every polynomial $f in K[x]$ possesses a splitting field without assuming $CC$ or an ambient larger field in advance, we adjoin roots one factor at a time using $K[x] slash (p)$.

#theorem("Existence of splitting fields")[
  Let $K$ be a field and $f in K[x]$ nonconstant. Then a splitting field of $f$ over $K$
  exists.
] <ext3B-thm-splitting-exists>

#proof[
  *Proof strategy.* Induct on $"deg" f$. If $f$ has an irreducible factor $p$ of degree at least $2$, form the extension $K_1 = K[x] slash (p)$ containing one root $alpha$ of $p$, factor out $(x - alpha)$, and apply induction to the lower-degree quotient $g in K_1[x]$.

  Induct on the degree of $f$. If $f$ is linear, $K$ splits $f$; if every irreducible factor
  of $f$ is linear, $K$ itself is a splitting field. Otherwise choose an irreducible factor $p$ of degree at least
  $2$ and put $K_1 = K[x] slash (p)$, a field by @co3-thm-poly-quotient-field. The class of
  $x$ in $K_1$ is a root $alpha$ of $p$, hence of $f$, so $f = (x - alpha) g$ in $K_1 [x]$
  with $"deg" g = "deg" f - 1$ (@co3-cor-root-factor). By induction $g$ has a splitting field $L$ over $K_1$; then
  $L$ is generated over $K_1 = K(alpha)$ by the roots of $g$, so $L = K(alpha, "roots of" g)$
  is generated over $K$ by the roots of $f$, and $f$ splits completely in $L[x]$.
]

Proving uniqueness of splitting fields by induction on degree requires extending
an arbitrary base isomorphism $sigma : K -> K'$ rather than only the identity on
$K$, because after adjoining one root the induction compares splitting fields
over two isomorphic rather than identical simple extensions.

#lemma("Extending an isomorphism to a simple extension")[
  Let $sigma : K -> K'$ be an isomorphism of fields, $p in K[x]$ irreducible with image
  $p' = sigma(p)$, and let $alpha$, $alpha'$ be roots of $p$, $p'$ in extensions of $K$,
  $K'$. Then there is a unique isomorphism $tau : K(alpha) -> K'(alpha')$ whose restriction to
  $K$ is $sigma$ and which sends $alpha$ to $alpha'$.
] <ext3B-lem-extend>

#proof[
  Evaluation at $alpha$ is a homomorphism $K[x] -> K(alpha)$ with kernel $(p)$ (since $p$ is irreducible
  and monic up to a nonzero scalar in $K$, hence generates the kernel of $"ev"_alpha$), and at
  $alpha'$ one with kernel $(p')$; by @co3-thm-simple-extension the induced maps are
  isomorphisms $K[x] slash (p) tilde.equiv K(alpha)$ and $K'[x] slash (p') tilde.equiv K'(alpha')$. The
  isomorphism $sigma$ induces a ring isomorphism $K[x] -> K'[x]$ carrying $(p)$ onto $(p')$, hence
  an isomorphism $K[x] slash (p) -> K'[x] slash (p')$. Composing gives $tau : K(alpha) -> K'(alpha')$,
  which restricts to $sigma$ on $K$ and sends $alpha$ to $alpha'$. It is unique because $K(alpha)$ is
  generated over $K$ by $alpha$.
]

With @ext3B-lem-extend in hand, strong induction on $"deg" f$ proves the stronger base-isomorphism extension statement for splitting fields, from which uniqueness over a fixed base field $K$ follows immediately.

#theorem("Uniqueness of splitting fields")[
  Let $K$ be a field, $f in K[x]$ nonconstant, and let $L$, $L'$ be splitting fields of $f$
  over $K$. Then there is an isomorphism $L -> L'$ fixing $K$ pointwise. More generally, for any
  field isomorphism $sigma : K -> K'$, if $L slash K$ is a splitting field of $f$ and $L' slash K'$ is a splitting field of $sigma(f)$,
  then $sigma$ extends to an isomorphism $L -> L'$.
] <ext3B-thm-splitting-unique>

#proof[
  *Proof strategy.* Prove the second, stronger statement by induction on $"deg" f$. Match one irreducible factor $p$ of $f$ with $p' = sigma(p)$ via @ext3B-lem-extend to extend $sigma$ to $tau : K(alpha) -> K'(alpha')$, then apply the induction hypothesis to the degree-reduced quotients $f slash (x - alpha)$ and $sigma(f) slash (x - alpha')$.

  We induct on $n = "deg" f$. If every irreducible factor of $f$ in $K[x]$ is linear, then $f$ already splits over $K$, so $L = K$; likewise $sigma(f)$ splits over $K'$, so $L' = K'$, and $sigma$ itself is the desired isomorphism.

  Otherwise let $p in K[x]$ be an irreducible factor of $f$ of degree at least $2$, and set $p' = sigma(p) in K'[x]$, which is also irreducible because $sigma : K[x] -> K'[x]$ is a ring isomorphism. Since $f$ splits in $L[x]$ and $sigma(f)$ splits in $L'[x]$, choose roots $alpha in L$ of $p$ and $alpha' in L'$ of $p'$. By @ext3B-lem-extend, $sigma$ extends to an isomorphism $tau : K(alpha) -> K'(alpha')$ sending $alpha$ to $alpha'$.

  Over $K(alpha)$, write $f(x) = (x - alpha) g(x)$ with $g in K(alpha)[x]$ of degree $n - 1$. Applying the coefficientwise isomorphism $tau : K(alpha)[x] -> K'(alpha')[x]$ yields
  $ sigma(f)(x) = tau(f)(x) = (x - alpha') tau(g)(x). $
  Because $L$ is generated over $K$ by the roots of $f$ and $alpha in K(alpha)$, $L$ is generated over $K(alpha)$ by the roots of $g$, and $g$ splits in $L[x]$; thus $L slash K(alpha)$ is a splitting field of $g$. Likewise $L' slash K'(alpha')$ is a splitting field of $tau(g)$. Since $"deg" g = n - 1 < n$, the induction hypothesis extends $tau$ to an isomorphism $L -> L'$, which agrees with $sigma$ on $K$. Setting $K' = K$ and $sigma = id_K$ yields the first claim.
] <ext3B-thm-splitting-unique-proof>

== Separability and Characteristic <ext3B-sec-separable>

Before counting automorphisms of a splitting field, we must know whether all $"deg" p$ roots of an irreducible polynomial $p$ are *distinct*. That depends crucially on the characteristic of the base field.

#definition("Characteristic, prime subfield")[
  The *characteristic* of a field $K$ is the least positive $n$ with $n dot 1 = 0$, or $0$
  if there is none. The *prime subfield* is the smallest subfield of $K$; it is isomorphic
  to $QQ$ in characteristic $0$ and to $FF_p = ZZ slash p ZZ$ in characteristic $p$.
] <ext3B-def-characteristic>

The characteristic is the nonnegative generator of the kernel of the unique ring homomorphism $ZZ -> K$, so it is $0$ or a prime $p$ (if the characteristic were composite, $n = a b$ with $1 < a, b < n$, then $(a dot 1)(b dot 1) = n dot 1 = 0$ would give zero divisors in $K$). In characteristic $p$, the binomial coefficients $binom(p, j)$ are divisible by $p$ for $1 <= j <= p - 1$, so the map $F(x) = x^p$---called the *Frobenius* map---satisfies $(u + v)^p = u^p + v^p$ and $(u v)^p = u^p v^p$. It is an injective ring endomorphism of $K$, and is bijective whenever $K$ is finite.

#definition("Separable polynomial, separable element")[
  A nonconstant polynomial $f in K[x]$ is *separable* if its roots in a splitting field $L slash K$
  are pairwise distinct: writing $f(x) = c product_(i=1)^n (x - alpha_i)$ in $L[x]$,
  $
    forall i, j in {1, dots, n}, quad (i != j ==> alpha_i != alpha_j).
  $
  An algebraic element $alpha$ over $K$ is *separable* if $m_alpha$ is separable, and an algebraic
  extension $L slash K$ is *separable* if $forall alpha in L$, $alpha$ is separable over $K$.
] <ext3B-def-separable>

Testing separability does not require constructing a splitting field: the formal algebraic derivative $D(sum_i (a_i x^i)) = sum_(i >= 1) (i a_i x^(i - 1))$ satisfies the sum and product rules purely algebraically and detects repeated roots inside $K[x]$ via the Euclidean algorithm.

#lemma("Separability and the derivative")[
  Let $K$ be a field and $f in K[x]$ nonconstant. Then $f$ is separable if and only if
  $gcd(f, f') = 1$ in $K[x]$.
] <ext3B-lem-derivative>

#proof[
  Note first that $gcd(f, f')$ computed in $K[x]$ agrees with the gcd computed in $L[x]$ for any splitting field $L$ of $f$, because the Euclidean algorithm (@co3-thm-euclidean-algorithm) depends only on polynomial division and produces the same monic gcd in $K[x]$ and $L[x]$ (or via the Bezout identity $d = u f + v f'$).

  Suppose $alpha in L$ is a repeated root of $f$, so $f = (x - alpha)^2 g$ in $L[x]$. The product rule gives
  $f' = 2 (x - alpha) g + (x - alpha)^2 g'$, hence $f'(alpha) = 0$, and $x - alpha$ divides
  both $f$ and $f'$ in $L[x]$, so $gcd(f, f') != 1$. Conversely suppose $gcd(f, f') != 1$; since $f$ splits in $L[x]$, $f$ and $f'$ share a linear factor $x - alpha$ in $L[x]$, i.e., a common root $alpha$. From $f(alpha) = 0$ write $f = (x - alpha) h$ in $L[x]$; then
  $f' = h + (x - alpha) h'$, so $0 = f'(alpha) = h(alpha)$, giving $h = (x - alpha) k$ and
  $f = (x - alpha)^2 k$: the root $alpha$ is repeated.
]

In characteristic $0$, taking the derivative of a nonconstant polynomial never kills the leading term, making every irreducible polynomial automatically separable.

#theorem("Characteristic zero is separable")[
  Let $K$ be a field of characteristic $0$. Then every irreducible polynomial in $K[x]$ is
  separable, and every algebraic extension of $K$ is separable.
] <ext3B-thm-char0-separable>

#proof[
  Let $p$ be irreducible of degree $n >= 1$. Its derivative has degree $n - 1$ and is
  nonzero, since the coefficient of $x^(n - 1)$ in $p'$ is $n a_n$ with $n != 0$ in $K$ and
  $a_n != 0$. The monic gcd of $p$ and $p'$ divides the irreducible $p$, so it is $1$ or the monic associate of $p$, and it cannot be the latter because $"deg" p' < "deg" p$. So $gcd(p, p') = 1$ and $p$ is
  separable by @ext3B-lem-derivative. An algebraic element has an irreducible minimal
  polynomial, so it is separable.
]

In characteristic $p > 0$, however, $p$ itself vanishes in $K$, so $f'$ can vanish identically even for an irreducible polynomial.

#example([An inseparable irreducible polynomial over $FF_p (t)$])[
  Let $K = FF_p (t)$ from @ext3B-ex-fpt and consider $f(x) = x^p - t in K[x]$. In $K[x]$, its
  derivative is $f'(x) = p x^(p - 1) = 0$, so $gcd(f, f') = f != 1$ and @ext3B-lem-derivative shows $f$ is
  not separable. Indeed, if $alpha$ is a root of $f$ in a splitting field $L$, then $alpha^p = t$ gives
  $ f(x) = x^p - alpha^p = (x - alpha)^p, $
  so $f$ has only one root $alpha$ repeated $p$ times.

  Yet $f$ *is* irreducible over $K$: suppose $f = g h$ in $K[x]$ with $g$ monic of degree $1 <= k < p$.
  In $L[x]$, unique factorization of linear factors forces $g(x) = (x - alpha)^k = x^k - k alpha x^(k-1) + dots.c$.
  Since $g in K[x]$ and $k != 0$ in $FF_p$, its $x^(k - 1)$ coefficient gives $alpha in K = FF_p (t)$,
  contradicting @ext3B-ex-fpt. Thus $FF_p (t)[x] slash (x^p - t)$ is an inseparable extension of degree $p$
  whose only $K$-automorphism is the identity.
] <ext3B-ex-inseparable>

#proposition("Finite fields are perfect: irreducibles are separable")[
  Let $K$ be a finite field of characteristic $p$. Then every irreducible polynomial in $K[x]$ is separable.
] <ext3B-prop-finite-separable>

#proof[
  Let $f in K[x]$ be irreducible. If $gcd(f, f') != 1$, then $f | f'$ forces $f' = 0$ since $"deg" f' < "deg" f$. Thus every nonzero term $a_m x^m$ of $f$ has $p | m$, so $f(x) = sum_j (c_j x^(p j))$. Because $K$ is finite, the injective Frobenius map $a |-> a^p$ is surjective, so each $c_j = b_j^p$ for some $b_j in K$, yielding $f(x) = (sum_j (b_j x^j))^p$, contradicting irreducibility.
]

We now package two foundational counting lemmas needed both for the primitive element theorem and for the Galois group order: first, counting distinct $K$-embeddings of a finite separable extension; second, showing that every finite subgroup of a field's multiplicative group is cyclic.

#lemma("Counting embeddings of a finite separable extension")[
  Let $L = K(alpha_1, dots, alpha_r)$ be a finite extension of $K$, and let $N slash K$ be an extension in which the minimal polynomial $m_(alpha_j) in K[x]$ of each generator splits into distinct linear factors. Then there are exactly $[L : K]$ distinct field embeddings $L -> N$ that fix $K$ pointwise.
] <ext3B-lem-count-embeddings>

#proof[
  *Proof strategy.* Induct on the number of generators $r$. Each $K$-embedding of $M = K(alpha_1)$ into $N$ is uniquely determined by sending $alpha_1$ to one of the $[M : K]$ distinct roots of $m_(alpha_1)$ in $N$; over each image field $M_i subset.eq N$, the transported minimal polynomials of the remaining generators still split into distinct linear factors in $N$, so the induction hypothesis and @co3-thm-tower-law multiply the embedding counts.

  Induct on $r$. For $r = 0$, $L = K$ and the inclusion $K -> N$ is the unique $K$-embedding ($1 = [K : K]$). Assume $r >= 1$ and put $M = K(alpha_1)$. Let $d_1 = [M : K] = "deg" m_(alpha_1)$ (@co3-thm-simple-extension). Because $m_(alpha_1)$ splits into distinct linear factors in $N[x]$, it has $d_1$ distinct roots $beta_1, dots, beta_(d_1) in N$. Any $K$-embedding $M -> N$ must send $alpha_1$ to a root of $m_(alpha_1)$ in $N$, and conversely by @ext3B-lem-extend (with $sigma = id_K$ and $K' = K$) each $beta_i$ yields a unique $K$-embedding $tau_i : M -> N$ sending $alpha_1 |-> beta_i$.

  Fix $i$ and set $M_i = tau_i (M) subset.eq N$. Every $K$-embedding $L -> N$ restricts to some $tau_i$ on $M$, so it suffices to check that each $tau_i$ extends in exactly $[L : M]$ ways to $L -> N$. Now $L = M(alpha_2, dots, alpha_r)$, and for each $j >= 2$ the minimal polynomial $p_j in M[x]$ of $alpha_j$ over $M$ divides $m_(alpha_j)$ in $M[x]$. Thus $tau_i (p_j)$ divides $tau_i (m_(alpha_j)) = m_(alpha_j)$ in $N[x]$ and also splits into distinct linear factors. Give $N$ the structure of an extension of $M$ via $tau_i$. The induction hypothesis for the $(r - 1)$-generator extension $L slash M$ then gives exactly $[L : M]$ embeddings $L -> N$ extending $tau_i$. In total there are $d_1 dot [L : M] = [M : K][L : M] = [L : K]$ distinct $K$-embeddings $L -> N$.
]

#lemma("Finite subgroups of field multiplicative groups are cyclic")[
  Let $F$ be a field and $G <= F^times$ a finite subgroup of order $N$. Then $G$ is cyclic.
] <ext3B-lem-mult-cyclic>

#proof[
  For each positive divisor $d | N$, any element $g in G$ of order $d$ generates a cyclic subgroup $lr(chevron.l g chevron.r)$ of order $d$ whose elements are all roots of $x^d - 1 in F[x]$. By @co3-cor-root-factor (and induction on degree), $x^d - 1$ has at most $d$ roots in $F$, so *every* element of $G$ of order $d$ lies in $lr(chevron.l g chevron.r)$; since $lr(chevron.l g chevron.r) tilde.equiv ZZ slash d ZZ$ has exactly $phi(d)$ generators of order $d$ (where $phi(d)$ is the number of integers in ${1, dots, d}$ coprime to $d$), $G$ contains either $0$ or $phi(d)$ elements of order $d$.

  On the other hand, grouping the $N$ integers $1 <= k <= N$ according to $N slash gcd(k, N) = d$ gives $sum_(d | N) phi(d) = N$. Since every element of $G$ has order dividing $N$ by @co3-cor-lagrange-consequences, counting elements of $G$ by order yields
  $ N = sum_(d | N) abs({x in G : op("ord")(x) = d}) <= sum_(d | N) phi(d) = N. $
  Equality holds for every $d | N$; in particular $G$ has $phi(N) >= 1$ elements of order $N$, so $G$ is cyclic.
]

Combining @ext3B-lem-count-embeddings and @ext3B-lem-mult-cyclic proves that every finite separable extension can be generated by a single primitive element---for example, $QQ(sqrt(2), sqrt(3))$ is generated by $sqrt(2) + sqrt(3)$.

#theorem("Primitive element theorem")[
  Let $L slash K$ be a finite separable extension. Then there is an $alpha in L$ such that $L = K(alpha)$.
] <ext3B-thm-primitive-element>

#proof[
  *Proof strategy.* If $K$ is finite, $L^times$ is cyclic by @ext3B-lem-mult-cyclic and any generator generates $L$. If $K$ is infinite, induct on the number of generators to reduce to $L = K(alpha, beta)$; construct a splitting field $N$ of $m_alpha m_beta$, apply @ext3B-lem-count-embeddings to get $n = [L : K]$ distinct embeddings $sigma_i : L -> N$, and pick $c in K$ outside finitely many forbidden values so $sigma_i (alpha + c beta)$ are all distinct.

  If $K$ is finite, then $L$ is finite (a finite-dimensional vector space over a finite field). By @ext3B-lem-mult-cyclic, $L^times$ is cyclic; if $theta$ generates $L^times$, then every nonzero element of $L$ is a power of $theta$, so $L = K(theta)$.

  Assume now that $K$ is infinite. Because $[L : K]$ is finite, $L = K(alpha_1, dots, alpha_r)$ for finitely many elements (for instance, a $K$-basis of $L$). By induction on $r$, it suffices to treat the two-generator case $L = K(alpha, beta)$: replacing $alpha_1, alpha_2$ by a single generator $gamma$ drops the generator count by $1$ until one remains.

  Let $n = [L : K]$ and let $N$ be a splitting field of $m_alpha m_beta in K[x]$ over $K$, which exists by @ext3B-thm-splitting-exists. By @ext3B-lem-count-embeddings, there are $n$ distinct $K$-embeddings $sigma_1, dots, sigma_n : L -> N$. For each pair $i != j$, the equality
  $ sigma_i (alpha) + c sigma_i (beta) = sigma_j (alpha) + c sigma_j (beta) $
  can hold for at most one $c in K$: if $sigma_i (beta) != sigma_j (beta)$ it forces $c = -(sigma_i (alpha) - sigma_j (alpha)) slash (sigma_i (beta) - sigma_j (beta))$, whereas if $sigma_i (beta) = sigma_j (beta)$ we must have $sigma_i (alpha) != sigma_j (alpha)$ (since $sigma_i != sigma_j$ on $L = K(alpha, beta)$) so no $c in K$ solves it. Since there are finitely many pairs $(i, j)$ and $K$ is infinite, choose $c in K$ avoiding all forbidden values and put $gamma = alpha + c beta in L$.

  Then $sigma_1(gamma), dots, sigma_n (gamma)$ are $n$ pairwise distinct elements of $N$. Because each $sigma_i$ fixes $K$ pointwise, applying $sigma_i$ to $m_gamma (gamma) = 0$ gives $m_gamma (sigma_i (gamma)) = 0$, so $m_gamma$ has at least $n$ distinct roots in $N$. Hence $[K(gamma) : K] = "deg" m_gamma >= n = [L : K]$. Since $K(gamma) subset.eq L$, we conclude $L = K(gamma)$.
]

#example([A primitive element for $QQ(sqrt(2), sqrt(3))$])[
  Put $gamma = sqrt(2) + sqrt(3) in QQ(sqrt(2), sqrt(3))$. Clearly $QQ(gamma) subset.eq QQ(sqrt(2), sqrt(3))$.
  Conversely, $gamma^2 = 5 + 2 sqrt(6)$, so $sqrt(6) = (gamma^2 - 5) slash 2 in QQ(gamma)$, and multiplying by $gamma$ gives
  $ gamma^3 = (sqrt(2) + sqrt(3))(5 + 2 sqrt(6)) = 11 sqrt(2) + 9 sqrt(3) = 9 gamma + 2 sqrt(2). $
  Hence $sqrt(2) = (gamma^3 - 9 gamma) slash 2 in QQ(gamma)$ and $sqrt(3) = gamma - sqrt(2) in QQ(gamma)$,
  so $QQ(sqrt(2) + sqrt(3)) = QQ(sqrt(2), sqrt(3))$. Squaring $gamma^2 - 5 = 2 sqrt(6)$ gives
  $gamma^4 - 10 gamma^2 + 1 = 0$, the minimal polynomial of $gamma$ of degree $4$.
] <ext3B-ex-primitive-elem>

== The Galois Group and the Galois Correspondence <ext3B-sec-galois>

We now study the symmetries of an extension $L slash K$---the automorphisms of $L$ that leave every scalar in $K$ fixed.

#definition("Galois group, fixed field")[
  Let $L slash K$ be a field extension. The *Galois group* $"Gal"(L slash K)$ is the group of field
  automorphisms of $L$ fixing $K$ pointwise, and for any subgroup $H <= "Gal"(L slash K)$ the
  *fixed field* is the subfield fixed pointwise by $H$:
  $
    "Gal"(L slash K) &= {sigma in op("Aut")(L) : forall x in K, thin sigma(x) = x}, \
    L^H &= {x in L : forall sigma in H, thin sigma(x) = x}.
  $
] <ext3B-def-galois-group>

Notice that $L^H$ is always a subfield containing $K$ (since sums, products, and inverses of $H$-fixed elements stay $H$-fixed). However, $"Gal"(L slash K)$ can be smaller than $[L : K]$ unless $L$ contains all conjugate roots and those roots are distinct.

#definition("Galois extension")[
  A finite extension $L slash K$ is *Galois* if it is the splitting field of a separable
  polynomial over $K$.
] <ext3B-def-galois>

#example([Symmetries of $QQ(sqrt(2))$ versus $QQ(root(3, 2))$])[
  (a) $QQ(sqrt(2)) slash QQ$ is the splitting field of the separable polynomial $x^2 - 2$, hence Galois.
  Any $QQ$-automorphism $sigma$ sends $sqrt(2)$ to a root of $x^2 - 2$ in $QQ(sqrt(2))$, so $sigma(sqrt(2)) = plus.minus sqrt(2)$.
  Thus $"Gal"(QQ(sqrt(2)) slash QQ) = {id, sigma}$ has order $2 = [QQ(sqrt(2)) : QQ]$, and its fixed field is $QQ$.

  (b) By contrast, let $K_1 = QQ(root(3, 2)) subset.eq RR$. Any $QQ$-automorphism $tau : K_1 -> K_1$
  must send $root(3, 2)$ to a root of $x^3 - 2$ inside $K_1$. Because $K_1 subset.eq RR$ contains only
  one root of $x^3 - 2$, namely $root(3, 2)$ itself, $tau(root(3, 2)) = root(3, 2)$ forces $tau = id$.
  Here $|"Gal"(K_1 slash QQ)| = 1 < 3 = [K_1 : QQ]$, and $K_1^("Gal"(K_1 slash QQ)) = K_1 != QQ$: $K_1 slash QQ$ fails to be Galois because $x^3 - 2$ does not split in $K_1$.

  (c) Likewise, in @ext3B-ex-inseparable, $L = FF_p (t)[x] slash (x^p - t)$ splits $x^p - t = (x - alpha)^p$,
  yet any $FF_p (t)$-automorphism must send $alpha$ to the unique root $alpha$, so $|"Gal"(L slash FF_p (t))| = 1 < p$: splitting alone fails without separability.
] <ext3B-ex-galois-vs-nongalois>

To prove the fundamental correspondence between subgroups of $"Gal"(L slash K)$ and intermediate fields, we first need Artin's theorem showing that for any finite automorphism group $H$ of $L$, the degree $[L : L^H]$ matches $|H|$ exactly. The proof rests on a clean algebraic fact: distinct automorphisms cannot satisfy any nontrivial $L$-linear dependence relation.

#lemma("Distinct automorphisms are linearly independent")[
  Let $sigma_1, dots, sigma_m$ be distinct automorphisms of a field $L$. If
  $
    sum_i (a_i sigma_i (x)) = 0
  $
  for all $x in L$ (with $a_i in L$), then every $a_i = 0$.
] <ext3B-lem-independence>

#proof[
  *Proof strategy.* Assume a nontrivial relation and pick one of shortest length $k$. If $k >= 2$, pick $y$ separating $sigma_1$ and $sigma_k$, replace $x$ by $x y$, and subtract $sigma_k (y)$ times the original relation so the $k$-th term cancels and leaves a shorter nontrivial relation.

  Suppose a nontrivial relation exists and choose one with the fewest nonzero coefficients,
  renumbered $a_1, dots, a_k$. If $k = 1$ then $a_1 = 0$ because $sigma_1 (1) = 1$. So
  $k >= 2$, and $sigma_1 != sigma_k$, so some $y in L$ has $sigma_1 (y) != sigma_k (y)$. For
  every $x in L$, the assumed relation at $x y$ gives
  $
    sum_i (a_i sigma_i (x y)) = 0.
  $
  Since each $sigma_i$ is multiplicative, this yields
  $
    sum_i (a_i sigma_i (y) sigma_i (x)) = 0,
  $
  while multiplying the original relation by $sigma_k (y)$ gives
  $
    sum_i (a_i sigma_k (y) sigma_i (x)) = 0.
  $
  Subtracting, we obtain
  $
    sum_(i < k) (a_i (sigma_i (y) - sigma_k (y)) sigma_i (x)) = 0
  $
  for all $x$, a shorter
  nontrivial relation, because the coefficient of $sigma_1$ is
  $a_1 (sigma_1 (y) - sigma_k (y)) != 0$. Contradiction.
]

Now we establish Artin's fixed-field theorem, which controls the degree $[L : L^H]$ from both sides.

#theorem("Artin fixed-field theorem")[
  Let $H$ be a finite group of automorphisms of a field $L$, and let $F = L^H$. Then
  $ [L : F] = abs(H), quad "Gal"(L slash F) = H. $
] <ext3B-thm-artin-fixed-field>

#proof[
  *Proof strategy.* To show $[L : F] <= |H|$, assume $m + 1$ elements are $F$-independent, solve the homogeneous $m times (m+1)$ system $(sigma(x_j))$ in $L$, and take a shortest nonzero solution normalized with $a_1 = 1$: applying $tau in H$ permutes the rows and forces every $a_j in F$, giving an $F$-relation. For the reverse bound $m <= [L : F]$ and $"Gal"(L slash F) = H$, view automorphisms as independent vectors inside the $[L : F]$-dimensional $L$-space $"Hom"_F (L, L)$ via @ext3B-lem-independence.

  Put $m = abs(H)$. Suppose first that $[L : F] > m$, and choose $m + 1$ elements $x_1, dots, x_(m + 1)$ that are linearly independent over $F$. Consider the homogeneous system of $m$ equations in $m + 1$ unknowns over $L$:
  $
    sum_(j = 1)^(m + 1) (a_j sigma(x_j)) = 0 quad (sigma in H).
  $
  Because a homogeneous system over $L$ with fewer equations than unknowns has a nontrivial solution (by @co3-thm-rank-nullity applied to $L^(m+1) -> L^m$), choose a nonzero coefficient vector with the fewest nonzero entries, renumber so $a_1 != 0$, and scale so $a_1 = 1$. For any $tau in H$, apply $tau$ to the equation indexed by $tau^(-1) compose sigma$; since $tau$ fixes $0$ and $tau(tau^(-1)(sigma(x_j))) = sigma(x_j)$, we obtain
  $ sum_(j = 1)^(m + 1) (tau(a_j) sigma(x_j)) = 0 quad (sigma in H). $
  Subtract the original relation: the first coordinate $tau(1) - 1 = 0$ cancels. If any other coordinate differed, the difference would be a nonzero solution with fewer nonzero entries, contradicting minimality. Therefore $tau(a_j) = a_j$ for every $tau in H$, so each $a_j in F$. Evaluating the equation indexed by $id_L in H$ gives $sum_(j=1)^(m+1) (a_j x_j) = 0$, contradicting $F$-independence of the $x_j$. Thus $[L : F] <= m$.

  Since $[L : F]$ is finite, the $L$-vector space $"Hom"_F (L, L)$ has dimension $[L : F]$ over $L$: fixing an $F$-basis of $L$ identifies each $F$-linear map $L -> L$ with its tuple of $[L : F]$ values in $L$. Every automorphism in $H$ lies in $"Hom"_F (L, L)$, and @ext3B-lem-independence says they are linearly independent over $L$. Thus $m <= [L : F]$, proving $[L : F] = m$. Finally, $H <= "Gal"(L slash F)$; if any $phi in "Gal"(L slash F) minus H$ existed, adjoining it to $H$ would give $m + 1$ $L$-independent vectors inside $"Hom"_F (L, L)$ of $L$-dimension $m$, impossible. Hence $"Gal"(L slash F) = H$.
]

#example([Complex conjugation on $CC slash RR$])[
  Complex conjugation $sigma(z) = overline(z)$ on $CC$ satisfies $sigma^2 = id$, so $H = {id, sigma}$ has
  order $2$. Its fixed field is $CC^H = {z in CC : overline(z) = z} = RR$. By @ext3B-thm-artin-fixed-field,
  $[CC : RR] = 2$ and $"Gal"(CC slash RR) = {id, sigma}$.
] <ext3B-ex-complex-conj>

Next we count the automorphisms of any Galois extension $L slash K$ directly inside $L$ itself using @ext3B-lem-count-embeddings.

#theorem("The order of the Galois group")[
  Let $L slash K$ be a finite Galois extension. Then
  $ abs("Gal"(L slash K)) = [L : K]. $
] <ext3B-thm-galois-order>

#proof[
  Let $f in K[x]$ be a separable polynomial with splitting field $L$, and let $alpha_1, dots, alpha_r in L$ be its roots in $L$, so $L = K(alpha_1, dots, alpha_r)$. Each minimal polynomial $m_(alpha_j) in K[x]$ divides $f$, so it is separable and splits into distinct linear factors in $L[x]$. Applying @ext3B-lem-count-embeddings with $N = L$ gives exactly $[L : K]$ distinct $K$-embeddings $L -> L$. Every $K$-embedding $L -> L$ is an injective $K$-linear endomorphism of the finite-dimensional $K$-vector space $L$, hence surjective by @co3-thm-rank-nullity, and therefore a $K$-automorphism of $L$. Thus $abs("Gal"(L slash K)) = [L : K]$.
]

Pairing @ext3B-thm-galois-order with Artin's fixed-field theorem establishes the Galois correspondence between subgroups and intermediate fields.

#theorem("Fundamental theorem of Galois theory")[
  Let $L slash K$ be a finite Galois extension with group $G = "Gal"(L slash K)$. Then the
  maps $H |-> L^H$ and $M |-> "Gal"(L slash M)$ are mutually inverse, inclusion-reversing
  bijections between the subgroups of $G$ and the intermediate fields
  $K subset.eq M subset.eq L$. For every subgroup $H$,
  $[L : L^H] = abs(H)$ and $[L^H : K] = [G : H]$. A subgroup $H$ is normal in $G$ if and
  only if $L^H slash K$ is Galois, and then
  $ "Gal"(L^H slash K) tilde.equiv G slash H. $
] <ext3B-thm-ftgt>

#proof[
  *Proof strategy.* Write $Phi(H) = L^H$ (from subgroups $H <= G$ to intermediate fields $K subset.eq M subset.eq L$) and $Psi(M) = H_M := "Gal"(L slash M)$ (in the opposite direction). First, for any intermediate field $M$, note that $L slash M$ remains Galois, so $M subset.eq L^(H_M)$ and $[L : L^(H_M)] = abs(H_M) = [L : M]$, forcing $L^(H_M) = M$ ($Phi(Psi(M)) = M$). Second, apply @ext3B-thm-artin-fixed-field to $H$ to obtain $[L : L^H] = abs(H)$ and $"Gal"(L slash L^H) = H$ ($Psi(Phi(H)) = H$), establishing that $Phi$ and $Psi$ are mutually inverse bijections. Finally, match normal subgroups of $G$ with $G$-invariant (hence Galois) intermediate fields via the restriction homomorphism $G -> "Gal"(L^H slash K)$.

  *(Easy half: inclusions and bounds.)* Both maps reverse inclusions: an automorphism fixing
  the larger field fixes the smaller, and an element fixed by the larger subgroup is fixed by
  the smaller. Moreover, for any intermediate field $K subset.eq M subset.eq L$, the extension $L slash M$
  is Galois: $L$ is the splitting field over $K$ of a separable $f in K[x]$, so $f$ remains separable in
  $M[x]$ and its roots still generate $L$ over $M$. Applying @ext3B-thm-galois-order to $L slash M$ gives
  $abs("Gal"(L slash M)) = [L : M]$. Setting $M = L^H$, every $h in H$ fixes $L^H$ pointwise, so
  $H <= "Gal"(L slash L^H)$ and $abs(H) <= [L : L^H]$.

  *(Hard half: Artin's fixed-field theorem.)* Apply @ext3B-thm-artin-fixed-field to $H$ acting on $L$ with fixed field $L^H$; it gives $[L : L^H] = abs(H)$ and $"Gal"(L slash L^H) = H$, showing that $H |-> L^H |-> "Gal"(L slash L^H)$ is the identity on subgroups. For any intermediate field $M$, put $H_M = "Gal"(L slash M)$; clearly $M subset.eq L^(H_M)$, while @ext3B-thm-galois-order and @ext3B-thm-artin-fixed-field give $[L : M] = abs(H_M) = [L : L^(H_M)]$. By @co3-thm-tower-law, $[L^(H_M) : M] = 1$, so $L^("Gal"(L slash M)) = M$. In particular $L^G = K$, and for every $H <= G$,
  $ [L^H : K] = [L : K] slash [L : L^H] = abs(G) slash abs(H) = [G : H]. $

  *(Normality.)* If $H lt.closed.eq G$, then $G$ preserves $L^H$: for $g in G$ and $x in L^H$, every $h in H$ satisfies
  $h(g(x)) = g(g^(-1) h g)(x) = g(x)$ since $g^(-1) h g in H$, so $g(x) in L^H$. Thus restriction $g |-> g|_(L^H)$
  is a well-defined group homomorphism $Phi : G -> "Gal"(L^H slash K)$ with kernel $H$. By @co3-thm-first-iso,
  $"im" Phi tilde.equiv G slash H$ is a subgroup of $"Gal"(L^H slash K)$ of order $[G : H] = [L^H : K]$.
  Notice that every element $y in L^H$ is separable over $K$: if $y_1, dots, y_m$ are the distinct elements of the
  $G$-orbit of $y$ in $L$, then $q(x) = product_(i=1)^m (x - y_i)$ is invariant under every $g in G$, so its
  coefficients lie in $L^G = K$; because $q(y) = 0$ and $q$ has distinct roots, $m_y | q$ is separable.
  By @ext3B-thm-primitive-element we may therefore write $L^H = K(gamma)$ for some $gamma in L^H$. Let
  $gamma_1, dots, gamma_k in L^H$ be the distinct images of $gamma$ under $"im" Phi$; then the separable polynomial
  $p(x) = product_(i=1)^k (x - gamma_i)$ is fixed by $"im" Phi$, hence has coefficients in $(L^H)^("im" Phi) = L^G = K$
  (since $Phi(g)(x) = g(x)$ on $L^H$). Because $p(gamma) = 0$ and $p$ splits into distinct linear factors in
  $L^H = K(gamma)$, $L^H$ is the splitting field of the separable polynomial $p$ over $K$, so $L^H slash K$ is Galois.
  By @ext3B-thm-galois-order, $abs("Gal"(L^H slash K)) = [L^H : K] = abs("im" Phi)$, forcing $Phi$ to be surjective
  and giving $"Gal"(L^H slash K) tilde.equiv G slash H$.

  Conversely, if $L^H slash K$ is Galois, it is the splitting field over $K$ of some separable polynomial. Every $g in G$ carries each root of that polynomial in $L^H$ to a root in $L$, which already lies in $L^H$ because the polynomial splits in $L^H$; thus $g(L^H) subset.eq L^H$. Hence restriction defines a homomorphism $G -> "Gal"(L^H slash K)$ whose kernel is $H$, so $H lt.closed.eq G$.
] <ext3B-thm-ftgt-proof>

Let us put the Galois correspondence to work on two concrete lattices: an abelian extension where every subgroup is normal, and a non-abelian $S_3$ extension where one intermediate field fails to be Galois.

#example([The Galois correspondence for $QQ(sqrt(2), sqrt(3))$ and $QQ(root(3, 2), omega)$])[
  (a) The field $L = QQ(sqrt(2), sqrt(3))$ is the splitting field of the separable polynomial
  $(x^2 - 2)(x^2 - 3)$ over $QQ$, of degree $4$ (@ext3B-ex-biquadratic-tower). By @ext3B-thm-galois-order,
  $G = "Gal"(L slash QQ)$ has order $4$. Any $QQ$-automorphism must send $sqrt(2) |-> plus.minus sqrt(2)$
  and $sqrt(3) |-> plus.minus sqrt(3)$, so $G = {id, sigma, tau, sigma tau} tilde.equiv ZZ slash 2 ZZ times ZZ slash 2 ZZ$, where
  $sigma(sqrt(2)) = -sqrt(2), sigma(sqrt(3)) = sqrt(3)$ and $tau(sqrt(2)) = sqrt(2), tau(sqrt(3)) = -sqrt(3)$.
  The five subgroups of $G$ match the five intermediate fields via @ext3B-thm-ftgt:
  - ${id}$ fixes $L$ (degree $4$ over $QQ$);
  - $lr(chevron.l sigma chevron.r)$ fixes $QQ(sqrt(3))$, $lr(chevron.l tau chevron.r)$ fixes $QQ(sqrt(2))$, and $lr(chevron.l sigma tau chevron.r)$ fixes $QQ(sqrt(6))$ (each of degree $[G : H] = 2$ over $QQ$);
  - $G$ fixes $QQ$ (degree $1$).
  Since $G$ is abelian, every subgroup is normal, and all three quadratic intermediate fields are Galois over $QQ$.

  (b) For $E = QQ(root(3, 2), omega)$, the splitting field of $x^3 - 2$ of degree $6$ (@ext3B-ex-splitting-cubic),
  $G = "Gal"(E slash QQ)$ permutes the three distinct roots ${root(3, 2), root(3, 2) omega, root(3, 2) omega^2}$
  faithfully, giving an injective homomorphism $G arrow.r.hook S_3$. Since $|G| = [E : QQ] = 6 = |S_3|$,
  we have $G tilde.equiv S_3$. The subgroup $H = {"id", tau}$ of order $2$ generated by complex conjugation
  fixes $root(3, 2)$ and conjugates $omega |-> omega^2$, so $E^H = QQ(root(3, 2))$. Because $H$ is *not*
  normal in $S_3$ (@co3-ex-normal-vs-nonnormal), @ext3B-thm-ftgt explains why $QQ(root(3, 2)) slash QQ$
  is not Galois (@ext3B-ex-galois-vs-nongalois). Meanwhile, $A_3 lt.closed.eq S_3$ of index $2$ fixes $QQ(omega)$
  with $"Gal"(QQ(omega) slash QQ) tilde.equiv S_3 slash A_3 tilde.equiv ZZ slash 2 ZZ$.
] <ext3B-ex-galois-lattices>

== Finite Fields <ext3B-sec-finite>

Splitting fields of $x^(p^n) - x$ classify all finite fields up to isomorphism and make every finite-field Galois group cyclic.

#theorem("Finite fields")[
  Every finite field has $p^n$ elements for a prime $p$ and $n >= 1$; conversely, for each
  prime power $p^n$ there is exactly one field with $p^n$ elements up to isomorphism,
  denoted $FF_(p^n)$.
] <ext3B-thm-finite-fields>

#proof[
  *Proof strategy.* Viewing a finite field $F$ as a vector space over its prime subfield $FF_p$ gives $|F| = p^n$. Existence constructs a splitting field of $x^(p^n) - x$ over $FF_p$ and verifies that its roots already form a field; uniqueness identifies any field of order $p^n$ as a splitting field of $x^(p^n) - x$ via Lagrange's theorem and applies @ext3B-thm-splitting-unique.

  Let $F$ be a finite field. Its characteristic must be a prime $p$ (characteristic $0$ fields contain $QQ$ and are infinite), so its prime subfield is $FF_p$. Since $F$ is finite, it is finite-dimensional over $FF_p$ with some degree $n = [F : FF_p] >= 1$, giving $abs(F) = p^n$.

  For existence, let $L$ be a splitting field of $f(x) = x^(p^n) - x$ over $FF_p$, which exists by @ext3B-thm-splitting-exists, and let $S = {a in L : a^(p^n) = a}$ be the set of its roots in $L$. Notice $0, 1 in S$. Because $(a + b)^p = a^p + b^p$ in characteristic $p$, iterating $n$ times gives $(a + b)^(p^n) = a^(p^n) + b^(p^n) = a + b$ for $a, b in S$, and $(a b)^(p^n) = a^(p^n) b^(p^n) = a b$, while $(-a)^(p^n) = -a$ (for $p = 2$, $-a = a$; for odd $p$, $(-1)^(p^n) = -1$) and $(a^(-1))^(p^n) = (a^(p^n))^(-1) = a^(-1)$ for $a != 0$. Thus $S$ is a subfield of $L$, hence $S = L$ by minimality of the splitting field. Moreover $f'(x) = p^n x^(p^n - 1) - 1 = -1$, so $gcd(f, f') = 1$; by @ext3B-lem-derivative, $f$ has $p^n$ distinct roots in $S = L$, so $abs(L) = p^n$.

  For uniqueness, if $abs(F) = p^n$, then every $a in F^times$ satisfies $a^(p^n - 1) = 1$ by @co3-cor-lagrange-consequences applied to $F^times$. Multiplying by $a$ shows that every element of $F$ (including $0$) satisfies $x^(p^n) - x = 0$. Since $F$ has $p^n$ elements and $x^(p^n) - x$ has degree $p^n$, $F$ is generated over $FF_p$ by all roots of $x^(p^n) - x$ and splits it completely. Two such splitting fields are isomorphic over $FF_p$ by @ext3B-thm-splitting-unique.
]

#example([Explicit construction of $FF_4$ and $FF_9$])[
  (a) Over $FF_2$, the quadratic $p(x) = x^2 + x + 1$ has no roots ($p(0) = 1$, $p(1) = 1$), so it is
  irreducible. Thus $FF_4 tilde.equiv FF_2 [x] slash (x^2 + x + 1) = {0, 1, alpha, alpha + 1}$ where
  $alpha^2 = alpha + 1$. Note that $alpha^3 = alpha(alpha + 1) = alpha^2 + alpha = 1$, so $FF_4^times = lr(chevron.l alpha chevron.r)$
  is cyclic of order $3$, and every element satisfies $u^4 = u$. The Frobenius map $phi(u) = u^2$ fixes
  $0, 1$ and swaps $alpha <-> alpha + 1$, generating $"Gal"(FF_4 slash FF_2) tilde.equiv ZZ slash 2 ZZ$.

  (b) Over $FF_3$, $x^2 + 1$ has no roots ($0^2 + 1 = 1$, $(plus.minus 1)^2 + 1 = 2$), so
  $FF_9 tilde.equiv FF_3 [x] slash (x^2 + 1)$ has $9$ elements $a + b i$ with $i^2 = -1$. Here
  $(1 + i)^2 = 2 i$, $(1 + i)^4 = -1$, and $1 + i$ has order $8$, generating the cyclic group $FF_9^times$.
] <ext3B-ex-f4-f9>

Finally, we record the exact Galois group and multiplicative-group structure of every finite field.

#corollary("Frobenius generates the Galois group")[
  Let $F = FF_(p^n)$. Then $F slash FF_p$ is Galois, the Frobenius map $phi (x) = x^p$ is an automorphism of $F$ of
  order $n$, and $"Gal"(F slash FF_p)$ is cyclic of order $n$, generated by $phi$.
] <ext3B-cor-frobenius>

#proof[
  By the proof of @ext3B-thm-finite-fields, $F$ is the splitting field over $FF_p$ of the separable polynomial $x^(p^n) - x$, so $F slash FF_p$ is Galois and $"Gal"(F slash FF_p)$ has order $n = [F : FF_p]$ by @ext3B-thm-galois-order. The map $phi(x) = x^p$ is a ring homomorphism, injective because a field has no nonzero nilpotents and
  bijective because $F$ is finite. Its fixed field is $FF_p$ (if $x^p = x$ then $x$ is a root
  of $x^p - x$, which has at most $p$ roots, and all $p$ elements of $FF_p$ are roots), so $phi in "Gal"(F slash FF_p)$. Its order
  is $n$: $phi^n$ is the identity because $x^(p^n) = x$ for all $x in F$, while if $phi^d$
  were the identity for $1 <= d < n$ then all $p^n$ elements would satisfy $x^(p^d) - x = 0$, a
  polynomial with at most $p^d < p^n$ roots. So $lr(chevron.l  phi  chevron.r)$ has order $n = abs("Gal"(F slash FF_p))$,
  and hence equals all of $"Gal"(F slash FF_p)$.
]

Because $F^times$ is a finite subgroup of the multiplicative group of a field, @ext3B-lem-mult-cyclic applies immediately.

#corollary("The multiplicative group of a finite field is cyclic")[
  Let $F$ be a finite field. Then $F^times$ is cyclic.
] <ext3B-cor-multiplicative-cyclic>

#proof[
  Apply @ext3B-lem-mult-cyclic directly to $G = F^times <= F^times$, which is finite of order $p^n - 1$.
]

== Recap: Finite Fields <co3-sec-extensions.finite>

The existence and uniqueness of $FF_(p^n)$ (@ext3B-thm-finite-fields) rest
directly on @ext3B-thm-splitting-exists and @ext3B-thm-splitting-unique applied
to the separable polynomial $x^(p^n) - x$ over $FF_p$, while the cyclicity of
$"Gal"(FF_(p^n) slash FF_p)$ and $FF_(p^n)^times$ follows from bounding the
number of roots of a polynomial over a field by its degree.

Returning to the two questions from the opening: viewing $L slash K$ as a $K$-vector space turns degree into dimension and yields the tower law, while splitting fields and separability isolate the exact extensions---*Galois* extensions---for which automorphism subgroups match intermediate subfields in an inclusion-reversing bijection. Extended Note 1 pairs this Galois correspondence with solvable groups to characterize solvability by radicals and classical ruler-and-compass impossibilities, while Chapter 5 returns to linear algebra over fields to study eigenvalues and minimal polynomials of linear operators.

#key-idea[
  A simple algebraic extension is $K(alpha) tilde.equiv K[x] slash (m_alpha)$, and degrees multiply in towers ($[M : K] = [M : L][L : K]$). Every nonconstant polynomial has a splitting field, unique up to $K$-isomorphism, and when $L$ is the splitting field of a *separable* polynomial ($gcd(f, f') = 1$), $"Gal"(L slash K)$ has order $[L : K]$ and its subgroups stand in an inclusion-reversing bijection with the intermediate fields $K subset.eq M subset.eq L$, matching normal subgroups with Galois subextensions.
]

#reference-note[
  Fields of fractions, algebraic and splitting fields, separability, finite fields, and Galois theory correspond to Judson, *Abstract Algebra: Theory and Applications* (2026 ed.), #("\u{00A7}")#("\u{00A7}")18.1--18.2, #("\u{00A7}")#("\u{00A7}")21.1--21.3, #("\u{00A7}")22.1, and #("\u{00A7}")#("\u{00A7}")23.1--23.3; the vector-space viewpoint on extensions connects with Axler, *Linear Algebra Done Right* (4th ed.), #("\u{00A7}")3F. Applications to solvability by radicals and constructibility appear in Part IV's Extended Note 1, and Grothendieck's categorical unification of field Galois theory with covering spaces and #("\u{00E9}")tale fundamental groups appears in #note-ref(<p10-note-galois>, [Part X's Extended Note on Grothendieck's Galois theory]).
]

== Exercises <ext3B-sec-exercises>

#exercise("Degrees and splitting field for the cube root of two \u{25C6}")[
  Continue @co3-exer-cube-root with $alpha = root(3, 2) in RR$ and
  $omega = e^(2 pi i slash 3)$. (a) Apply @co3-thm-simple-extension to deduce
  $[QQ(alpha) : QQ] = 3$ with $QQ$-basis $(1, alpha, alpha^2)$. (b) Verify that
  $L = QQ(alpha, omega)$ is a splitting field of $x^3 - 2$ over $QQ$ and use
  @co3-thm-tower-law to compute $[L : QQ] = 6$. (c) Explain why $QQ(alpha) slash QQ$ is not
  Galois and identify the subgroup of $"Gal"(L slash QQ) tilde.equiv S_3$ that fixes
  $QQ(alpha)$ under @ext3B-thm-ftgt.
] <ext3B-exer-cube-root-splitting>

#exercise("A quartic with dihedral Galois group")[
  Let $f = x^4 - 2$ over $QQ$ and let $L$ be its splitting field. (a) Show that
  $L = QQ(root(4, 2), i)$ and compute $[L : QQ]$. (b) Show that $L slash QQ$ is Galois and
  determine $"Gal"(L slash QQ)$ as a group of order $8$. (c) Match the intermediate fields
  with the subgroups, checking the index formula of @ext3B-thm-ftgt. (d) Explain why
  $root(4, 2)$ generates a subfield that is not Galois over $QQ$, and name the subgroup.
] <ext3B-exer-quartic>

#exercise("The field with sixteen elements")[
  (a) Show that $x^4 + x + 1$ is irreducible over $FF_2$, and deduce that
  $FF_2 [x] slash (x^4 + x + 1)$ is a field with $16$ elements. (b) Compute the order of the
  class of $x$ in the multiplicative group. (c) Compute the Frobenius automorphism and check
  that it has order $4$, as @ext3B-cor-frobenius predicts. (d) Identify the subfield with $4$
  elements as the fixed field of the subgroup of order $2$.
] <ext3B-exer-f16>

#exercise("Separability in characteristic p")[
  Let $K = FF_p (t)$ and $f = x^p - t$. (a) Show that $f$ is irreducible over $K$ and that
  $f' = 0$, so @ext3B-lem-derivative shows that $f$ is not separable; identify the repeated
  root in a splitting field. (b) Explain why this cannot occur over a finite field, by
  showing that Frobenius is surjective there. (c) Show that the separable elements of a
  finite extension of a finite field form a subfield.
] <ext3B-exer-separable>
