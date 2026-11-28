#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Analytic Number Theory, Dirichlet $L$-Functions, and the Prime Number Theorem <p10-note-analytic-nt>

Core Chapters 1--6 of the algebraic number theory sequence develop prime factorization in Dedekind domains, splitting of primes, class groups, units, and local fields (#ref(<ant1-number-fields>)--@ant6-unit06). Yet fundamental quantitative questions about primes---how many primes lie below $x$, whether every coprime residue class $a mod q$ contains infinitely many primes, and how the class number $h_K$ and regulator $R_K$ of a number field $K$ relate to the distribution of prime ideals---belong to *analytic number theory*. Its central mechanism converts unique factorization into an *Euler product* for a complex analytic Dirichlet series, turning multiplicative arithmetic into poles, zeros, and contour integrals (#part-ref(<cha-c02>, [Part VII Chapter 2])).

== Dirichlet Series, Multiplicative Functions, and Euler Products <p10-ant-sec-euler>

#definition("Dirichlet series, Dirichlet convolution, and multiplicative functions")[
  + An *arithmetic function* is a map $f : NN_(>= 1) -> CC$. It is *multiplicative* if $f(1) = 1$ and $f(m n) = f(m) f(n)$ whenever $gcd(m, n) = 1$. A multiplicative function is *completely multiplicative* if this identity holds for all $m, n >= 1$.
  + The *Dirichlet convolution* of $f, g$ is $(f * g)(n) := sum_(d | n) f(d) g(n slash d)$, making arithmetic functions a commutative ring with identity $delta_1 (n) = [n = 1]$ and M#("\u{00F6}")bius inverse $mu * 1 = delta_1$.
  + The *Dirichlet series* attached to $f$ is $D_f (s) := sum_(n = 1)^infinity f(n) n^(-s)$ for $s = sigma + i t in CC$. Whenever $D_f (s)$ and $D_g (s)$ converge absolutely, $D_f (s) D_g (s) = D_(f * g)(s)$.
] <p10-ant-def-dirichlet>

#theorem("Euler product identity")[
  Let $f$ be a multiplicative arithmetic function such that $sum_(n = 1)^infinity |f(n)| n^(-sigma) < infinity$. Then for all $s in CC$ with $op("Re")(s) >= sigma$,
  $
    sum_(n = 1)^infinity f(n) / n^s = product_(p "prime") (1 + f(p) / p^s + f(p^2) / p^(2 s) + dots.c).
  $
  If $f$ is completely multiplicative, each local factor sums as a geometric series:
  $
    sum_(n = 1)^infinity f(n) / n^s = product_(p "prime") (1 - f(p) / p^s)^(-1),
  $
  and in particular $D_f (s) != 0$ throughout the half-plane of absolute convergence.
] <p10-ant-thm-euler-product>

#proof[
  For any $N >= 1$, let $S_N$ be the set of positive integers whose prime divisors all satisfy $p <= N$. By unique prime factorization in $ZZ$ and multiplicativity of $f$, multiplying out the finite product $P_N (s) := product_(p <= N) (sum_(k = 0)^infinity f(p^k) p^(-k s))$ (each series converges absolutely since it is a subseries of $sum |f(n)| n^(-sigma)$) gives $P_N (s) = sum_(n in S_N) f(n) n^(-s)$. Because every integer $1 <= n <= N$ lies in $S_N$,
  $
    |D_f (s) - P_N (s)| = |sum_(n in.not S_N) f(n) n^(-s)| <= sum_(n > N) |f(n)| n^(-sigma) -> 0 quad (N -> infinity).
  $
  When $f$ is completely multiplicative, $f(p^k) = f(p)^k$ and $|f(p) p^(-s)| < 1$ (since $sum_(k >= 0) |f(p)|^k p^(-k sigma) < infinity$), yielding $(1 - f(p) p^(-s))^(-1)$. Since $sum_p |f(p)| p^(-sigma) < infinity$, the infinite product converges to a nonzero limit.
] <p10-ant-proof-euler-product>

#example("Classical Dirichlet series and the Dedekind zeta function")[
  + *Riemann zeta function:* $zeta(s) := sum_(n = 1)^infinity n^(-s) = product_p (1 - p^(-s))^(-1)$ for $op("Re")(s) > 1$. Its multiplicative inverse is $1 slash zeta(s) = sum_(n = 1)^infinity mu(n) n^(-s)$, and its logarithmic derivative is $-zeta'(s) slash zeta(s) = sum_(n = 1)^infinity Lambda(n) n^(-s)$, where the *von Mangoldt function* is $Lambda(p^k) = log p$ and $0$ otherwise.
  + *Dedekind zeta function of a number field $K$:* Using unique factorization of nonzero ideals in $cal(O)_K$ (@ant3-unit03),
    $
      zeta_K (s) := sum_(0 != frak(a) subset.eq cal(O)_K) N(frak(a))^(-s) = product_(frak(p) "prime") (1 - N(frak(p))^(-s))^(-1) quad (op("Re")(s) > 1).
    $
] <p10-ant-ex-zeta>

== Meromorphic Continuation and the Functional Equation of $zeta(s)$ <p10-ant-sec-functional-eq>

To extract asymptotic information about primes from $zeta(s)$, we must continue $zeta(s)$ past the abscissa $op("Re")(s) = 1$. The cleanest mechanism combines the Mellin transform with Poisson summation (#part-ref(<cha-c05>, [Part VII Chapter 5])).

#lemma("Jacobi theta transformation via Poisson summation")[
  For $t > 0$, define the theta function $theta(t) := sum_(n in ZZ) e^(-pi n^2 t) = 1 + 2 psi(t)$, where $psi(t) := sum_(n = 1)^infinity e^(-pi n^2 t)$. Then
  $
    theta(1 / t) = sqrt(t) dot theta(t).
  $
] <p10-ant-lem-theta>

#proof[
  The Gaussian $g_t (x) = e^(-pi t x^2)$ belongs to the Schwartz space $cal(S)(RR)$ and has Fourier transform $hat(g)_t (xi) = integral_RR e^(-pi t x^2 - 2 pi i x xi) dif x = t^(-1 slash 2) e^(-pi xi^2 slash t)$. Applying the Poisson summation formula $sum_(n in ZZ) g_t (n) = sum_(m in ZZ) hat(g)_t (m)$ (#part-ref(<cha-c05>, [Part VII Chapter 5])) gives $theta(t) = t^(-1 slash 2) theta(1 slash t)$.
] <p10-ant-proof-theta>

#theorem("Riemann's functional equation and analytic continuation")[
  The completed zeta function $xi(s) := pi^(-s slash 2) Gamma(s slash 2) zeta(s)$ extends from $op("Re")(s) > 1$ to a meromorphic function on all of $CC$ with only simple poles at $s = 0$ and $s = 1$ (residues $-1$ and $+1$), and satisfies
  $
    xi(s) = xi(1 - s) quad forall s in CC without {0, 1}.
  $
  Consequently, $zeta(s)$ continues meromorphically to $CC$ with a single simple pole at $s = 1$ of residue $1$, trivial zeros at $s = -2, -4, -6, dots$, and $zeta(0) = -1 slash 2$.
] <p10-ant-thm-functional-eq>

#proof[
  For $op("Re")(s) > 1$, substituting $u = pi n^2 t$ into the Gamma integral $Gamma(s slash 2) = integral_0^infinity u^(s slash 2 - 1) e^(-u) dif u$ yields $pi^(-s slash 2) Gamma(s slash 2) n^(-s) = integral_0^infinity t^(s slash 2 - 1) e^(-pi n^2 t) dif t$. Summing over $n >= 1$ (justified by Tonelli's theorem for $op("Re")(s) > 1$) gives $xi(s) = integral_0^infinity t^(s slash 2 - 1) psi(t) dif t$. Split the integral at $t = 1$ and substitute $t |-> 1 slash t$ on $(0, 1)$, using $psi(1 slash t) = sqrt(t) psi(t) + (sqrt(t) - 1) slash 2$ from @p10-ant-lem-theta:
  $
    xi(s) = - 1 / s - 1 / (1 - s) + integral_1^infinity (t^(s slash 2 - 1) + t^((1 - s) slash 2 - 1)) psi(t) dif t.
  $
  Because $psi(t) = O(e^(-pi t))$ as $t -> infinity$, the remaining integral defines an *entire* function of $s$ manifestly invariant under $s <-> 1 - s$. Dividing by $pi^(-s slash 2) Gamma(s slash 2)$ (whose simple poles at $s = 0, -2, -4, dots$ cancel the pole of $xi$ at $0$ and force zeros of $zeta$ at $-2 k$) yields all claims.
] <p10-ant-proof-functional-eq>

#remark("Analytic class number formula for Dedekind zeta functions")[
  For a number field $K$ with $r_1$ real embeddings, $r_2$ pairs of complex embeddings, discriminant $D_K$, $w_K$ roots of unity, class number $h_K$, and regulator $R_K$ (@ant5-unit), Hecke's generalization of @p10-ant-thm-functional-eq shows that $zeta_K (s)$ has a simple pole at $s = 1$ with residue
  $
    op("Res")_(s = 1) zeta_K (s) = (2^(r_1) (2 pi)^(r_2) h_K R_K) / (w_K sqrt(|D_K|)).
  $
  This residue combines the discriminant, signature, roots of unity, class number, and regulator in one analytic quantity.
] <p10-ant-rem-class-number>

== Dirichlet Characters, $L(1, chi) != 0$, and Primes in Arithmetic Progressions <p10-ant-sec-dirichlet>

#definition([Dirichlet character and Dirichlet $L$-function])[
  Fix a modulus $q >= 1$. A *Dirichlet character* modulo $q$ is a completely multiplicative arithmetic function $chi : NN_(>= 1) -> CC$ induced by a group homomorphism $(ZZ slash q ZZ)^times -> SS^1$ extended by $chi(n) = 0$ whenever $gcd(n, q) > 1$. The *principal character* $chi_0$ takes value $1$ on all integers coprime to $q$. Its *Dirichlet $L$-function* is
  $
    L(s, chi) := sum_(n = 1)^infinity chi(n) / n^s = product_(p "prime") (1 - chi(p) / p^s)^(-1) quad (op("Re")(s) > 1).
  $
] <p10-ant-def-l-function>

#lemma([Character orthogonality and analyticity of non-principal $L$-functions])[
  Let $q >= 1$ and $phi(q) = |(ZZ slash q ZZ)^times|$.
  + *(Orthogonality)* For all $a, n$ coprime to $q$, $sum_(chi mod q) overline(chi(a)) chi(n) = phi(q)$ if $n equiv a (mod q)$ and $0$ otherwise; for every non-principal $chi != chi_0$, $sum_(n = 1)^q chi(n) = 0$.
  + *(Continuation to $op("Re")(s) > 0$)* If $chi != chi_0$, then the partial sums $A(x) = sum_(n <= x) chi(n)$ are bounded, so by Abel summation $L(s, chi) = s integral_1^infinity A(x) x^(-s - 1) dif x$ converges and is holomorphic on the entire half-plane $op("Re")(s) > 0$.
] <p10-ant-lem-orthogonality>

#proof[
  Orthogonality is the specialization of finite abelian character orthogonality (#part-ref(<co4-unit-representation>, [Part IV Chapter 6]), #note-ref(<p7-note-abstract-harmonic>, [Part VII Extended Note 4])) to $G = (ZZ slash q ZZ)^times$. Because $chi$ is $q$-periodic with zero sum over a full period, $|A(x)| <= q$ for all $x >= 1$. For $op("Re")(s) > 1$, summation by parts gives $sum_(n = 1)^N chi(n) n^(-s) = A(N) N^(-s) + s integral_1^N A(x) x^(-s - 1) dif x$; as $N -> infinity$, the boundary term vanishes and the integral converges locally uniformly on $op("Re")(s) > 0$.
] <p10-ant-proof-orthogonality>

#theorem("Dirichlet's theorem on primes in arithmetic progressions")[
  For every $q >= 1$ and every integer $a$ with $gcd(a, q) = 1$, there are infinitely many primes $p equiv a (mod q)$; more precisely,
  $
    sum_(p equiv a (mod q)) (log p) / p^s = 1 / phi(q) dot 1 / (s - 1) + O(1) quad (s -> 1^+).
  $
] <p10-ant-thm-dirichlet-ap>

#proof[
  Taking logarithmic derivatives of the Euler products in @p10-ant-def-l-function and summing against $overline(chi(a))$ using @p10-ant-lem-orthogonality gives, for $s > 1$,
  $
    sum_(p equiv a (mod q)) (log p) / p^s = 1 / phi(q) (- (L'(s, chi_0)) / L(s, chi_0) - sum_(chi != chi_0) overline(chi(a)) (L'(s, chi)) / L(s, chi)) + O(1),
  $
  where the $O(1)$ absorbs prime powers $p^k$ ($k >= 2$). Since $L(s, chi_0) = zeta(s) product_(p | q) (1 - p^(-s))$ has a simple pole at $s = 1$, $-L'(s, chi_0) slash L(s, chi_0) = (s - 1)^(-1) + O(1)$. The entire theorem therefore reduces to showing $L(1, chi) != 0$ for every $chi != chi_0$.
  Consider the product $F(s) := product_(chi mod q) L(s, chi)$ for $s > 1$. Its logarithm is
  $
    log F(s) = sum_(chi mod q) sum_p sum_(k >= 1) (chi(p^k)) / (k p^(k s)) = phi(q) sum_(p^k equiv 1 (mod q)) 1 / (k p^(k s)) >= 0,
  $
  so $F(s) >= 1$ for all real $s > 1$. Suppose $L(1, chi_1) = 0$ for some $chi_1 != chi_0$.
  + If $chi_1$ is non-real, then $overline(chi_1) != chi_1$ also vanishes at $s = 1$. The two zeros outweigh the single simple pole of $L(s, chi_0)$, so $F(s) -> 0$ as $s -> 1^+$, contradicting $F(s) >= 1$.
  + If $chi_1$ is real, consider $zeta(s) L(s, chi_1)$ instead. It is holomorphic throughout $op("Re")(s) > 0$ because the zero at $1$ cancels the pole of $zeta$. For $op("Re")(s) > 1$ its Dirichlet series has multiplicative coefficients $a(n) = sum_(d | n) chi_1(d)$. Each prime-power factor $a(p^j) = sum_(r=0)^j chi_1(p)^r$ is nonnegative, and it is at least $1$ for even $j$, so $a(m^2) >= 1$ for every $m >= 1$. Landau's theorem says that the finite abscissa of convergence of a Dirichlet series with nonnegative coefficients is a singularity on the real axis. The series diverges at $s = 1 slash 2$ by comparison with $sum_(m >= 1) a(m^2) slash m$, so its abscissa lies in $[1 slash 2, 1]$. This contradicts holomorphy throughout $op("Re")(s) > 0$.
] <p10-ant-proof-dirichlet-ap>

== Non-Vanishing on $op("Re")(s) = 1$ and the Prime Number Theorem <p10-ant-sec-pnt>

The Prime Number Theorem asserts $pi(x) tilde x slash log x$ as $x -> infinity$, equivalently $psi(x) := sum_(n <= x) Lambda(n) tilde x$. Its analytic heart is the absence of zeros of $zeta(s)$ on the boundary line $op("Re")(s) = 1$.

#theorem([Hadamard--de la Vall#("\u{00E9}")e Poussin non-vanishing on $op("Re")(s) = 1$])[
  For every $t in RR without {0}$, $zeta(1 + i t) != 0$. At $t = 0$, $zeta$ has a pole, not a zero.
] <p10-ant-thm-nonvanishing>

#proof[
  Suppose for contradiction that $zeta(1 + i t) = 0$ for some $t != 0$, of multiplicity $m >= 1$. For any $sigma > 1$, the trigonometric inequality $3 + 4 cos theta + cos(2 theta) = 2 (1 + cos theta)^2 >= 0$ applied to $theta = -t log(p^k)$ yields
  $
    log |zeta(sigma)^3 zeta(sigma + i t)^4 zeta(sigma + 2 i t)| = sum_(p, k >= 1) (3 + 4 cos(k t log p) + cos(2 k t log p)) / (k p^(k sigma)) >= 0,
  $
  so $|zeta(sigma)^3 zeta(sigma + i t)^4 zeta(sigma + 2 i t)| >= 1$ for all $sigma > 1$. On the other hand, as $sigma -> 1^+$, $zeta(sigma) = O((sigma - 1)^(-1))$, $zeta(sigma + i t) = O((sigma - 1)^m)$, and $zeta(sigma + 2 i t) = O(1)$ (holomorphic at $1 + 2 i t$ since $2 t != 0$). Multiplying gives
  $
    1 <= |zeta(sigma)^3 zeta(sigma + i t)^4 zeta(sigma + 2 i t)| = O((sigma - 1)^(4 m - 3)) -> 0 quad (sigma -> 1^+)
  $
  because $4 m - 3 >= 1$, a contradiction.
] <p10-ant-proof-nonvanishing>

#theorem("The Prime Number Theorem")[
  Let $pi(x) := |{p <= x : p "prime"}|$ and $psi(x) := sum_(n <= x) Lambda(n)$. Then
  $
    lim_(x -> infinity) psi(x) / x = 1 #h(2em) "and equivalently" #h(2em) lim_(x -> infinity) (pi(x) log x) / x = 1.
  $
] <p10-ant-thm-pnt>

#proof-sketch[
  By @p10-ant-thm-nonvanishing and @p10-ant-thm-functional-eq, the function $g(s) := -zeta'(s) slash zeta(s) - 1 slash (s - 1)$ extends holomorphically to an open neighborhood of the closed half-plane $op("Re")(s) >= 1$. Rewriting $-zeta'(s) slash zeta(s) = s integral_1^infinity psi(x) x^(-s - 1) dif x$ via Abel summation and applying Newman's analytic Tauberian theorem (contour integration of $integral_0^infinity (psi(e^u) e^(-u) - 1) e^(-z u) dif u$ along a shifted rectangular contour hugging $op("Re")(z) = 0$) yields $psi(x) slash x -> 1$ (since $psi(x) = O(x)$ by Chebyshev's elementary bound). Finally, partial summation between $theta.alt(x) = sum_(p <= x) log p = psi(x) + O(sqrt(x) log x)$ and $pi(x)$ converts $psi(x) tilde x$ into $pi(x) tilde x slash log x$.
] <p10-ant-proof-pnt>

#key-idea[
  *From Euler products to prime asymptotics.* The analytic proof of the prime number theorem encodes unique factorization in an Euler product, continues $zeta(s)$ to the line $op("Re")(s) = 1$, and uses non-vanishing away from the simple pole at $s = 1$ to obtain an asymptotic count. The *Riemann Hypothesis*---that every nontrivial zero of $zeta(s)$ has $op("Re")(s) = 1 slash 2$---is equivalent to the square-root error term $psi(x) = x + O(x^(1 slash 2) log^2 x)$.
] <p10-ant-key-pipeline>

== Exercises <p10-ant-sec-exercises>

#exercise("Dirichlet convolution identities")[
  Using Euler products (@p10-ant-thm-euler-product), prove that for $op("Re")(s) > 2$: $sum_(n = 1)^infinity d(n) n^(-s) = zeta(s)^2$, $sum_(n = 1)^infinity sigma_1 (n) n^(-s) = zeta(s) zeta(s - 1)$, and $sum_(n = 1)^infinity phi(n) n^(-s) = zeta(s - 1) slash zeta(s)$.
] <p10-ant-ex-identities>

#exercise("Special values from the functional equation")[
  Use @p10-ant-thm-functional-eq together with $zeta(2) = pi^2 slash 6$ and $Gamma(1 slash 2) = sqrt(pi)$ to compute $zeta(-1) = -1 slash 12$ and $zeta(0) = -1 slash 2$.
] <p10-ant-ex-special-values>

#exercise([Explicit non-vanishing for $q = 4$])[
  Let $chi_4$ be the unique non-principal Dirichlet character modulo $4$ ($chi_4 (1) = 1$, $chi_4 (3) = -1$). Evaluate $L(1, chi_4) = sum_(k = 0)^infinity (-1)^k slash (2 k + 1) = pi slash 4 != 0$ directly, and relate this via @p10-ant-rem-class-number to the class number $h_(QQ(i)) = 1$ of the Gaussian integers.
] <p10-ant-ex-q4>

#exercise([Equivalence of $psi(x) tilde x$ and $pi(x) tilde x slash log x$])[
  Using Chebyshev's relation $psi(x) = sum_(k >= 1) theta.alt(x^(1 slash k))$ and Abel summation $pi(x) = theta.alt(x) slash log x + integral_2^x theta.alt(t) slash (t log^2 t) dif t$, prove directly that $psi(x) slash x -> 1$ iff $pi(x) (log x) slash x -> 1$.
] <p10-ant-ex-pnt-equiv>
