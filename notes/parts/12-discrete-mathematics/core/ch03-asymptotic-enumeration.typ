#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide

= Asymptotic Enumeration <dm-a-chapter>

Chapter 1 packaged exact counting sequences inside closed expressions such as $binom(n, k)$ and formal power series such as $x slash (1 - x - x^2)$ or $exp(e^x - 1)$. Yet an exact formula or formal power series does not by itself reveal how large the $n$-th count is when $n$ grows: it is not immediately clear from the recurrence for binary trees whether the twentieth Catalan number is closer to $10^6$ or $10^10$, nor whether labeled trees on $n$ vertices form a noticeable fraction of all labeled graphs.

How do we turn exact factorial formulas and generating functions into explicit growth scales as $n -> infinity$? Two complementary mechanisms do the work: integral comparison and Stirling's formula tame products and binomial coefficients, while viewing a convergent generating function in the complex plane ties its coefficient growth directly to the location and type of its nearest singularity.

#prerequisites[
  - *Formal Part XII Core:* Ordinary and exponential generating functions, formal power series inversion, binomial coefficients, and Bell numbers (@dm-c-def-ogf, @dm-c-def-egf, @dm-c-thm-binomial, @dm-c-thm-bell-egf); labeled graph counts (@dm-g-def-graph).
  - *Formal analytic background:* Sequences, limits, and infinite series from Part VI, #part-ref(<ra-u01-sec-sequences>, [Chapter 1, Completeness, Sequences, and Series])\; Riemann integration of continuous functions from Part VI, #part-ref(<ra-u04-def-riemann>, [Chapter 4, Riemann Integration])\; and holomorphic functions and Cauchy's residue theorem from Part VII, #part-ref(<cha-c01>, [Chapter 1]) and #part-ref(<cha-c02-thm-residue-extraction>, [Chapter 2]), used only in the cited analytic transfer theorem.
  - *Informal intuition (for motivation only):* Exponential versus polynomial growth rates and Taylor series radii in $CC$ motivate definitions and are never used inside Core proofs.
]

#reading-guide((
  ([Growth scales and Stirling's formula], [Keller--Trotter, *Applied Combinatorics*, 2017, #("\u{00A7}")#("\u{00A7}")4.2--4.4], [#("\u{00A7}")1]),
  ([Generating functions and coefficient asymptotics], [Flajolet--Sedgewick, *Analytic Combinatorics*, Chs. I--VI], [#("\u{00A7}")#("\u{00A7}")2--4]),
  ([Partitions and asymptotic enumeration], [Flajolet--Sedgewick, Ch. VIII; Hardy--Ramanujan, partition asymptotics], [#("\u{00A7}")5]),
))

== Growth rates and counting estimates <dm-a-sec-growth>

Before approximating factorials or generating functions, we fix precise notation to compare two positive sequences: whether one dominates the other up to a constant factor, grows strictly slower, or agrees in leading constant.

#definition("Asymptotic growth notation")[
  Let $(a_n)$ and $(b_n)$ be sequences of positive real numbers. As $n -> infinity$:
  + *$a_n = O(b_n)$* if there exist constants $C > 0$ and $n_0$ such that $a_n <= C b_n$ for all $n >= n_0$.
  + *$a_n = Omega(b_n)$* if $b_n = O(a_n)$, and *$a_n = Theta(b_n)$* if both $a_n = O(b_n)$ and $a_n = Omega(b_n)$.
  + *$a_n = o(b_n)$* if $lim_(n -> infinity) a_n slash b_n = 0$.
  + *$a_n tilde.op b_n$* (*asymptotic equivalence*) if $lim_(n -> infinity) a_n slash b_n = 1$.
  In quantifier form:
  $
    a_n = O(b_n) &<=> exists C > 0, exists n_0 in NN, forall n >= n_0, space a_n <= C b_n, \
    a_n = Omega(b_n) &<=> exists c > 0, exists n_0 in NN, forall n >= n_0, space a_n >= c b_n, \
    a_n = Theta(b_n) &<=> exists c, C > 0, exists n_0 in NN, forall n >= n_0, \
      &quad c b_n <= a_n <= C b_n, \
    a_n = o(b_n) &<=> forall epsilon > 0, exists n_0 in NN, forall n >= n_0, space a_n <= epsilon b_n, \
    a_n tilde.op b_n &<=> forall epsilon > 0, exists n_0 in NN, forall n >= n_0, \
      &quad |a_n slash b_n - 1| <= epsilon.
  $
] <dm-a-def-asymptotics>

The distinction between $Theta$ and $tilde.op$ is essential: $O$ and $Theta$ absorb constant factors and lower-order terms, whereas $tilde.op$ fixes the exact leading coefficient. Similarly, comparing logarithms separates superexponential scales where ratios diverge too fast to inspect directly.

#example("Comparing asymptotic scales and superexponential counts")[
  + *Constants and equivalence:* For $a_n = 2 n^2 + 5 n + 1$, we have $a_n = O(n^2)$ and $a_n = Theta(n^2)$, as well as $a_n = o(n^2 log n)$. Furthermore, $a_n tilde.op 2 n^2$ because $(2 n^2 + 5 n + 1) slash (2 n^2) -> 1$, whereas $a_n$ is *not* $tilde.op n^2$ (the ratio tends to $2$, not $1$).
  + *Labeled trees versus labeled graphs:* On $n$ labeled vertices, there are $2^(binom(n, 2))$ simple graphs (one binary choice per unordered vertex pair) and $n^(n - 2)$ labeled trees (Cayley's formula). Taking natural logarithms gives $binom(n, 2) log 2 = Theta(n^2)$ versus $(n - 2) log n = Theta(n log n)$. Already at $n = 10$, $2^45 approx 3.5 times 10^13$ dwarfs $10^8$, and as $n -> infinity$, $n^(n - 2) = o(2^(binom(n, 2)))$.
] <dm-a-ex-growth-scales>

#theorem("Stirling's formula")[
  As $n -> infinity$,
  $ n! tilde.op sqrt(2 pi n) (n slash e)^n . $
] <dm-a-thm-stirling>

#reference-note[
  Stirling's formula is stated here as a standard asymptotic theorem, not proved. It is the analytic input for the coefficient estimates below. A useful consequence, obtained by substituting @dm-a-thm-stirling into $n! slash (k! (n - k)!)$, is
  $ binom(n, k) tilde.op exp(n H(p_n)) slash sqrt(2 pi n p_n (1 - p_n)) $
  whenever $p_n = k slash n -> p in (0, 1)$, where $H(x) = -x log x - (1 - x) log(1 - x)$ is the binary entropy in natural logarithms.
]

Unlike the entropy asymptotic above (which requires $k slash n -> p in (0, 1)$ as $n -> infinity$), a non-asymptotic upper bound holds for *every* $n$ and $k$ and is proved directly by comparing the logarithm of $k!$ against a Riemann integral.

#lemma("Uniform upper bound on binomial coefficients")[
  For all integers $1 <= k <= n$,
  $ binom(n, k) <= (e n slash k)^k . $
] <dm-a-lem-binomial-bound>

*Proof strategy.* Bound $binom(n, k) <= n^k slash k!$, then lower-bound $log(k!) = sum_(j=1)^k log j$ by the integral of the increasing function $log x$ over $[1, k]$.

#proof[
  Since $n (n - 1) dots.c (n - k + 1) <= n^k$, we have $binom(n, k) <= n^k slash k!$. Because $x mapsto log x$ is increasing on $[1, k]$, each term $log j$ for $j >= 2$ satisfies $log j >= integral_(j - 1)^j (log x) dif x$, while $log 1 = 0$. Summing over $j = 1, dots, k$ gives
  $
    log(k!)
    &= sum_(j = 1)^k log j >= integral_1^k (log x) dif x \
    &= k log k - k + 1 >= k log k - k .
  $
  Exponentiating yields $k! >= (k slash e)^k$, and substituting into $n^k slash k!$ gives $binom(n, k) <= (e n slash k)^k$.
]

#example("Uniform bound versus exact entropy asymptotic")[
  When $k = 3$ is fixed and $n -> infinity$, @dm-a-lem-binomial-bound gives $binom(n, 3) <= (e slash 3)^3 n^3 = O(n^3)$, matching the true $Theta(n^3)$ scale (specifically $n^3 slash 6$). By contrast, in the central regime $k = n slash 2$ ($p = 1 slash 2$, even $n$), Stirling's entropy formula gives $H(1 slash 2) = log 2$ and $binom(n, n slash 2) tilde.op 2^n slash sqrt(pi n slash 2)$, whereas @dm-a-lem-binomial-bound gives $(2 e)^(n slash 2) approx (2.3316)^n$, overshooting the exponential base $2$.
] <dm-a-ex-binomial-scales>

== Dominant singularities of generating functions <dm-a-sec-singularity>

#recall("Formal generating functions")[
  By @dm-c-def-ogf, the ordinary generating function of $(a_n)_(n >= 0)$ is the formal series $A(z) = sum_(n >= 0) a_n z^n$, where algebraic operations require no convergence. When $A(z)$ does converge on an open disk in $CC$, complex analysis relates its coefficients to singularities on the boundary circle.
]

Whenever coefficients satisfy $limsup_(n -> infinity) |a_n|^(1 slash n) < infinity$, the power series $A(z) = sum_(n >= 0) a_n z^n$ converges absolutely on a disk $|z| < rho$ of positive radius $rho = 1 slash limsup_(n -> infinity) |a_n|^(1 slash n)$ (when the limit superior is $0$, $rho = infinity$). This formula determines the exponential rate in the limit superior, not necessarily along every subsequence. For finite $rho$, Cauchy's estimate gives $|[z^n] A(z)| = O((rho - epsilon)^(-n))$ for every $0 < epsilon < rho$; for infinite $rho$, it gives $O(r^(-n))$ for every fixed finite radius $r > 0$. A singularity on $|z| = rho$ prevents the series from extending analytically to any strictly larger disk.

#definition("Dominant singularity and Delta-domain")[
  Let $F(z) = sum_(n >= 0) f_n z^n$ be a power series with finite positive radius of convergence $rho > 0$. A point $z_0$ on the boundary circle $|z| = rho$ at which $F$ fails to extend analytically to any open neighborhood of $z_0$ is a *dominant singularity* of $F$. Given parameters $eta > 0$ and $0 < phi < pi slash 2$, the indented disk
  $
    Delta(rho, eta, phi) = {z in CC : |z| < rho (1 + eta), space z != rho, space |arg(z - rho)| > phi}
  $
  is a *Delta-domain* at $rho$: it enlarges $|z| < rho$ around the boundary except inside a wedge of half-angle $phi$ pointing outward from $rho$.
] <dm-a-def-dominant-singularity>

To read subexponential factors off a singularity of the shape $(1 - z slash rho)^(-alpha)$, we first establish the asymptotic for the pure algebraic model $(1 - z)^(-alpha)$.

#theorem("A coefficient transfer rule")[
  For fixed $alpha in RR without ZZ_(<= 0)$ (that is, $alpha$ is not a nonpositive integer), as $n -> infinity$,
  $ [z^n] (1 - z)^(-alpha) = binom(n + alpha - 1, n) tilde.op n^(alpha - 1) slash Gamma(alpha) . $
] <dm-a-thm-transfer>

#proof-sketch[
  By the generalized binomial expansion,
  $
    [z^n] (1 - z)^(-alpha) = frac(alpha (alpha + 1) dots.c (alpha + n - 1), n!) .
  $
  When $alpha = k in ZZ_(>= 1)$, $Gamma(k) = (k - 1)!$ and the right-hand side is the polynomial $(n + k - 1) dots.c (n + 1) slash (k - 1)! tilde.op n^(k - 1) slash (k - 1)!$ directly as $n -> infinity$. When $alpha = 1 slash 2$, @dm-a-thm-stirling gives
  $
    [z^n] (1 - z)^(-1 slash 2) = 4^(-n) binom(2 n, n) tilde.op frac(1, sqrt(pi n)) = frac(n^(-1 slash 2), Gamma(1 slash 2)) .
  $
  For general $alpha in RR without ZZ_(<= 0)$, $Gamma(alpha)$ is finite and nonzero, the recurrence $Gamma(x + 1) = x Gamma(x)$ writes the coefficient as $Gamma(n + alpha) slash (Gamma(alpha) Gamma(n + 1))$, and the omitted analytic step is Stirling's ratio asymptotic $Gamma(n + alpha) slash Gamma(n + 1) = n^(alpha - 1) + O(n^(alpha - 2))$ as $n -> infinity$ (Flajolet--Sedgewick, *Analytic Combinatorics*, Ch. VI). When $alpha in ZZ_(<= 0)$, defining $binom(n + alpha - 1, n) = alpha (alpha + 1) dots.c (alpha + n - 1) slash n!$ keeps $[z^n](1 - z)^(-alpha) = binom(n + alpha - 1, n)$ valid for every $alpha in RR$, vanishing for $n > -alpha$ because $(1 - z)^(-alpha)$ is a polynomial.
]

Why does a Delta-domain suffice to transfer the local behavior of $F(z)$ near $z = rho$ to $[z^n] F(z)$? By Cauchy's coefficient extraction in Part VII (#part-ref(<cha-c02-thm-residue-extraction>, [Chapter 2, Cauchy's theorem and residues])),
$
  [z^n] F(z) = frac(1, 2 pi i) integral.cont F(z) z^(-n - 1) dif z .
$
Extending analytically into $Delta(rho, eta, phi)$ allows us to push the contour past $|z| = rho$ everywhere except near $rho$, shrinking the contribution from an outer arc of radius $rho(1 + delta)$ to $O((rho(1 + delta))^(-n))$ for a fixed $0 < delta < eta$ while matching $(1 - z slash rho)^(-alpha)$ on a tight loop around $rho$.

#theorem("Delta-domain transfer theorem")[
  Let $rho > 0$ be the radius of convergence of $F$, and suppose $z = rho$ is its *unique* dominant singularity on $|z| = rho$. Assume $F$ extends analytically to a Delta-domain $Delta(rho, eta, phi)$ for some $eta > 0$ and $0 < phi < pi slash 2$. Let $alpha, beta in RR$ satisfy $alpha > beta$ (with $binom(n + alpha - 1, n) = [z^n](1 - z)^(-alpha)$). If, as $z -> rho$ in $Delta(rho, eta, phi)$,
  $
    F(z) = c (1 - z slash rho)^(-alpha) + O((1 - z slash rho)^(-beta)) ,
  $
  then, as $n -> infinity$,
  $
    [z^n] F(z) = c rho^(-n) binom(n + alpha - 1, n) + O(rho^(-n) n^(beta - 1)) .
  $
  In particular, when $alpha in.not ZZ_(<= 0)$, replacing $binom(n + alpha - 1, n)$ by its leading asymptotic $n^(alpha - 1) slash Gamma(alpha) + O(n^(alpha - 2))$ yields
  $
    [z^n] F(z) = frac(c rho^(-n) n^(alpha - 1), Gamma(alpha)) + O(rho^(-n) n^(max(alpha - 2, beta - 1))) .
  $
] <dm-a-thm-delta-transfer>

#proof-sketch[
  Replacing $z$ by $rho z$ scales the singularity to $z = 1$ and pulls out $rho^(-n)$. Write $R(z) = F(z) - c (1 - z slash rho)^(-alpha)$; by @dm-a-thm-transfer (and polynomial truncation when $alpha in ZZ_(<= 0)$), the leading term has exact coefficient $c rho^(-n) binom(n + alpha - 1, n)$. To bound $[z^n] R(z) = O(rho^(-n) n^(beta - 1))$, deform Cauchy's integral contour $(2 pi i)^(-1) integral.cont R(rho z) z^(-n - 1) dif z$ inside $Delta(1, eta, phi)$ onto a Hankel contour wrapping around $z = 1$ at distance $1 slash n$ combined with circular arcs of radius $1 + delta > 1$. On the outer arcs $|z|^(-n)$ decays exponentially faster than $n^(beta - 1)$ for every $beta in RR$. On the Hankel loop, substituting $z = 1 + w slash n$ pulls out $n^(beta - 1)$ against a convergent integral of $|w|^(-beta) |e^(-w)|$ along the rays, yielding $O(rho^(-n) n^(beta - 1))$. Substituting $binom(n + alpha - 1, n) = n^(alpha - 1) slash Gamma(alpha) + O(n^(alpha - 2))$ when $alpha in.not ZZ_(<= 0)$ accounts for the $O(rho^(-n) n^(alpha - 2))$ truncation error. See Flajolet--Sedgewick, *Analytic Combinatorics*, Ch. VI for the contour estimates.
]

Unpacking the hypotheses of @dm-a-thm-delta-transfer prevents two common errors:
+ *Exponential factor:* $rho^(-n)$ comes solely from the distance $rho$ from $0$ to the nearest singularity.
+ *Polynomial factor and expansion error:* For $alpha in.not ZZ_(<= 0)$, $(1 - z slash rho)^(-alpha)$ contributes the exact coefficient $rho^(-n) binom(n + alpha - 1, n)$, with $binom(n + alpha - 1, n) = n^(alpha - 1) slash Gamma(alpha) + O(n^(alpha - 2))$. Keeping only the first asymptotic term $n^(alpha - 1) slash Gamma(alpha)$ introduces its own $O(rho^(-n) n^(alpha - 2))$ error even if the function-side remainder is zero---for instance, $F(z) = (1 - z)^(-3)$ ($rho = c = 1, alpha = 3, beta = 1$) has exact coefficients $binom(n + 2, n) = n^2 slash 2 + 3 n slash 2 + 1 = n^2 slash 2 + O(n)$, not $n^2 slash 2 + O(1)$. A double pole ($alpha = 2$) gives a linear polynomial factor $n$, while a square-root branch point $F(z) = c_0 + c_1 (1 - z slash rho)^(1 slash 2) + O(1 - z slash rho)$ with $c_1 != 0$ gives the polynomial factor $n^(-3 slash 2)$ in the leading coefficient term $c_1 rho^(-n) n^(-3 slash 2) slash Gamma(-1 slash 2)$. Here we subtract the constant $c_0$ before applying @dm-a-thm-delta-transfer with $alpha = -1 slash 2$ and $beta = -1$.
+ *Uniqueness on $|z| = rho$:* If two or more singularities share modulus $rho$, their $rho^(-n)$ contributions can interfere or cancel periodically.

#example("Rational generating functions and competing singularities")[
  + *Pole order sets polynomial growth:* For $A(z) = 1 slash (1 - z)^2 = sum_(n >= 0) (n + 1) z^n$, the unique singularity is a double pole ($alpha = 2$) at $rho = 1$, matching $[z^n] A(z) = n + 1 tilde.op n^(2 - 1) slash Gamma(2) = n$.
  + *Nearest pole wins:* For $B(z) = 1 slash ((1 - z)(1 - 3z)) = -1 slash (2(1 - z)) + 3 slash (2(1 - 3z))$, the poles are at $z = 1$ and $z = 1 slash 3$. The closer pole $rho = 1 slash 3$ dominates, giving $[z^n] B(z) = (3^(n + 1) - 1) slash 2 tilde.op (3 slash 2) dot 3^n$.
  + *Why uniqueness on $|z| = rho$ matters:* For $C(z) = 1 slash (1 - z^2) = sum_(k >= 0) z^(2 k)$, both $z = 1$ and $z = -1$ lie on $|z| = 1$. Near $z = 1$, $C(z) = (1 slash 2)(1 - z)^(-1) + O(1)$, which alone would predict $[z^n] C(z) tilde.op 1 slash 2$. Instead, the pole at $z = -1$ contributes $(-1)^n slash 2$, yielding $1$ for even $n$ and $0$ for odd $n$.
] <dm-a-ex-rational>

== Catalan numbers and labeled structures <dm-a-sec-catalan>

Rational functions only have poles, yielding exponential times polynomial factors $n^k$ with integer $k >= 0$. Algebraic equations like quadratic recurrences introduce square-root branch points, producing fractional powers $n^(-3 slash 2)$.

#definition("Rooted ordered full binary trees and Catalan numbers")[
  A *rooted ordered full binary tree* is defined inductively as either a single vertex (a *leaf*, with $0$ internal vertices) or a root vertex equipped with an ordered pair $(T_L, T_R)$ of rooted ordered full binary trees (its left and right subtrees). For $n in NN$, the $n$-th *Catalan number* $C_n$ is the number of rooted ordered full binary trees with $n$ internal vertices.
] <dm-a-def-catalan>

Because a tree with $n >= 1$ internal vertices has a root ($1$ internal vertex) plus left and right subtrees whose internal-vertex counts sum to $n - 1$, splitting at the root yields the convolution recurrence
$ C_0 = 1, quad C_n = sum_(i = 0)^(n - 1) C_i C_(n - 1 - i) quad (n >= 1). $
In the ring of formal power series (@dm-c-def-ogf), the right-hand side is $[z^(n - 1)] C(z)^2$, so multiplying by $z^n$ and summing gives the algebraic equation $C(z) = 1 + z C(z)^2$.

#example("Small Catalan numbers and trees")[
  At $n = 0$, the single leaf gives $C_0 = 1$. For $n = 1$, both subtrees must be leaves, so $C_1 = 1$. For $n = 2$, the left subtree has $0$ or $1$ internal vertices, giving $C_2 = C_0 C_1 + C_1 C_0 = 2$ (left-leaning versus right-leaning). Continuing the recurrence gives $C_3 = 5$ and $C_4 = 14$.
] <dm-a-ex-catalan-small>

#theorem("Catalan enumeration and asymptotics")[
  The ordinary generating function $C(z) = sum_(n >= 0) C_n z^n$ satisfies
  $ C(z) = frac(1 - sqrt(1 - 4 z), 2 z), quad C_n = frac(1, n + 1) binom(2 n, n), $
  and as $n -> infinity$,
  $ C_n tilde.op frac(4^n, sqrt(pi) n^(3 slash 2)) . $
] <dm-a-thm-catalan>

*Proof strategy.* Solve the quadratic $z C(z)^2 - C(z) + 1 = 0$, discard the branch that diverges at $z = 0$, expand $(1 - 4 z)^(1 slash 2)$ by the binomial series to extract $C_n$, and apply Stirling's formula to $binom(2 n, n)$.

#proof[
  Multiplying $z C(z)^2 - C(z) + 1 = 0$ by $4 z$ and completing the square yields $(2 z C(z) - 1)^2 = 1 - 4 z$. As a formal power series with constant term $C(0) = 1$, $2 z C(z) - 1$ has constant term $-1$, forcing us to choose the root $-sqrt(1 - 4 z)$ rather than $+sqrt(1 - 4 z)$ (whose expansion $1 - 2 z + dots$ would require $2 z C(z) = 2 + dots$). Thus $C(z) = (1 - sqrt(1 - 4 z)) slash (2 z)$.

  Using the generalized binomial expansion
  $
    (1 - 4 z)^(1 slash 2) = 1 - sum_(k >= 1) frac(2, k) binom(2 k - 2, k - 1) z^k
  $
  (checked by writing $[z^k](1 - 4z)^(1 slash 2) = (-4)^k binom(1 slash 2, k)$ and expanding the falling factorial $(1 slash 2)_k$). Subtracting from $1$ and dividing by $2 z$ gives, for $k = n + 1$,
  $
    C_n = frac(1, n + 1) binom(2 n, n) .
  $
  Finally, applying Stirling's formula (@dm-a-thm-stirling) to $(2n)!$ and $n!$ gives
  $
    binom(2 n, n) = frac((2 n)!, (n!)^2) tilde.op frac(sqrt(4 pi n) (2 n slash e)^(2 n), 2 pi n (n slash e)^(2 n)) = frac(4^n, sqrt(pi n)) .
  $
  Dividing by $n + 1 tilde.op n$ yields $C_n tilde.op 4^n slash (sqrt(pi) n^(3 slash 2))$. Notice how the square-root singularity of $C(z)$ at $rho = 1 slash 4$ predicts both the exponential base $4^n$ and the $n^(-3 slash 2)$ polynomial decay.
]

Compare $C_10 = 16796$ with the asymptotic formula $4^10 slash (sqrt(pi) 10^(3 slash 2)) approx 18708$ (with relative error about $11.4\%$ at $n = 10$). Notice also how Cayley's $n^(n - 2)$ and $C_n tilde.op 4^n slash (sqrt(pi) n^(3 slash 2))$ count structurally different tree classes: Cayley's trees carry distinct vertex labels with no left/right child order, whereas Catalan trees are unlabeled with ordered left and right subtrees.

When a labeled structure decomposes as an unordered set of nonempty labeled components whose exponential generating function is $B(z)$, the EGF product rule (@dm-c-def-egf) gives $A(z) = exp(B(z))$. The Bell-number identity @dm-c-thm-bell-egf is the instance $B(z) = e^z - 1$, where each component is simply a nonempty set of labels; the $1 slash n!$ weights absorb the multinomial label partitions that an OGF ignores.

== Partition numbers and growth beyond exponentials <dm-a-sec-partitions>

Nonpolynomial rational and algebraic generating functions analytic at the origin have finite positive radii of convergence and isolated finite singularities. With a unique dominant singularity and a nonzero leading singular term, coefficient asymptotics typically have the form $C rho^(-n) n^alpha$; with several dominant singularities their contributions can cancel on some indices. By contrast, counting unordered integer partitions generates an infinite product with singularities dense on $|z| = 1$ and yields an intermediate subexponential scale.

#definition("Integer partition and partition function")[
  An *integer partition* of $n in NN$ is a finite multiset of positive integers (called *parts*) whose sum is $n$; equivalently, a nonincreasing sequence $lambda_1 >= lambda_2 >= dots >= lambda_r >= 1$ with $sum_(i=1)^r lambda_i = n$. The *partition function* $p(n)$ counts the integer partitions of $n$, with $p(0) = 1$ (the empty partition):
  $
    p(n) = |{(lambda_1, dots, lambda_r) : r >= 0, space lambda_1 >= dots >= lambda_r >= 1, space sum_(i = 1)^r lambda_i = n}|.
  $
] <dm-a-def-partition>

Choosing how many copies $m_j >= 0$ of part size $j$ appear contributes $1 + z^j + z^(2 j) + dots = 1 slash (1 - z^j)$. Multiplying independent choices across all part sizes $j >= 1$ yields Euler's formal identity
$ sum_(n >= 0) p(n) z^n = product_(j >= 1) frac(1, 1 - z^j) . $

#example("Small integer partitions and Euler's product")[
  For $n = 4$, the partitions are $4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$, and $1 + 1 + 1 + 1$, so $p(4) = 5$. Directly, the first values are $p(0) = 1$, $p(1) = 1$, $p(2) = 2$, $p(3) = 3$, $p(4) = 5$, $p(5) = 7$, $p(6) = 11$. Truncating Euler's product to part sizes $j <= 4$ already recovers $[z^n]$ for $n <= 4$:
  $
    #pdf-math-align (1 + z + z^2 + z^3 + z^4)(1 + z^2 + z^4)(1 + z^3)(1 + z^4) \
    &= 1 + z + 2 z^2 + 3 z^3 + 5 z^4 + O(z^5) .
  $
] <dm-a-ex-partitions-small>

#theorem("Hardy\u{2013}Ramanujan partition asymptotic")[
  As $n -> infinity$,
  $ p(n) tilde.op frac(1, 4 n sqrt(3)) dot exp(pi sqrt(2 n slash 3)) . $
] <dm-a-thm-partition-asymptotic>

#reference-note[
  This asymptotic is quoted, not proved. Its derivation requires saddle-point analysis of the infinite product near $z = 1$ and the full modular transformation of Dedekind's eta function, substantially beyond the rational and algebraic examples above; see Flajolet--Sedgewick, *Analytic Combinatorics*, Ch. VIII, and Hardy--Ramanujan (1918). It exhibits a subexponential, superpolynomial scale: $p(n)$ grows faster than $n^d$ for every fixed $d$ yet slower than $c^n$ for every fixed $c > 1$, because $log p(n) = Theta(sqrt(n))$.
]

Returning to our opening question, asymptotic enumeration resolves exact formulas into sharp scales: Stirling's formula places $n!$ and $binom(2n, n)$, dominant singularities explain $C_n tilde.op 4^n slash (sqrt(pi) n^(3 slash 2))$, and $p(n) = exp(Theta(sqrt(n)))$ sits strictly between polynomial and exponential growth. In the chapters ahead, Stirling's formula turns Sperner's middle binomial coefficient and Ramsey upper bounds (@dm-e-chapter) into explicit asymptotics, while the uniform bound @dm-a-lem-binomial-bound controls union sums in probabilistic combinatorics (@dm-p-chapter) and random graph thresholds (@dm-rg-chapter).

#key-idea[
  Use a generating function twice: first as an algebraic encoding in the formal power-series ring, then as an analytic function whose nearest singularity $rho$ fixes the exponential base $rho^(-n)$ and whose singularity type fixes the subexponential factor. Where complex continuation is blocked, integral bounds and Stirling's formula still pin down factorial and binomial scales.
]

#reference-note[
  This chapter uses Keller--Trotter, *Applied Combinatorics* (2017), #("\u{00A7}")#("\u{00A7}")4.2--4.4 for elementary asymptotic notation and estimates; Flajolet--Sedgewick, *Analytic Combinatorics* (2009), Chs. I--VIII for symbolic specifications, singularity transfer, and saddle-point ideas; and Hardy--Ramanujan (1918) for the partition asymptotic. Stirling's formula, the general Gamma-ratio step in @dm-a-thm-transfer, the contour integration in @dm-a-thm-delta-transfer, and @dm-a-thm-partition-asymptotic are explicitly cited rather than proved in full.
]

== Connections and exercises <dm-a-sec-exercises>

#exercise("Compare two growth scales")[
  Use Stirling's formula to show that $log_2(n!) = n log_2 n - (log_2 e) n + O(log n)$. Then compare the number $n!$ of orderings with the $2^(binom(n, 2))$ labeled graphs on $n$ vertices by taking logarithms. Which is larger for all sufficiently large $n$, and why?
] <dm-a-exer-growth>

#exercise("A pole and its coefficient")[
  Find the coefficient of $z^n$ in $1 slash ((1 - z)(1 - 2 z))$ by partial fractions. State its asymptotic equivalent and identify which singularity determines the leading term.
] <dm-a-exer-pole>

#exercise("Catalan structure")[
  (a) Derive the recurrence for rooted ordered full binary trees by splitting at the root. (b) Expand the recurrence to compute $C_0, dots, C_5$. (c) Use @dm-a-thm-catalan to estimate $C_20$ to one significant figure, and explain why the factor $20^(-3 slash 2)$ is visible even though the main growth is exponential.
] <dm-a-exer-catalan>

#exercise("Labeled components")[
  Starting from @dm-c-thm-bell-egf, explain why the exponential generating function for set partitions is $exp(e^z - 1)$. Compute its first five coefficients $B_n slash n!$ and use them to check $B_0, dots, B_4$.
] <dm-a-exer-bell>

#exercise("Partition growth")[
  Apply the Hardy--Ramanujan asymptotic to estimate $p(100)$ to the nearest power of ten. Then compare $log p(n)$ with $log(n!)$ and $log(2^(binom(n, 2)))$ as $n$ grows. State which comparisons follow from the theorem and which are only numerical estimates at $n = 100$.
] <dm-a-exer-partitions>
