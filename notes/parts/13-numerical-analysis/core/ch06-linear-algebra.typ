#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table, data-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Dense Linear Systems <na-unit-linear-algebra>

Take the $2 times 2$ matrix $A = mat(10^(-20), 1; 1, 1)$ and right-hand side
$b = (1, 2)^T$. Because $kappa_infinity (A) approx 4$, solving $A x = b$ is completely
well-conditioned, and its exact solution is close to $(1, 1)^T$. Yet if we perform
standard row reduction without swapping rows in 64-bit arithmetic, the tiny nonzero pivot
$10^(-20)$ generates multiplier $10^20$, the updated $(2, 2)$ entry $1 - 10^20$ rounds to
$-10^20$, and back-substitution returns $hat(x) = (0, 1)^T$---a 100% forward error on a
problem with condition number $4$. Meanwhile, in overdetermined least squares, forming
$A^T A x = A^T b$ squares $kappa_2(A)$ while orthogonal reflections preserve it.

Exact linear algebra checks only whether pivots are nonzero. Numerical linear algebra
must simultaneously control *floating-point entry growth*, *arithmetic cost* in flops,
and *backward stability*, and when systems become large or structured, trade direct
factorizations for stationary iterations whose convergence is governed by spectral radius.

#prerequisites[
  - *Formal Part XIII Core:* Floating-point standard model and gamma bounds
    (@na-def-standard-model, @na-lem-gamma), induced matrix norms, conditioning, backward
    error, Rigal--Gaches residual formula, and normal-equation penalty (@na-def-matrix-norm,
    @na-prop-residual, @na-def-backward, @na-prop-rigal-gaches, @na-ex-normal-equations).
  - *Formal Part IV and Part VI Core:* Results from Part IV, Chapter 5
    (#part-ref(<co3-def-inner-product>, [inner products]), #part-ref(<co3-def-eigenvalue>,
    [eigenvalues])); and the *spectral radius formula from Part VI,
    #part-ref(<co4-u4-thm-spectral-radius>, [Chapter 8 (spectral radius formula)])*.
  - *Informal intuition (for motivation only):* Row reduction, back-substitution, and
    matrix multiplication.
]

#reading-guide((
  (
    [LU factorization, partial pivoting, and growth factor],
    [Trefethen and Bau [TB], Gaussian elimination; Higham [H], LU backward error],
    [@na-def-gepp, @na-def-growth, @na-thm-gepp-backward],
  ),
  (
    [Cholesky and Householder QR for least squares],
    [Trefethen and Bau [TB], Cholesky and QR; Higham [H], least squares],
    [@na-def-cholesky, @na-def-householder-qr, @na-prop-ls-qr, @na-prop-qr-backward],
  ),
  (
    [Stationary splittings and spectral convergence],
    [Saad [S], basic iterations; Part VI spectral radius formula],
    [@na-def-stationary, @na-thm-stationary-conv],
  ),
))

== LU factorization, pivoting, and growth

Solving $A x = b$ for a general dense $n times n$ matrix factors $A$ into triangular
matrices so triangular solves replace general inversion.

#definition("Flop count and LU factorization with partial pivoting")[
  A *floating-point operation (flop)* counts one scalar addition, subtraction,
  multiplication, or division. *Gaussian elimination with partial pivoting (GEPP)* computes
  a permutation matrix $P$, a unit lower triangular matrix $L$ ($l_(i i) = 1$,
  $abs(l_(i j)) <= 1$), and an upper triangular matrix $U$ satisfying $P A = L U$ in exact
  arithmetic. At step $k in {1, dots.c, n - 1}$, GEPP swaps row $k$ with a row $r >= k$ maximizing
  $abs(a_(r k)^((k)))$. If the pivot is nonzero, it sets $l_(i k) = a_(i k)^((k)) / a_(k k)^((k))$
  and updates $a_(i j)^((k+1)) = a_(i j)^((k)) - l_(i k) a_(k j)^((k))$ for $i, j > k$. If the
  pivot is zero, the active column is zero: it can be skipped with zero multipliers for
  factorization, but ordinary triangular solution cannot use the resulting singular factor.
  For nonzero pivots throughout, the factorization costs
  $
    sum_(k=1)^(n-1) (2(n - k)^2 + (n - k)) = 2/3 n^3 + O(n^2) "flops",
  $
  followed by $2 n^2 + O(n)$ flops to solve a nonsingular system by forward and back
  substitution ($L y = P b$ and $U x = y$).
] <na-def-gepp>

Even when $A$ is nonsingular and every leading minor is nonzero, skipping row
interchanges destroys numerical stability.

#example("A pivot is a numerical choice")[
  The matrix $A = mat(10^(-20), 1; 1, 1)$ with $b = (1, 2)^T$ is well-conditioned
  ($kappa_infinity (A) approx 4$) with exact solution $x approx (1, 1)^T$, and exact
  elimination without pivoting succeeds because $10^(-20) != 0$. In binary64, however, the
  multiplier is $l_(2 1) = 10^20$, so the updated $(2, 2)$ entry $1 - 10^20$ rounds to
  $hat(u)_(2 2) = -10^20$, erasing the $1$ entirely! Back-substitution then gives
  $hat(x)_2 = (2 - 10^20)/(-10^20) = 1$ and $hat(x)_1 = (1 - 1)/10^(-20) = 0$, incurring
  $O(1)$ backward and forward error. Swapping the two rows puts $1$ in the pivot
  position, giving $l_(2 1) = 10^(-20)$, $hat(u)_(2 2) = 1$, and $hat(x) = (1, 1)^T$ to
  working precision.
] <na-ex-pivot>

Partial pivoting enforces $abs(hat(l)_(i k)) <= 1$, yet stability also depends on how
large the intermediate entries $a_(i j)^((k))$ in $hat(U)$ grow relative to $A$.

#definition("Element growth factor")[
  For Gaussian elimination producing intermediate submatrices $(a_(i j)^((k)))$ from $A != 0$,
  the *element growth factor* is
  $
    rho = (max_(i, j, k) abs(a_(i j)^((k)))) / (max_(i, j) abs(a_(i j))).
  $
] <na-def-growth>

Although $rho$ stays small on typical matrices, partial pivoting does not guarantee small
$rho$ for *every* matrix: Wilkinson's $n times n$ matrix with $1$ on the diagonal and last
column, $-1$ below the diagonal, and $0$ elsewhere---for $n = 4$,
$W_4 = mat(1, 0, 0, 1; -1, 1, 0, 1; -1, -1, 1, 1; -1, -1, -1, 1)$---satisfies every partial
pivoting tie without swapping rows and doubles its last column at every stage, attaining
$rho = 2^(n-1)$. The theorem below explains precisely how $rho$ enters the backward error.

#theorem("Backward error of Gaussian elimination with partial pivoting")[
  If the pivoted factorization completes with nonzero pivots and all arithmetic follows
  @na-def-standard-model, then for $n u < 1$ the computed factors satisfy:
  $
    exists Delta A in RR^(n times n), quad &(P A + Delta A = hat(L) hat(U) \
    &and forall i, j in {1, dots.c, n}, abs((Delta A)_(i j)) <= gamma_n (abs(hat(L)) abs(hat(U)))_(i j)),
  $
  where $gamma_n = (n u)/(1 - n u)$ and $abs(dot)$ acts entrywise. The factor $gamma_n$ accumulates
  $n$-scale rounding, while $abs(hat(L)) abs(hat(U))$ measures how elimination growth
  scales those perturbations relative to $A$; the growth factor $rho$ from @na-def-growth
  controls this amplification.
] <na-thm-gepp-backward>

*Proof strategy.* Fix $(i, j)$ in $B = P A$, trace the sequence of rounded outer-product
updates $b_(i j)^((k+1)) = (b_(i j)^((k)) - hat(l)_(i k) hat(u)_(k j)(1 + mu_k))(1 + alpha_k)$,
and telescope the recurrence by dividing out cumulative factors $1 + alpha_r$. Applying
  Applying @na-lem-gamma to each resulting product of at most $n$ rounding factors yields the
  entrywise bound by $(abs(hat(L)) abs(hat(U)))_(i j)$.

#proof[
  Write $B = P A$ with $b_(i j)^((1)) = b_(i j)$. At stage $k = 1, dots.c, m$, where
  $m = i - 1$ if $i <= j$ and $m = j - 1$ if $i > j$, the standard model gives
  $
    b_(i j)^((k+1)) = (b_(i j)^((k)) - hat(l)_(i k) hat(u)_(k j)(1 + mu_k))(1 + alpha_k), quad abs(mu_k), abs(alpha_k) <= u.
  $
  Dividing step $k$ by $product_(r=1)^k (1 + alpha_r)$ turns the left side into a
  telescoping difference:
  $
    b_(i j)^((k)) / (product_(r=1)^(k-1) (1 + alpha_r)) - b_(i j)^((k+1)) / (product_(r=1)^k (1 + alpha_r)) = (hat(l)_(i k) hat(u)_(k j)(1 + mu_k)) / (product_(r=1)^(k-1) (1 + alpha_r)).
  $
  Summing from $k = 1$ to $m$ cancels intermediate terms and yields
  $
    b_(i j) = sum_(k=1)^m hat(l)_(i k) hat(u)_(k j) (1 + mu_k) / (product_(r=1)^(k-1) (1 + alpha_r)) + b_(i j)^((m+1)) / (product_(r=1)^m (1 + alpha_r)).
  $
  If $i <= j$, then $m = i - 1$, $b_(i j)^((i)) = hat(u)_(i j) = hat(l)_(i i) hat(u)_(i j)$,
  and every term carries at most $i <= n$ factors $(1 + delta)^(plus.minus 1)$. If
  $i > j$, then $m = j - 1$ and
  $
    hat(l)_(i j) = op("fl")(b_(i j)^((j)) / hat(u)_(j j)) = b_(i j)^((j)) / hat(u)_(j j) (1 + delta_d),
  $
  so $b_(i j)^((j)) = hat(l)_(i j) hat(u)_(j j) / (1 + delta_d)$ and the final term carries
  $j <= n - 1$ factors. By @na-lem-gamma, each $k$-th term in $sum_(k=1)^(min(i,j)) hat(l)_(i k) hat(u)_(k j)$
  is perturbed by a factor $1 + theta_(i j k)$ with $abs(theta_(i j k)) <= gamma_n$.
  Subtracting $(hat(L) hat(U))_(i j)$ gives
  $
    abs((P A - hat(L) hat(U))_(i j)) <= gamma_n sum_(k=1)^(min(i, j)) abs(hat(l)_(i k)) abs(hat(u)_(k j)) = gamma_n (abs(hat(L)) abs(hat(U)))_(i j).
  $
]

Pairing @na-thm-gepp-backward with standard backward-error bounds for triangular solves
gives normwise residual $norm(r)_infinity <= c(n) rho u norm(A)_infinity norm(hat(x))_infinity$,
  which is small when the combined growth and rounding factor is small. Evaluating
  $r = b - A hat(x)$ in higher precision, or using accurate dot products that address
  both multiplication and summation errors, can keep rounding from obscuring a small residual.

#remark("Residual-based forward estimate")[
  The Chapter 2 result @na-prop-residual already proves the residual-to-forward-error
  bound $norm(x - hat(x))/norm(x) <= kappa(A) norm(r)/norm(b)$ under the same
  nonsingularity and $b != 0$ hypotheses, and @na-prop-rigal-gaches identifies
  $
    eta_infinity = norm(r)_infinity / (norm(A)_infinity norm(hat(x))_infinity + norm(b)_infinity)
  $
  as the exact normwise backward error.
] <na-thm-linear-residual>

== Cholesky and Householder QR

When $A$ has symmetry or orthogonality structure, specialized factorizations cut
storage and arithmetic cost or eliminate pivot growth completely.

#definition("Symmetric positive definite matrix and Cholesky factorization")[
  A real matrix $A in RR^(n times n)$ is *symmetric positive definite (SPD)* if
  $A = A^T$ and $x^T A x > 0$ for every nonzero $x in RR^n$:
  $
    A "is SPD" quad <=> quad (A = A^T and forall x in RR^n without {bold(0)}, quad x^T A x > 0).
  $
  Every SPD matrix admits a unique *Cholesky factorization* $A = L L^T$, computed in
  $1/3 n^3 + O(n^2)$ flops, where $L$ is lower triangular with strictly positive diagonal
  entries:
  $
    A "is SPD" quad ==> quad &exists! L in RR^(n times n), \
                             &(L "lower triangular," quad (forall j in {1, dots.c, n}, l_(j j) > 0), quad A = L L^T).
  $
] <na-def-cholesky>

Because $A = L L^T$ implies $sum_(j=1)^n l_(i j)^2 = a_(i i)$, every entry of $L$ satisfies
$abs(l_(i j)) <= sqrt(a_(i i)) <= sqrt(norm(A)_2)$ and $norm(L)_2^2 = norm(A)_2$: entry
growth is bounded without pivoting. In the standard rounding model, Cholesky is backward
stable when it completes. The exact positivity of $A$ does not guarantee successful
floating-point factorization when its smallest eigenvalue is on the scale of the
rounding perturbation, which includes a dimension-dependent factor.

#example("2x2 Cholesky factorization and near-singular breakdown")[
  For SPD $A = mat(4, 2; 2, 5)$, equating
  $
    L L^T = mat(l_(11)^2, l_(11) l_(21); l_(11) l_(21), l_(21)^2 + l_(22)^2) = mat(4, 2; 2, 5)
  $
  gives $l_(11) = sqrt(4) = 2$, $l_(21) = 2/2 = 1$, and $l_(22) = sqrt(5 - 1^2) = 2$,
  yielding $L = mat(2, 0; 1, 2)$. For a near-singular SPD example in binary64, take
  $B = mat(3, 1; 1, c)$ with $c = 6004799503160662 / 2^54$, the smallest binary64 number
  above $1/3$. Its exact determinant is $2^(-53)$, but with separate rounded operations,
  $l_(2 1) = op("fl")(1 / op("fl")(sqrt(3)))$ has rounded square $c + 2^(-54)$.
  The computed update $c - op("fl")(l_(2 1)^2) = -2^(-54)$ therefore causes breakdown.
] <na-ex-cholesky>

For overdetermined least-squares problems $min_x norm(A x - b)_2$ with
$A in RR^(m times n)$ ($m >= n$) and full column rank, orthogonal transformations
preserve the Euclidean norm and avoid forming $A^T A$.

#definition("Householder reflector and QR factorization")[
  Given a nonzero vector $v in RR^m$, the *Householder reflector* is
  $H = I - 2 (v v^T) / (v^T v)$, which is symmetric ($H^T = H$) and orthogonal
  ($H^T H = I$). To zero out entries $2, dots.c, m$ of a nonzero vector $x in RR^m$, set
  $s = 1$ when $x_1 >= 0$ and $s = -1$ when $x_1 < 0$, then choose
  $v = x + s norm(x)_2 e_1$ (making $v_1$ free of cancellation), giving
  $H x = -s norm(x)_2 e_1$. Applying $n$ reflectors sequentially factors
  $A = Q R$ (orthogonal $Q in RR^(m times m)$, upper triangular $R in RR^(m times n)$) in
  $2 m n^2 - 2/3 n^3 + O(m n)$ flops.
] <na-def-householder-qr>

#example("One Householder reflection by hand")[
  Zero out the last two entries of $x = (1, 2, 2)^T$. Here
  $norm(x)_2 = sqrt(1 + 4 + 4) = 3$. Since $x_1 = 1 > 0$, choosing
  $v = x + 3 e_1 = (4, 2, 2)^T$ avoids cancellation ($v_1 = 4$). Then $v^T v = 24$ and
  $v^T x = 12$, so
  $
    H x = x - 2 (v^T x) / (v^T v) v = (1, 2, 2)^T - 2 (12 / 24) (4, 2, 2)^T = (-3, 0, 0)^T.
  $
] <na-ex-householder>

#proposition("Least-squares conditioning and normal-equation penalty")[
  Let $A in RR^(m times n)$ ($m >= n >= 1$) have full column rank $n$. Then
  $kappa_2(A^T A) = kappa_2(A)^2$, whereas for every orthogonal matrix $Q in RR^(m times m)$
  the transformed problem preserves all singular values and Euclidean residual norms:
  $norm(Q^T (A x - b))_2 = norm(A x - b)_2$ for all $x in RR^n, b in RR^m$, and
  $kappa_2(Q^T A) = kappa_2(A)$.
] <na-prop-ls-qr>

#proof[
  Since $norm(A x)_2^2 = x^T (A^T A) x$ and $A^T A$ is SPD, Part IV's real spectral
  theorem (#part-ref(<co3-thm-spectral-real>, [Chapter 5])) gives orthonormal eigenvectors
  with eigenvalues $0 < lambda_"min" <= dots.c <= lambda_"max"$. Maximizing and minimizing
  the Rayleigh quotient $(x^T (A^T A) x) / norm(x)_2^2$ yields $norm(A)_2 = sqrt(lambda_"max")$
  and $min_(norm(x)_2 = 1) norm(A x)_2 = sqrt(lambda_"min")$, so $kappa_2(A) = sqrt(lambda_"max"/lambda_"min")$
  while $kappa_2(A^T A) = lambda_"max"/lambda_"min" = kappa_2(A)^2$. Orthogonal reflectors
  preserve the 2-norm of every residual and column without squaring eigenvalues, avoiding
  the exact-problem condition squaring seen in @na-ex-normal-equations.
]

Solving the normal equations $A^T A x = A^T b$ exposes the computation to the
squared condition number of the coefficient matrix. For zero-residual problems,
this can inflate first-order sensitivity compared with the original least-squares
problem, as in @na-ex-normal-equations. For a general nonzero residual, perturbing
the design matrix can intrinsically amplify errors like $kappa_2(A)^2$ even with
backward-stable QR: for $A = [e_1, epsilon e_2]$ and $b = e_1 + e_3$ in $RR^3$,
changing column two to $epsilon e_2 + t e_3$ changes the second solution component from
zero to $t / (epsilon^2 + t^2)$. Exact norm preservation alone does not settle floating-point
stability, because constructing and applying each computed reflector introduces rounding
errors. The lemma below tracks how per-step perturbations accumulate across $n$ exact
orthogonal steps.

#lemma("Accumulation of orthogonal-step perturbations")[
  Let $P_1, dots.c, P_n in RR^(m times m)$ be exact orthogonal matrices, and suppose
  vectors $hat(y)_0 = y_0$ and $hat(y)_k = P_k hat(y)_(k-1) + f_k$ ($k = 1, dots.c, n$)
  satisfy $norm(f_k)_2 <= epsilon norm(hat(y)_(k-1))_2$ with $n epsilon < 1$. Setting the
  exact orthogonal product $tilde(Q) := P_1^T dots.c P_n^T$, we have
  $tilde(Q) hat(y)_n = y_0 + Delta y_0$ with
  $
    norm(Delta y_0)_2 <= ((1 + epsilon)^n - 1) norm(y_0)_2 <= (n epsilon) / (1 - n epsilon) norm(y_0)_2.
  $
] <na-lem-ortho-accum>

#proof[
  By the triangle inequality and orthogonality of $P_k$,
  $norm(hat(y)_k)_2 <= norm(P_k hat(y)_(k-1))_2 + norm(f_k)_2 <= (1 + epsilon) norm(hat(y)_(k-1))_2$,
  so induction gives $norm(hat(y)_(k-1))_2 <= (1 + epsilon)^(k-1) norm(y_0)_2$.
  Multiplying $hat(y)_k - P_k hat(y)_(k-1) = f_k$ on the left by $P_1^T dots.c P_k^T$
  produces a telescoping sum (with empty product $I$ at $k = 1$):
  $
    tilde(Q) hat(y)_n - y_0 = sum_(k=1)^n (P_1^T dots.c P_k^T hat(y)_k - P_1^T dots.c P_(k-1)^T hat(y)_(k-1)) = sum_(k=1)^n P_1^T dots.c P_k^T f_k.
  $
  Because orthogonal matrices preserve the 2-norm,
  $
    norm(tilde(Q) hat(y)_n - y_0)_2 <= sum_(k=1)^n norm(f_k)_2 <= sum_(k=1)^n epsilon (1 + epsilon)^(k-1) norm(y_0)_2 = ((1 + epsilon)^n - 1) norm(y_0)_2,
  $
  and @na-lem-gamma (applied with $epsilon$ in place of $u$ and $rho_j = +1$) bounds
  $(1 + epsilon)^n - 1 <= (n epsilon) / (1 - n epsilon)$.
]

Pairing @na-lem-ortho-accum with the single-reflector floating-point error bound yields
the backward stability of Householder QR.

#proposition("Backward stability of Householder QR")[
  Let $A in RR^(m times n)$ ($m >= n$) be factored by Householder QR under
  @na-def-standard-model with $c m n u <= 1/2$ for a suitable absolute constant $c > 0$. Then
  there exists an exact orthogonal matrix $tilde(Q) in RR^(m times m)$ such that the
  computed upper triangular factor $hat(R) in RR^(m times n)$ satisfies
  $
    A + Delta A = tilde(Q) hat(R), quad norm(Delta a_j)_2 = O(m n u) norm(a_j)_2 quad (j = 1, dots.c, n),
  $
  so $norm(Delta A)_F = O(m n u) norm(A)_F$ (and $norm(Delta A)_2 = O(m n^(3/2) u) norm(A)_2$).
  Moreover, if $A$ has full column rank $n$ and the computed leading $n times n$ block
  $hat(R)_1$ of $hat(R)$ is nonsingular (for rank-deficient $A$---such as
  $A = op("diag")(1, 0)$, or in floating point where rank deficiency may appear as a
  tiny rather than exact-zero diagonal entry---plain triangular back-substitution can
  break down or lose accuracy, so general rank-deficient problems are commonly solved
  via column-pivoted QR or SVD), then applying the same reflectors
  to $b$ to form $hat(c) = (hat(c)_1, hat(c)_2)^T$ and solving $hat(R)_1 x = hat(c)_1$ by
  back-substitution yields an exact least-squares minimizer $hat(x)$ of
  $
    #pdf-math-align min_x norm((A + Delta A_"ls") x - (b + Delta b))_2, #pdf-math-break
    #pdf-math-align quad norm(Delta A_"ls")_F = O(m n u) norm(A)_F, quad norm(Delta b)_2 = O(m n u) norm(b)_2,
  $
  without squaring $kappa_2(A)$.
] <na-prop-qr-backward>

#proof-sketch[
  Under @na-def-standard-model and @na-lem-gamma, constructing the $k$-th Householder
  vector and applying the computed reflector to any vector $hat(y)_(k-1)$ satisfies
  $hat(y)_k = P_k hat(y)_(k-1) + f_k$ for an exact symmetric orthogonal reflector
  $P_k = P_k^T$ with $norm(f_k)_2 <= c m u norm(hat(y)_(k-1))_2$ (deferring the
  elementary inner-product and subdiagonal-zeroing arithmetic to Higham [H], Chapter 19).
  Applying @na-lem-ortho-accum with $epsilon = c m u$ independently to each column $a_j$
  and to $b$ with $tilde(Q) = P_1 dots.c P_n$ yields $A + Delta A = tilde(Q) hat(R)$ and
  $b + Delta b = tilde(Q) hat(c)$ with $norm(Delta a_j)_2 <= (c m n u)/(1 - c m n u) norm(a_j)_2$
  and $norm(Delta b)_2 <= (c m n u)/(1 - c m n u) norm(b)_2$; summing squares over
  $j = 1, dots.c, n$ gives the Frobenius and 2-norm factorization bounds. When $hat(R)_1$
  is nonsingular, backward stability of triangular back-substitution (Higham [H],
  Chapter 8 and Theorem 20.3) gives $(hat(R)_1 + Delta R_1) hat(x) = hat(c)_1$ with
  $abs(Delta R_1) <= gamma_n abs(hat(R)_1)$, so $norm(Delta R_1)_F = O(n u) norm(A)_F$.
  Folding $tilde(Q) mat(Delta R_1; 0)$ into $Delta A_"ls" := Delta A + tilde(Q) mat(Delta R_1; 0)$
  preserves $norm(Delta A_"ls")_F = O(m n u) norm(A)_F$, and orthogonality of $tilde(Q)$
  makes $hat(x)$ an exact minimizer of $norm((A + Delta A_"ls") x - (b + Delta b))_2$.
]

#data-table(
  (
    ([Pivoted LU ($P A = L U$)], [Square nonsingular], [$2/3 n^3$], [Conditional on growth $rho$], [$O(kappa u rho)$]),
    ([Cholesky ($A = L L^T$)], [Square SPD], [$1/3 n^3$], [Backward stable when it completes], [$O(kappa u)$ with dimension factors]),
    ([Householder QR ($A = Q R$)], [$m >= n$, full rank], [$2 m n^2 - 2/3 n^3$], [Normwise backward stable], [No formed normal matrix]),
    ([Normal eqs. + Cholesky], [$m >= n$, full rank], [$m n^2 + 1/3 n^3$], [Not in general for the original least-squares data], [Normal matrix has $kappa_2(A)^2$]),
  ),
  columns: (1.35fr, 1.05fr, 1.05fr, 1.3fr, 0.9fr),
  header: ([Factorization], [Domain], [Leading flops], [Backward stability], [Sensitivity]),
  size: 8.5pt,
  inset: 4pt,
)

== Stationary iterative methods

Instead of factoring $A$ directly, iterative solvers split $A$ into an easily inverted
piece $M$ and remainder $N$ and refine an initial guess repeatedly.

#recall("Spectral radius formula")[
  For any matrix $B in RR^(n times n)$ and any induced matrix norm $norm(dot)$, Part VI's
  spectral radius formula (#part-ref(<co4-u4-thm-spectral-radius>, [Chapter 8 (spectral
  radius formula)])) states that the spectral radius $rho(B) = max_(lambda in sigma(B)) abs(lambda)$
  satisfies $lim_(k -> infinity) norm(B^k)^(1/k) = rho(B)$.
]

#definition("Matrix splitting and stationary iteration")[
  Given a splitting $A = M - N$ with $M$ invertible, the *stationary iteration* starts
  from $x_0 in RR^n$ and updates
  $
    M x_(k+1) = N x_k + b, quad "equivalently" quad x_(k+1) = B x_k + c,
  $
  where $B = M^(-1) N = I - M^(-1) A$ is the *iteration matrix* and $c = M^(-1) b$. Writing
  $A = D - L_s - U_s$ into diagonal, strictly lower, and strictly upper parts, $M = D$
  gives *Jacobi iteration* and $M = D - L_s$ gives *Gauss--Seidel iteration*.
] <na-def-stationary>

#theorem("Spectral convergence criterion for stationary iterations")[
  Let $A$ be invertible with splitting $A = M - N$ and exact solution $x = A^(-1) b$. The
  stationary iteration $x_(k+1) = B x_k + c$ converges to $x$ from every starting vector
  $x_0 in RR^n$ if and only if $rho(B) < 1$:
  $
    (forall x_0 in RR^n, quad lim_(k -> infinity) x_k = x) quad <=> quad rho(B) < 1.
  $
] <na-thm-stationary-conv>

*Proof strategy.* Express the error as $e_k = x_k - x = B^k e_0$. If $rho(B) < 1$, choose
$epsilon > 0$ with $rho(B) + epsilon < 1$ and apply #part-ref(<co4-u4-thm-spectral-radius>,
[Part VI, Chapter 8]) to bound $norm(B^k) <= (rho(B) + epsilon)^k$ eventually; conversely,
if $rho(B) >= 1$, test $e_0$ along an eigenvector for a dominant eigenvalue.

#proof[
  Since $x = B x + c$, subtracting from $x_(k+1) = B x_k + c$ gives $e_(k+1) = B e_k$ and
  by induction $e_k = B^k e_0$.

  Suppose $rho(B) < 1$, and pick $r in (rho(B), 1)$. By
  #part-ref(<co4-u4-thm-spectral-radius>, [Part VI, Chapter 8 (spectral radius formula)]),
  $lim_(k -> infinity) norm(B^k)^(1/k) = rho(B) < r$, so there exists $K$ such that
  $norm(B^k)^(1/k) <= r$, i.e., $norm(B^k) <= r^k$, for all $k >= K$. Hence for every
  $e_0 in RR^n$, $norm(e_k) <= r^k norm(e_0) -> 0$ as $k -> infinity$.

  Conversely, suppose $rho(B) >= 1$, and choose an eigenvalue $lambda in CC$ of $B$ with
  $abs(lambda) = rho(B) >= 1$ and nonzero eigenvector $v in CC^n$ ($B v = lambda v$). Then
  $B^k v = lambda^k v$ cannot tend to zero. If every real start converged, both
  $B^k op("Re")(v)$ and $B^k op("Im")(v)$ would tend to zero, forcing $B^k v -> 0$.
  Thus convergence fails for at least one real starting error.
]

While @na-thm-stationary-conv guarantees asymptotic decay whenever $rho(B) < 1$, finite
iterations on a *nonnormal* iteration matrix can grow transiently before decaying.

#example("Transient growth despite spectral radius below 1")[
  Consider $B = mat(0.9, 100; 0, 0.9)$ with initial error $e_0 = (0, 1)^T$. Since $B$ is
  upper triangular, $rho(B) = 0.9 < 1$, so @na-thm-stationary-conv guarantees $B^k e_0 -> 0$
  as $k -> infinity$. Yet $B^k e_0 = (100 k (0.9)^(k-1), (0.9)^k)^T$ grows initially to
  magnitude $> 360$ around $k = 10$ before decaying for large $k$. Moreover, since
  $e_k = -(I - B)^(-1)(x_(k+1) - x_k)$, a tiny update $norm(x_(k+1) - x_k)$ can conceal a
  large error whenever $rho(B)$ is near $1$, so practical stopping tests monitor the
  scaled residual (@na-prop-rigal-gaches) rather than step differences alone.
] <na-ex-transient-growth>

Gauss--Seidel converges whenever $A$ is SPD, while SPD alone does not ensure Jacobi
convergence (strict diagonal dominance is another sufficient condition for Jacobi).
For example, $A = mat(1, 3/4, 3/4; 3/4, 1, 3/4; 3/4, 3/4, 1)$ is SPD but its Jacobi
iteration matrix has eigenvalue $-3/2$. Left preconditioning $M^(-1) A x = M^(-1) b$
improves convergence only when the saved iterations outweigh the cost of applying
$M^(-1)$; for SPD matrices, conjugate gradients (Chapter 7) requires no splitting and
beats stationary convergence rates.

Returning to our opening breakdowns, @na-ex-pivot and @na-thm-gepp-backward show that
pivoting controls entry growth $rho$ to achieve $O(c(n) rho u)$ backward error, while
Cholesky and Householder QR exploit symmetry and orthogonality to bypass growth and
normal-equation conditioning squaring (@na-prop-ls-qr, @na-prop-qr-backward).

#key-idea[
  Factorization choice governs cost and backward stability ($2/3 n^3$ flops for pivoted LU
  with growth factor $rho$, $1/3 n^3$ for Cholesky, backward stable when it completes,
  and $2 m n^2 - 2/3 n^3$ for Householder QR without forming $A^T A$); scaled residuals
  measure backward error (@na-thm-linear-residual); and stationary iterations converge from
  every start if and only if $rho(B) < 1$ (@na-thm-stationary-conv).
]

#reference-note[
  Flop counts, Householder QR, and least-squares conditioning follow Trefethen and Bau [TB];
  componentwise GEPP backward-error bounds, Wilkinson growth, and Cholesky stability
  follow Higham [H]; stationary splittings follow Saad [S]; see
  `textbook/part13/SOURCES.md`. Except for the two Higham [H] bounds cited in
  #ref(<na-prop-qr-backward>)---the single-reflector floating-point step bound (Chapter 19, whose
  $n$-step orthogonal accumulation is proved in @na-lem-ortho-accum) and componentwise
  backward stability of triangular back-substitution (Chapter 8 and Theorem 20.3)---all
  proofs in this chapter are
  self-contained using @na-lem-gamma and Part VI's spectral radius formula
  (#part-ref(<co4-u4-thm-spectral-radius>, [Chapter 8])).
]

== Exercises

#exercise("6.1 * \u{2014} Normal-equation penalty")[
  If $kappa_2(A)=10^5$, estimate $kappa_2(A^T A)$ for full-column-rank $A$. Why might normal equations lose about five decimal digits more than QR in a worst-case first-order estimate?
] <na-ex-6-1>

#exercise("6.2 \u{2014} Iteration convergence")[
  For $B=mat(1/2, 0; 0, -2)$, determine whether $x_(k+1)=B x_k+c$ converges to its fixed point for every initial vector when a fixed point exists. State the spectral criterion.
] <na-ex-6-2>

#exercise("6.3 \u{2014} Residual scale")[
  Explain why $norm(b - A hat(x))_infinity=10^(-8)$ means different things for systems with $norm(b)_infinity=10^(-7)$ and $norm(b)_infinity=10^8$. Construct the simplest relative residuals.
] <na-ex-6-3>
