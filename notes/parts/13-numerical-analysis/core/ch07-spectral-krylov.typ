#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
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

= Eigenvalues, Spectral Methods, and Krylov Spaces <na-unit-spectral-krylov>

Dense $O(n^3)$ factorizations from Chapter 6 succeed up to a few thousand unknowns, yet
discretizing a three-dimensional physical field on a $100 times 100 times 100$ grid yields a
$10^6 times 10^6$ matrix whose nonzero count is only $m approx 7 times 10^6$: storing a
dense factor would require terabytes, and Gaussian elimination fills in zeros rapidly.
Meanwhile, computing eigenvalues introduces an equally striking phenomenon: perturbing a
symmetric matrix by size $10^(-8)$ shifts its eigenvalues by at most $10^(-8)$, whereas
perturbing a $2 times 2$ upper-triangular Jordan matrix by $10^(-8)$ can move its
eigenvalues by $1$.

Why can matrix asymmetry destabilize eigenvalues by orders of magnitude, and how can we
solve sparse systems or compute spectra accessing $A$ solely through matrix-vector
products $v |-> A v$? Both questions turn on matrix structure: normal operators admit
unitary eigenbases with optimal eigenvalue conditioning, while Krylov subspaces
$op("span"){r_0, A r_0, dots.c, A^(m-1) r_0}$ replace explicit factorizations with
low-dimensional projections.

#prerequisites[
  - *Formal Part XIII Core:* Matrix norms, conditioning, and normal-equation penalties
    (@na-def-matrix-norm, @na-def-matrix-cond), Householder QR and stationary
    iterations (@na-def-householder-qr, @na-def-stationary, @na-thm-stationary-conv), and
    Chebyshev polynomials (@na-def-chebyshev).
  - *Formal Part IV and Part VI Core:* Results from Part IV, Chapter 5
    (#part-ref(<co3-def-eigenvalue>, [eigenvalues]), #part-ref(<co3-thm-triangular>,
    [Schur triangularization]), #part-ref(<co3-def-self-adjoint-normal>, [normal operators]),
    #part-ref(<co3-thm-spectral-real>, [real spectral theorem]), #part-ref(<co3-thm-spectral-complex>,
    [complex spectral theorem])); and the *spectral radius formula from Part VI,
    #part-ref(<co4-u4-thm-spectral-radius>, [Chapter 8 (spectral radius formula)])*.
  - *Informal intuition (for motivation only):* Diagonalization, sparse grids, and
    polynomial evaluation.
]

#reading-guide((
  (
    [Eigenvalue conditioning: Bauer--Fike and normal matrices],
    [Trefethen and Bau [TB], eigenvalue sensitivity; Higham [H], perturbations],
    [@na-thm-bauer-fike, @na-thm-normal-spectrum, @na-ex-nonnormal],
  ),
  (
    [Power iteration and shifted QR algorithms],
    [Trefethen and Bau [TB], QR eigenvalue algorithm and Hessenberg reduction],
    [@na-def-power-iteration, @na-prop-power-conv, @na-def-qr-iteration],
  ),
  (
    [Sparse CSR storage, Arnoldi, GMRES, and Conjugate Gradients],
    [Saad [S], sparse formats and Krylov methods; Trefethen and Bau [TB], CG/GMRES],
    [@na-def-sparse-csr, @na-def-krylov-arnoldi, @na-thm-cg-convergence],
  ),
))

== Perturbation and eigenvalue algorithms

How far can a matrix perturbation $E$ move the eigenvalues of $A$? The answer separates
diagonalizable matrices with orthogonal eigenvectors from skewed or defective ones.

#recall("Schur triangularization and spectral theorems")[
  From Part IV, Chapter 5 (#part-ref(<co3-thm-triangular>, [Schur triangularization]),
  #part-ref(<co3-thm-spectral-complex>, [complex spectral theorem])), every complex $n times n$ matrix
  admits an upper-triangular representation, and a matrix $A$ is *normal* ($A^* A = A A^*$)
  if and only if it is unitarily diagonalizable ($A = V Lambda V^*$ with $V^* V = I$).
  By #part-ref(<co4-u4-thm-spectral-radius>, [Part VI, Chapter 8 (spectral radius
  formula)]), $rho(B) = lim_(k -> infinity) norm(B^k)^(1/k)$.
]

#theorem("Bauer\u{2013}Fike eigenvalue perturbation theorem")[
  Suppose $A in CC^(n times n)$ is diagonalizable, $A = V Lambda V^(-1)$ with
  $Lambda = op("diag")(lambda_1, dots.c, lambda_n)$, and let $E in CC^(n times n)$. Then
  every eigenvalue $hat(lambda)$ of $A + E$ lies within distance $kappa_2(V) norm(E)_2$ of
  the spectrum $sigma(A)$:
  $
    forall hat(lambda) in sigma(A + E), quad min_(lambda in sigma(A)) abs(hat(lambda) - lambda) <= kappa_2(V) norm(E)_2.
  $
] <na-thm-bauer-fike>

*Proof strategy.* If $hat(lambda) in.not sigma(A)$, invert $hat(lambda) I - A$ in the
eigenvector identity $(A + E) v = hat(lambda) v$ to get $v = (hat(lambda) I - A)^(-1) E v$,
take 2-norms, and factor $(hat(lambda) I - A)^(-1) = V (hat(lambda) I - Lambda)^(-1) V^(-1)$.

#proof[
  If $hat(lambda) in sigma(A)$, the left-hand side is zero and the inequality holds
  trivially. Suppose $hat(lambda) in.not sigma(A)$, and let $v != 0$ satisfy
  $(A + E) v = hat(lambda) v$. Rearranging gives $(hat(lambda) I - A) v = E v$, so
  $v = (hat(lambda) I - A)^(-1) E v$. Taking the 2-norm and dividing by $norm(v)_2 > 0$
  yields $1 <= norm((hat(lambda) I - A)^(-1))_2 norm(E)_2$. Using $A = V Lambda V^(-1)$,
  $
    norm((hat(lambda) I - A)^(-1))_2 &= norm(V (hat(lambda) I - Lambda)^(-1) V^(-1))_2 \
    &<= norm(V)_2 norm((hat(lambda) I - Lambda)^(-1))_2 norm(V^(-1))_2 = (kappa_2(V)) / (min_(lambda in sigma(A)) abs(hat(lambda) - lambda)),
  $
  since $(hat(lambda) I - Lambda)^(-1)$ is diagonal with entries $1 / (hat(lambda) - lambda_j)$
  whose spectral norm is $1 / (min_(lambda in sigma(A)) abs(hat(lambda) - lambda))$. Multiplying
  both sides of $1 <= norm((hat(lambda) I - A)^(-1))_2 norm(E)_2$ by that minimum distance
  gives the bound.
]

Whenever $A$ is normal, its eigenvector matrix $V$ is unitary, collapsing $kappa_2(V)$ to
$1$ and yielding optimal spectral conditioning.

#theorem("Eigenvalue perturbation for normal matrices")[
  If $A in CC^(n times n)$ is normal and $E in CC^(n times n)$ is a perturbation, then
  every eigenvalue $hat(lambda)$ of $A + E$ lies within distance $norm(E)_2$ of the
  spectrum of $A$:
  $
    forall hat(lambda) in sigma(A + E), quad min_(lambda in sigma(A)) abs(hat(lambda) - lambda) <= norm(E)_2.
  $
] <na-thm-normal-spectrum>

#proof[
  By Part IV's complex spectral theorem (#part-ref(<co3-thm-spectral-complex>,
  [Chapter 5])), normal $A$ admits a unitary diagonalization $A = V Lambda V^*$ with
  $V^* = V^(-1)$ and $norm(V)_2 = norm(V^(-1))_2 = 1$, hence $kappa_2(V) = 1$. Applying
  @na-thm-bauer-fike gives $min_(lambda in sigma(A)) abs(hat(lambda) - lambda) <= norm(E)_2$.
]

Nearly collinear eigenvectors inflate $kappa_2(V)$, while a defective (nondiagonalizable)
matrix has no finite $kappa_2(V)$ and can suffer fractional-power eigenvalue shifts
$O(norm(E)_2^(1/p))$ for a Jordan block of size $p$.

#example("A tiny perturbation can move a nonnormal spectrum")[
  Let $A = mat(1, M; 0, 1)$ and $E = mat(0, 0; epsilon, 0)$. Both eigenvalues of $A$ equal
  $1$, while the characteristic polynomial of $A + E$ is $(1 - lambda)^2 - M epsilon = 0$,
  giving eigenvalues $1 plus.minus sqrt(M epsilon)$. Taking $M = 10^8$ and
  $epsilon = 10^(-8)$ shifts the eigenvalues by $1$ even though $norm(E)_2 = 10^(-8)$,
  because the defective Jordan block has infinite first-order eigenvalue condition
  number. Even a backward-stable eigensolver introducing a perturbation $E$ of norm
  $norm(E)_2 = epsilon$ can suffer $O(sqrt(M epsilon))$ forward eigenvalue error.
] <na-ex-nonnormal>

To compute eigenvalues numerically, iterative algorithms repeatedly apply $A$ to amplify
dominant directions or apply orthogonal similarities to drive $A$ toward triangular
Schur form.

#definition("Power iteration and Rayleigh quotient")[
  Given $A in RR^(n times n)$ and unit vector $x_0 in RR^n$, *power iteration* repeats
  $y_k = A x_k$, $x_(k+1) = y_k / norm(y_k)_2$ whenever $y_k != 0$, and estimates the
  eigenvalue via the *Rayleigh quotient* $hat(lambda)_k = x_k^T A x_k$.
] <na-def-power-iteration>

#remark("Power iteration")[
  For symmetric $A$ and normalized iterates, the update and Rayleigh-quotient estimate
  are
  $
    x_(k+1) = A x_k / norm(A x_k)_2, quad hat(lambda)_k = x_k^T A x_k.
  $
  If $abs(lambda_1) > abs(lambda_2)$ and the initial vector has a nonzero component in
  the leading eigenvector, the directional error is $O((abs(lambda_2)/abs(lambda_1))^k)$.
] <na-alg-power-iteration>

#example("Two steps of power iteration on a 2x2 symmetric matrix")[
  For symmetric $A = mat(2, 1; 1, 2)$ ($lambda_1 = 3, lambda_2 = 1$) and $x_0 = (1, 0)^T$,
  $A x_0 = (2, 1)^T$ gives $x_1 = (2, 1)^T / sqrt(5)$ and Rayleigh quotient
  $hat(lambda)_1 = 14/5 = 2.8$. One more step gives $A x_1 prop (5, 4)^T$ and
  $hat(lambda)_2 = 122/41 approx 2.9756$, shrinking the eigenvalue error from $0.2$ to
  $approx 0.0244$ by factor $approx (1/3)^2 = 1/9$.
] <na-ex-power-hand>

#proposition("Convergence rate of power iteration")[
  Suppose the real matrix $A$ is diagonalizable over $CC$ with eigenvalues
  $abs(lambda_1) > abs(lambda_2) >= dots.c >= abs(lambda_n)$ and unit eigenvectors
  $v_1, dots.c, v_n$. The uniquely dominant eigenvalue is real, and we choose $v_1$ real.
  If $x_0 = sum_(j=1)^n c_j v_j$ has $c_1 != 0$, then up to sign factors
  $s_k = op("sign")(c_1 lambda_1^k)$,
  $
    norm(s_k x_k - v_1)_2 = O((abs(lambda_2) / abs(lambda_1))^k).
  $
  When $A$ is real symmetric, the Rayleigh quotient converges at the squared rate
  $
    abs(hat(lambda)_k - lambda_1) = O((lambda_2 / lambda_1)^(2k)).
  $
] <na-prop-power-conv>

#proof[
  Because $x_k$ is $A^k x_0$ normalized, divide $A^k x_0$ by $c_1 lambda_1^k$ to get
  $
    w_k := A^k x_0 / (c_1 lambda_1^k) = v_1 + sum_(j=2)^n (c_j / c_1) (lambda_j / lambda_1)^k v_j = v_1 + r_k,
  $
  where $norm(r_k)_2 <= C (abs(lambda_2)/abs(lambda_1))^k -> 0$. Normalizing $w_k$ gives
  $s_k x_k = w_k / norm(w_k)_2 = v_1 + O(norm(r_k)_2)$. When $A$ is symmetric, choose
  orthonormal eigenvectors so $v_1 perp r_k$; then $norm(w_k)_2^2 = 1 + norm(r_k)_2^2$ and
  $w_k^T A w_k = lambda_1 + r_k^T A r_k$, so
  $
    hat(lambda)_k - lambda_1 = (w_k^T A w_k) / norm(w_k)_2^2 - lambda_1 = (r_k^T (A - lambda_1 I) r_k) / (1 + norm(r_k)_2^2) = O((lambda_2 / lambda_1)^(2k)).
  $
]

Power iteration recovers only a single dominant eigenpair and stalls when
$abs(lambda_2 / lambda_1) approx 1$. Computing the entire spectrum of a dense matrix
uses orthogonal similarity iterations.

#definition("Shifted QR iteration and Hessenberg reduction")[
  Starting from $A_0 = Q_0^T A Q_0$ (initially reduced orthogonally to *upper Hessenberg*
  form, $a_(i j) = 0$ for $i > j + 1$, or *tridiagonal* form when $A$ is symmetric),
  *shifted QR iteration* chooses a shift $mu_k$ near an eigenvalue (e.g. a trailing entry
  or Wilkinson shift), factors $A_k - mu_k I = Q_k R_k$, and forms
  $A_(k+1) = R_k Q_k + mu_k I = Q_k^T A_k Q_k$.
] <na-def-qr-iteration>

#remark("Shifted QR iteration")[
  With an orthogonal QR factorization, one shifted step is
  $
    A_k - mu_k I = Q_k R_k, quad A_(k+1) = R_k Q_k + mu_k I = Q_k^T A_k Q_k.
  $
  Each step is an orthogonal similarity and preserves eigenvalues in exact arithmetic.
  Deflate an eigenvalue when the corresponding subdiagonal entry is negligible.
] <na-alg-shifted-qr>

#example("One step of shifted QR on a 2x2 matrix")[
  Take $B = mat(3, 1; 1, 1)$ (eigenvalues $2 plus.minus sqrt(2) approx 3.414, 0.586$) with
  Rayleigh shift $mu_0 = b_(22) = 1$. Factoring $B - I = mat(2, 1; 1, 0) = Q_0 R_0$ with
  $Q_0 = 1/sqrt(5) mat(2, -1; 1, 2)$ and $R_0 = 1/sqrt(5) mat(5, 2; 0, -1)$ yields
  $
    B_1 = R_0 Q_0 + I = mat(17/5, -1/5; -1/5, 3/5) = mat(3.4, -0.2; -0.2, 0.6),
  $
  cutting the off-diagonal coupling fivefold in a single step while preserving trace $4$
  and determinant $2$.
] <na-ex-power-qr>

Preliminary Householder reduction to Hessenberg form (general $A$, $approx 10/3 n^3$
flops) or tridiagonal form (symmetric $A$, $approx 4/3 n^3$ flops) lowers each shifted QR
step from $O(n^3)$ to $O(n^2)$ or $O(n)$ flops respectively, bringing total cost to
$O(n^3)$ (or $O(n^2)$ for tridiagonal eigenvalues alone).

== Sparse matrices and Krylov subspaces

When $n$ reaches $10^5$ or $10^6$ and $A$ has only $m << n^2$ nonzeros, even $O(n^2)$
storage is impossible. Sparse formats store only nonzero entries and compute matrix-vector
products in $O(m)$ flops.

#definition("Sparse matrix and CSR storage")[
  A matrix $A in RR^(n times n)$ with $m$ nonzero entries is *sparse* when $m << n^2$.
  *Compressed sparse row (CSR)* storage keeps three arrays: the $m$ nonzero values
  `val`, their $m$ column indices `col_ind`, and $n + 1$ row offsets `row_ptr` marking
  where each row starts in `val`. Total storage is $O(m + n)$ and each product $A v$
  costs $O(m)$ flops; direct sparse LU or Cholesky can suffer *fill-in* pushing storage
  toward $O(n^2)$ and cost toward $O(n^3)$.
] <na-def-sparse-csr>

Iterative Krylov methods avoid factorizing $A$ altogether by searching inside low-dimensional
polynomial subspaces generated by matrix-vector products.

#definition("Krylov subspace and Arnoldi orthogonalization")[
  Given $A in RR^(n times n)$, initial guess $x_0$, and residual $r_0 = b - A x_0$, the
  *$m$-th Krylov subspace* is
  $
    K_m (A, r_0) = op("span"){r_0, A r_0, dots.c, A^(m-1) r_0}.
  $
  If $r_0 != 0$, *Arnoldi iteration* starts from $v_1 = r_0 / norm(r_0)_2$ and applies
  modified Gram--Schmidt (#part-ref(<co3-thm-gram-schmidt>, [Part IV, Chapter 5])).
  Until the Krylov space becomes invariant it builds an orthonormal basis
  $V_m = [v_1, dots.c, v_m]$ satisfying the *Arnoldi relation*
  $A V_m = V_(m+1) overline(H)_m$, where $overline(H)_m in RR^((m+1) times m)$ is upper
  Hessenberg. When the new vector vanishes before normalization, Arnoldi stops with
  $A V_m = V_m H_m$ on the invariant space. When $A$ is symmetric, the compressed matrix
  is tridiagonal and Arnoldi reduces to the three-term *Lanczos recurrence*, costing
  $O(n)$ vector work per step in addition to the matrix-vector product.
] <na-def-krylov-arnoldi>

When the initial residual contains a component in a unique dominant eigendirection,
powers $A^k r_0$ can align exponentially with that direction. Arnoldi replaces
the raw powers with an orthonormal basis $V_m$, letting iterative solvers project $A x = b$
onto $K_m (A, r_0)$ in two distinct ways depending on symmetry.

#definition("GMRES and Conjugate Gradients")[
  Let $A in RR^(n times n)$ be nonsingular with exact solution $x^* = A^(-1) b$ and
  initial residual $r_0 = b - A x_0$. At step $m$, *GMRES* selects $x_m in x_0 + K_m (A, r_0)$
  minimizing the Euclidean residual norm $norm(b - A y)_2$, whereas for SPD $A$ the
  *conjugate gradient (CG)* method selects $x_m in x_0 + K_m (A, r_0)$ minimizing the
  $A$-energy error $norm(z)_A = sqrt(z^T A z)$ via a three-term recurrence:
  $
    "GMRES:" &quad x_m in x_0 + K_m (A, r_0), \
             &quad forall y in x_0 + K_m (A, r_0), quad norm(b - A x_m)_2 <= norm(b - A y)_2, \
    "CG (SPD):" &quad x_m in x_0 + K_m (A, r_0), \
                     &quad forall y in x_0 + K_m (A, r_0), quad norm(x^* - x_m)_A <= norm(x^* - y)_A.
  $
] <na-def-gmres-cg>

#remark("Arnoldi, GMRES, and CG updates")[
  For nonzero $r_0 = b - A x_0$, set $beta = norm(r_0)_2$ and $v_1 = r_0 / beta$, and let
  $V_m$ be the Arnoldi basis. The Arnoldi relation and GMRES least-squares problem are
  $
    A V_m = V_(m+1) overline(H)_m, quad x_m = x_0 + V_m y_m, quad y_m = op("argmin")_y norm(beta e_1 - overline(H)_m y)_2.
  $
  Since $r_0 = beta v_1$, this reduced problem is exactly the residual minimization over
  $x_0 + K_m (A, r_0)$ stated above. At invariant-space termination use $H_m$ in the
  reduced problem instead; for nonsingular $A$ this yields zero residual.

  For SPD $A$, conjugate gradients starts with $p_0 = r_0$ and updates
  $
    alpha_k &= (r_k^T r_k) / (p_k^T A p_k), quad x_(k+1) = x_k + alpha_k p_k, quad r_(k+1) = r_k - alpha_k A p_k, \
    beta_(k+1) &= norm(r_(k+1))_2^2 / norm(r_k)_2^2, quad p_(k+1) = r_(k+1) + beta_(k+1) p_k.
  $
  In exact arithmetic, these updates maintain $r_i^T r_j = 0$ and $p_i^T A p_j = 0$ for
  $i != j$, yielding the energy minimizer over each growing Krylov space. Full GMRES
  accumulates $O(m n)$ storage and $O(m^2 n)$ orthogonalization flops; restarting every
  $k$ steps caps storage at $O(k n)$ at the risk of stagnation on nonnormal systems.
] <na-alg-krylov-updates>

#example("Two steps of Conjugate Gradients on a 2x2 SPD system")[
  Solve $A x = b$ with $A = mat(4, 1; 1, 3)$, $b = (1, 2)^T$, and $x_0 = (0, 0)^T$ (exact
  solution $x = (1/11, 7/11)^T$).
  + *Step 0:* $r_0 = p_0 = (1, 2)^T$, $A p_0 = (6, 7)^T$, $r_0^T r_0 = 5$,
    $p_0^T A p_0 = 20$, so $alpha_0 = 5/20 = 1/4$, $x_1 = (1/4, 1/2)^T$, and
    $r_1 = (1, 2)^T - 1/4 (6, 7)^T = (-1/2, 1/4)^T$ (orthogonal to $r_0$). Next
    $r_1^T r_1 = 5/16$, $beta_1 = 1/16$, and $p_1 = (-1/2, 1/4)^T + 1/16 (1, 2)^T = (-7/16, 3/8)^T$.
    Check $A$-conjugacy: $p_1^T A p_0 = (-7/16)(6) + (3/8)(7) = 0$.
  + *Step 1:* $A p_1 = (-11/8, 11/16)^T$ and $p_1^T A p_1 = 55/64$, so
    $alpha_1 = (5/16)/(55/64) = 4/11$ and
    $x_2 = (1/4, 1/2)^T + 4/11 (-7/16, 3/8)^T = (1/11, 7/11)^T$, hitting the exact
    solution in $n = 2$ steps.
] <na-ex-cg-hand>

How rapidly does CG shrink the energy error before step $n$ when $n$ is huge? Using
Chebyshev polynomials from Chapter 4 (@na-def-chebyshev), we prove the sharp
condition-number bound.

#theorem("Conjugate gradient energy-norm convergence")[
  Let $A in RR^(n times n)$ be SPD with condition number
  $kappa = kappa_2(A) = lambda_"max" / lambda_"min"$. In exact arithmetic, the $m$-th CG
  iterate (@na-def-gmres-cg) minimizes $norm(x - y)_A$ over $y in x_0 + K_m (A, r_0)$ and
  satisfies
  $
    norm(e_m)_A <= 2 ((sqrt(kappa) - 1) / (sqrt(kappa) + 1))^m norm(e_0)_A, quad e_k = x - x_k.
  $
] <na-thm-cg-convergence>

*Proof strategy.* By induction on $k$ in @na-alg-krylov-updates, residuals stay orthogonal
and search directions stay $A$-conjugate, so $e_m$ is $A$-orthogonal to $K_m (A, r_0)$ and
minimizes $norm(p(A) e_0)_A$ over polynomials $p in cal(P)_m$ with $p(0) = 1$.
Diagonalizing $A$ via Part IV's spectral theorem and testing a shifted Chebyshev
polynomial $T_m$ mapped onto $[lambda_"min", lambda_"max"]$ yields the geometric rate.

#proof[
  Set $r_k = b - A x_k = A e_k$. If $r_0 = 0$, then $x_0 = x$ and the claim holds for
  every $m >= 0$. Otherwise, we prove by induction on $k >= 0$ that as long as
  $r_0, dots.c, r_k$ remain nonzero, the iterates in @na-alg-krylov-updates are
  well-defined ($p_k^T A p_k > 0$) and satisfy:
  (i) $op("span"){r_0, dots.c, r_k} = op("span"){p_0, dots.c, p_k} = K_(k+1)(A, r_0)$,
  (ii) $r_i^T r_j = 0$ for all $0 <= j < i <= k$, and
  (iii) $p_i^T A p_j = 0$ for all $0 <= j < i <= k$.

  For $k = 0$, $p_0 = r_0 != 0$, so (i) holds and (ii)--(iii) are vacuous. Assume (i)--(iii)
  hold at step $k$ with $r_k != 0$. Then $r_k^T p_k = r_k^T r_k > 0$ (for $k = 0$ since
  $p_0 = r_0$, and for $k >= 1$ since $p_k = r_k + beta_k p_(k-1)$ with
  $p_(k-1) in K_k (A, r_0) = op("span"){r_0, dots.c, r_(k-1)} perp r_k$), so $p_k != 0$.
  Because $A$ is SPD, $p_k^T A p_k > 0$, making $alpha_k > 0$ and
  $r_(k+1) = r_k - alpha_k A p_k$ well-defined. Testing $r_(k+1)$ against $p_j$ for each
  $0 <= j <= k$ gives
  $
    r_(k+1)^T p_j = r_k^T p_j - alpha_k p_j^T A p_k.
  $
  For $j < k$, $p_j in op("span"){r_0, dots.c, r_j}$ gives $r_k^T p_j = 0$, and symmetry
  $A = A^T$ together with (iii) gives $p_j^T A p_k = p_k^T A p_j = 0$, so
  $r_(k+1)^T p_j = 0$; for $j = k$, $r_k^T p_k = r_k^T r_k$ yields
  $r_(k+1)^T p_k = r_k^T r_k - alpha_k p_k^T A p_k = 0$. Hence
  $r_(k+1) perp op("span"){p_0, dots.c, p_k} = K_(k+1)(A, r_0) = op("span"){r_0, dots.c, r_k}$,
  proving $r_(k+1)^T r_j = 0$ for all $0 <= j <= k$.

  If $r_(k+1) = 0$, then $x_(k+1) = x$ and optimality holds at step $k + 1$ (and for all
  $m >= k + 1$). Otherwise $r_(k+1) != 0$. Since $p_k in K_(k+1)(A, r_0)$, we have
  $A p_k in K_(k+2)(A, r_0)$ and hence $r_(k+1) = r_k - alpha_k A p_k in K_(k+2)(A, r_0)$;
  because $r_0, dots.c, r_(k+1)$ are $k + 2$ nonzero mutually orthogonal vectors in
  $K_(k+2)(A, r_0)$ (whose dimension is at most $k + 2$), they span $K_(k+2)(A, r_0)$, and
  $p_(k+1) = r_(k+1) + beta_(k+1) p_k$ gives
  $op("span"){p_0, dots.c, p_(k+1)} = K_(k+2)(A, r_0)$. Moreover, substituting
  $A p_j = (r_j - r_(j+1))/alpha_j$ for $0 <= j <= k$ gives
  $
    p_(k+1)^T A p_j = (r_(k+1)^T (r_j - r_(j+1))) / alpha_j + beta_(k+1) p_k^T A p_j.
  $
  For $j < k$, both $r_j$ and $r_(j+1)$ lie in $K_(k+1)(A, r_0) perp r_(k+1)$ while
  $p_k^T A p_j = 0$ by (iii), so $p_(k+1)^T A p_j = 0$; for $j = k$,
  $r_(k+1)^T r_k = 0$ leaves
  $
    p_(k+1)^T A p_k = -(r_(k+1)^T r_(k+1)) / alpha_k + (r_(k+1)^T r_(k+1)) / (r_k^T r_k) p_k^T A p_k = 0.
  $
  This completes the induction.

  Consequently, at step $m$ (either before termination or after hitting $r_k = 0$ at some
  $k <= m$, where $x_m = x$), we have $x_m = x_0 + sum_(j=0)^(m-1) alpha_j p_j in x_0 + K_m (A, r_0)$
  and $r_m perp K_m (A, r_0)$, meaning $e_m^T A q = (A e_m)^T q = r_m^T q = 0$ for every
  $q in K_m (A, r_0)$. For any $y = x_0 + q in x_0 + K_m (A, r_0)$, expanding
  $x - y = e_m + (x_m - y)$ with $x_m - y in K_m (A, r_0)$ gives
  $norm(x - y)_A^2 = norm(e_m)_A^2 + norm(x_m - y)_A^2 >= norm(e_m)_A^2$, proving
  optimality.

  Every $y in x_0 + K_m (A, r_0)$ writes as $x_0 + q(A) r_0$ with $deg(q) <= m - 1$;
  since $r_0 = A e_0$, the error is $x - y = (I - A q(A)) e_0 = p(A) e_0$ for
  $p in cal(P)_m$ with $p(0) = 1$. Expanding $e_0 = sum_(j=1)^n c_j u_j$ in an
  orthonormal eigenbasis of $A$ (#part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5]))
  gives
  $
    norm(e_m)_A^2 <= norm(p(A) e_0)_A^2 = sum_(j=1)^n lambda_j p(lambda_j)^2 c_j^2 <= (max_(lambda in sigma(A)) p(lambda)^2) norm(e_0)_A^2.
  $
  If $lambda_"max" = lambda_"min"$, then $A = lambda_"min" I$, $kappa = 1$, and $x_1 = x$
  gives $e_m = 0$ for all $m >= 1$. Otherwise $lambda_"max" > lambda_"min"$; choose the
  normalized Chebyshev candidate (@na-def-chebyshev)
  $
    p_m (lambda) = (T_m ((lambda_"max" + lambda_"min" - 2 lambda) / (lambda_"max" - lambda_"min"))) / (T_m ((lambda_"max" + lambda_"min") / (lambda_"max" - lambda_"min"))).
  $
  Then $p_m (0) = 1$, and on $[lambda_"min", lambda_"max"]$ the argument lies in $[-1, 1]$,
  so the numerator has magnitude at most $1$. Setting $z = (sqrt(kappa) + 1)/(sqrt(kappa) - 1)$
  gives
  $
    (z + z^(-1)) / 2 = (kappa + 1) / (kappa - 1) = (lambda_"max" + lambda_"min") / (lambda_"max" - lambda_"min").
  $
  Induction on the recurrence $T_(m+1)(x) = 2 x T_m (x) - T_(m-1)(x)$ yields
  $T_m ((z + z^(-1))/2) = (z^m + z^(-m))/2 >= z^m / 2$, and hence
  $
    norm(e_m)_A <= 2 z^(-m) norm(e_0)_A = 2 ((sqrt(kappa) - 1) / (sqrt(kappa) + 1))^m norm(e_0)_A.
  $
]

Because @na-thm-cg-convergence replaces the discrete spectrum $sigma(A)$ with the full
interval $[lambda_"min", lambda_"max"]$, clustered eigenvalues often converge much faster
than $kappa_2(A)$ predicts; in floating-point arithmetic, loss of $A$-orthogonality can
delay convergence beyond the exact-arithmetic bound.

#remark("Preconditioners and the true residual")[
  A preconditioner reduces total cost only if saved iterations outweigh its per-step
  application cost. In preconditioned CG with SPD $M = L L^T$, use the SPD operator
  $L^(-1) A L^(-top)$, or equivalently $M^(-1) A$ in the $M$-inner product. The raw
  left-preconditioned matrix need not be symmetric in the Euclidean inner product.
  For restarted GMRES and finite-precision Krylov iterations, evaluating the *true*
  residual $b - A hat(x)$ detects drift between the recursively updated residual and the
  actual backward error.
]

== Spectral discretization

Discretizing differential operators in global Fourier or Chebyshev bases (Chapter 4)
replaces sparse stencils by dense $n times n$ differentiation matrices ($O(n^2)$ flops
directly, or $O(n log n)$ via FFT for Fourier and Chebyshev grids). Boundary conditions
and advection terms frequently make spectral differentiation matrices strongly nonnormal,
so their eigenvalue sensitivity is governed by Bauer--Fike (@na-thm-bauer-fike) rather than
@na-thm-normal-spectrum. As $n -> infinity$, geometric convergence in $norm(dot)_infinity$
or $L^2$ requires analyticity (plus periodicity for Fourier); $C^k$ regularity gives only
algebraic decay, and discontinuities or unresolved aliasing destroy spectral rates.

Returning to our opening contrasts, unitary diagonalizability bounds normal eigenvalue
perturbations by $norm(E)_2$ (@na-thm-normal-spectrum) while nonnormal skewing inflates
them via $kappa_2(V)$ or fractional Jordan powers (@na-ex-nonnormal), and sparse Krylov
methods replace $O(n^3)$ dense factorizations with $O(m)$ matrix-vector products governed
by conditioning and clustering (@na-thm-cg-convergence).

#key-idea[
  Matrix structure separates both conditioning and cost: normal matrices have unit 2-norm
  eigenvalue conditioning ($op("dist")(hat(lambda), sigma(A)) <= norm(E)_2$), whereas
  nonnormal or defective matrices amplify even $O(u)$ backward-stable perturbations
  (@na-thm-bauer-fike); sparse structure replaces $O(n^3)$ dense factorizations with
  sparse matrix-vector products costing $O(m)$ per product. CG adds $O(n)$ vector
  work per step; full GMRES also incurs a growing orthogonalization cost.
]

#reference-note[
  Bauer--Fike, power iteration, shifted QR, and CG convergence follow Trefethen and Bau
  [TB] and Saad [S], supplemented by Higham [H] for finite-precision behavior and
  Trefethen [T] for spectral differentiation; see `textbook/part13/SOURCES.md`.
  All proofs in this chapter are self-contained using Part IV's Schur and spectral
  theorems and Part VI's spectral radius formula (#part-ref(<co4-u4-thm-spectral-radius>,
  [Chapter 8])).
]

== Exercises

#exercise("7.1 * \u{2014} Nonnormal spectrum")[
  Compute the characteristic polynomial and eigenvalues of $mat(1,M; epsilon,1)$, and show that they are $1 plus.minus sqrt(M epsilon)$. Which matrix entries changed from the Jordan example, and why does this not contradict the normal-matrix perturbation theorem?
] <na-ex-7-1>

#exercise("7.2 \u{2014} Krylov termination")[
  Explain why exact-arithmetic GMRES must reach zero residual in at most $n$ steps for a nonsingular $n$ by $n$ system in the absence of a breakdown that already gives the solution. Why does this not imply practical cost is always $n$ matrix-vector products?
] <na-ex-7-2>

#exercise("7.3 \u{2014} CG estimate")[
  For $kappa(A)=9$, evaluate the convergence factor $(sqrt(kappa)-1)/(sqrt(kappa)+1)$. How many CG steps make the theorem's bound's geometric factor at most $10^(-2)$, ignoring its leading factor 2?
] <na-ex-7-3>
