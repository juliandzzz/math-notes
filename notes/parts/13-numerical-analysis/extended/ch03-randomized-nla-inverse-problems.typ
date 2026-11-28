#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Randomized Numerical Linear Algebra, Preconditioning, and Inverse Problems <p13-note-rnla-inverse>

Core Chapters 2, 6, 7, and 9 analyze conditioning, dense factorizations, Krylov iterations, and PDE discretizations (@na-unit-conditioning, @na-unit-linear-algebra, @na-unit-spectral-krylov, @na-unit-pdes). Modern scientific computing routinely confronts matrices too large to factor densely, elliptic discretizations whose condition number explodes as $h^(-2)$, and observational operators whose singular values decay to zero so inversion amplifies noise catastrophically. Three structural ideas resolve these bottlenecks: *randomized sketching* powered by measure concentration (#note-ref(<p11-note-high-dim-prob>, [Part XI Extended Note 4])), *multilevel preconditioning* that splits error by frequency, and *Tikhonov / Bayesian regularization* of ill-posed inverse problems.

== Oblivious Subspace Embeddings and Randomized SVD <p13-ri-sec-rnla>

#definition("Subspace embedding and randomized range finder")[
  + A linear sketching matrix $S in RR^(ell times m)$ is an *$epsilon$-subspace embedding* for a $k$-dimensional subspace $cal(U) subset.eq RR^m$ ($0 < epsilon < 1$) if
    $
      (1 - epsilon) ||u||_2^2 <= ||S u||_2^2 <= (1 + epsilon) ||u||_2^2 quad forall u in cal(U).
    $
   + Given $A in RR^(m times n)$, target rank $k$, and oversampling $p >= 2$, the *randomized range finder* (Halko--Martinsson--Tropp) draws a test matrix $Omega in RR^(n times (k + p))$ (e.g. i.i.d. $cal(N)(0, 1)$) and forms $Y := A Omega$. Let $q = op("rank")(Y) <= k + p$. Compute a matrix $Q in RR^(m times q)$ whose columns form an orthonormal basis of $op("col")(Y)$, for example by rank-revealing QR (@na-unit-linear-algebra). The projected approximation $Q Q^top A$ has rank at most $k + p$.
] <p13-ri-def-sketch>

#proposition("Sketch-and-solve least squares guarantee")[
  Let $A in RR^(m times n)$ ($m >= n$), $b in RR^m$, and let $S in RR^(ell times m)$ be an $epsilon$-subspace embedding for $cal(U) := op("span")(op("col")(A) union {b})$ with $epsilon in (0, 1 slash 2)$. Let $x^* in arg min_x ||A x - b||_2$ and $tilde(x) in arg min_x ||S(A x - b)||_2$. Then
  $
    ||A tilde(x) - b||_2 <= sqrt((1 + epsilon) / (1 - epsilon)) ||A x^* - b||_2 <= (1 + 2 epsilon) ||A x^* - b||_2.
  $
] <p13-ri-prop-sketch-ls>

#proof[
  Both $A tilde(x) - b$ and $A x^* - b$ belong to $cal(U)$. Applying the subspace embedding bounds together with optimality of $tilde(x)$ for the sketched problem yields
  $
    (1 - epsilon) ||A tilde(x) - b||_2^2 <= ||S(A tilde(x) - b)||_2^2 <= ||S(A x^* - b)||_2^2 <= (1 + epsilon) ||A x^* - b||_2^2.
  $
  Dividing by $1 - epsilon$ and taking square roots gives the exact factor $sqrt((1 + epsilon) slash (1 - epsilon))$, which is at most $1 + 2 epsilon$ for $epsilon in (0, 1 slash 2)$ (since $(1 + 2 epsilon)^2 (1 - epsilon) = 1 + 3 epsilon - 4 epsilon^3 >= 1 + epsilon$).
] <p13-ri-proof-sketch-ls>

#theorem("Halko\u{2013}Martinsson\u{2013}Tropp structural bound for randomized SVD")[
  Let $A = U Sigma V^top in RR^(m times n)$ have singular values $sigma_1 >= dots.c >= sigma_r >= 0$, partition $V = [V_1, V_2]$ and $Sigma = op("diag")(Sigma_1, Sigma_2)$ after index $k$, and let $Omega in RR^(n times ell)$ ($ell = k + p$) satisfy that $Omega_1 := V_1^top Omega in RR^(k times ell)$ has full row rank $k$. Setting $Omega_2 := V_2^top Omega$ and letting $P_Y = Q Q^top$ be the orthogonal projector onto $op("col")(A Omega)$,
  $
    ||(I - Q Q^top) A||_F^2 <= ||Sigma_2||_F^2 + ||Sigma_2 Omega_2 Omega_1^+||_F^2,
  $
  where $Omega_1^+ = Omega_1^top (Omega_1 Omega_1^top)^(-1)$ is the Moore--Penrose pseudoinverse. When $Omega$ has i.i.d. $cal(N)(0, 1)$ entries and $p >= 2$, taking expectations yields
  $
    EE[||(I - Q Q^top) A||_F^2] <= (1 + k / (p - 1)) ||Sigma_2||_F^2 = (1 + k / (p - 1)) sum_(j > k) sigma_j^2.
  $
] <p13-ri-thm-hmt>

#proof[
  Because orthogonal invariance of the Frobenius norm and $P_Y$ lets us work in the left singular basis ($U = I$), write $A = [Sigma_1, 0; 0, Sigma_2] V^top$ and $Y = A Omega = [Sigma_1 Omega_1; Sigma_2 Omega_2]$. Since $Omega_1$ has full row rank, $Omega_1 Omega_1^+ = I_k$, so the matrix $Z := Y Omega_1^+ = [Sigma_1; Sigma_2 Omega_2 Omega_1^+]$ has columns inside $op("col")(Y) = op("col")(Q)$. Hence for every column of $A$, orthogonal projection $Q Q^top$ onto $op("col")(Y)$ has residual norm no larger than projection onto $op("col")(Z)$, and in particular no larger than the explicit approximation $hat(A) := Z V_1^top = [Sigma_1; Sigma_2 Omega_2 Omega_1^+] V_1^top$ whose columns lie in $op("col")(Z) subset.eq op("col")(Y)$. Computing the Frobenius residual of $hat(A)$ directly:
  $
    ||(I - Q Q^top) A||_F^2 #pdf-math-align <= ||A - hat(A)||_F^2 #pdf-math-break
    #pdf-math-align = ||[0; -Sigma_2 Omega_2 Omega_1^+] V_1^top + [0; Sigma_2] V_2^top||_F^2 #pdf-math-break
    #pdf-math-align = ||Sigma_2 Omega_2 Omega_1^+||_F^2 + ||Sigma_2||_F^2
  $
  by orthogonality of $V_1$ and $V_2$. When $Omega$ is standard Gaussian, rotational invariance makes $Omega_1 in RR^(k times (k + p))$ and $Omega_2$ *independent* standard Gaussian matrices; conditioning on $Omega_1$ gives $EE[||Sigma_2 Omega_2 Omega_1^+||_F^2 | Omega_1] = ||Sigma_2||_F^2 dot ||Omega_1^+||_F^2$, and the inverse-Wishart expectation $EE[op("tr")((Omega_1 Omega_1^top)^(-1))] = k slash (p - 1)$ completes the bound.
] <p13-ri-proof-hmt>

== Preconditioning and Multigrid Complementarity <p13-ri-sec-multigrid>

In @na-unit-spectral-krylov, Conjugate Gradient (CG) applied to an SPD system $A x = b$ has relative energy-error bound $2 ((sqrt(kappa(A)) - 1) slash (sqrt(kappa(A)) + 1))^k$ after $k$ iterations in exact arithmetic. For the standard Poisson discretization on a uniform grid (@na-unit-pdes), $kappa(A_h) = Theta(h^(-2))$, so the bound guarantees reduction by any prescribed factor in $O(h^(-1))$ iterations. Particular right-hand sides may converge much sooner.

#definition("Symmetric preconditioning and two-grid iteration")[
   + Given SPD matrices $A, M in RR^(n times n)$ with $M = L L^top$, *preconditioned CG* applies CG to the SPD system $(L^(-1) A L^(-top)) y = L^(-1) b$, with $x = L^(-top) y$. The 2-norm condition number of the symmetric matrix is the ratio of the largest to smallest eigenvalues of the similar matrix $M^(-1) A$, not in general the Euclidean condition number of that nonsymmetric matrix.
   + A *two-grid method* for $A_h u_h = f_h$ combines an error-smoothing operator $S_h$ with coarse-grid correction $C_h = I - P A_(2 h)^(-1) P^top A_h$, where $P : V_(2 h) -> V_h$ is prolongation and $A_(2 h) = P^top A_h P$ is the Galerkin coarse operator. Damped Jacobi uses $S_h = I - omega D_h^(-1) A_h$ with $D_h$ the diagonal of $A_h$. The two-grid error propagator with $nu_1$ pre-sweeps and $nu_2$ post-sweeps is $E_"TG" = S_h^(nu_2) C_h S_h^(nu_1)$.
] <p13-ri-def-precond>

#proposition("Smoothing\u{2013}approximation complementarity for 1D Poisson")[
   For the $1$D Dirichlet Laplacian $A_h = h^(-2) op("tridiag")(-1, 2, -1)$ on $n$ interior nodes of $[0, 1]$ with $h = 1/(n+1)$, the eigenvalues are $lambda_k = 4 h^(-2) sin^2 (k pi h slash 2)$ ($1 <= k <= n$). For damped Jacobi with $omega = 2 slash 3$:
   + *(High-frequency damping)* If $k >= (n + 1) slash 2$, then $theta_k = k pi h >= pi slash 2$, and the amplification factor $mu(theta) = 1 - 2 omega sin^2 (theta slash 2)$ satisfies $abs(mu(theta)) <= 1 slash 3$.
   + *(Mesh-independent two-grid convergence)* On nested grids of spacings $h$ and $2 h$ with odd $n >= 3$, linear interpolation for $P$, and one pre-sweep followed by exact Galerkin coarse correction, $rho(E_"TG") <= 1 slash 3$ uniformly in $h$. One such cycle costs $O(n)$ in this model problem.
] <p13-ri-prop-multigrid>

#proof[
   On $[pi slash 2, pi]$, the Jacobi factor decreases from $1/3$ to $-1/3$. For the two-grid estimate, a low sine mode of angle $theta < pi slash 2$ is paired with the sine mode at $pi - theta$. Set $a = sin^2(theta/2)$. Linear prolongation of the corresponding coarse sine has coefficients $(1-a, -a)$ in this fine pair, as can be checked at the even nodes and by averaging there to get the odd nodes. Thus the coarse direction is not the pure low sine. In an $A_h$-orthonormal basis of the pair, the unit vector spanning the complement of the prolongated coarse direction has components $(sqrt(a), sqrt(1-a))$. Since $C_h$ is the $A_h$-orthogonal projection onto that complement, $C_h S_h$ has one zero eigenvalue on the pair and the other is
   $
     a mu(theta) + (1-a) mu(pi-theta) = 1 - 4/3 (a^2 + (1-a)^2).
   $
   Its magnitude is at most $1/3$. The unpaired mode at $pi slash 2$ is unchanged by coarse correction and damped by $1/3$. The coarse solve is tridiagonal in this setting, so its cost and the fine work are both linear.
] <p13-ri-proof-multigrid>

== Ill-Posed Inverse Problems, Tikhonov Regularization, and Bayes MAP <p13-ri-sec-inverse>

Consider recovering an unknown cause $x in cal(H)_1$ from noisy indirect measurements $y^delta = K x + eta$ ($||eta|| <= delta$), where $K : cal(H)_1 -> cal(H)_2$ is a compact linear operator (#part-ref(<co4-unit-functional>, [Part VI Chapter 8])) with singular value decomposition $K x = sum_(j = 1)^infinity sigma_j lr(chevron.l x, v_j chevron.r) u_j$ and $sigma_j -> 0$.

#definition("Picard criterion and Tikhonov regularization")[
   + *(Picard's existence criterion)* An element $y in overline(op("ran")(K))$ lies in $op("ran")(K)$ iff $sum_(j = 1)^infinity sigma_j^(-2) |lr(chevron.l y, u_j chevron.r)|^2 < infinity$. When $sigma_j -> 0$, the inverse restricted to the minimum-norm solution in $(ker K)^perp$ is unbounded on $op("ran")(K)$: small high-frequency perturbations can be amplified arbitrarily, and some noisy data may fall outside the range.
  + For regularization parameter $alpha > 0$, the *Tikhonov regularized estimator* minimizes
    $
      J_alpha (x) := 1 / 2 ||K x - y^delta||^2 + alpha / 2 ||x||^2.
    $
] <p13-ri-def-tikhonov>

#theorem("Tikhonov normal equation, spectral filter, and source-condition rate")[
  For every $alpha > 0$ and $y^delta in cal(H)_2$:
  + *(Unique closed-form solution)* $J_alpha$ has a unique minimizer $x_alpha^delta = (K^* K + alpha I)^(-1) K^* y^delta$, given in the singular basis by
    $
      x_alpha^delta = sum_(j = 1)^infinity sigma_j / (sigma_j^2 + alpha) lr(chevron.l y^delta, u_j chevron.r) v_j.
    $
  + *(Stability bound)* The linear reconstruction operator $R_alpha := (K^* K + alpha I)^(-1) K^*$ is bounded with operator norm $||R_alpha|| <= 1 slash (2 sqrt(alpha))$.
  + *(Source-condition convergence rate)* Suppose $y = K x^dagger$ where the true solution satisfies the smoothness source condition $x^dagger = K^* w$ for some $w in cal(H)_2$ (i.e. $x^dagger in op("ran")(K^*)$). Then for $||y^delta - y|| <= delta$,
    $
      ||x_alpha^delta - x^dagger|| <= delta / (2 sqrt(alpha)) + sqrt(alpha) / 2 ||w||.
    $
     If $delta > 0$ and $norm(w) > 0$, choosing $alpha = delta slash norm(w)$ minimizes this bound and gives $norm(x_alpha^delta - x^dagger) <= sqrt(delta norm(w)) = O(delta^(1 slash 2))$.
] <p13-ri-thm-tikhonov>

#proof[
  + Setting the Fr#("\u{00E9}")chet gradient $nabla J_alpha (x) = K^* (K x - y^delta) + alpha x = 0$ gives $(K^* K + alpha I) x = K^* y^delta$. Since $K^* K >= 0$ and $alpha > 0$, $K^* K + alpha I >= alpha I$ is boundedly invertible; diagonalizing via $K^* K v_j = sigma_j^2 v_j$ yields the spectral filter $sigma_j slash (sigma_j^2 + alpha)$.
  + By the AM--GM inequality, $sigma_j^2 + alpha >= 2 sigma_j sqrt(alpha)$ for every $sigma_j >= 0$, so $sigma_j slash (sigma_j^2 + alpha) <= 1 slash (2 sqrt(alpha))$, proving $||R_alpha|| <= 1 slash (2 sqrt(alpha))$.
  + Split the total error into data-noise propagation and approximation bias: $x_alpha^delta - x^dagger = R_alpha (y^delta - y) + (R_alpha K - I) x^dagger$. The noise term satisfies $||R_alpha (y^delta - y)|| <= delta slash (2 sqrt(alpha))$. For the bias term, using $x^dagger = K^* w$ gives
    $
      (R_alpha K - I) K^* w = - alpha (K^* K + alpha I)^(-1) K^* w = - alpha sum_(j = 1)^infinity sigma_j / (sigma_j^2 + alpha) lr(chevron.l w, u_j chevron.r) v_j,
    $
   whose norm is bounded by $alpha dot (1 slash (2 sqrt(alpha))) ||w|| = (sqrt(alpha) slash 2) ||w||$. Sum the bounds and minimize over $alpha > 0$ when both terms have nonzero coefficients.
] <p13-ri-proof-tikhonov>

#remark("Bayesian MAP interpretation of Tikhonov regularization")[
  In finite dimensions, suppose $x ~ cal(N)(0, tau^2 I_n)$ is a Gaussian prior and $y | x ~ cal(N)(K x, sigma^2 I_m)$ (#part-ref(<ps-u3-unit>, [Part XI Chapter 3])). The negative log-posterior is $(2 sigma^2)^(-1) ||K x - y||_2^2 + (2 tau^2)^(-1) ||x||_2^2 + "const"$, so the *maximum a posteriori* (MAP) estimate is identically the Tikhonov minimizer $x_alpha$ with $alpha = sigma^2 slash tau^2$ (the noise-to-signal variance ratio), and the posterior covariance is $Sigma_"post" = sigma^2 (K^top K + alpha I)^(-1)$.
] <p13-ri-rem-bayes>

== Exercises <p13-ri-sec-exercises>

#exercise("Subspace embedding preserves singular values")[
   Let $S in RR^(ell times m)$ be an $epsilon$-subspace embedding for $op("col")(A)$ ($A in RR^(m times n)$). Using the min-max characterization for the eigenvalues of $A^top A$ and $(S A)^top S A$, prove that $(1 - epsilon)^(1 slash 2) sigma_j (A) <= sigma_j (S A) <= (1 + epsilon)^(1 slash 2) sigma_j (A)$ for all $1 <= j <= n$, with zeros included, and deduce the corresponding 2-norm condition-number bound when $A$ has full column rank.
] <p13-ri-ex-singular-sketch>

#exercise("Power iteration boosts randomized SVD accuracy")[
   In @p13-ri-thm-hmt, replacing $Y = A Omega$ by $Y_q = (A A^top)^q A Omega$ preserves a singular basis while replacing singular values $sigma_j$ by $sigma_j^(2 q + 1)$. For $0 < sigma_(k+1) < sigma_k$, show that the tail ratio decays as $(sigma_(k + 1) slash sigma_k)^(2 q + 1)$. What happens at a tie $sigma_(k+1) = sigma_k$?
] <p13-ri-ex-power-rsvd>

#exercise("Optimal damping for 2D five-point Laplacian Jacobi smoother")[
   Compute the eigenvalues of the $2$D five-point Dirichlet Laplacian on a uniform grid on $[0, 1]^2$. In the continuous Fourier-symbol model, find the damping weight $omega^*$ minimizing $max_theta abs(mu(theta_1, theta_2))$ over $theta in [-pi, pi]^2$ with $max(abs(theta_1), abs(theta_2)) >= pi slash 2$.
] <p13-ri-ex-2d-smoother>

#exercise([Tikhonov saturation at $O(delta^(2 slash 3))$])[
   Repeat the bias analysis of @p13-ri-thm-tikhonov under the stronger source condition $x^dagger = K^* K z$ ($z in cal(H)_1$). Show that the bias is at most $alpha norm(z)$ and balancing against $delta slash (2 sqrt(alpha))$ yields a worst-case bound $O(delta^(2 slash 3))$. For any fixed $x^dagger != 0$ of this form, use one nonzero singular coefficient to show the bias cannot be $o(alpha)$, even if the solution satisfies a stronger source condition. The saturation of this bias estimate is not a lower bound for every individual noisy data set.
] <p13-ri-ex-saturation>
