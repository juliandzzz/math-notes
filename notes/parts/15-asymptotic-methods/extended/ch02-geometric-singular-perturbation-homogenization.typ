#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Geometric Singular Perturbation Theory, Homogenization, and Uniform Caustics <p15-note-gspt-homog>

Core Chapters 2 and 4--6 build three classical asymptotic engines: Laplace and steepest-descent integrals (@am15-u2-chapter), matched asymptotic expansions for boundary layers (@am15-u4-chapter), and multiple scales and WKB turning points (@am15-u5-chapter, @am15-u6-chapter). Three rigorous counterparts are *Fenichel's geometric singular perturbation theory* away from loss of normal hyperbolicity, *periodic homogenization* for effective coefficients of elliptic PDEs, and *Chester--Friedman--Ursell uniform asymptotics* for the contribution of coalescing saddles to suitable contour integrals.

== Fast--Slow Systems and Fenichel's Invariant Slow Manifolds <p15-gh-sec-fenichel>

#definition("Fast\u{2013}slow ODE system, critical manifold, and normal hyperbolicity")[
  A *fast--slow dynamical system* on $RR^n times RR^m$ with small parameter $0 < epsilon << 1$ is written on the *slow time* $tau$ as
  $
    x' = f(x, y, epsilon), #h(2em) epsilon y' = g(x, y, epsilon),
  $
  or equivalently on the *fast time* $t = tau slash epsilon$ as $dot(x) = epsilon f(x, y, epsilon)$, $dot(y) = g(x, y, epsilon)$, with $f, g in C^r$ ($r >= 2$).
  + The *critical set* is the zero set $S_0 := {(x, y) : g(x, y, 0) = 0}$ of equilibria of the fast *layer problem* $dot(y) = g(x, y, 0)$ (with $x$ frozen as a parameter). Where this set is a smooth submanifold it is called a *critical manifold*.
  + A compact $n$-dimensional submanifold $M_0 subset.eq S_0$ (possibly with boundary) is *normally hyperbolic* if at every $(x, y) in M_0$, all eigenvalues of the fast Jacobian $D_y g(x, y, 0) in RR^(m times m)$ have *nonzero real part*. If all eigenvalues have strictly negative real part, compactness makes $M_0$ *uniformly attracting*. Solving $g(x, h_0 (x), 0) = 0$ locally via the implicit function theorem defines the *reduced slow flow* $x' = f(x, h_0 (x), 0)$ on that graph.
] <p15-gh-def-fast-slow>

#theorem("Fenichel's geometric singular perturbation theorem")[
  Let $M_0 = {(x, h_0 (x)) : x in K} subset.eq S_0$ be a compact, normally hyperbolic critical manifold of the $C^r$ fast--slow system (@p15-gh-def-fast-slow), where $K$ is the closure of a smooth domain compactly contained in a graph chart for $h_0$. Then for all sufficiently small $epsilon > 0$:
  + *(Persistence of the slow manifold)* There is a locally invariant graph $M_epsilon = {(x, h_epsilon (x)) : x in K}$ which can be chosen jointly $C^r$ in $(x, epsilon)$ up to $epsilon = 0$. It converges in $C^r$ to $M_0$, with an $O(epsilon)$ bound in $C^(r-1)$. In $C^0$ it has the expansion $h_epsilon (x) = h_0 (x) + epsilon h_1 (x) + O(epsilon^2)$, where
    $
      D_y g(x, h_0 (x), 0) h_1 (x) = D_x h_0 (x) f(x, h_0 (x), 0) - partial_epsilon g(x, h_0 (x), 0).
    $
    An $O(epsilon)$ bound in $C^r$ follows with $C^(r+1)$ data.
  + *(Slow flow convergence)* In graph coordinates the restricted vector field $f(x, h_epsilon (x), epsilon)$ converges in $C^r$ to the reduced vector field $f(x, h_0 (x), 0)$. The resulting flows converge in $C^r$ on fixed time intervals within the chart.
  + *(Exponential fiber contraction)* If $op("Re")(lambda) <= -c < 0$ for every eigenvalue of $D_y g$ along $M_0$, then for any fixed $0 < c' < c$ and sufficiently small $epsilon$, nearby trajectories track their base trajectories on $M_epsilon$ along stable fibers at rate $O(e^(-c' tau slash epsilon))$, while both remain in the local fiber chart. This describes the fast initial transient of @am15-u4-chapter.
] <p15-gh-thm-fenichel>

#proof-sketch[
  Extend the graph slightly past $K$ and use a cutoff outside $K$ to apply local invariant manifold persistence without a boundary exit in the auxiliary problem. Treat $epsilon$ as a frozen center variable. At $epsilon = 0$ the fast-time linearization has only zero tangential eigenvalues (including the parameter) and the uniformly separated normal spectrum of $D_y g$. The Fenichel graph transform gives a jointly $C^r$ persisting graph and stable fibers in the attracting case (#note-ref(<de-extE-title>, [Part VIII Extended Note 5])). The resulting estimates use a strict spectral margin $c' < c$, so they do not assert the sharp rate at a Jordan block. Differentiating $epsilon D_x h_epsilon (x) f(x, h_epsilon (x), epsilon) = g(x, h_epsilon (x), epsilon)$ at $epsilon = 0$ gives the equation for $h_1$, and joint regularity gives the stated Taylor bounds.
] <p15-gh-proof-fenichel>

#example("Van der Pol relaxation oscillations and canards")[
  The Van der Pol oscillator in Li#("\u{00E9}")nard coordinates $epsilon x' = y - (x^3 slash 3 - x)$, $y' = -x$ has fast variable $x$ and cubic critical set $S_0 : y = x^3 slash 3 - x$. The fast derivative is $1 - x^2$, so the outer branches $|x| > 1$ are attracting and the middle branch $|x| < 1$ is repelling. Normal hyperbolicity fails at the folds $x = plus.minus 1$. In the singular relaxation cycle, the slow motion on each attracting branch reaches a fold, followed by a fast jump with $y$ frozen to the opposite attracting branch. Replacing the slow equation by $y' = a - x$ moves the equilibrium to the right fold at $a = 1$. For small $epsilon$, near a parameter $a = 1 + O(epsilon)$, canard cycles follow the repelling branch for $O(1)$ slow time; the rapid change in cycle size takes place across an exponentially narrow parameter interval.
] <p15-gh-ex-vdp>

== Periodic Homogenization of Elliptic PDEs <p15-gh-sec-homog>

Consider heat conduction or electrostatics in a composite material whose conductivity tensor $A(y)$ oscillates periodically on a microscopic length scale $epsilon << 1$: on a bounded smooth domain $Omega subset.eq RR^d$,
$
  - op("div")(A(x / epsilon) nabla u_epsilon (x)) = f(x) quad "in" Omega, #h(2em) u_epsilon = 0 quad "on" partial Omega,
$
where $A : TT^d -> RR^(d times d)$ is $Y = [0, 1]^d$-periodic, symmetric, measurable, and uniformly elliptic ($alpha |xi|^2 <= lr(chevron.l A(y) xi, xi chevron.r) <= beta |xi|^2$). Does $u_epsilon$ converge to the solution of an *effective* constant-coefficient PDE?

#definition("Cell problem and homogenized conductivity tensor")[
  For each basis direction $e_j in RR^d$, the *cell problem* seeks the unique $Y$-periodic zero-mean weak solution $chi_j in H_"per"^1 (Y)$ to
  $
    - op("div")_y (A(y) (e_j + nabla_y chi_j (y))) = 0 quad "in" Y.
  $
  The *homogenized (effective) tensor* $A^"hom" in RR^(d times d)$ is defined entrywise by
  $
    A_(i j)^"hom" #pdf-math-align := integral_Y lr(chevron.l A(y) (e_j + nabla_y chi_j (y)), e_i chevron.r) dif y #pdf-math-break
    #pdf-math-align = integral_Y lr(chevron.l A(y)(e_j + nabla_y chi_j (y)), e_i + nabla_y chi_i (y) chevron.r) dif y.
  $
] <p15-gh-def-homog>

#theorem("Periodic homogenization, variational representation, and Voigt\u{2013}Reuss bounds")[
  Let $A : Y -> RR^(d times d)$ be measurable, symmetric, $Y$-periodic, and uniformly elliptic with $0 < alpha I <= A(y) <= beta I$ almost everywhere, and take $f in H^(-1)(Omega)$ in the Dirichlet problem above.
  + *(Variational characterization)* For every $xi in RR^d$,
    $
      lr(chevron.l A^"hom" xi, xi chevron.r) = inf_(w in H_"per"^1 (Y)) integral_Y lr(chevron.l A(y)(xi + nabla_y w(y)), xi + nabla_y w(y) chevron.r) dif y.
    $
  + *(Voigt--Reuss / Wiener arithmetic--harmonic bounds)* $A^"hom"$ is symmetric and satisfies the tight operator inequalities
    $
      (integral_Y A(y)^(-1) dif y)^(-1) <= A^"hom" <= integral_Y A(y) dif y.
    $
    In dimension $d = 1$, the lower bound is *exact*: $A^"hom" = (integral_0^1 a(y)^(-1) dif y)^(-1)$ (the harmonic mean, matching the $Gamma$-limit in #note-ref(<de-extF-title>, [Part VIII Extended Note 6])).
  + *(Homogenization convergence)* As $epsilon -> 0^+$, the weak solutions $u_epsilon$ converge weakly in $H_0^1 (Omega)$ (and strongly in $L^2 (Omega)$) to the unique weak solution $u_0 in H_0^1 (Omega)$ of $-op("div")(A^"hom" nabla u_0) = f$, while the fluxes $A(x slash epsilon) nabla u_epsilon$ converge weakly in $L^2 (Omega; RR^d)$ to $A^"hom" nabla u_0$.
] <p15-gh-thm-homog>

#proof[
  + By linearity, $chi_xi := sum_j xi_j chi_j$ satisfies the Euler--Lagrange equation $-op("div")_y (A(y)(xi + nabla_y chi_xi)) = 0$ of the functional in (1). The functional is invariant under adding constants; on the zero-mean periodic subspace it is strictly convex and coercive by ellipticity and the periodic Poincar#("\u{00E9}") inequality (#note-ref(<de-extF-title>, [Part VIII Extended Note 6])). Expanding at its minimizer $chi_xi$ gives the minimum in (1). The bilinear cell formula in @p15-gh-def-homog also gives symmetry of $A^"hom"$.
  + Testing the infimum in (1) with the constant trial function $w equiv 0$ immediately gives the *Voigt upper bound* $lr(chevron.l A^"hom" xi, xi chevron.r) <= integral_Y lr(chevron.l A(y) xi, xi chevron.r) dif y$. For the *Reuss lower bound*, let $eta in RR^d$ be arbitrary; since $integral_Y nabla_y w(y) dif y = 0$ for every $Y$-periodic $w$, Cauchy--Schwarz in the $A(y)$ inner product yields
    $
      lr(chevron.l xi, eta chevron.r)^2 #pdf-math-align = (integral_Y lr(chevron.l A(y)^(1 slash 2)(xi + nabla_y w), A(y)^(-1 slash 2) eta chevron.r) dif y)^2 #pdf-math-break
      #pdf-math-align <= (integral_Y lr(chevron.l A(y)(xi + nabla_y w), xi + nabla_y w chevron.r) dif y)(integral_Y lr(chevron.l A(y)^(-1) eta, eta chevron.r) dif y).
    $
    Taking the infimum over $w$ and setting $eta := (integral_Y A^(-1))^(-1) xi$ yields $lr(chevron.l A^"hom" xi, xi chevron.r) >= lr(chevron.l (integral_Y A^(-1))^(-1) xi, xi chevron.r)$. When $d = 1$, solving $(a(y)(1 + chi'(y)))' = 0$ gives $a(y)(1 + chi'(y)) = c$, and $integral_0^1 chi'(y) dif y = 0$ forces $c = (integral_0^1 a(y)^(-1) dif y)^(-1) = A^"hom"$.
  + Ellipticity and the energy estimate give weak $H_0^1$ and strong $L^2$ subsequential limits for $u_epsilon$ and a weak $L^2$ limit $p$ for the flux $p_epsilon := A(x slash epsilon) nabla u_epsilon$. Tartar's oscillating coordinates are $w_(j,epsilon) (x) = x_j + epsilon chi_j (x slash epsilon)$. Their gradients converge weakly to $e_j$, while their fluxes $b_(j,epsilon) := A(x slash epsilon) nabla w_(j,epsilon)$ are divergence-free and converge weakly to $A^"hom" e_j$ by periodic averaging. By the div--curl lemma, the equal products $p_epsilon dot nabla w_(j,epsilon) = b_(j,epsilon) dot nabla u_epsilon$ converge in distributions respectively to $p dot e_j$ and $(A^"hom" e_j) dot nabla u_0$. Hence $p = A^"hom" nabla u_0$. Passing to the limit in $-op("div") p_epsilon = f$ and using uniqueness upgrades subsequential convergence to convergence of the family.
    The weak solution limit can also be obtained from $Gamma$-convergence of the Dirichlet energies (#note-ref(<de-extF-title>, [Part VIII Extended Note 6])).
] <p15-gh-proof-homog>

== Uniform Asymptotics of Coalescing Saddles and Caustics <p15-gh-sec-caustics>

In @am15-u2-chapter, steepest descent evaluates $I(lambda; alpha) = integral_C g(z) e^(lambda Phi(z; alpha)) dif z$ ($lambda -> +infinity$) by expanding about isolated nondegenerate saddles $Phi_z = 0$, $Phi_(z z) != 0$. After factoring out the saddle exponential, each quadratic approximation has a factor $lambda^(-1 slash 2) Phi_(z z)^(-1 slash 2)$. At a generic cubic coalescence ($Phi_z = Phi_(z z) = 0$, $Phi_(z z z) != 0$, $partial_alpha Phi_z != 0$), the latter factor in the curvature grows like $|alpha|^(-1 slash 4)$. This indicates failure of the separated-saddle approximation, not divergence of the integral.

#theorem("Chester\u{2013}Friedman\u{2013}Ursell uniform cubic normal form and Airy caustic")[
  Suppose $Phi(z; alpha)$ is holomorphic near $(0, 0)$ with $Phi_z (0; 0) = Phi_(z z)(0; 0) = 0$ and $Phi_(z z z)(0; 0) != 0$, and has two simple saddles $z_+(alpha), z_-(alpha) -> 0$ for small $alpha != 0$.
  + *(Cubic change of variables)* There is a local biholomorphic coordinate $z = z(u; alpha)$ and holomorphic functions $A(alpha), zeta(alpha)$ such that
    $
      Phi(z(u; alpha); alpha) = A(alpha) - zeta(alpha) u + u^3 / 3.
    $
    On consistent branches, $z_+$ corresponds to $u = sqrt(zeta)$ and $z_-$ to $u = -sqrt(zeta)$; matching their critical values gives $A = (Phi(z_+) + Phi(z_-)) slash 2$ and $(4 slash 3) zeta^(3 slash 2) = Phi(z_-) - Phi(z_+)$.
  + *(Uniform Airy expansion on an Airy contour)* For the integral assume also that $g$ is holomorphic in the chart and that $C$ can be deformed so its local segment in the $u$-plane runs from $kappa r - i r$ to $kappa r + i r$, where $kappa = 1 slash sqrt(3)$ and $r > 0$ is fixed and small. Assume the part of the deformed integral outside this segment is $O(e^(lambda (op("Re")(A) - d)))$ for some $d > 0$ uniformly in the parameter. Write $G(u; alpha) = g(z(u; alpha)) partial_u z(u; alpha)$, and let $p_0 + q_0 u$ interpolate $G$ at $u = plus.minus sqrt(zeta)$ (match its value and derivative at $0$ when $zeta = 0$). For sufficiently small real $zeta$, uniformly as $lambda -> +infinity$,
    $
      I(lambda; alpha) = 2 pi i e^(lambda A) (p_0 op("Ai")(x) / lambda^(1 slash 3) - q_0 op("Ai")'(x) / lambda^(2 slash 3)) + R_lambda,
    $
    where $x = lambda^(2 slash 3) zeta$ and $|R_lambda| <= C e^(lambda op("Re")(A) - (2 slash 3) lambda max(zeta, 0)^(3 slash 2)) lambda^(-4 slash 3)$. The bound is additive, including at zeros of the leading expression. Here
    $
      op("Ai")(x) = (2 pi i)^(-1) integral_(infinity e^(-i pi slash 3))^(infinity e^(i pi slash 3)) e^(v^3 slash 3 - x v) dif v.
    $
    The oscillatory Airy asymptotics for $x < 0$ encode the two saddle contributions, while exponential decay for $x > 0$ describes the shadow side. Different contour classes may instead select other Airy combinations.
] <p15-gh-thm-cfu>

#proof-sketch[
  The cubic coordinate is the parameter-dependent analytic normal form of a cubic critical point. Write $Psi(u) = u^3 slash 3 - zeta u$ and $G = p_0 + q_0 u + (u^2 - zeta) H$. Analytic division by $u^2 - zeta$ makes $H$ and $partial_u H$ uniformly bounded on a smaller chart containing the local contour. Extending the integrals of $p_0$ and $q_0 u$ along the Airy rays incurs an exponentially small error. The scaling $v = lambda^(1 slash 3) u$ and differentiation of the Airy integral give respectively the $op("Ai")$ and $-op("Ai")'$ terms. The remaining integral is, up to an exponentially small boundary term, $-lambda^(-1) integral e^(lambda Psi) partial_u H dif u$, by integration by parts.

  To bound this last integral, write $u = w + i v$, $s = |v|$, and $a = sqrt(|zeta|)$. For $zeta >= 0$ deform the local segment onto $w = a + kappa s$, where $op("Re")(Psi) <= -(2 slash 3) a^3 - c s^3$ with $c > 0$. For $zeta < 0$ use $w = kappa (s - a)$, where $op("Re")(Psi) <= -c (s - a)^2 (s + a) <= -c |s - a|^3$. These bounds follow by substitution into $op("Re")(Psi) = w (w^2 slash 3 - v^2 - zeta)$. Join each path back to the fixed endpoints at $v = plus.minus r$; the short connectors have uniformly negative real phase for sufficiently small $|zeta|$. The integrals of the cubic decay bounds are $O(lambda^(-1 slash 3))$, with the additional factor $e^(-(2 slash 3) lambda a^3)$ when $zeta >= 0$. This gives the additive error after integration by parts; shrinking the parameter range makes exterior, endpoint, and connector errors smaller than this bound.
]

#key-idea[
  *Asymptotics as geometry.* Normal hyperbolicity organizes slow dynamics away from folds (@p15-gh-thm-fenichel), periodic cell problems determine effective elliptic coefficients (@p15-gh-thm-homog), and some WKB turning points and coalescing saddles give fold caustics governed by Airy integrals (@p15-gh-thm-cfu). For suitable divergent series, Borel singularities control Stokes jumps (@p15-note-borel-resurgence).
] <p15-gh-key-synthesis>

== Exercises <p15-gh-sec-exercises>

#exercise("Explicit slow manifold expansion for a linear\u{2013}nonlinear system")[
  Consider $x' = -x$, $epsilon y' = -y + x^2$. Find an exact invariant slow manifold of the form $y = a(epsilon) x^2$ for all sufficiently small $epsilon > 0$ and check its first-order coefficient against @p15-gh-thm-fenichel.
] <p15-gh-ex-slow-manifold>

#exercise("Exact homogenization of layered 2D laminates")[
  Let $A(y_1, y_2) = a(y_1) I_2$ depend only on the first coordinate $y_1 in [0, 1]$ (a laminate composite). Solve the two cell problems (@p15-gh-def-homog) explicitly and show that $A^"hom" = op("diag")((integral_0^1 a^(-1))^(-1), integral_0^1 a)$---simultaneously achieving the Reuss lower bound perpendicular to the layers and the Voigt upper bound parallel to the layers!
] <p15-gh-ex-laminate>

#exercise("Corrector convergence in 1D homogenization")[
  In the one-dimensional Dirichlet problem on $(0, 1)$ with $f in L^2(0, 1)$ and $a(y) = (2 + cos(2 pi y))^(-1)$, compute $A^"hom"$ and the zero-mean periodic corrector $chi(y)$. Show that $u_epsilon' - u_0' (1 + chi'(x slash epsilon)) -> 0$ strongly in $L^2(0, 1)$, but $u_epsilon'$ does not converge strongly to $u_0'$ if $u_0' != 0$ in $L^2(0, 1)$. Hint: in one dimension the flux is a constant minus a primitive of $f$.
] <p15-gh-ex-1d-corrector>

#exercise("Airy integral at the fold caustic")[
  For positive integers $n$, use $J_n (n x) = (2 pi)^(-1) integral_(-pi)^pi exp(i n (x sin theta - theta)) dif theta$. The two saddles given by $cos theta = 1 slash x$ coalesce at $theta = 0$ when $x = 1$. Control the nonstationary part, then match the cubic at the fold to the oriented Airy contour to show that $J_n (n) tilde 2^(1 slash 3) op("Ai")(0) n^(-1 slash 3)$ as $n -> infinity$.
] <p15-gh-ex-bessel-airy>
