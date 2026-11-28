#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Mathematical General Relativity, Black Holes, and Holographic Entanglement <p9-note-math-gr-holography>

General relativity replaces the fixed Euclidean or Minkowskian arena of classical mechanics with a dynamical Lorentzian manifold $(M, g)$ whose curvature is coupled to matter through Einstein's field equations. Studying its global structure brings together nearly every branch of differential geometry and geometric analysis: elliptic constraint equations and quasilinear hyperbolic PDEs for the Cauchy problem, Dirac operators and Lichnerowicz--Weitzenb#("\u{00F6}")ck identities for the positivity of gravitational mass, geodesic focusing and global causality for singularity theorems and black hole mechanics, and asymptotically hyperbolic conformal geometry for the AdS/CFT correspondence and holographic entanglement entropy.

Throughout this note we adopt the Part IX conventions (#part-ref(<dg-ch05>, [Part IX, Chapter 5]); #part-ref(<dg-extD>, [Part IX, Extended Note 4])): Lorentzian metrics have signature $(-, +, dots.c, +)$, the Riemann curvature tensor is $R(X, Y) Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_([X, Y]) Z$ (#part-ref(<dg-def-riemann-curvature>, [Riemann curvature])), the Ricci tensor is the trace $op("Ric")(Y, Z) = op("tr")(X |-> R(X, Y) Z)$, and Clifford multiplication obeys $c(u) c(v) + c(v) c(u) = -2 g(u, v) op("id")$. We set the speed of light $c = 1$ throughout and indicate Newton's constant $G_N$ and $planck$ explicitly whenever thermodynamic or quantum formulas appear.

== Einstein Field Equations, Constraints, and the Cauchy Problem <p9-mgr-sec-cauchy>

In Riemannian geometry, curvature tensors are static invariants of a prescribed metric. In Lorentzian geometry, the Einstein equations elevate the Ricci tensor into a diffeomorphism-covariant nonlinear PDE system whose initial-value formulation splits sharply into underdetermined elliptic constraints on a spacelike slice and hyperbolic evolution off it.

#definition("Einstein tensor and Einstein field equations")[
  Let $(M, g)$ be a $D$-dimensional Lorentzian manifold ($D >= 3$) with Levi-Civita connection $nabla$, Ricci tensor $R_(mu nu)$, and scalar curvature $R := g^(mu nu) R_(mu nu)$. The *Einstein tensor* is the symmetric $(0, 2)$-tensor
  $
    G_(mu nu) := R_(mu nu) - frac(1, 2) R g_(mu nu).
  $
  Given a cosmological constant $Lambda in RR$ and a symmetric matter stress-energy tensor $T_(mu nu)$, the *Einstein field equations* read
  $
    G_(mu nu) + Lambda g_(mu nu) = 8 pi G_N T_(mu nu).
  $
  When $T_(mu nu) = 0$ and $Lambda = 0$ (the *vacuum Einstein equations*), taking the trace gives $(1 - D / 2) R = 0$, hence $R = 0$ and equivalently $R_(mu nu) = 0$. More generally, vacuum with cosmological constant $Lambda$ is equivalent to the Einstein condition $R_(mu nu) = (2 Lambda / (D - 2)) g_(mu nu)$.
] <p9-mgr-def-einstein>

#proposition("Contracted second Bianchi identity")[
  On any pseudo-Riemannian manifold $(M, g)$, the Einstein tensor is identically divergence-free:
  $
    nabla^mu G_(mu nu) = 0.
  $
  Consequently, every solution of the Einstein field equations automatically satisfies the local conservation law $nabla^mu T_(mu nu) = 0$.
] <p9-mgr-prop-bianchi>

#proof[
  Write $R_(mu nu rho sigma) := g(R(partial_mu, partial_nu) partial_rho, partial_sigma)$. By the symmetries of $R$ (#part-ref(<dg-prop-curvature-symmetries>, [curvature symmetries])), $R_(mu nu rho sigma)$ is skew-symmetric in $(mu, nu)$ and in $(rho, sigma)$ and symmetric under pair exchange $(mu nu) <-> (rho sigma)$, while the Ricci tensor is the first-fourth contraction $R_(nu rho) = g^(mu sigma) R_(mu nu rho sigma)$. In geodesic normal coordinates at $p in M$ ($Gamma^alpha_(beta gamma)(p) = 0$), differentiating $R(X, Y) Z$ and using the Jacobi identity for covariant derivatives yields the second Bianchi identity
  $
    nabla_lambda R_(mu nu rho sigma) + nabla_mu R_(nu lambda rho sigma) + nabla_nu R_(lambda mu rho sigma) = 0.
  $
  Contracting with $g^(mu sigma) g^(nu rho)$ and using metric compatibility $nabla g^(-1) = 0$ gives three terms:
  - $g^(mu sigma) g^(nu rho) nabla_lambda R_(mu nu rho sigma) = nabla_lambda (g^(nu rho) R_(nu rho)) = nabla_lambda R$;
  - $g^(mu sigma) g^(nu rho) nabla_mu R_(nu lambda rho sigma) = -g^(mu sigma) g^(nu rho) nabla_mu R_(nu lambda sigma rho) = -g^(mu sigma) nabla_mu R_(lambda sigma) = -nabla^mu R_(mu lambda)$;
  - $g^(mu sigma) g^(nu rho) nabla_nu R_(lambda mu rho sigma) = -g^(nu rho) g^(mu sigma) nabla_nu R_(mu lambda rho sigma) = -g^(nu rho) nabla_nu R_(lambda rho) = -nabla^mu R_(mu lambda)$.
  Summing yields $nabla_lambda R - 2 nabla^mu R_(mu lambda) = 0$, which is precisely $-2 nabla^mu (R_(mu lambda) - (1 / 2) R g_(mu lambda)) = -2 nabla^mu G_(mu lambda) = 0$. Since $nabla^mu g_(mu nu) = 0$, the Einstein equation immediately forces $8 pi G_N nabla^mu T_(mu nu) = nabla^mu (G_(mu nu) + Lambda g_(mu nu)) = 0$.
]

To pose an initial-value (Cauchy) problem for $4$-dimensional spacetime $(M^4, g)$, one splits spacetime into a one-parameter family of spacelike $3$-manifolds via the *Arnowitt--Deser--Misner (ADM) $3 + 1$ decomposition*.

#definition("ADM 3+1 decomposition and initial data set")[
  Suppose $(M^4, g)$ is foliated by spacelike hypersurfaces $Sigma_t = {t} times Sigma$ ($t in I subset.eq RR$) with future-directed unit timelike normal $n$ ($g(n, n) = -1$). Decompose the time-evolution vector field $partial_t$ orthogonally as $partial_t = N n + beta$, where $N > 0$ is the *lapse function* and $beta in frak(X)(Sigma_t)$ is the *shift vector field*. In adapted coordinates $(t, x^1, x^2, x^3)$, the metric takes the ADM form
  $
    g = -N^2 dif t^2 + gamma_(i j) (dif x^i + beta^i dif t) (dif x^j + beta^j dif t),
  $
  where $gamma = g|_(T Sigma_t)$ is the induced Riemannian metric on $Sigma_t$ with Levi-Civita connection $D$. The *second fundamental form* (extrinsic curvature) of $Sigma_t$ is the symmetric $(0, 2)$-tensor $k in Gamma(op("Sym")^2 T^* Sigma_t)$ defined by
  $
    k(X, Y) := g(nabla_X n, Y) = -g(n, nabla_X Y) quad (X, Y in frak(X)(Sigma_t)),
  $
  with associated shape operator $K : T Sigma_t -> T Sigma_t$, $K(X) := nabla_X n$ (so $gamma(K(X), Y) = k(X, Y)$). Along the foliation, $partial_t gamma_(i j) = 2 N k_(i j) + (cal(L)_beta gamma)_(i j)$. An *initial data set* is a triple $(Sigma, gamma, k)$ consisting of a Riemannian $3$-manifold $(Sigma, gamma)$ and a symmetric $(0, 2)$-tensor $k$ on $Sigma$.
] <p9-mgr-def-adm>

Because $G_(mu nu)$ is symmetric and obeys $nabla^mu G_(mu nu) = 0$, the four normal components $G(n, n)$ and $G(n, partial_i)$ contain no second time derivatives of $gamma_(i j)$: they restrict the admissible Cauchy data $(gamma, k)$ on any spacelike hypersurface $Sigma$.

#theorem("Gauss--Codazzi Hamiltonian and momentum constraints")[
  Let $Sigma subset.eq (M^4, g)$ be a spacelike hypersurface with future-directed unit normal $n$, induced metric $gamma$, Levi-Civita connection $D$, scalar curvature $R_gamma$, and second fundamental form $k$. Define the energy density $rho := T(n, n)$ and momentum density $1$-form $J(X) := -T(n, X)$ for $X in T Sigma$. Then $g$ satisfies the Einstein equations with $Lambda = 0$ along $Sigma$ only if $(gamma, k)$ obeys the *Hamiltonian constraint* and *momentum constraint*:
  $
    R_gamma + (op("tr")_gamma k)^2 - |k|_gamma^2 &= 16 pi G_N rho, \
    D^j (k_(i j) - (op("tr")_gamma k) gamma_(i j)) &= -8 pi G_N J_i,
  $
  where $|k|_gamma^2 := gamma^(i p) gamma^(j q) k_(i j) k_(p q)$ and $op("tr")_gamma k := gamma^(i j) k_(i j)$.
] <p9-mgr-thm-constraints>

#proof[
  For any tangent vector fields $X, Y, Z in frak(X)(Sigma)$, orthogonal decomposition relative to $n$ ($g(n, n) = -1$) gives the Gauss--Weingarten formulas
  $
    nabla_X Y = D_X Y + k(X, Y) n, quad nabla_X n = K(X).
  $
  (Indeed, $g(nabla_X Y, n) = -k(X, Y) = g(k(X, Y) n, n)$, and $g(nabla_X n, n) = (1 / 2) X(g(n, n)) = 0$.) Differentiating $nabla_Y Z = D_Y Z + k(Y, Z) n$ along $X$ yields
  $
    nabla_X nabla_Y Z = D_X D_Y Z + k(X, D_Y Z) n + X(k(Y, Z)) n + k(Y, Z) K(X).
  $
  Antisymmetrizing in $(X, Y)$ and subtracting $nabla_([X, Y]) Z = D_([X, Y]) Z + k([X, Y], Z) n$ separates $R(X, Y) Z$ into tangential and normal parts:
  $
    R(X, Y) Z = (R^gamma (X, Y) Z + k(Y, Z) K(X) - k(X, Z) K(Y)) + ((D_X k)(Y, Z) - (D_Y k)(X, Z)) n,
  $
  where we used $(D_X k)(Y, Z) - (D_Y k)(X, Z) = X(k(Y, Z)) - Y(k(X, Z)) - k(Y, D_X Z) + k(X, D_Y Z) - k([X, Y], Z)$ by torsion-freeness of $D$. Pairing with $W in T Sigma$ and with $n$ ($g(n, n) = -1$) gives the Lorentzian *Gauss* and *Codazzi* equations:
  $
    g(R(X, Y) Z, W) &= gamma(R^gamma (X, Y) Z, W) + k(Y, Z) k(X, W) - k(X, Z) k(Y, W), \
    g(R(X, Y) Z, n) &= (D_Y k)(X, Z) - (D_X k)(Y, Z).
  $
  Now choose a local $g$-orthonormal frame $(e_0 = n, e_1, e_2, e_3)$ along $Sigma$ with $epsilon_0 = -1$ and $epsilon_i = +1$. For the Hamiltonian constraint, $G(n, n) = op("Ric")_g(n, n) + (1 / 2) R_g$, and expanding $R_g = -op("Ric")_g(n, n) + sum_(i = 1)^3 op("Ric")_g(e_i, e_i)$ gives $G(n, n) = (1 / 2) op("Ric")_g(n, n) + (1 / 2) sum_(i = 1)^3 op("Ric")_g(e_i, e_i)$. On the other hand,
  $
    op("Ric")_g(e_i, e_i) = -g(R(n, e_i) e_i, n) + sum_(j = 1)^3 g(R(e_j, e_i) e_i, e_j) = -g(R(e_i, n) n, e_i) + sum_(j = 1)^3 g(R(e_j, e_i) e_i, e_j),
  $
  using skew-symmetry in both curvature pairs. Summing over $i = 1, 2, 3$ cancels $op("Ric")_g(n, n) = sum_(i = 1)^3 g(R(e_i, n) n, e_i)$ completely, leaving
  $
    2 G(n, n) = sum_(i, j = 1)^3 g(R(e_j, e_i) e_i, e_j) = sum_(i, j = 1)^3 (gamma(R^gamma (e_j, e_i) e_i, e_j) + k(e_i, e_i) k(e_j, e_j) - k(e_i, e_j)^2) = R_gamma + (op("tr")_gamma k)^2 - |k|_gamma^2.
  $
  Equating $2 G(n, n) = 16 pi G_N T(n, n) = 16 pi G_N rho$ gives the Hamiltonian constraint. For the momentum constraint, since $g(X, n) = 0$ and $g(R(n, X) n, n) = 0$, the Codazzi equation yields
  $
    G(X, n) = op("Ric")_g(X, n) = sum_(i = 1)^3 g(R(e_i, X) n, e_i) = -sum_(i = 1)^3 g(R(e_i, X) e_i, n) = sum_(i = 1)^3 ((D_(e_i) k)(e_i, X) - (D_X k)(e_i, e_i)).
  $
  In components, $G(partial_i, n) = D^j k_(j i) - D_i (op("tr")_gamma k) = D^j (k_(i j) - (op("tr")_gamma k) gamma_(i j))$. Equating this to $8 pi G_N T(partial_i, n) = -8 pi G_N J_i$ proves the momentum constraint.
]

Even after imposing the constraints, the vacuum equation $R_(mu nu) = 0$ is not strictly hyperbolic because diffeomorphisms act on solutions without changing the geometry. Choquet-Bruhat resolved this degeneracy by fixing *wave (harmonic) coordinates*.

#proposition("Wave-coordinate reduction and gauge propagation")[
  In local coordinates $(x^0, x^1, x^2, x^3)$ on $(M^4, g)$, define the contracted Christoffel symbols
  $
    Gamma^lambda := g^(alpha beta) Gamma^lambda_(alpha beta) = -square_g x^lambda, quad Gamma_nu := g_(nu lambda) Gamma^lambda.
  $
  Then the Ricci tensor decomposes identically as
  $
    R_(mu nu) = -frac(1, 2) g^(alpha beta) partial_alpha partial_beta g_(mu nu) + frac(1, 2) (nabla_mu Gamma_nu + nabla_nu Gamma_mu) + Q_(mu nu)(g, partial g),
  $
  where $Gamma_nu$ is differentiated as a coordinate $1$-form ($nabla_mu Gamma_nu := partial_mu Gamma_nu - Gamma^lambda_(mu nu) Gamma_lambda$) and $Q_(mu nu)(g, partial g)$ is quadratic in $partial g$ with rational coefficients in $g_(alpha beta)$ and $g^(alpha beta)$. Consequently:
  + Setting the reduced Ricci tensor $R_(mu nu)^"red" := R_(mu nu) - (1 / 2)(nabla_mu Gamma_nu + nabla_nu Gamma_mu)$ to zero yields the quasilinear hyperbolic wave system
    $
      g^(alpha beta) partial_alpha partial_beta g_(mu nu) = N_(mu nu)(g, partial g) := 2 Q_(mu nu)(g, partial g),
    $
    which agrees with the vacuum Einstein equation $R_(mu nu) = 0$ in wave coordinates ($Gamma^lambda = 0$, i.e., $square_g x^lambda = 0$).
  + Conversely, if $g$ solves $R_(mu nu)^"red" = 0$ (equivalently the wave system in (1)), then $Gamma_nu$ satisfies the homogeneous linear wave equation $g^(alpha beta) nabla_alpha nabla_beta Gamma_nu + R_nu^lambda Gamma_lambda = 0$. In particular, if $Gamma_nu = 0$ and $partial_0 Gamma_nu = 0$ on $Sigma_0$, then $Gamma_nu equiv 0$ throughout the domain of dependence, so $R_(mu nu) = 0$.
] <p9-mgr-prop-wave-gauge>

#proof[
  For any scalar function $f$, $square_g f = g^(alpha beta)(partial_alpha partial_beta f - Gamma^lambda_(alpha beta) partial_lambda f)$; setting $f = x^lambda$ gives $square_g x^lambda = -g^(alpha beta) Gamma^lambda_(alpha beta) = -Gamma^lambda$. Expressing $R_(mu nu) = partial_alpha Gamma^alpha_(mu nu) - partial_mu Gamma^alpha_(alpha nu) + Gamma^alpha_(alpha beta) Gamma^beta_(mu nu) - Gamma^alpha_(mu beta) Gamma^beta_(alpha nu)$ in terms of $g_(alpha beta)$ via $Gamma^alpha_(mu nu) = (1 / 2) g^(alpha beta)(partial_mu g_(beta nu) + partial_nu g_(beta mu) - partial_beta g_(mu nu))$ and $Gamma^alpha_(alpha nu) = (1 / 2) g^(alpha beta) partial_nu g_(alpha beta)$, all second derivatives of $g$ arise from
  $
    partial_alpha Gamma^alpha_(mu nu) - partial_mu Gamma^alpha_(alpha nu) &= -frac(1, 2) g^(alpha beta) partial_alpha partial_beta g_(mu nu) + frac(1, 2) g^(alpha beta)(partial_alpha partial_mu g_(beta nu) + partial_alpha partial_nu g_(beta mu) - partial_mu partial_nu g_(alpha beta)) + tilde(Q)_(mu nu)(g, partial g).
  $
  On the other hand, $Gamma_lambda = g^(alpha beta)(partial_alpha g_(beta lambda) - (1 / 2) partial_lambda g_(alpha beta))$, so $(1 / 2)(nabla_mu Gamma_nu + nabla_nu Gamma_mu) = (1 / 2)(partial_mu Gamma_nu + partial_nu Gamma_mu) - Gamma^lambda_(mu nu) Gamma_lambda$ reproduces the exact parenthesized second-derivative combination up to terms quadratic in $partial g$. Absorbing all quadratic first-derivative terms (including $+Gamma^lambda_(mu nu) Gamma_lambda$) into $Q_(mu nu)(g, partial g)$ establishes the decomposition and part (1).
  For part (2), rewrite $R_(mu nu) = (1 / 2)(nabla_mu Gamma_nu + nabla_nu Gamma_mu)$ when $R_(mu nu)^"red" = 0$, so $R = nabla^lambda Gamma_lambda$ and $G_(mu nu) = (1 / 2)(nabla_mu Gamma_nu + nabla_nu Gamma_mu - (nabla^lambda Gamma_lambda) g_(mu nu))$. Applying $nabla^mu$ and invoking @p9-mgr-prop-bianchi ($nabla^mu G_(mu nu) = 0$) together with the Ricci commutation identity $[nabla_mu, nabla_nu] Gamma^mu = R_(nu lambda) Gamma^lambda$ gives
  $
    0 = 2 nabla^mu G_(mu nu) = nabla^mu nabla_mu Gamma_nu + (nabla^mu nabla_nu - nabla_nu nabla^mu) Gamma_mu = square_g Gamma_nu + R_nu^lambda Gamma_lambda.
  $
  By energy uniqueness for linear hyperbolic wave equations (#part-ref(<de-extC-title>, [Part VIII, hyperbolic energy estimates]); #part-ref(<p9-mfm-thm-multiplier>, [Part IX, multiplier estimates])), vanishing Cauchy data $(Gamma_nu, partial_0 Gamma_nu)|_(Sigma_0) = (0, 0)$ forces $Gamma_nu equiv 0$ in the domain of dependence; note that $Gamma_nu|_(Sigma_0) = 0$ is fixed algebraically by choosing initial lapse/shift derivatives, while $partial_0 Gamma_nu|_(Sigma_0) = 0$ follows directly from the vacuum constraints $G(n, dot.c)|_(Sigma_0) = 0$: in initial coordinates with $N = 1$ and $beta = 0$ on $Sigma_0$ (so $g_(0 0) = -1$ and $g_(0 i) = 0$), evaluating $2 G_(0 nu) = nabla_0 Gamma_nu + nabla_nu Gamma_0 - (nabla^lambda Gamma_lambda) g_(0 nu)$ along $Sigma_0$ (where $Gamma_lambda = partial_i Gamma_lambda = 0$) gives $2 G_(0 nu)|_(Sigma_0) = partial_0 Gamma_nu|_(Sigma_0)$.
]

#theorem("Choquet-Bruhat (1952) and Choquet-Bruhat--Geroch (1969)")[
  Let $(Sigma, gamma, k)$ be a smooth $3$-dimensional initial data set satisfying the vacuum constraint equations $R_gamma + (op("tr")_gamma k)^2 - |k|_gamma^2 = 0$ and $D^j (k_(i j) - (op("tr")_gamma k) gamma_(i j)) = 0$.
  + *(Local well-posedness, Choquet-Bruhat):* There exists a time-oriented, globally hyperbolic vacuum spacetime $(M, g)$ (#part-ref(<dg-extD-sec-causality>, [Part IX, global causality])) together with a spacelike embedding $iota : Sigma arrow.r.hook M$ whose image is a Cauchy hypersurface with induced metric $iota^* g = gamma$ and second fundamental form $k$ with respect to the future-directed unit normal. The solution depends continuously on $(gamma, k)$ in local Sobolev norms and obeys finite speed of propagation.
  + *(Maximal globally hyperbolic development, Choquet-Bruhat--Geroch):* There exists a *maximal globally hyperbolic vacuum development* $(M^*, g^*, iota^*)$ of $(Sigma, gamma, k)$ such that every other time-oriented globally hyperbolic vacuum development $(M, g, iota)$ admits a time-orientation-preserving isometric embedding onto an open subset of $(M^*, g^*)$ intertwining $iota$ and $iota^*$. Moreover, $(M^*, g^*, iota^*)$ is unique up to a unique time-orientation-preserving isometry fixing $Sigma$.
] <p9-mgr-thm-cbg>

#proof-sketch[
  For part (1), cover $Sigma$ by coordinate balls and prescribe wave-coordinate Cauchy data $(g_(mu nu), partial_0 g_(mu nu))|_(Sigma_0)$ with $Gamma_nu|_(Sigma_0) = 0$. Quasilinear hyperbolic energy estimates (in $H^s$, $s > 5 / 2$, via Leray--Friedrichs symmetric hyperbolic theory; cf. #part-ref(<de-pde-title>, [Part VIII, PDEs])) yield local-in-time existence, uniqueness, and finite speed of propagation for the reduced wave system $R_(mu nu)^"red" = 0$ of @p9-mgr-prop-wave-gauge(1). By @p9-mgr-prop-wave-gauge(2), the vacuum constraints ensure $partial_0 Gamma_nu|_(Sigma_0) = 0$ and hence $Gamma_nu equiv 0$, so the local solutions solve $R_(mu nu) = 0$. On overlaps, solve the coordinate wave equations with matching initial coordinate values and normal derivatives; uniqueness of the reduced metric system in this common gauge identifies the local developments and permits gluing.
  For part (2), one partially orders isomorphism classes of time-oriented globally hyperbolic vacuum developments under time-orientation-preserving isometric embeddings fixing $Sigma$. Every nested chain admits a Hausdorff union as an upper bound, so Zorn's lemma produces a maximal element (Sbierski's modern proof avoids the axiom of choice by quotienting the disjoint union of all developments). To show that any two developments $(M_1, g_1)$ and $(M_2, g_2)$ admit a common extension---making the maximal element a unique greatest development---one glues $M_1$ and $M_2$ along their maximal common globally hyperbolic open isometric domain $phi : U_1 tilde.equiv U_2$. Hausdorffness of the glued manifold holds because $U_1$ and $U_2$ cannot admit a pair of corresponding boundary points $p_1 in partial U_1$ and $p_2 in partial U_2$ approached by a common sequence $x_k in U_1$ ($x_k -> p_1$, $phi(x_k) -> p_2$): choosing a first such pair along a causal curve from $Sigma$ would allow extending $phi$ across neighborhoods of $p_1, p_2$ via local geometric uniqueness from part (1), contradicting maximality of $(U_1, U_2, phi)$.
]

#key-idea[
  Diffeomorphism invariance shapes the Einstein equations into a three-part engine: the Gauss--Codazzi equations impose *underdetermined elliptic constraints* on initial data, wave coordinates convert the remaining components into *quasilinear hyperbolic wave equations*, and the contracted Bianchi identity propagates the gauge condition dynamically.
] <p9-mgr-key-cauchy>

== Asymptotic Flatness and the Positive Mass Theorem <p9-mgr-sec-pmt>

An isolated gravitating system approaches Minkowski space at spatial infinity. Its total energy $E$ and linear momentum $P$ are measured by boundary fluxes of the metric and extrinsic curvature. The Positive Mass Theorem says these fluxes give $E >= ||P||_2$ under local energy positivity, and that zero energy forces Minkowski initial data.

Throughout this section we work in geometric units $G_N = 1$.

#definition("Asymptotically flat initial data and ADM energy-momentum")[
  A complete, connected, oriented $3$-dimensional initial data set $(Sigma, gamma, k)$ is *asymptotically flat* (of decay order $tau > 1 / 2$) if there exists a compact subset $K subset.eq Sigma$ such that $Sigma without K$ is diffeomorphic to a finite disjoint union of Euclidean ends $RR^3 without overline(B_R(0))$ on each of which, in Cartesian coordinates $x = (x^1, x^2, x^3)$ with $r := ||x||_2$,
  $
    gamma_(i j)(x) = delta_(i j) + h_(i j)(x), quad |partial^alpha h_(i j)| <= C r^(-tau - |alpha|) quad (|alpha| <= 2),
  $
  $
    |partial^beta k_(i j)| <= C r^(-tau - 1 - |beta|) quad (|beta| <= 1),
  $
  and the constraint densities $rho := (16 pi)^(-1)(R_gamma + (op("tr")_gamma k)^2 - |k|_gamma^2)$ and $J_i := -(8 pi)^(-1) D^j (k_(i j) - (op("tr")_gamma k) gamma_(i j))$ belong to $L^1(Sigma)$. For each asymptotically flat end, the *ADM energy* $E$ and *ADM linear momentum* $P = (P_1, P_2, P_3)$ are the boundary limits over coordinate spheres $S_r := {|x| = r}$ with outward Euclidean unit normal $nu^i = x^i / r$:
  $
    E &:= frac(1, 16 pi) lim_(r -> infinity) integral_(S_r) sum_(i, j = 1)^3 (partial_j gamma_(i j) - partial_i gamma_(j j)) nu^i dif S, \
    P_i &:= frac(1, 8 pi) lim_(r -> infinity) integral_(S_r) sum_(j = 1)^3 (k_(i j) - (op("tr")_gamma k) gamma_(i j)) nu^j dif S.
  $
  The initial data set satisfies the *(initial-data) Dominant Energy Condition (DEC)* if $rho >= |J|_gamma$ everywhere on $Sigma$ (the restriction to the unit normal $v = n$ of the spacetime Dominant Energy Condition requiring $-T(v, dot.c)^sharp$ to be future-directed causal for every future-directed causal vector $v$).
] <p9-mgr-def-af-adm>

Bartnik (1986) and Chru#("\u{015B}")ciel (1986) proved that the decay conditions $tau > 1 / 2$ and $(rho, J) in L^1(Sigma)$ are sufficient for the limits $(E, P)$ to exist, be finite, and be geometrically well-defined independently of the asymptotically flat coordinate chart: $E$ is invariant under asymptotic coordinate changes, while the components of $P$ transform as an $op("O")(3)$-vector under asymptotic rotations (so $||P||_2$ is invariant).

#theorem("Positive Mass Theorem (Schoen--Yau 1979/1981; Witten 1981)")[
  Let $(Sigma, gamma, k)$ be a complete, connected asymptotically flat $3$-dimensional initial data set satisfying the Dominant Energy Condition $rho >= |J|_gamma$. Then on every asymptotically flat end,
  $
    E >= ||P||_2.
  $
  Moreover, *rigidity* holds: $E = 0$ on an end if and only if $(Sigma, gamma, k)$ embeds isometrically (with induced metric $gamma$ and second fundamental form $k$) as a spacelike hypersurface in Minkowski space $RR^(1, 3)$. In particular, in the time-symmetric case $k = 0$ (where DEC reduces to $R_gamma >= 0$), $E >= 0$, with $E = 0$ if and only if $(Sigma, gamma)$ is isometric to Euclidean space $(RR^3, delta)$.
] <p9-mgr-thm-pmt>

Witten's spinor proof derives $E >= ||P||_2$ in a single stroke from a Lichnerowicz--Weitzenb#("\u{00F6}")ck identity for the hypersurface restriction of the spacetime Dirac operator. Because every orientable $3$-manifold is parallelizable, $Sigma$ automatically admits a spin structure (#part-ref(<dg-extD-sec-spin-bundles>, [Part IX, spinor bundles])); the identical proof extends to any dimension $n >= 3$ provided $Sigma^n$ is spin.

#lemma("Sen--Witten Lichnerowicz--Weitzenb\u{00F6}ck identity")[
  Let $cal(E) := T Sigma plus.o RR n$ have the Lorentzian metric $g_L := gamma plus.o (-1)$, and let $S -> Sigma$ be its rank-$4$ complex Dirac spinor bundle (the restriction of the spacetime bundle when a spin development is given), equipped with the Clifford action of $cal(E)$ satisfying $c(u) c(v) + c(v) c(u) = -2 g_L(u, v) op("id")$ (#part-ref(<dg-extD-sec-clifford>, [Part IX, Clifford algebras])) and a positive-definite Hermitian inner product $chevron.l dot.c, dot.c chevron.r$ compatible with the intrinsic spin connection $D$ in which $c(X)^* = -c(X)$ for $X in T Sigma$ and $c(n)^* = +c(n)$. Define the *Sen--Witten connection* and *Sen--Witten Dirac operator* by
  $
    nabla^W_X psi := D_X psi + frac(1, 2) c(K(X)) c(n) psi, quad D_W psi := sum_(i = 1)^3 c(e_i) nabla^W_(e_i) psi = D_Sigma psi - frac(1, 2) H c(n) psi,
  $
  where ${e_1, e_2, e_3}$ is a local $gamma$-orthonormal frame, $D_Sigma := sum_(i = 1)^3 c(e_i) D_(e_i)$ is the intrinsic Riemannian Dirac operator, and $H := op("tr")_gamma k$. Then $D_W$ is formally self-adjoint with respect to $chevron.l dot.c, dot.c chevron.r$, and every smooth spinor $psi in Gamma(S)$ obeys the pointwise divergence identity
  $
    op("div")_gamma (V_psi) = |nabla^W psi|^2 - |D_W psi|^2 + 4 pi chevron.l psi, (rho - c(J) c(n)) psi chevron.r,
  $
  where the real tangent vector field $V_psi in frak(X)(Sigma)$ has components $V_psi^i := op("Re") chevron.l psi, (nabla^W_(e_i) + c(e_i) D_W) psi chevron.r$. We use Clifford multiplication by the metric dual for a covector, so $c(J) := c(J^sharp)$. Under the Dominant Energy Condition $rho >= |J|_gamma$, the zeroth-order term is pointwise nonnegative:
  $
    chevron.l psi, (rho - c(J) c(n)) psi chevron.r >= (rho - |J|_gamma) |psi|^2 >= 0.
  $
  In the time-symmetric case ($k = 0$), this reduces to the classical Riemannian Lichnerowicz--Weitzenb#("\u{00F6}")ck identity $op("div")_gamma (V_psi) = |D psi|^2 - |D_Sigma psi|^2 + (1 / 4) R_gamma |psi|^2$.
] <p9-mgr-lem-witten-lich>

#proof[
  First verify the formula for $D_W$: since $k_(i j) = k_(j i)$ is symmetric, $sum_(i = 1)^3 c(e_i) c(K(e_i)) = (1 / 2) sum_(i, j) k_(i j)(c(e_i) c(e_j) + c(e_j) c(e_i)) = -sum_i k_(i i) op("id") = -H op("id")$, so $D_W = D_Sigma - (1 / 2) H c(n)$. Because $D_Sigma$ is formally self-adjoint and $H$ is real while $c(n)^* = c(n)$, $D_W$ is formally self-adjoint.
  Fix $p in Sigma$ and choose a local $gamma$-orthonormal frame ${e_i}$ with $(D_(e_i) e_j)(p) = 0$. Write $A_i := (1 / 2) c(K(e_i)) c(n)$, so $nabla^W_i = D_i + A_i$. Note that $A_i^* = (1 / 2) c(n)^* c(K(e_i))^* = -(1 / 2) c(n) c(K(e_i)) = +(1 / 2) c(K(e_i)) c(n) = A_i$ is Hermitian, and $sum_i A_i^2 = -(1 / 4) sum_i c(K(e_i))^2 c(n)^2 = +(1 / 4) |k|_gamma^2 op("id")$ since $c(n)^2 = +op("id")$ and $c(X)^2 = -|X|_gamma^2 op("id")$. Expanding $|nabla^W psi|^2 = sum_i chevron.l (D_i + A_i) psi, (D_i + A_i) psi chevron.r$ and moving derivatives onto total divergences at $p$ gives
  $
    D_i chevron.l psi, nabla^W_i psi chevron.r = |nabla^W psi|^2 + chevron.l psi, sum_(i = 1)^3 D_i^2 psi chevron.r + frac(1, 2) chevron.l psi, c(op("div")_gamma k) c(n) psi chevron.r - frac(1, 4) |k|_gamma^2 |psi|^2.
  $
  Next compute $D_i chevron.l psi, c(e_i) D_W psi chevron.r$. Since $c(e_i)^* = -c(e_i)$,
  $
    D_i chevron.l psi, c(e_i) D_W psi chevron.r = -chevron.l D_Sigma psi, D_W psi chevron.r + chevron.l psi, D_Sigma D_W psi chevron.r.
  $
  Substitute $D_Sigma = D_W + (1 / 2) H c(n)$ in the first term and $D_W = D_Sigma - (1 / 2) H c(n)$ in the second. Because $c(n)$ commutes with $D_i$ and anticommutes with $c(e_i)$, we have $D_Sigma (H c(n) psi) = c(D H) c(n) psi - H c(n) D_Sigma psi$. Combining the cross terms using $c(n)^* = c(n)$ yields an exact cancellation of $D_Sigma$:
  $
    -frac(1, 2) H chevron.l c(n) psi, (D_Sigma - frac(1, 2) H c(n)) psi chevron.r + frac(1, 2) H chevron.l psi, c(n) D_Sigma psi chevron.r = frac(1, 4) H^2 |psi|^2.
  $
  Recall the intrinsic Riemannian Lichnerowicz formula $D_Sigma^2 = -sum_(i = 1)^3 D_i^2 + (1 / 4) R_gamma$ (obtained from $D_Sigma^2 = -sum_i D_i^2 + (1 / 2) sum_(i, j) c(e_i) c(e_j) R^S (e_i, e_j)$, where $R^S (e_i, e_j) = (1 / 4) sum_(a, b) R^gamma_(i j a b) c(e_a) c(e_b)$, and applying the first Bianchi identity to collapse the quadruple Clifford sum to $(1 / 4) R_gamma$). Substituting this into the second divergence gives
  $
    D_i chevron.l psi, c(e_i) D_W psi chevron.r = -|D_W psi|^2 - chevron.l psi, sum_(i = 1)^3 D_i^2 psi chevron.r + frac(1, 4) R_gamma |psi|^2 - frac(1, 2) chevron.l psi, c(D H) c(n) psi chevron.r + frac(1, 4) H^2 |psi|^2.
  $
  Adding the two divergence identities cancels $chevron.l psi, sum_i D_i^2 psi chevron.r$ identically; since the resulting right-hand side is pointwise real, taking real parts yields
  $
    op("div")_gamma (V_psi) = |nabla^W psi|^2 - |D_W psi|^2 + frac(1, 4)(R_gamma + H^2 - |k|_gamma^2) |psi|^2 + frac(1, 2) chevron.l psi, c(op("div")_gamma k - D H) c(n) psi chevron.r.
  $
  Inserting the Gauss--Codazzi constraints (@p9-mgr-thm-constraints with $G_N = 1$), namely $R_gamma + H^2 - |k|_gamma^2 = 16 pi rho$ and $op("div")_gamma k - D H = -8 pi J$, gives the claimed identity. Finally, $B := c(J) c(n)$ is Hermitian ($B^* = c(n)^* c(J)^* = -c(n) c(J) = c(J) c(n) = B$) and satisfies $B^2 = -c(J)^2 c(n)^2 = |J|_gamma^2 op("id")$, so its eigenvalues lie in ${plus.minus |J|_gamma}$. Hence $chevron.l psi, (rho - B) psi chevron.r >= (rho - |J|_gamma) |psi|^2 >= 0$ under DEC.
]

#proposition("Asymptotic flux integral of a Witten spinor")[
  Let $(Sigma, gamma, k)$ be asymptotically flat as in @p9-mgr-def-af-adm, and suppose $psi in Gamma(S)$ satisfies $D_W psi = 0$ with $psi = psi_0 + phi$ on an asymptotically flat end, where $psi_0$ is a constant spinor (in the asymptotically flat framing) and $phi = O(r^(-delta))$, $partial phi = O(r^(-delta - 1))$ for some $delta > 1 / 2$. Let $nu_gamma$ be the $gamma$-unit outward normal to the coordinate sphere $S_r$. Then the flux of $V_psi$ through $S_r$ converges as $r -> infinity$ to
  $
    lim_(r -> infinity) integral_(S_r) gamma(V_psi, nu_gamma) dif S_gamma = 4 pi chevron.l psi_0, (E + c(P) c(n)) psi_0 chevron.r.
  $
  In particular, in the time-symmetric case ($k = 0$, $P = 0$) with $|psi_0| = 1$, the boundary integral equals $4 pi E$.
] <p9-mgr-prop-witten-flux>

#proof[
  On the end, construct a $gamma$-orthonormal frame by symmetric inverse-square-root orthonormalization: $e_a := (gamma^(-1 / 2))_a^j partial_j = (delta_a^j - (1 / 2) h_(a j)) partial_j + O(r^(-2 tau))$. Its spin connection $1$-form $omega_(i a b) := gamma(D_(e_i) e_a, e_b)$ satisfies
  $
    omega_(i a b) = Gamma^b_(i a) - frac(1, 2) partial_i h_(a b) + O(r^(-2 tau - 1)) = frac(1, 2)(partial_a h_(i b) - partial_b h_(i a)) + O(r^(-2 tau - 1)).
  $
  Likewise, $nu_gamma = nu + O(r^(-tau))$ and $dif S_gamma = (1 + O(r^(-tau))) dif S$. Set $sigma := min(tau, delta) > 1 / 2$; since $2 sigma + 1 > 2$, all $O(r^(-2 sigma - 1))$ error terms vanish when integrated over $S_r$ (whose area grows as $r^2$). Expand $V_psi^i = op("Re") chevron.l psi_0 + phi, (nabla^W_i + c(e_i) D_W)(psi_0 + phi) chevron.r$ up to $O(r^(-2 sigma - 1))$. Because $D_W psi = 0$, the term $c(e_i) D_W psi$ vanishes identically; retaining the combination $nabla^W_i + c(e_i) D_W$ makes the leading $O(r^(-delta - 1))$ contribution of $partial phi$ manifestly tangential to $S_r$:
  $
    nu^i (partial_i phi + c(e_i) sum_(j = 1)^3 c(e_j) partial_j phi) = sum_(i != j) nu^i c(e_i) c(e_j) partial_j phi = frac(1, 2) sum_(i, j = 1)^3 c(e_i) c(e_j)(nu^i partial_j - nu^j partial_i) phi,
  $
  since the $j = i$ term $c(e_i)^2 partial_i phi = -partial_i phi$ cancels $+partial_i phi$. Because $psi_0$ is constant and $nu^i partial_j - nu^j partial_i$ is a divergence-free tangential vector field on the closed sphere $S_r$, the integral of $op("Re") chevron.l psi_0, c(e_i) c(e_j)(nu^i partial_j - nu^j partial_i) phi chevron.r$ over $S_r$ vanishes identically by Stokes' theorem (#part-ref(<dg-ch02>, [Part IX, Stokes' theorem])).
  Only the connection and extrinsic-curvature terms acting on $psi_0$ survive at leading order. For the metric spin-connection contribution $(D_i + c(e_i) D_Sigma) psi_0 = (1 / 4) sum_(a, b) omega_(i a b) c(e_a) c(e_b) psi_0 + (1 / 4) sum_(j, a, b) omega_(j a b) c(e_i) c(e_j) c(e_a) c(e_b) psi_0$, note that $c(e_a) c(e_b)$ ($a != b$) is skew-Hermitian, so its expectation value in $psi_0$ is purely imaginary, whereas $op("Re") chevron.l psi_0, (D_i + c(e_i) D_Sigma) psi_0 chevron.r$ selects only the scalar contractions in the quadruple product (${i = a, j = b}$ with $c(e_i) c(e_j) c(e_i) c(e_j) = -1$, and ${i = b, j = a}$ with $c(e_i) c(e_j) c(e_j) c(e_i) = +1$). Using $omega_(j i j) = -omega_(j j i)$, both contractions add equally to yield
  $
    frac(1, 2) sum_(j = 1)^3 omega_(j j i) |psi_0|^2 = frac(1, 4) sum_(j = 1)^3 (partial_j h_(i j) - partial_i h_(j j)) |psi_0|^2 + O(r^(-2 tau - 1)).
  $
  Integrating against $nu^i dif S$ over $S_r$ and letting $r -> infinity$ produces $(1 / 4)(16 pi E) |psi_0|^2 = 4 pi E |psi_0|^2$. Similarly, the extrinsic curvature part of $(nabla^W_i + c(e_i) D_W) psi_0$ is $(1 / 2)(c(K(e_i)) - H c(e_i)) c(n) psi_0 = (1 / 2) sum_j (k_(i j) - H delta_(i j)) c(e_j) c(n) psi_0$ (whose expectation value in $psi_0$ is already real since $c(e_j) c(n)$ is Hermitian), and its flux integral over $S_r$ converges to $(1 / 2)(8 pi P_j) chevron.l psi_0, c(e_j) c(n) psi_0 chevron.r = 4 pi chevron.l psi_0, c(P) c(n) psi_0 chevron.r$. Summing the two limits establishes the formula.
]

#proof-sketch[
  *(Proof sketch of @p9-mgr-thm-pmt via Witten's spinor method.)* Fix a unit constant spinor $psi_0$ on the chosen end and zero on the others. Extend it smoothly to $tilde(psi)_0$ constant in the end framings outside a compact set, and seek $psi = tilde(psi)_0 + phi$ with $D_W phi = -D_W tilde(psi)_0$. Choose $1 / 2 < delta < min(tau, 1)$ so that the source $O(r^(-tau - 1))$ lies in $L^2_(-delta - 1)$. Here $L^2_(-q)$ has squared norm weighted by $r^(2 q - 3)$ on each end, and $H^1_(-q)$ also controls the first derivative in $L^2_(-q - 1)$. The weighted Fredholm theorem for asymptotically Euclidean Dirac operators (Parker--Taubes 1982; Bartnik 1986) applies to $D_W : H^1_(-delta)(Sigma, S) -> L^2_(-delta - 1)(Sigma, S)$. The cokernel is identified via the unweighted pairing and formal self-adjointness with distributional $D_W$-harmonic spinors in $L^2_(-(2 - delta))$.
  Weighted elliptic regularity gives a kernel spinor and its first derivative the pointwise orders $O(r^(-q))$ and $O(r^(-q - 1))$, respectively, for $q = delta$ or $q = 2 - delta$. Both $q > 1 / 2$, so integrating @p9-mgr-lem-witten-lich over an exhaustion $Omega_r$ with one sphere on each end kills all boundary fluxes, which are $O(r^(1 - 2 q))$. By DEC the integral forces each such harmonic spinor to be $nabla^W$-parallel; decay forces it to vanish, since the connection coefficients on an end are integrable along radial rays and a nonzero parallel spinor has a nonzero limit there. Both kernel and cokernel vanish. The solution $phi$ has orders $O(r^(-delta))$ and $O(r^(-delta - 1))$ for itself and its first derivative by weighted elliptic estimates with the decaying source. Integrating the identity for $psi$ over $Omega_r$ and using @p9-mgr-prop-witten-flux on every end (with zero constant spinor on the other ends) gives
  $
    4 pi chevron.l psi_0, (E + c(P) c(n)) psi_0 chevron.r = integral_Sigma (|nabla^W psi|^2 + 4 pi chevron.l psi, (rho - c(J) c(n)) psi chevron.r) dif mu_gamma >= 0.
  $
  Since $c(P) c(n)$ is Hermitian, squares to $||P||_2^2 op("id")$, and anticommutes with $c(n)$, it has eigenvalue $-||P||_2$ (also when $P = 0$). Choosing $psi_0$ to be a unit eigenvector for that eigenvalue proves $E >= ||P||_2$.
  If $E = 0$ on the chosen end, then $P = 0$. Each of the four constant basis spinors there generates a $nabla^W$-parallel spinor, and they form a global frame by independence at infinity and parallel transport on connected $Sigma$. The Sen connection is the spin lift of the Lorentzian connection $nabla^cal(E)$ on $cal(E)$ with $nabla^cal(E)_X Y = D_X Y + k(X, Y) n$ and $nabla^cal(E)_X n = K(X)$; this follows from the Clifford commutators of $(1 / 2) c(K(X)) c(n)$ with $c(Y)$ and $c(n)$. The Dirac representation of the time-oriented spin group is faithful, so trivial spin holonomy gives a global parallel Lorentz frame of $cal(E)$ which approaches a constant frame on the chosen end. This trivializes the tangentially restricted ambient connection, not the curvature in directions transverse to $Sigma$.
  In this frame let $alpha^mu$ be the component $1$-forms of the inclusion $T Sigma -> cal(E)$. They are closed since $D$ is torsion-free and $k$ is symmetric. The metric $h := sum_(i = 1)^3 (alpha^i)^2 = gamma + (alpha^0)^2$ is complete, with a global parallel orthonormal coframe $alpha^1, alpha^2, alpha^3$. Its universal cover is Euclidean and its deck transformations are translations. The chosen end has cubic volume growth for $h$ since its frame approaches a constant frame, whereas a quotient of Euclidean $3$-space by any nonzero translation has at most quadratic volume growth. Thus the deck group is trivial. Integrating the forms $alpha^mu$ now gives a spacelike graph over $RR^3$ realizing $(gamma, k)$ in Minkowski space. Conversely, for such an embedding the restrictions of constant Minkowski spinors are $nabla^W$-parallel. Their coefficients on an end have constant limits forming a basis, with error $O(r^(-tau))$ and derivative $O(r^(-tau - 1))$ by parallel transport in the end framing. Their flux therefore vanishes for every constant limiting spinor, giving $E = 0$. When $k = 0$ the embedded hypersurface is a hyperplane, since its normal is constant.
]

#remark("Schoen--Yau minimal-hypersurface method and the Penrose inequality")[
  Schoen and Yau originally proved @p9-mgr-thm-pmt without spinors: in the time-symmetric case ($k = 0$), assuming $E < 0$ allows one to construct a complete area-minimizing hypersurface $S subset.eq Sigma$ whose stability inequality and Gauss--Bonnet theorem contradict $R_gamma >= 0$ (extending to dimensions $3 <= n <= 7$ via inductive descent, and to $k != 0$ via the Jang equation). For a complete, asymptotically flat, time-symmetric ($k = 0$) $3$-manifold $(Sigma, gamma)$ with $R_gamma >= 0$ and compact outermost minimal boundary $partial Sigma$ of total area $A$, Huisken--Ilmanen (2001, for a single connected component via inverse mean curvature flow) and Bray (2001, for an arbitrary finite union of components via conformal flow) strengthened $E >= 0$ to the *Riemannian Penrose inequality* $E >= sqrt(A / (16 pi))$.
] <p9-mgr-rem-schoen-yau>

== Raychaudhuri Equations, Singularity Theorems, and Black Hole Thermodynamics <p9-mgr-sec-sing-bh>

In Riemannian geometry, completeness together with a uniform positive lower bound on Ricci curvature forces geodesics to develop conjugate points and bounds diameter via Bonnet--Myers (#part-ref(<dg-extB-thm-bonnet-myers>, [Part IX, Bonnet--Myers theorem])). In Lorentzian geometry, the exact counterpart is the *Raychaudhuri equation*, which governs the expansion of timelike and null geodesic congruences and drives both the Penrose--Hawking singularity theorems and the Hawking area theorem.

#theorem("Timelike and null Raychaudhuri equations")[
  Let $(M^4, g)$ be a $4$-dimensional Lorentzian spacetime.
  + *(Timelike congruence):* Let $u$ be a smooth future-directed unit timelike geodesic vector field ($g(u, u) = -1$, $nabla_u u = 0$) with proper-time parameter $tau$. Define the spatial projection $h_(mu nu) := g_(mu nu) + u_mu u_nu$ and the optical tensor $B_(mu nu) := nabla_nu u_mu$, decomposed into expansion $theta := B^mu_mu = nabla_mu u^mu$, trace-free symmetric shear $sigma_(mu nu) := B_((mu nu)) - (1 / 3) theta h_(mu nu)$, and skew-symmetric vorticity $omega_(mu nu) := B_([mu nu])$. Then
    $
      frac(dif theta, dif tau) = -frac(1, 3) theta^2 - sigma_(mu nu) sigma^(mu nu) + omega_(mu nu) omega^(mu nu) - op("Ric")(u, u).
    $
  + *(Null congruence):* Let $L$ be an affinely parameterized null geodesic vector field ($g(L, L) = 0$, $nabla_L L = 0$) with affine parameter $lambda$. Choose a transverse auxiliary null vector field $underline(L)$ ($g(underline(L), underline(L)) = 0$, $g(L, underline(L)) = -1$, $nabla_L underline(L) = 0$) defining the $2$-dimensional screen projection $h_(mu nu) := g_(mu nu) + L_mu underline(L)_nu + underline(L)_mu L_nu$. Projecting $B_(mu nu) := nabla_nu L_mu$ onto the screen space (equivalently onto the canonical quotient $L^perp / RR L$) as $hat(B)_(mu nu) := h^alpha_mu h^beta_nu B_(alpha beta) = (1 / 2) theta h_(mu nu) + hat(sigma)_(mu nu) + hat(omega)_(mu nu)$, we have
    $
      frac(dif theta, dif lambda) = -frac(1, 2) theta^2 - hat(sigma)_(mu nu) hat(sigma)^(mu nu) + hat(omega)_(mu nu) hat(omega)^(mu nu) - op("Ric")(L, L).
    $
] <p9-mgr-thm-raychaudhuri>

#proof[
  For part (1), observe that $B_(mu nu) u^nu = (nabla_u u)_mu = 0$ and $u^mu B_(mu nu) = (1 / 2) nabla_nu (u^mu u_mu) = 0$, so $B_(mu nu)$ is purely spatial ($h$-transverse) and $h^mu_mu = 4 - 1 = 3$. Differentiating $B_(mu nu) = nabla_nu u_mu$ along $u$ and applying the Ricci identity $g((nabla_alpha nabla_nu - nabla_nu nabla_alpha) u, partial_mu) = u^rho R_(alpha nu rho mu)$ yields
  $
    u^alpha nabla_alpha B_(mu nu) &= u^alpha nabla_nu nabla_alpha u_mu + u^alpha u^rho R_(alpha nu rho mu) \
    &= nabla_nu (u^alpha nabla_alpha u_mu) - (nabla_nu u^alpha)(nabla_alpha u_mu) + g(R(u, partial_nu) u, partial_mu) \
    &= -B^alpha_nu B_(mu alpha) - g(R(partial_nu, u) u, partial_mu),
  $
  where $u^alpha nabla_alpha u_mu = 0$ and skew-symmetry in the first curvature pair gave the minus sign on $R$. Contracting with $g^(mu nu)$ gives $dif theta / dif tau = -B_(mu alpha) B^(alpha mu) - op("Ric")(u, u)$ (since $g^(mu nu) g(R(partial_nu, u) u, partial_mu) = op("Ric")(u, u)$). Substituting $B_(mu nu) = (1 / 3) theta h_(mu nu) + sigma_(mu nu) + omega_(mu nu)$ and noting that symmetric and antisymmetric parts are trace-orthogonal while $omega_(mu alpha) omega^(alpha mu) = -omega_(mu alpha) omega^(mu alpha)$ gives
  $
    B_(mu alpha) B^(alpha mu) = frac(1, 3) theta^2 + sigma_(mu nu) sigma^(mu nu) - omega_(mu nu) omega^(mu nu),
  $
  proving part (1).
  For part (2), the identical Ricci-identity computation for $L$ yields $dif (B^mu_mu) / dif lambda = -B_(mu alpha) B^(alpha mu) - op("Ric")(L, L)$. Because $B_(mu nu) L^nu = (nabla_L L)_mu = 0$ and $L^mu B_(mu nu) = (1 / 2) nabla_nu (g(L, L)) = 0$, expanding the traces in the null frame $(L, underline(L), e_1, e_2)$ (where $g^(L underline(L)) = -1$ and $g^(A B) = delta^(A B)$) kills all components involving $L$ or $underline(L)$: $B^mu_mu = delta^(A B) hat(B)_(A B) = theta$ and $B_(mu alpha) B^(alpha mu) = hat(B)_(A B) hat(B)^(B A)$. Since the screen space has dimension $h^mu_mu = 4 - 2 = 2$, the irreducible decomposition $hat(B)_(A B) = (1 / 2) theta delta_(A B) + hat(sigma)_(A B) + hat(omega)_(A B)$ yields $hat(B)_(A B) hat(B)^(B A) = (1 / 2) theta^2 + hat(sigma)_(A B) hat(sigma)^(A B) - hat(omega)_(A B) hat(omega)^(A B)$, proving part (2).
]

#corollary("Geodesic focusing and finite-parameter focal points")[
  + If a null geodesic congruence is orthogonal to a spacelike $2$-surface $S$ (so $hat(omega)_(mu nu) = 0$ by Frobenius' theorem) and satisfies the *null convergence condition* $op("Ric")(L, L) >= 0$ (equivalent via Einstein's equations to the matter *Null Energy Condition (NEC)* $T(L, L) >= 0$) along a generator with initial expansion $theta(0) = theta_0 < 0$, then a focal point to $S$ occurs at some affine parameter $lambda_* <= 2 / |theta_0|$ (assuming the geodesic extends that far).
  + If a timelike geodesic congruence is orthogonal to a spacelike hypersurface $Sigma$ ($omega_(mu nu) = 0$) and satisfies the *timelike convergence condition* $op("Ric")(u, u) >= 0$ (equivalent at $Lambda = 0$ to the matter *Strong Energy Condition (SEC)* $(T_(mu nu) - (1 / 2) T g_(mu nu)) u^mu u^nu >= 0$) with $theta(0) = theta_0 < 0$, then a focal point to $Sigma$ occurs within proper time $tau_* <= 3 / |theta_0|$ (assuming the geodesic extends that far).
] <p9-mgr-cor-focusing>

#proof[
  Let $J(s)$ be the normal Jacobi map on the timelike orthogonal complement or the null screen, obtained from varying the starting point on the initial surface. Use parallel frames and set $a(s) := |det J(s)|^(1 / m)$ with $m = 2$ for a null generator and $m = 3$ for a timelike generator. Before the first focal point the map is invertible, and the optical endomorphism is $J' J^(-1)$, so $a' / a = theta / m$. The normal congruence has zero vorticity, and curvature convergence and nonnegative squared shear give $theta' <= -theta^2 / m$. Thus $a'' / a = theta' / m + theta^2 / m^2 <= 0$ as long as $a > 0$.
  Starting with $a'(0) = (theta_0 / m) a(0) < 0$, the tangent line bounds $a(s) <= a(0) (1 + s theta_0 / m)$. The Jacobi map extends smoothly along the generator wherever the geodesic exists, so its determinant vanishes by $s = m / |theta_0|$. Singularity of the normal Jacobi map is the focal-point criterion. In the null case a vanishing screen component is a multiple of the generator; a variation of the initial null speed removes that component at the focal parameter.
]

#definition("Closed trapped surface")[
  A compact, connected, spacelike $2$-dimensional submanifold $S subset.eq (M^4, g)$ without boundary is a *(future) closed trapped surface* if the expansions in both independent future null normal directions are strictly negative everywhere on $S$. One may label these directions $L_+, L_-$ locally; their expansions have the same sign under any positive renormalization.
] <p9-mgr-def-trapped>

#theorem("Penrose (1965) and Hawking (1967) incompleteness theorems")[
  Let $(M^4, g)$ be a connected, time-oriented, globally hyperbolic spacetime.
  + *(Penrose's black-hole singularity theorem):* Suppose $(M^4, g)$ admits a non-compact Cauchy hypersurface $Sigma$, satisfies the null convergence condition $op("Ric")(L, L) >= 0$ for all null vectors $L$, and contains a closed trapped surface $S$. Then $(M^4, g)$ is future null geodesically incomplete.
  + *(Hawking's cosmological singularity theorem):* Suppose $(M^4, g)$ satisfies the timelike convergence condition $op("Ric")(u, u) >= 0$ for all timelike vectors $u$ and admits a Cauchy hypersurface $Sigma$ whose future-directed mean curvature satisfies $H = op("tr")_gamma k >= H_0 > 0$ everywhere on $Sigma$ (uniformly expanding universe). Then no past-directed timelike curve starting on $Sigma$ has proper length exceeding $3 / H_0$; in particular, every past-directed timelike geodesic from $Sigma$ is incomplete.
] <p9-mgr-thm-penrose-hawking>

#proof-sketch[
  *Part (1):* Suppose all future null geodesics orthogonal to $S$ are complete. Choose a smooth complete future timelike field $T$ (rescale a timelike field to have unit norm in a complete auxiliary Riemannian metric). The set $cal(N)$ of future null normals to $S$ normalized by $g(L,T) = -1$ is a compact two-sheeted cover of $S$. The initial expansion has a negative maximum $theta_0$ on $cal(N)$, so @p9-mgr-cor-focusing(1) gives a uniform focal bound $2 / |theta_0|$.
  Global hyperbolicity and compactness of $S$ imply $J^+(S)$ is closed. Every point of $partial J^+(S)$ outside $S$ is reached by an orthogonal null geodesic segment from $S$ with no intermediate focal point: past such a point the index form allows a timelike variation from $S$, placing the endpoint in $I^+(S)$ (#part-ref(<dg-thm-index-form>, [Part IX, index form])). Thus the closed boundary $partial J^+(S)$ lies in the compact image of $cal(N) times [0, 2 / |theta_0|]$ under the normal geodesic map. It is an achronal topological $3$-manifold without boundary, since it is also $partial I^+(S)$.
  Because $T$ is complete, every integral curve of $T$ is inextendible, so it meets the Cauchy hypersurface $Sigma$ exactly once and meets the achronal set $partial J^+(S)$ at most once, defining a continuous injective map $Phi : partial J^+(S) -> Sigma$. By invariance of domain, $Phi(partial J^+(S))$ is open in $Sigma$; since $partial J^+(S)$ is compact and $Sigma$ is Hausdorff, $Phi(partial J^+(S))$ is also closed. Connectedness of $Sigma$ forces $Phi$ to be a homeomorphism $partial J^+(S) tilde.equiv Sigma$, contradicting the non-compactness of $Sigma$.
  *Part (2):* If there existed a past-directed timelike curve from $p in Sigma$ to $q in I^-(Sigma)$ of proper length $L > 3 / H_0$, then global hyperbolicity and the Cauchy property make $J^+(q) inter Sigma$ compact. The maximum over starting points on that compact set is attained by a past-directed timelike geodesic $gamma$ from $Sigma$ to $q$. Such a maximizer must intersect $Sigma$ orthogonally with initial past expansion $theta_"past"(0) = -H <= -H_0 < 0$ and have no focal points strictly before $q$. Yet @p9-mgr-cor-focusing(2) forces a focal point within proper time $<= 3 / H_0 < L$, a contradiction.
]

The same null focusing law governs the horizon geometry of black holes, giving rise to an exact structural parallel with classical thermodynamics.

#definition("Killing horizon and surface gravity")[
  Let $chi$ be a Killing vector field on $(M^4, g)$ ($cal(L)_chi g = 0$, equivalently $nabla_mu chi_nu + nabla_nu chi_mu = 0$; #part-ref(<dg-ch06>, [Part IX, Killing fields])). A smooth null hypersurface $cal(H) subset.eq M$ is a *Killing horizon* for $chi$ if $chi$ is normal to $cal(H)$ and nonvanishing on $cal(H)$. Because $g(chi, chi) = 0$ identically along $cal(H)$, its gradient $nabla_mu (chi_nu chi^nu) = -2 chi^nu nabla_nu chi_mu$ is normal to $cal(H)$ and hence proportional to $chi_mu$. The smooth function $kappa : cal(H) -> RR$ defined by
  $
    chi^nu nabla_nu chi^mu = kappa chi^mu quad ("equivalently," quad nabla_mu (chi_nu chi^nu) = -2 kappa chi_mu)
  $
  on $cal(H)$ is the *surface gravity* of the Killing horizon.
] <p9-mgr-def-killing-horizon>

#proposition("Surface gravity identity and Schwarzschild horizon")[
  On any Killing horizon $cal(H)$ with Killing generator $chi$ and surface gravity $kappa$,
  $
    kappa^2 = -frac(1, 2) (nabla_mu chi_nu)(nabla^mu chi^nu).
  $
  For the Schwarzschild black hole of mass $M$ in ingoing Eddington--Finkelstein coordinates $g = -f(r) dif v^2 + 2 dif v dif r + r^2 g_(S^2)$ ($f(r) = 1 - 2 G_N M / r$) with Killing field $chi = partial_v$, the horizon $r = r_+ := 2 G_N M$ has surface gravity $kappa = (1 / 2) f'(r_+) = (4 G_N M)^(-1)$.
] <p9-mgr-prop-kappa>

#proof[
  Since $chi$ is hypersurface-orthogonal along $cal(H)$, Frobenius' theorem gives $chi_([alpha) nabla_beta chi_(gamma]) = 0$ on $cal(H)$. Using $nabla_beta chi_gamma = -nabla_gamma chi_beta$, this reads
  $
    chi_alpha nabla_beta chi_gamma + chi_beta nabla_gamma chi_alpha + chi_gamma nabla_alpha chi_beta = 0.
  $
  Contracting with $nabla^alpha chi^beta$ and using $chi_alpha nabla^alpha chi^beta = kappa chi^beta$ (and hence $chi_beta nabla^alpha chi^beta = -chi_beta nabla^beta chi^alpha = -kappa chi^alpha$) gives
  $
    kappa chi^beta nabla_beta chi_gamma - kappa chi^alpha nabla_gamma chi_alpha + chi_gamma (nabla_alpha chi_beta)(nabla^alpha chi^beta) = 0.
  $
  Since $-chi^alpha nabla_gamma chi_alpha = +chi^alpha nabla_alpha chi_gamma = kappa chi_gamma$, the first two terms sum to $2 kappa^2 chi_gamma$. Because $chi$ is nonvanishing on $cal(H)$, dividing out $chi_gamma$ yields $kappa^2 = -(1 / 2)(nabla_alpha chi_beta)(nabla^alpha chi^beta)$. For Schwarzschild, $chi_nu chi^nu = g_(v v) = -f(r)$ and $chi_r = g_(r v) = 1$, so $-f'(r_+) = nabla_r (chi_nu chi^nu)|_(r_+) = -2 kappa chi_r|_(r_+) = -2 kappa$, giving $kappa = (1 / 2) f'(r_+) = (4 G_N M)^(-1)$.
]

#theorem("Laws of black hole mechanics (Hawking 1971; Bardeen--Carter--Hawking 1973)")[
  Consider asymptotically flat $4$-dimensional black-hole spacetimes satisfying Einstein's equations:
  + *(Zeroth law):* If the Dominant Energy Condition holds, the surface gravity $kappa$ is constant on a connected Killing event horizon of a stationary black hole. On each connected branch of a bifurcate Killing horizon it is constant without an energy condition; $kappa^2$ is the same on branches attached to a connected bifurcation surface, but signed $kappa$ can reverse between branches.
  + *(First law):* For regular stationary variations of an asymptotically flat, stationary, axisymmetric vacuum black hole with a bifurcate Killing event horizon, ADM mass $M$, angular momentum $J$, horizon area $A$, horizon angular velocity $Omega_H$, and surface gravity $kappa$,
    $
      delta M = frac(kappa, 8 pi G_N) delta A + Omega_H delta J.
    $
  + *(Second law --- Hawking's Area Theorem):* In a strongly asymptotically predictable spacetime satisfying the null convergence condition $op("Ric")(L, L) >= 0$, the area of spacelike cuts $S_t := cal(H)^+ inter Sigma_t$ of the future event horizon by ordered Cauchy slices is non-decreasing with time: $A(S_(t_2)) >= A(S_(t_1))$ for $t_2 >= t_1$.
  + *(Third law --- unattainability):* In Israel's formulation a nonextremal black hole cannot be driven to extremality in finite advanced time by a process with bounded stress-energy satisfying the weak energy condition near the outer apparent horizon, under the requisite regularity and nondecreasing-area (semirigidity) hypothesis for that horizon. This is a qualified result about dynamical evolution, not an exclusion of extremal stationary solutions.
] <p9-mgr-thm-bh-laws>

#proof-sketch[
  *Second law (Area Theorem):* The future event horizon is the achronal boundary of the past of future null infinity $cal(I)^+$ in spacetime. Its null generators have no future endpoints there, although generators can join at past endpoints. If a smooth cut had strictly negative expansion at a point, continuity permits an outward deformation supported in a small negative-expansion patch. Use a compact deformed patch with boundary on the black-hole side, whose part in the exterior still has strictly negative outward expansion; inward null normals from this part cross the horizon for a sufficiently small deformation.
  The strong asymptotic predictability argument produces a prompt null generator from the interior of this patch that stays on the boundary of its future up to $cal(I)^+$, and it must be outward. It has infinite physical affine length to $cal(I)^+$. Null convergence and @p9-mgr-cor-focusing(1) give a focal point at finite affine parameter, contradicting promptness past that point. Thus the horizon expansion is nonnegative wherever smooth. Along smooth generators $dif (dif A) / dif lambda = theta dif A >= 0$, and generators can only enter the horizon to the future. For nonsmooth horizons the corresponding area monotonicity uses the almost-everywhere expansion and the area formula for spacelike cuts (Chru#("\u{015B}")ciel--Delay--Galloway--Howard 2001).
  *Zeroth law:* On a Killing horizon the null second fundamental form vanishes (its symmetric part by the Killing equation and its skew part by hypersurface orthogonality). After an affine rescaling, the null Raychaudhuri equation gives $op("Ric")(chi, chi) = 0$. DEC then makes $-T(chi, dot.c)^sharp$ causal and orthogonal to $chi$, hence proportional to $chi$. In particular $op("Ric")(chi, X) = 8 pi G_N T(chi, X) = 0$ for every tangent vector $X$. To relate this contraction to surface gravity, write $nabla_X chi = omega(X) chi$ on the horizon. The Killing flow preserves the $1$-form $omega$, so $dif omega(X, chi) = X(kappa)$, as $omega(chi) = kappa$. This gives $R(X, chi) chi = X(kappa) chi$; tracing in an adapted null frame gives $X(kappa) = -op("Ric")(chi, X) = 0$.
  For a bifurcate Killing horizon the Killing identity $nabla_alpha nabla_beta chi_gamma = R_(beta gamma alpha rho) chi^rho$ makes the derivative of $-(nabla_beta chi_gamma)(nabla^beta chi^gamma) / 2$ vanish on the bifurcation surface $cal(B)$ where $chi = 0$. This scalar is invariant under the Killing flow and equals $kappa^2$ on each branch, so it is constant there by continuity from $cal(B)$.
  *First law:* Wald's covariant phase-space formalism integrates the closed $(D - 2)$-form $delta Q_chi - iota_chi Theta(g, delta g)$ between spatial infinity and $cal(B)$. Here $Q_chi$ is the Noether charge, $Theta$ the symplectic potential, and $chi = partial_t + Omega_H partial_phi$ is held fixed in the variation. The boundary integral at infinity is $delta M - Omega_H delta J$, and that at $cal(B)$, where $chi = 0$, is $(kappa / (8 pi G_N)) delta A$.
]

#remark("Hawking radiation and Bekenstein--Hawking entropy")[
  In classical general relativity, the laws in @p9-mgr-thm-bh-laws appear to be a formal analogy with thermodynamics. In 1975, Hawking showed via Bogoliubov transformations of quantum fields on a collapsing black-hole background that a black hole radiates at the *Hawking temperature* $T_H = (planck kappa) / (2 pi)$ (setting Boltzmann's constant $k_B = 1$; the spectrum observed at infinity is thermal up to gravitational greybody backscattering factors). Dividing the First law $delta M - Omega_H delta J = T_H delta S_"BH"$ by $T_H = kappa / (2 pi)$ on the non-extremal branch ($kappa > 0$, at $planck = 1$) determines the *Bekenstein--Hawking entropy* up to an additive constant. In the conventional normalization,
  $
    S_"BH" = frac(A, 4 G_N) quad ("in full units," quad S_"BH" = frac(k_B c^3 A, 4 G_N planck)).
  $
  That gravitational entropy scales with horizon *area* rather than spatial volume became the foundational clue to the holographic principle.
] <p9-mgr-rem-bh-entropy>

== AdS/CFT Geometry and Holographic Entanglement Entropy <p9-mgr-sec-adscft>

The Anti-de Sitter / Conformal Field Theory (AdS/CFT) correspondence gives a sharp mathematical realization of holography: $(d + 1)$-dimensional asymptotically hyperbolic (or Lorentzian AdS) Einstein geometry encodes the partition function, correlation functions, and entanglement structure of a $d$-dimensional conformal field theory living on its conformal boundary. Throughout this section we set $planck = 1$ (restoring $planck$ replaces $4 G_N$ by $4 G_N planck$ in every entropy formula, where $G_N$ denotes the $(d + 1)$-dimensional Newton constant).

#definition("Anti-de Sitter space and conformal boundary")[
  Fix a curvature radius $L > 0$ and dimension $d >= 2$. Lorentzian *Anti-de Sitter space* $op("AdS")_(d + 1)$ is the universal cover of the hyperboloid
  $
    -(X^0)^2 - (X^(d + 1))^2 + sum_(i = 1)^d (X^i)^2 = -L^2
  $
  inside $RR^(2, d)$, and its Euclidean counterpart is hyperbolic space $HH^(d + 1)$. Both are maximally symmetric spaces of constant sectional curvature $-1 / L^2$ solving the vacuum Einstein equations with negative cosmological constant $Lambda = -d (d - 1) / (2 L^2)$, equivalently $R_(mu nu) = -(d / L^2) g_(mu nu)$. In *Poincar#("\u{00E9}") patch* coordinates $(z, x^mu) in RR_(> 0) times RR^d$, the metric takes the warped form
  $
    g = frac(L^2, z^2) (dif z^2 + eta_(mu nu) dif x^mu dif x^nu) quad ("Euclidean:" quad g = frac(L^2, z^2) (dif z^2 + delta_(i j) dif x^i dif x^j)).
  $
  Multiplying by the square of the boundary defining function $z$ extends $bar(g) := z^2 g$ smoothly to the *Poincar#("\u{00E9}") patch* ${z = 0}$ of the conformal boundary (the Minkowski patch of the Lorentzian boundary cylinder $RR times S^(d - 1)$, or the Euclidean chart of $S^d$ omitting one point); since rescaling $z |-> e^omega z$ rescales $bar(g)|_(z = 0)$ by $e^(2 omega)$, the bulk geometry canonically induces only a *conformal class* $[g_((0))]$ of metrics on $partial M$.
] <p9-mgr-def-ads>

#theorem("Fefferman--Graham asymptotic expansion (1985/2012)")[
  Let $(M^(d + 1), g)$ be asymptotically locally AdS Einstein ($R_(mu nu) = -(d / L^2) g_(mu nu)$) with a regular polyhomogeneous conformal compactification $overline(M) = M union partial M$ and conformal boundary $(partial M, [g_((0))])$; the Riemannian version is asymptotically locally hyperbolic. Each smooth representative $g_((0))$ determines a unique germ of boundary-fixing collar coordinates, with a uniform product collar for compact $partial M$, in which $g$ takes the *Fefferman--Graham normal form*
  $
    g = frac(L^2, z^2) (dif z^2 + g_(i j)(x, z) dif x^i dif x^j), quad g_(i j)(x, 0) = g_((0) i j)(x),
  $
  with formal asymptotic expansion as $z -> 0^+$:
  $
    g(x, z) = g_((0)) + sum_(0 < 2k < d) z^(2k) g_((2k)) + z^d g_((d)) + cases(
      O(z^(d + 1)) & "if" d "is odd,",
      z^d log(z) h_((d)) + O(z^(d + 1)) & "if" d "is even."
    )
  $
  Every coefficient $g_((2 k))$ ($2 k < d$) and the logarithmic obstruction tensor $h_((d))$ (for even $d$) is a local curvature invariant of $g_((0))$---for instance, when $d > 2$, $g_((2))$ equals the negative Schouten tensor:
  $
    g_((2)) = -frac(1, d - 2) (op("Ric")_(g_((0))) - frac(1, 2 (d - 1)) R_(g_((0))) g_((0))).
  $
  In even $d$, $h_((d))$ is trace-free and divergence-free. It is related to the metric variation of the integrated Weyl anomaly, not to its full local trace density: for $d = 2$, $h_((2)) = 0$ even when the trace anomaly $chevron.l T^i_i chevron.r prop R_(g_((0)))$ is nonzero. The trace and divergence of $g_((d))$ are fixed locally by the boundary metric, but its remaining transverse-traceless data depend on the bulk solution.
  In the usual holographic renormalization scheme the stress tensor is $chevron.l T_(i j) chevron.r = (d L^(d - 1) / (16 pi G_N)) g_((d) i j) + X_(i j)[g_((0))]$, with $X_(i j)$ a local curvature contribution (zero in odd $d$ in this scheme).
] <p9-mgr-thm-fg>

#proof-sketch[
  Given $g_((0))$, the defining function $z$ is uniquely fixed near $partial M$ by solving the eikonal equation $|dif z|_(z^2 g)^2 = L^(-2)$ with initial condition $z^2 g|_(partial M) = L^2 g_((0))$, and flowing along the gradient of $z$ eliminates cross terms $dif z dif x^i$. Writing the Einstein equation $R_(mu nu) = -(d / L^2) g_(mu nu)$ in the collar metric $g = (L^2 / z^2)(dif z^2 + g_(i j)(x, z) dif x^i dif x^j)$ produces a radial Fuchsian second-order PDE in $(z, x)$ for $g_(i j)(x, z)$ whose trace-free tangential sector has indicial polynomial $m (m - d)$ at $z = 0$, while the radial-radial and radial-tangential Gauss--Codazzi components fix the trace and divergence of the order-$d$ term. Differentiating recursively at $z = 0$ solves uniquely for all even powers $g_((2 k))$ with $2 k < d$ (and forces odd powers $< d$ to vanish), while at order $m = d$ the indicial factor $m (m - d)$ vanishes: for odd $d$ the trace-free $z^d$ equation is homogeneous, leaving the transverse-traceless part of $g_((d))$ free as Neumann data; for even $d$ a resonance occurs, generating the unique logarithmic obstruction $z^d log(z) h_((d))$ while leaving the transverse-traceless part of $g_((d))$ free.
]

#definition("GKPW bulk-boundary partition function dictionary")[
  In the Gubser--Klebanov--Polyakov--Witten (1998) dictionary, a bulk scalar $phi$ obeying $(square_g - m^2) phi = 0$ on $op("AdS")_(d + 1)$ has indicial powers $z^(d - Delta)$ and $z^Delta$. Their leading coefficients in standard quantization are the source $phi_((0))$ and the independent response data, respectively. Intermediate local terms can precede the response, and further logarithms can occur at resonances (for the Poincar#("\u{00E9}") metric when the indicial gap $2 Delta - d$ is positive and even). At the repeated root $Delta = d / 2$ the leading behavior is $z^(d / 2) (phi_((0)) log z + phi_((1)))$, with source the logarithmic coefficient. The dual primary has scaling dimension $Delta = Delta_+ := d / 2 + sqrt(d^2 / 4 + m^2 L^2)$ in standard quantization, with
  $
    Delta (Delta - d) = m^2 L^2, quad m^2 L^2 >= -frac(d^2, 4) quad ("Breitenlohner--Freedman bound")
  $
  (alternative quantization $Delta = Delta_-$ is also admissible for $-d^2 / 4 < m^2 L^2 < -d^2 / 4 + 1$). In the Euclidean dictionary the bulk Dirichlet data are the boundary value $g_((0))$ of the tangential part of $L^(-2) z^2 g$ and the scalar source coefficient just specified. Then
  $
    Z_"CFT" [g_((0)), phi_((0))] = Z_"grav" [g_((0)), phi_((0))].
  $
  The normalized expectation of $exp(-integral_(partial M) phi_((0)) cal(O) dif mu_(g_((0))))$ is the ratio $Z_"CFT"[g_((0)), phi_((0))] / Z_"CFT"[g_((0)), 0]$, equal to the corresponding bulk ratio. Source derivatives at zero source (with the sign from the negative source coupling) give full correlators for the normalized partition function and connected correlators for its logarithm.
  In the semiclassical (large-$N$, strong-coupling) saddle-point limit $G_N -> 0$, this reduces to $log Z_"CFT" [g_((0)), phi_((0))] = -I_"grav"^"ren" [g_*, phi_*] + O(G_N^0)$, where $I_"grav"^"ren"$ is the holographically renormalized Euclidean gravitational plus bulk matter action (with Gibbons--Hawking--York term and local gravitational and matter boundary counterterms removing $z = epsilon$ divergences; cf. #part-ref(<p11-note-qft-rg-super>, [Part XI, renormalization group])).
] <p9-mgr-def-gkpw>

Remarkably, the Bekenstein--Hawking area law $A / (4 G_N)$ extends far beyond event horizons: in AdS/CFT, the area of bulk minimal surfaces computes the von Neumann entanglement entropy of boundary spatial subregions.

#definition("Ryu--Takayanagi holographic entanglement entropy (2006)")[
  Let $(M^(d + 1), g)$ be a static asymptotically AdS spacetime with a time-symmetric spacelike slice $(Sigma^d, gamma)$ ($k = 0$) and conformal boundary $partial Sigma$. For a smooth boundary subregion $A subset.eq partial Sigma$, for an Einstein-gravity dual the *Ryu--Takayanagi (RT) formula* expresses the leading-order von Neumann entanglement entropy $S(rho_A) := -op("Tr")(rho_A log rho_A)$ of the boundary state reduced to $A$ as
  $
    S(rho_A) = frac(1, 4 G_N) inf_(gamma_A tilde.op A) op("Area")(gamma_A) + O(G_N^0),
  $
  The infimum ranges over bulk surfaces $gamma_A$ anchored at $partial A$ and *homologous* to $A$: there is a bulk homology region $r_A$ with boundary $A union gamma_A$. Areas are evaluated with a common Fefferman--Graham UV cutoff $Sigma_epsilon := {z >= epsilon}$. At fixed cutoff one can use the finite-perimeter formulation: prescribe the boundary trace of the characteristic function of $r_A$ on $partial Sigma_epsilon$ to be that of the regulated $A$ and minimize its relative perimeter in the interior. This perimeter is the bulk surface area for a smooth homology region and allows nonsmooth competitors.
] <p9-mgr-def-rt>

In quantum information theory, the deepest universal inequality satisfied by von Neumann entropy is *strong subadditivity* (Lieb--Ruskai 1973; equivalent to monotonicity of quantum relative entropy, #part-ref(<p6-mq-thm-dpi>, [Part VI, Data Processing Inequality])). Under the Ryu--Takayanagi prescription, this profound operator-algebraic inequality becomes a four-line theorem of minimal surface geometry.

#theorem("Holographic strong subadditivity (Headrick--Takayanagi 2007)")[
  Let $(Sigma^d, gamma)$ be a time-symmetric slice of a static asymptotically AdS spacetime regulated at $Sigma_epsilon := {z >= epsilon}$ ($epsilon > 0$), and let $A, B, C subset.eq partial Sigma_epsilon$ be pairwise disjoint boundary subregions with finite regulated RT areas (introducing a matching IR cutoff if $partial Sigma$ is noncompact). In the finite-perimeter formulation of @p9-mgr-def-rt the leading-order functional $S_"RT"(X) := (4 G_N)^(-1) inf_(gamma_X tilde.op X) op("Area")(gamma_X)$ satisfies *strong subadditivity*:
  $
    S_"RT"(A B) + S_"RT"(B C) >= S_"RT"(B) + S_"RT"(A B C),
  $
  where $A B := A union B$, $B C := B union C$, and $A B C := A union B union C$.
] <p9-mgr-thm-ssa>

#proof[
  Write $Omega := op("int")(Sigma_epsilon)$, and let $P(r; Omega)$ be the relative perimeter of a homology region $r$ in $Omega$, as in the finite-perimeter formulation of @p9-mgr-def-rt. Given $eta > 0$, choose homology regions $r_(A B)$ and $r_(B C)$ with boundary traces $A B$ and $B C$ and perimeter within $eta$ of the corresponding infima:
  $
    P(r_(A B); Omega) <= 4 G_N S_"RT"(A B) + eta, quad P(r_(B C); Omega) <= 4 G_N S_"RT"(B C) + eta.
  $
  Form the intersection and union bulk regions
  $
    r_1 := r_(A B) inter r_(B C), quad r_2 := r_(A B) union r_(B C).
  $
  Because $A, B, C$ are pairwise disjoint, their boundary traces on $partial Sigma_epsilon$ satisfy
  $
    (A union B) inter (B union C) = B, quad (A union B) union (B union C) = A union B union C,
  $
  so $r_1$ and $r_2$ are admissible finite-perimeter homology regions for $B$ and $A B C$, respectively.
  On any Riemannian manifold, sets of finite perimeter obey the universal relative-perimeter submodularity inequality:
  $
    P(r_1; Omega) + P(r_2; Omega) <= P(r_(A B); Omega) + P(r_(B C); Omega).
  $
  This follows from the bounded-variation inequality for the sum of the total variations of the pointwise minimum and maximum of two characteristic functions. Using relative perimeter counts only the bulk parts of the boundaries, including coincidences and corners.
  Since $r_1$ and $r_2$ are admissible competitors for $B$ and $A B C$, taking infima gives
  $
    4 G_N (S_"RT"(B) + S_"RT"(A B C)) <= P(r_1; Omega) + P(r_2; Omega) <= 4 G_N (S_"RT"(A B) + S_"RT"(B C)) + 2 eta.
  $
  Letting $eta -> 0^+$ gives the inequality at every cutoff. For sufficiently regular regions with positive separation between $A$ and $C$ and no infrared divergence, the local UV singularities cancel in the combination $I(A : C | B) := S_"RT"(A B) + S_"RT"(B C) - S_"RT"(B) - S_"RT"(A B C)$, yielding a finite nonnegative limit. An interface shared directly by $A$ and $C$ need not cancel, so the regulated inequality does not in general imply UV finiteness.
]

#remark("Covariant HRT extremal surfaces, maximin, and the Quantum Extremal Surface / island formula")[
  The static RT prescription generalizes in two decisive steps to dynamical spacetimes and bulk quantum corrections:
  + *(Covariant HRT and maximin):* In a general time-dependent asymptotically AdS spacetime, Hubeny--Rangamani--Takayanagi (2007) replace minimal surfaces on a fixed time slice with codimension-$2$ *extremal surfaces* $gamma_A$ homologous to $A$ whose expansions vanish along two independent orthogonal null normal directions (e.g., both future-directed orthogonal null normals $L_+, L_-$, so $theta_+ = theta_- = 0$, equivalently vanishing mean curvature vector $H^mu = 0$), taking the minimal area if multiple extremal surfaces exist. Wall (2014) proved that for AdS-hyperbolic spacetimes (with the timelike conformal boundary included in the causal formulation), under null convergence $op("Ric")(L, L) >= 0$, the null generic condition, and existence of stable maximin surfaces, the HRT area admits a *maximin* variational characterization:
    $
      op("Area")(gamma_A) = sup_Sigma inf_(gamma subset.eq Sigma, gamma tilde.op A) op("Area")(gamma),
    $
    maximizing over complete achronal bulk slices $Sigma$ containing $partial A$ at the conformal boundary. To prove covariant strong subadditivity, one selects a joint maximin Cauchy slice $Sigma$ simultaneously realizing the minimal areas for the nested pair $B subset.eq A B C$, projects the HRT surfaces $gamma_(A B)$ and $gamma_(B C)$ onto $Sigma$ along non-expanding orthogonal null congruences using the null Raychaudhuri focusing theorem (@p9-mgr-cor-focusing(1)), and applies the perimeter submodularity argument of @p9-mgr-thm-ssa on $Sigma$; the same mechanism establishes *entanglement wedge nesting* ($A subset.eq B ==> cal(W)(A) subset.eq cal(W)(B)$, where $cal(W)(A) := D(r_A)$ is the domain of dependence of the homology slice $r_A$).
  + *(Quantum Extremal Surfaces and the island formula):* Engelhardt and Wall (2015) replace classical area by the renormalized *generalized entropy*
    $
      S_"gen"(gamma; r_gamma) := op("Ren")(S_"grav"(gamma) + S_"bulk"(r_gamma)).
    $
    Here $S_"bulk"$ is the entropy of the bulk quantum fields on the homology slice $r_gamma$ bounded by $A union gamma$ (#part-ref(<p6-note-modular-qinfo>, [Part VI, modular theory])), and $S_"grav"$ is the gravitational entropy term, starting with $op("Area")(gamma) / (4 G_N)$ in Einstein gravity and including higher-curvature terms when required. The two terms use a common regulator and are renormalized together with local counterterms. A *Quantum Extremal Surface (QES)* is stationary under variations of the anchoring-preserving surface; the semiclassical entropy of $A$ is the least generalized entropy among admissible homologous QESs.
    For an evaporating black hole coupled to an external radiation bath $R$, admissible homology regions can include disconnected bulk *islands* $I$. The corresponding island prescription (Penington 2019; Almheiri--Engelhardt--Marolf--Maxfield 2019) is
    $
      S(R) = min_I op("ext")_(partial I) S_"gen"(partial I; R union I).
    $
    The empty island is allowed. In suitable semiclassical evaporation models, it dominates early while the radiation entropy grows; after the Page time a nonempty near-horizon island can dominate, with radiation entropy tracking the decreasing black-hole entropy to leading order. The location and dominance of the QES depend on the model and state.
] <p9-mgr-rem-hrt-qes>

#key-idea[
  Across mathematical relativity and holography, a single geometric mechanism repeats at increasing depth: energy conditions control curvature via Bianchi, Lichnerowicz, and Raychaudhuri identities; curvature controls areas of null sheets and minimal surfaces; and those areas encode gravitational mass, black hole thermodynamics, and quantum entanglement.
] <p9-mgr-key-holo>

#reference-note[
  The Cauchy problem, constraints, and global Lorentzian geometry follow Wald, *General Relativity*, Hawking--Ellis, *The Large Scale Structure of Space-Time*, Choquet-Bruhat, *General Relativity and the Einstein Equations*, and Ringstr#("\u{00F6}")m, *The Cauchy Problem in General Relativity*. Asymptotic flatness and the Positive Mass Theorem follow Lee, *Geometric Relativity*, Schoen--Yau (1979, 1981), Witten (1981), and Parker--Taubes (1982). Black hole mechanics and thermodynamics follow Bardeen--Carter--Hawking (1973), Hawking (1971, 1975), Israel (1986), and Wald (1993). AdS/CFT geometry and holographic entanglement follow Fefferman--Graham, *The Ambient Metric*, Witten (1998), Ryu--Takayanagi (2006), Headrick--Takayanagi (2007), Hubeny--Rangamani--Takayanagi (2007), Wall (2014), Engelhardt--Wall (2015), and Almheiri--Hartman--Maldacena--Shaghoulian--Tajdini (2021).
] <p9-mgr-ref-note>

== Exercises <p9-mgr-sec-exercises>

#exercise("Schwarzschild initial data, ADM energy, and the Penrose inequality")[
  In units $G_N = 1$, consider the time-symmetric initial data set $(Sigma, gamma, k = 0)$ on $Sigma = RR^3 without {0}$ with conformally flat metric
  $
    gamma_(i j)(x) = u(r)^4 delta_(i j), quad u(r) := 1 + frac(M, 2 r) quad (M > 0, quad r = ||x||_2).
  $
  + Using the $3$-dimensional conformal scalar curvature identity $R_(u^4 delta) = -8 u^(-5) Delta_delta u$, verify that $(Sigma, gamma, 0)$ satisfies the vacuum Hamiltonian and momentum constraints (@p9-mgr-thm-constraints).
  + Compute the ADM energy $E$ directly from @p9-mgr-def-af-adm and verify $E = M$.
  + Show that the inversion $Phi(x) := (M^2 / (4 r^2)) x$ is an isometry of $(Sigma, gamma)$ fixing the sphere $S_(M / 2) = {r = M / 2}$, deduce that $S_(M / 2)$ is totally geodesic (hence minimal), compute the outward mean curvature $H(S_r) = 2 u(r)^(-2) (r - M / 2) / (r (r + M / 2))$ of the coordinate spheres $S_r$ to prove via the maximum principle (and $Phi$ on the mirrored end) that $S_(M / 2)$ is the *outermost* minimal surface, compute its area $A = 16 pi M^2$, and check that the exterior of the throat toward either chosen end saturates the Riemannian Penrose inequality $E = sqrt(A / (16 pi))$.
] <p9-mgr-exer-schwarzschild-adm>

#exercise("Kerr black hole mechanics: Smarr formula and the First law")[
  In geometric units $G_N = 1$, a sub-extremal Kerr black hole of mass $M > 0$ and angular momentum $J = M a$ ($|a| < M$) has outer horizon radius $r_+ = M + sqrt(M^2 - a^2)$, horizon area $A = 8 pi M r_+$, horizon angular velocity $Omega_H = a / (2 M r_+)$, and surface gravity $kappa = (r_+ - M) / (2 M r_+)$.
  + Verify the *Smarr formula* $M = (kappa / (4 pi)) A + 2 Omega_H J$.
  + Express $M$ as a function of $(A, J)$ via the Christodoulou mass formula $M^2 = A / (16 pi) + (4 pi J^2) / A$, differentiate with respect to $A$ and $J$, and verify the First law (@p9-mgr-thm-bh-laws): $dif M = (kappa / (8 pi)) dif A + Omega_H dif J$.
  + Check that $kappa -> 0$ in the extremal limit $|a| -> M$ at fixed $M$ while $A -> 8 pi M^2 > 0$.
] <p9-mgr-exer-kerr-first-law>

#exercise("Null Raychaudhuri focusing in flat space and Schwarzschild")[
  + On Minkowski space $RR^(1, 3)$ in spherical coordinates $(t, r, theta, phi)$, consider the future-directed outgoing and ingoing radial null congruences $L_(plus.minus) = partial_t plus.minus partial_r$. Compute the optical tensor $hat(B)_(A B)$, shear $hat(sigma)_(A B)$, vorticity $hat(omega)_(A B)$, and expansion $theta_(plus.minus) = plus.minus 2 / r$, and verify @p9-mgr-thm-raychaudhuri(2) explicitly.
  + In the Schwarzschild metric of @p9-mgr-prop-kappa ($f(r) = 1 - 2 G_N M / r$), choose future-directed radial null normals $L_+ = partial_v + (1 / 2) f(r) partial_r$ and $L_- = -partial_r$ to each round sphere $S_(v, r)$ of area $4 pi r^2$. Show that $theta_+ = f(r) / r$ and $theta_- = -2 / r$, and conclude that $S_(v, r)$ is a closed trapped surface (@p9-mgr-def-trapped) if and only if $0 < r < 2 G_N M$.
] <p9-mgr-exer-raychaudhuri-focus>

#exercise("Ryu--Takayanagi entanglement entropy for an interval in AdS3/CFT2")[
  Working in units $planck = 1$, consider the constant-time slice $(HH^2, gamma)$ of $op("AdS")_3$ in Poincar#("\u{00E9}") coordinates $gamma = (L^2 / z^2)(dif z^2 + dif x^2)$ ($z > 0$, $x in RR$) and a boundary interval $A = [-ell / 2, ell / 2]$ on ${z = 0}$ with UV cutoff $z = epsilon << ell$.
  + Using the Euler--Lagrange equation for the length functional $integral (L / z) sqrt(1 + (dif z / dif x)^2) dif x$, prove that the unique geodesic $gamma_A$ anchored at $x = plus.minus ell / 2$ is the Euclidean semicircle $x^2 + z^2 = (ell / 2)^2$.
  + Parametrize $gamma_A$ by $x = (ell / 2) cos theta$, $z = (ell / 2) sin theta$ and compute its total regulated length between the two cutoff endpoints at $z = epsilon$ (twice the integral from $z = epsilon$ to the turning point $z = ell / 2$) to obtain
    $
      S(rho_A) = frac(op("Length")(gamma_A), 4 G_N) = frac(L, 2 G_N) log(frac(ell, epsilon)) + O(epsilon^2 / ell^2).
    $
  + Substitute the Brown--Henneaux central charge $c = (3 L) / (2 G_N)$ (equivalently $c = (3 L) / (2 planck G_N)$ with $planck$ restored) to recover the universal logarithmic term of the vacuum entanglement entropy $S(rho_A) = (c / 3) log(ell / epsilon) + "const"$ for an interval on the infinite line in a $2$-dimensional CFT.
] <p9-mgr-exer-rt-ads3>
