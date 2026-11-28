#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Lorentzian Perturbative QFT, Algebraic QFT, and Quantum Anomalies <p8-note-lorentzian-aqft>

Whereas Euclidean constructive quantum field theory (#part-ref(<p11-qr-thm-os>, [Part XI, Extended Note 5])) can represent suitable bosonic fields by probability measures on distribution spaces, physical relativistic dynamics unfolds directly on four-dimensional Minkowski spacetime $MM^(1, 3) = (RR^4, eta)$, equipped here with signature $eta = op("diag")(+1, -1, -1, -1)$, d'Alembertian $square.stroked := partial_mu partial^mu = partial_t^2 - Delta$, and natural units ($planck = c = k_B = 1$). On $MM^(1, 3)$, hyperbolic PDE propagation (#part-ref(<de-pde-title>, [Part VIII, Chapter 4]); #part-ref(<de-extA-title>, [Part VIII, Extended Note 1])), tempered distribution theory (#part-ref(<cha-c06-def-tempered>, [Part VII, Chapter 6])), complex analytic continuation (#part-ref(<cha-c01>, [Part VII, Chapter 1])), operator algebras (#part-ref(<p6-note-modular-qinfo>, [Part VI, Extended Note 9])), and index-theoretic gauge geometry (#part-ref(<p9-ih-sec-index>, [Part IX, Extended Note 7])) interlock tightly. This note develops four core pillars of Lorentzian quantum field theory: *perturbative QFT, LSZ reduction, BPHZ/dimensional renormalization, and asymptotic freedom*; the *Wightman axioms, Reeh--Schlieder, PCT, and Spin--Statistics*; *Haag--Kastler algebraic QFT, Haag's theorem, and Bisognano--Wichmann / Unruh--Hawking thermality*; and *chiral, gauge, and 't Hooft quantum anomalies*.

== Lorentzian Perturbative QFT, LSZ Reduction, and Renormalization <p8-lqa-sec-pert-qft>

The basic building block of Lorentzian perturbation theory is the time-ordered Green function of the Klein--Gordon operator $square.stroked + m^2$ ($m > 0$). Because the symbol $-p^2 + m^2$ vanishes on the mass hyperboloid $p^2 := (p^0)^2 - |bold(p)|^2 = m^2$, inverting it in Fourier space (#part-ref(<cha-c05>, [Part VII, Chapter 5])) requires an explicit distributional boundary prescription.

#definition("Feynman propagator and free two-point Wightman distribution")[
  For mass $m > 0$ and $omega_(bold(p)) := sqrt(|bold(p)|^2 + m^2)$, the *Feynman propagator* $Delta_F in cal(S)'(RR^4)$ is the distributional limit
  $
    Delta_F(x) := lim_(epsilon -> 0^+) integral_(RR^4) (dif^4 p) / ((2 pi)^4) (i e^(-i p dot.c x)) / (p^2 - m^2 + i epsilon),
  $
  where $p dot.c x := p^0 x^0 - bold(p) dot.c bold(x)$. The positive-frequency *free two-point Wightman distribution* $W_2 in cal(S)'(RR^4)$ is defined on the upper mass shell $H_m^+ := { p in RR^(1, 3) : p^2 = m^2, p^0 > 0 }$ by
  $
    W_2(x) := integral_(RR^3) (dif^3 p) / ((2 pi)^3 2 omega_(bold(p))) e^(-i (omega_(bold(p)) x^0 - bold(p) dot.c bold(x))).
  $
] <p8-lqa-def-feynman-prop>

#proposition("Distributional properties and time-ordered representation of the Feynman propagator")[
  Let $phi_0$ be the free Hermitian Klein--Gordon field of mass $m > 0$ on bosonic Fock space with vacuum $Omega_0$, given by $phi_0(x) = integral (dif^3 p) / ((2 pi)^3 2 omega_(bold(p))) (a(bold(p)) e^(-i p dot.c x) + a^*(bold(p)) e^(i p dot.c x))$ with $[a(bold(p)), a^*(bold(q))] = (2 pi)^3 2 omega_(bold(p)) delta^3(bold(p) - bold(q))$. Then:
  + $Delta_F$ defines a well-posed tempered distribution in $cal(S)'(RR^4)$ satisfying the fundamental-solution equation $(square.stroked + m^2) Delta_F = -i delta_0$.
  + As a tempered distribution, $Delta_F$ coincides with the time-ordered vacuum expectation value:
    $
      Delta_F(x - y) = chevron.l Omega_0, T(phi_0(x) phi_0(y)) Omega_0 chevron.r = theta(x^0 - y^0) W_2(x - y) + theta(y^0 - x^0) W_2(y - x),
    $
    where $theta$ is the Heaviside step function.
   Continuing the positive- and negative-time branches with $x^0 = -i x_E^4$ gives the Euclidean Green function $C(x_E) = integral_(RR^4) (dif^4 p_E) / ((2 pi)^4) e^(i p_E dot.c x_E) / (p_E^2 + m^2)$ of $-Delta_E + m^2$.
] <p8-lqa-prop-feynman-prop>

#proof[
  For any Schwartz test function $f in cal(S)(RR^4)$ with Fourier transform $hat(f)(p) := integral e^(-i p dot.c x) f(x) dif^4 x$, pairing with the regularized kernel gives
  $
    chevron.l Delta_F^(epsilon), f chevron.r = integral_(RR^4) (dif^4 p) / ((2 pi)^4) (i hat(f)(p)) / (p^2 - m^2 + i epsilon).
  $
  Factor $p^2 - m^2 + i epsilon = (p^0 - omega_(bold(p), epsilon))(p^0 + omega_(bold(p), epsilon))$, where $omega_(bold(p), epsilon) := sqrt(omega_(bold(p))^2 - i epsilon) = omega_(bold(p)) - i epsilon / (2 omega_(bold(p))) + O(epsilon^2)$ lies strictly in the lower half-plane. Partial fractions yield
  $
    (1) / (p^2 - m^2 + i epsilon) = (1) / (2 omega_(bold(p), epsilon)) ((1) / (p^0 - omega_(bold(p), epsilon)) - (1) / (p^0 + omega_(bold(p), epsilon))).
  $
  Applying the Sokhotski--Plemelj identity $lim_(eta -> 0^+) (u plus.minus i eta)^(-1) = op("P.V.")(1 / u) minus.plus i pi delta(u)$ in $p^0$ (proved by integrating by parts with $ln(u plus.minus i eta)$ against $hat(f) in cal(S)$) yields a limit bounded by a Schwartz seminorm of $hat(f)$, hence $Delta_F in cal(S)'(RR^4)$. Applying $square.stroked + m^2$ multiplies the integrand by $-p^2 + m^2$, and by dominated convergence against $hat(f) in cal(S)(RR^4)$,
  $
    chevron.l (square.stroked + m^2) Delta_F, f chevron.r = lim_(epsilon -> 0^+) integral_(RR^4) (dif^4 p) / ((2 pi)^4) (i (-p^2 + m^2) hat(f)(p)) / (p^2 - m^2 + i epsilon) = -i integral_(RR^4) (dif^4 p) / ((2 pi)^4) hat(f)(p) = -i f(0).
  $
  For (2), evaluate the $p^0$-integral of $Delta_F^(epsilon)(x)$ for fixed $bold(p)$ and $x^0 != 0$ by Jordan's lemma. When $x^0 > 0$, $e^(-i p^0 x^0)$ decays in the lower half-plane $op("Im")(p^0) < 0$; closing clockwise encloses the single pole $p^0 = +omega_(bold(p), epsilon)$ with residue
  $
    (-2 pi i) / (2 pi) dot.c (i e^(-i omega_(bold(p), epsilon) x^0)) / (2 omega_(bold(p), epsilon)) = (e^(-i omega_(bold(p), epsilon) x^0)) / (2 omega_(bold(p), epsilon)) ->_(epsilon -> 0^+) (e^(-i omega_(bold(p)) x^0)) / (2 omega_(bold(p))).
  $
   The upper-half-plane pole for $x^0 < 0$ instead gives $e^(i omega_(bold(p)) x^0) / (2 omega_(bold(p)))$. In the spatial momentum representation these two expressions give the continuous-in-time kernel $e^(-i omega_(bold(p)) |x^0|) / (2 omega_(bold(p)))$. Pairing with spatial Schwartz functions and integrating in time justifies the two Heaviside terms as distributions, including across $x^0 = 0$. The Fock-space contraction in (2) gives $chevron.l Omega_0, phi_0(x) phi_0(y) Omega_0 chevron.r = W_2(x - y)$.
   For Euclidean time $tau = x_E^4 > 0$, continue $e^(-i omega_(bold(p)) x^0)$ in the lower half-plane to $x^0 = -i tau$. For $tau < 0$, continue $e^(i omega_(bold(p)) x^0)$ in the upper half-plane. The resulting Euclidean kernel $e^(-omega_(bold(p)) |tau|) / (2 omega_(bold(p)))$ has Euclidean time Fourier transform $1 / ((p_E^4)^2 + omega_(bold(p))^2)$, proving (3).
]

For an interacting theory with Lagrangian $cal(L) = frac(1, 2)(partial phi)^2 - frac(1, 2) m^2 phi^2 + cal(L)_"int"(phi)$, operator-level *Wick's theorem* expands any time-ordered product of free fields into normal-ordered products plus all pairwise Feynman contractions:
$
  T(phi_0(x_1) dots phi_0(x_n)) = :phi_0(x_1) dots phi_0(x_n): + sum_("contractions") :product_("uncontracted") phi_0(x_k): product_("pairs") Delta_F(x_a - x_b).
$
Taking the vacuum expectation value eliminates every term with uncontracted normal-ordered fields and recovers the Gaussian pairing formula (#part-ref(<p11-qr-thm-wick>, [Part XI, Extended Note 5])) with covariance $Delta_F$. Formally, the vacuum-normalized Gell-Mann--Low formula for $G^((n))(x_1, dots, x_n) := chevron.l Omega, T(phi(x_1) dots phi(x_n)) Omega chevron.r$ cancels vacuum bubbles, but still includes diagrams disconnected between groups of external legs. The connected functions $G_c^((n))$ are the cumulants of the full functions. LSZ reduction extracts the connected scattering amplitude from their external on-shell poles.

#theorem("Lehmann\u{2013}Symanzik\u{2013}Zimmermann (LSZ) reduction formula")[
   Assume a local Poincar#("\u{00E9}")-covariant theory with a vacuum, positive energy, and an isolated stable scalar one-particle mass shell $p^2 = m^2 > 0$ separated from the rest of the spectrum in a neighborhood of that shell. Let $phi$ be a Hermitian interpolating field with $chevron.l Omega, phi(0) | p chevron.r = sqrt(Z)$, $Z > 0$, in the relativistic delta normalization of @p8-lqa-prop-feynman-prop. Define $K_x := square.stroked_x + m^2$. For incoming and outgoing packets on that shell, the connected scattering matrix element has the distributional plane-wave kernel
   $
     chevron.l q_1, dots, q_s; "out" | p_1, dots, p_r; "in" chevron.r_c = (i / sqrt(Z))^(r + s) integral (product_(k = 1)^s dif^4 y_k e^(i q_k dot.c y_k) K_(y_k)) (product_(j = 1)^r dif^4 x_j e^(-i p_j dot.c x_j) K_(x_j)) G_c^((r + s))(y_1, dots, y_s, x_1, dots, x_r).
   $
   Here the connected scattering part excludes the identity and disconnected cluster contributions. Write $N = r+s$ and $k = (q_1, dots, q_s, -p_1, dots, -p_r)$, using $e^(i k dot.c x)$ in the transform of each argument. If $S_c$ denotes the connected kernel above, the momentum-space rule is
   $
     S_c = (-i / sqrt(Z))^N [ product_(a=1)^N (k_a^2-m^2) tilde(G)_c^((N))(k)]_"on shell".
   $
   The bracket extracts the simultaneous one-particle pole coefficient, with on-shell restriction understood through packets, not pointwise evaluation of singular distributions. Equivalently, if one amputates the full external pole factors $i Z / (k_a^2-m^2+i 0)$, the resulting kernel must be multiplied by $Z^(N / 2)$ to obtain $S_c$.
] <p8-lqa-thm-lsz>

#proof-sketch[
   For a smooth positive-frequency Klein--Gordon packet $f$, the formal equal-time Klein--Gordon pairing is
   $
     a_f(t) := i integral_(x^0 = t) dif^3 x (overline(f(x)) partial_0 phi(x) - (partial_0 overline(f(x))) phi(x)).
   $
   At times for which these sharp-time expressions are defined, differentiation and spatial integration by parts give $partial_t a_f(t) = i integral_(x^0=t) dif^3 x overline(f(x)) K_x phi(x)$. More generally the identity is tested against a smooth time cutoff. Bare sharp-time fields need not exist, and the bare pairing need not converge strongly: even for $phi = phi_m + phi_M$ of two free masses with $m < M < 2m$, the mass-$M$ component of $a_f(t)^* Omega$ retains its norm as it acquires the phase $e^(i (sqrt(|bold(p)|^2 + M^2) - omega_(bold(p))) t)$.
   In the rigorous scattering construction one uses Haag--Ruelle mass-shell isolation (smooth energy-momentum transfer filters or suitable time averages) and smooth packets with separated velocity supports within each scattering state; see Reed--Simon, Vol. III, Sec. XI.16. The asymptotic creation and annihilation operators carry the one-particle coefficient $sqrt(Z)$. Integrating the cutoff pairing gives the outgoing difference $a_f^("out") - a_f^("in")$ and the incoming difference $(a_g^("in"))^* - (a_g^("out"))^*$. Their signs are therefore both $+i$ after dividing by $sqrt(Z)$, with $overline(f)$ for an outgoing leg and $g$ for an incoming leg. Reducing the external insertions in the time-ordered product gives the packet version of the displayed formula, after separating the disconnected terms. In momentum space each $K_x$ supplies $-(k^2-m^2)$, while the K#("\u{00E4}")ll#("\u{00E9}")n--Lehmann representation gives the external pole $i Z / (k^2-m^2+i 0)$; together they give the stated residue normalization.
]

Loop diagrams in perturbative QFT exhibit ultraviolet (UV) divergences at large loop momenta; in position space this corresponds to extending products such as $Delta_F(x)^2$ across coincidence. For a connected graph $Gamma$ in $d$ dimensions, the superficial degree is $omega(Gamma) := d L(Gamma) - sum_(e) d_e + sum_(v) r_v$, with the edge sum over internal propagators of decay degree $d_e$ and $r_v$ the momentum degree of vertex $v$. For example, $d_e=2$ for scalar propagators, $d_e=1$ for Dirac propagators, and $omega(Gamma)=4-E_("ext")(Gamma)$ in four-dimensional $phi^4$ theory. Divergent subgraphs can occur even when $omega(Gamma)<0$; Zimmermann's forest formula accounts for their nesting and overlap.

#definition("Zimmermann\u{2013}BPHZ forest formula and dimensional regularization")[
  Let $Gamma$ be a 1PI Feynman graph with unrenormalized momentum-space integrand $I_Gamma(p, k)$. A *renormalization part* is a 1PI subgraph $gamma subset.eq Gamma$ with $omega(gamma) >= 0$. A *Zimmermann forest* $U in cal(F)(Gamma)$ is a (possibly empty) set of renormalization parts of $Gamma$ that is pairwise *non-overlapping*: for all $gamma_1, gamma_2 in U$, either $gamma_1 inter gamma_2 = emptyset$, $gamma_1 subset.eq gamma_2$, or $gamma_2 subset.eq gamma_1$. Let $t_gamma$ be the Taylor polynomial operator of degree $omega(gamma)$ in the external momenta of $gamma$ around a chosen subtraction point. The *BPHZ-renormalized integrand* is
  $
    R_Gamma := sum_(U in cal(F)(Gamma)) (product_(gamma in U) (-t_gamma)) I_Gamma,
  $
   where nested factors $gamma_1 subset.eq gamma_2$ act from innermost to outermost. Zimmermann's convergence theorem applies to Euclidean integrals with infrared-safe masses and subtraction conditions (for example, massive graphs with zero-momentum subtractions). The subtractions implement local counterterms. One cannot infer absolute convergence of Lorentzian boundary-value integrals or blindly subtract at exceptional momenta in a massless theory: the zero-momentum subtraction of a massless scalar bubble introduces an infrared-divergent $1 / (k_E^2)^2$ term.

   In *dimensional regularization*, loop measures are analytically continued to $d = 4 - 2 epsilon$ via $integral (dif^4 k) / (2 pi)^4 |-> mu^(2 epsilon) integral (dif^d k) / (2 pi)^d$ with $mu > 0$. Its Euclidean master formula for $Delta>0$ is
   $
     integral_(RR^d) (dif^d k_E) / ((2 pi)^d) ((k_E^2)^a) / ((k_E^2 + Delta)^b) = (1) / ((4 pi)^(d / 2)) (Gamma(a + d / 2) Gamma(b - a - d / 2)) / (Gamma(d / 2) Gamma(b)) Delta^(a + d / 2 - b).
   $
   This holds first in the radial convergence range $op("Re")(a+d/2)>0$ and $op("Re")(b-a-d/2)>0$, then by meromorphic continuation. In infrared-safe kinematics, UV poles up to order $L$ at $L$ loops are removed by local counterterms in $op("MS")$ or $overline(op("MS"))$. Dimensional regularization is compatible with gauge identities in standard anomaly-free vectorlike theories; chiral prescriptions for $gamma_5$ can require finite symmetry-restoring counterterms in anomaly-free theories and cannot remove a genuine anomaly.
] <p8-lqa-def-bphz>

#theorem("Callan\u{2013}Symanzik renormalization group equation")[
  In a massless renormalizable QFT regulated in $d = 4 - 2 epsilon$ dimensions with bare coupling $g_0 = mu^(c epsilon) Z_g(g, epsilon) g$ and bare field $phi_0 = Z_phi^(1 / 2)(g, epsilon) phi_R$, the bare $n$-point functions $G_0^((n)) = Z_phi^(n / 2) G_R^((n))$ are independent of the artificial renormalization scale $mu$ at fixed $(g_0, epsilon)$. Consequently, the renormalized Green's functions obey the *Callan--Symanzik PDE*
  $
    (mu (partial) / (partial mu) + beta(g) (partial) / (partial g) + n gamma(g)) G_R^((n))(p_1, dots, p_n; g, mu) = 0,
  $
  where the *beta function* and *field anomalous dimension* are $beta(g) := mu (dif g) / (dif mu)|_(g_0, epsilon)$ and $gamma(g) := frac(1, 2) mu (dif ln Z_phi) / (dif mu)|_(g_0, epsilon)$. Under uniform momentum rescaling $p_j |-> s p_j$ ($s > 0$) of a Green's function of canonical mass dimension $D_n$,
  $
    G_R^((n))(s p_1, dots, s p_n; g, mu) = s^(D_n) G_R^((n))(p_1, dots, p_n; overline(g)(s), mu) exp(-n integral_1^s (gamma(overline(g)(u))) / (u) dif u),
  $
  where the *running coupling* $overline(g)(s)$ solves the ODE $s (dif overline(g)) / (dif s) = beta(overline(g))$ with $overline(g)(1) = g$.
] <p8-lqa-thm-cs>

#proof[
  Applying $mu (dif) / (dif mu)|_(g_0, epsilon)$ to $G_0^((n))(p; g_0, epsilon) = Z_phi(g, epsilon)^(n / 2) G_R^((n))(p; g, mu, epsilon)$ gives
  $
    0 = Z_phi^(n / 2) ((n) / (2) (mu (dif ln Z_phi) / (dif mu)) G_R^((n)) + mu (partial G_R^((n))) / (partial mu) + (mu (dif g) / (dif mu)) (partial G_R^((n))) / (partial g)).
  $
  Dividing by $Z_phi^(n / 2)$ and taking $epsilon -> 0$ yields the Callan--Symanzik PDE (with finite limits $beta(g)$ and $gamma(g)$ guaranteed by renormalizability). By canonical dimensional analysis, $G_R^((n))(s p; g, mu) = s^(D_n) G_R^((n))(p; g, mu / s)$, so $(s partial_s + mu partial_mu - D_n) G_R^((n))(s p; g, mu) = 0$. Eliminating $mu partial_mu$ via the Callan--Symanzik PDE yields
  $
    (s (partial) / (partial s) - beta(g) (partial) / (partial g) - D_n + n gamma(g)) G_R^((n))(s p; g, mu) = 0.
  $
   Characteristics of this last PDE obey $dif g / dif ln s = -beta(g)$. Transporting backward from the final coupling $g$ to $s=1$ gives the initial coupling $overline(g)(s)$ and the stated exponential. For a massive theory at fixed bare parameters the RG differential also acts on the running mass; using the massless equation at large nonexceptional Euclidean momenta is a leading-power approximation, not an exact massive identity.
]

#theorem("One-loop non-Abelian Yang\u{2013}Mills beta function and asymptotic freedom")[
  Consider four-dimensional Yang--Mills theory (#part-ref(<dg-extE-sec-principal>, [Part IX, Extended Note 5])) with compact simple gauge group $G$, adjoint quadratic Casimir $C_A$ ($f^(a c d) f^(b c d) = C_A delta^(a b)$; $C_A = N$ for $op("SU")(N)$), and $n_f$ massless Dirac fermions in a representation $R$ with Dynkin index $T_F$ ($op("Tr")(T_R^a T_R^b) = T_F delta^(a b)$; $T_F = 1 / 2$ for the fundamental of $op("SU")(N)$). Then the one-loop beta function is
  $
    beta(g) = -(g^3) / (16 pi^2) ((11) / (3) C_A - (4) / (3) T_F n_f) + O(g^5).
  $
  Whenever $b_0 := frac(11, 3) C_A - frac(4, 3) T_F n_f > 0$ (for QCD with $op("SU")(3)$ and fundamental quarks, $n_f <= 16$), the one-loop running coupling obeys
  $
    g(mu)^2 = (g(mu_0)^2) / (1 + (b_0 g(mu_0)^2) / (8 pi^2) ln(mu / mu_0)) = (8 pi^2) / (b_0 ln(mu / Lambda_("YM"))) -> 0 quad (mu -> +infinity),
  $
  where $Lambda_("YM") := mu_0 exp(-8 pi^2 / (b_0 g(mu_0)^2))$ is the dynamically generated infrared scale (*asymptotic freedom*, Gross--Wilczek and Politzer, 1973).
] <p8-lqa-thm-ym-beta>

#proof-sketch[
   Work in background-field gauge (Peskin--Schroeder, Sec. 16.6), so that $Z_g Z_A^(1 / 2) = 1$ for the canonically normalized background field. For the heat-kernel computation use the connection normalization, in which the classical gauge action is $1 / (4 g^2) integral F_(mu nu)^a F_(mu nu)^a dif^4 x$. Write $F_(mu nu)^H = F_(mu nu)^a T^a$ in a Hermitian generator convention and choose $[D_mu,D_nu] = i F_(mu nu)^H$. The one-loop action is
   $
     Gamma_E^((1)) = frac(1,2) op("Tr") ln Delta_1 - op("Tr") ln Delta_0 - frac(1,2) n_f op("Tr") ln Delta_(1/2),
   $
   with vector operator $(Delta_1)_(mu nu) = -D_rho D_rho delta_(mu nu) - 2 i F_(mu nu)^H$, adjoint ghost operator $Delta_0 = -D_rho D_rho$, and squared Euclidean Dirac operator $Delta_(1/2) = -D_rho D_rho - frac(i,2) gamma^mu gamma^nu F_(mu nu)^H$ in $R$. In the flat-space pole calculation, the integrated heat coefficient for $Delta = -D_rho D_rho + E$ is $(16 pi^2)^(-1) integral op("tr")(frac(1,12) [D_mu,D_nu] [D_mu,D_nu] + frac(1,2) E^2) dif^4 x$ (up to total derivatives). Measured against $F_(mu nu)^a F_(mu nu)^a$, and including the determinant weights, it gives:
   - *Vector and ghost:* $-C_A / 12$ from the orbital term and $+C_A$ from the vector spin term. In the latter, the vector trace pairs $E_(mu nu)$ with $E_(nu mu)$, so the curvature antisymmetry changes the sign of the squared factor $-2 i$.
   - *Dirac fermions:* The orbital and spin terms before the fermion weight are $-T_F / 3$ and $+T_F$ per flavor; the spin term follows from the trace of four Euclidean gamma matrices. The weight $-1/2$ gives $-T_F / 3$ per flavor.
   The trace log contributes the negative of the heat coefficient to the pole, since $op("Tr") ln Delta$ has the proper-time representation $-integral (dif t / t) op("Tr") e^(-t Delta)$ up to subtractions. Thus the gauge counterterm is positive $b_0 / (4 dot.c 16 pi^2 epsilon)$ times $integral F_(mu nu)^a F_(mu nu)^a dif^4 x$, and $Z_A = 1 + b_0 g^2 / (16 pi^2 epsilon) + O(g^4)$. Differentiating $g_0 = mu^epsilon Z_A^(-1/2) g$ gives $beta(g) = -epsilon g - b_0 g^3 / (16 pi^2) + O(g^5)$ before taking $epsilon -> 0$. Integrating the four-dimensional one-loop equation yields the stated running.
]

#key-idea[
   The orbital contribution screens, while the gluon spin interaction antiscreens: $frac(11,3) C_A = 4 C_A - frac(1,3) C_A$. For $b_0>0$ the ultraviolet running makes short-distance perturbation theory useful in its weak-coupling regime and generates an RG scale by dimensional transmutation. It does not prove convergence of the perturbation series or determine the infrared phase.
] <p8-lqa-key-af>

== Wightman Axioms, Reeh--Schlieder, PCT, and Spin--Statistics <p8-lqa-sec-wightman>

Perturbative Feynman expansions are typically asymptotic rather than convergent. To establish model-independent structural theorems of relativistic quantum fields, Wightman (1956) formulated nonperturbative QFT in terms of operator-valued tempered distributions on $MM^(1, 3)$.

#definition("Wightman axioms for Poincar\u{00E9}-covariant QFT")[
  A *Wightman quantum field theory* consists of a separable Hilbert space $cal(H)$, a strongly continuous unitary representation $U(a, A)$ of the universal cover $cal(P)_+^arrow.t = RR^(1, 3) times.r op("SL")(2, CC)$ of the proper orthochronous Poincar#("\u{00E9}") group (#part-ref(<p9-ih-sec-wigner>, [Part IX, Extended Note 7])), a unit *vacuum vector* $Omega in cal(H)$, a dense invariant domain $cal(D) subset.eq cal(H)$ containing $Omega$, and a finite collection of *operator-valued tempered distributions* $phi_alpha : cal(S)(RR^4) -> op("End")(cal(D))$ satisfying:
  + *(Spectral condition and vacuum uniqueness)* By Stone's theorem, $U(a, I) = exp(i P dot.c a)$ where the joint energy-momentum spectral measure $E_P$ is supported in the closed forward light cone $overline(V)_+ := { p in RR^(1, 3) : p^2 >= 0, p^0 >= 0 }$. In momentum space, setting $tilde(phi)_alpha(p) := integral e^(-i p dot.c x) phi_alpha(x) dif^4 x$, every state $tilde(phi)_alpha(p) Omega$ satisfies $op("supp")(tilde(phi)_alpha(dot.c) Omega) subset.eq overline(V)_+$. The subspace of translation-invariant vectors is one-dimensional, spanned by $Omega$.
  + *(Temperedness and adjoints)* For all $psi_1, psi_2 in cal(D)$, $f |-> chevron.l psi_1, phi_alpha(f) psi_2 chevron.r$ belongs to $cal(S)'(RR^4)$, and the adjoint field $phi_alpha^*(f) := phi_alpha(overline(f))^*|_(cal(D))$ also preserves $cal(D)$.
  + *(Poincar#("\u{00E9}") covariance)* $U(a, A) cal(D) subset.eq cal(D)$ and, for a finite-dimensional representation $S$ of $op("SL")(2, CC)$ with covering map $Lambda : op("SL")(2, CC) -> cal(L)_+^arrow.t$,
    $
      U(a, A) phi_alpha(f) U(a, A)^(-1) = sum_beta S_(alpha beta)(A^(-1)) phi_beta(f_(a, A)), quad f_(a, A)(x) := f(Lambda(A)^(-1)(x - a)).
    $
   + *(Spacelike microcausality)* Assign each field and its adjoint a fixed Bose/Fermi degree $f_alpha in {0,1}$. If the supports of $f$ and $g$ are spacelike separated, the graded commutator of $phi_alpha(f)$ and $phi_beta(g)$ vanishes on $cal(D)$: their exchange sign is $(-1)^(f_alpha f_beta)$. The condition includes pairs involving adjoint fields.
   + *(Cyclicity of the vacuum)* The unital polynomial algebra $cal(P)(MM^(1, 3))$ generated by ${ phi_alpha(f), phi_alpha^*(f) : f in cal(S)(RR^4) }$ applied to $Omega$ spans a dense subspace $cal(D)_0 subset.eq cal(H)$.
] <p8-lqa-def-wightman>

The *Wightman reconstruction theorem* recovers the cyclic vacuum representation up to unitary equivalence from the normalized joint vacuum distributions of all field and adjoint words. These obey covariance, the spectral condition, graded locality, positivity for sums of polynomial words, and clustering for a unique vacuum. For example, $W_n(x_1, dots, x_n) := chevron.l Omega, phi_(alpha_1)(x_1) dots phi_(alpha_n)(x_n) Omega chevron.r$. Continuing to ordered imaginary times gives the Euclidean Schwinger functions (see #part-ref(<p11-qr-thm-os>, [Part XI, Extended Note 5])). The spectral condition and global cyclicity imply the density of vectors generated from the vacuum even in arbitrarily small open regions.

#theorem("Reeh\u{2013}Schlieder theorem (1961)")[
   Let $cal(O) subset.eq MM^(1, 3)$ be nonempty and open. Let $cal(P)(cal(O))$ be the unital polynomial algebra generated by fields and adjoints smeared with compactly supported smooth functions in $cal(O)$. Then:
   + *(Cyclicity)* $overline(cal(P)(cal(O)) Omega) = cal(H)$.
   + *(Separating property)* If the causal complement $cal(O)' := { y : (y - x)^2 < 0 " for all " x in cal(O) }$ has nonempty interior, a bounded operator localized in $cal(O)$ that commutes or graded-commutes with the complementary polynomials, preserving the domains required for these relations, is zero if it annihilates $Omega$. For a closable operator the conclusion is that it vanishes on its domain, provided that domain contains the complementary polynomial vectors and the same commutation relations hold.
] <p8-lqa-thm-reeh-schlieder>

#proof[
   Consider a single Hermitian scalar for notation; mixed words in fields and adjoints work the same way. Suppose $psi$ is orthogonal to $cal(P)(cal(O)) Omega$. Choose a ball $cal(O)_0$ with closure compactly contained in $cal(O)$ and smear the fields with $f_j in C_c^infinity(cal(O)_0)$. Write $f_j^((a_j))(x)=f_j(x-a_j)$, $xi_1=a_1$, and $xi_j=a_j-a_(j-1)$ for $j>1$. The translated vacuum amplitude is
   $
     G(xi_1,dots,xi_n) := chevron.l psi, U(xi_1) phi(f_1) U(xi_2) phi(f_2) dots U(xi_n) phi(f_n) Omega chevron.r.
   $
   The spectral condition gives forward-cone support in each Fourier variable (using $e^(-i p dot.c xi_j)$ in the transform). To see this first for $psi in cal(D)$, keep the other translations real and move the factors to the left of $U(xi_j)$ to the first vector as adjoints: the dependence on $xi_j$ is then a matrix element of the translation spectral measure. These one-variable support statements give support in the product of closed forward cones for the joint Fourier transform. For arbitrary $psi$, approximate it in Hilbert norm by vectors in $cal(D)$: the norm squared of a translated field word on $Omega$ is a smeared $2n$-point vacuum distribution with polynomial seminorm bounds in the translations. Thus the amplitudes converge as tempered distributions and the support statement persists.
   Fourier--Laplace continuation in the imaginary forward cones now gives a holomorphic function with boundary value $G$. For $xi_1,dots,xi_n$ sufficiently small the supports of all translated $f_j$ remain in $cal(O)$, so this boundary distribution vanishes on an open set. Applying edge-of-the-wedge uniqueness to the zero function on the opposite tube makes the amplitude vanish on the whole forward tube and hence on its real boundary. This argument uses real translated field products and distributional continuation, not unbounded field operators applied directly to complex-translated vectors.
   A finite partition of unity decomposes a compactly supported test function into translates of test functions supported in $cal(O)_0$. Density of compactly supported tests in $cal(S)$ and tempered continuity give vanishing for every vacuum field word. Global vacuum cyclicity then gives $psi=0$.

   For separation, choose a nonempty open ball $cal(O)_1$ inside $cal(O)'$. If $A Omega=0$, commuting $A$ past each complementary monomial $B$ gives $A B Omega=0$, with the appropriate grading sign. These vectors are dense by cyclicity. A bounded $A$ is therefore zero, and for a closable $A$ its graph closure contains all pairs $(v,0)$, so $A$ vanishes on its domain.
]

The same forward-tube analyticity yields two of the deepest symmetries of relativistic physics: *PCT invariance* and the *Spin--Statistics connection*. Write Wightman distributions in difference variables $xi_k := x_(k + 1) - x_k$ ($k = 1, dots, n - 1$). Because $phi(x_k) = U(x_k) phi(0) U(x_k)^(-1)$ and $U(a) Omega = Omega$, the distribution
$
  cal(W)_n(xi_1, dots, xi_(n - 1)) := chevron.l Omega, phi(0) U(xi_1) phi(0) dots U(xi_(n - 1)) phi(0) Omega chevron.r
$
is the distributional boundary value of a holomorphic function on the forward tube $T_(n - 1) := (RR^4 + i V_+)^(n - 1)$. By the *Bargmann--Hall--Wightman (BHW) theorem*, $cal(W)_n$ extends uniquely to a single-valued $cal(L)_+(CC)$-covariant holomorphic function on the *extended tube* $T'_(n - 1) := union.big_(Lambda in cal(L)_+(CC)) Lambda T_(n - 1)$, where $cal(L)_+(CC) = op("SO")(1, 3; CC)_0$ is the connected complex proper Lorentz group. Crucially, while total spacetime inversion $-I_4 in.not cal(L)_+^arrow.t$, it *does* lie in $cal(L)_+(CC)$ (combining a complex boost by rapidity $i pi$ in the $(x^0, x^1)$-plane with a spatial rotation by $pi$ in the $(x^2, x^3)$-plane). Moreover, by *Jost's theorem*, $T'_(n - 1)$ contains an open set of real configurations --- the *Jost points* $(xi_1, dots, xi_(n - 1)) in RR^(4(n - 1))$ for which every nontrivial convex combination $sum_(k = 1)^(n - 1) lambda_k xi_k$ ($lambda_k >= 0$) is strictly spacelike.

#theorem("Jost\u{2013}PCT theorem (1957)")[
   Assume the Wightman hypotheses with weak local commutativity of the vacuum distributions at real Jost points; full graded locality implies this condition. For an irreducible Lorentz field in the spinor-index convention $(2 j_1,2 j_2)$, let $f_alpha$ be $0$ when $2(j_1+j_2)$ is even and $1$ when it is odd. In a fixed common fermion-phase convention there is a unique antiunitary $Theta$ fixing $Omega$ and implementing
   $
     Theta phi_alpha(x) Theta^(-1) = (-1)^(2 j_2) i^(f_alpha) phi_alpha^*(-x)
   $
   on the polynomial domain, in the distributional sense. One may instead choose $-i$ consistently for the odd fields (composition with fermion parity). For a Hermitian scalar, $Theta phi(x) Theta^(-1) = phi(-x)$.
] <p8-lqa-thm-pct>

#proof-sketch[
  We show the mechanism for a Hermitian scalar field (Streater--Wightman, Theorem 4-6 treats general spin $(j_1, j_2)$). Because $-I_4 in cal(L)_+(CC)$, BHW analytic continuation on $T'_(n - 1)$ yields $cal(W)_n(zeta_1, dots, zeta_(n - 1)) = cal(W)_n(-zeta_1, dots, -zeta_(n - 1))$, i.e., $W_n(z_1, dots, z_n) = W_n(-z_1, dots, -z_n)$ on the extended tube. At any real Jost point $(x_1, dots, x_n)$, all differences $x_j - x_k$ ($j != k$) are spacelike, so weak local commutativity permits reversing the operator order: $W_n(x_1, dots, x_n) = W_n(x_n, dots, x_1)$. Combining both identities gives $W_n(x_1, dots, x_n) = W_n(-x_n, dots, -x_1)$ on the open real Jost region, hence everywhere on $T'_(n - 1)$ by the identity theorem for holomorphic functions, and thus on the real boundary as tempered distributions. Since $overline(W_n(x_1, dots, x_n)) = chevron.l phi(x_1) dots phi(x_n) Omega, Omega chevron.r = W_n(x_n, dots, x_1)$, we obtain
  $
    chevron.l Omega, phi(-x_1) dots phi(-x_n) Omega chevron.r = overline(chevron.l Omega\, phi(x_1) dots phi(x_n) Omega chevron.r).
  $
   Defining $Theta(phi(f_1) dots phi(f_n) Omega) := phi(tilde(f)_1) dots phi(tilde(f)_n) Omega$ with $tilde(f)(x) := overline(f(-x))$ therefore preserves inner products conjugate-linearly on the dense polynomial domain and extends uniquely to the antiunitary implementing the scalar transformation. For general spin, the complex lift $(+I_2,-I_2)$ of $-I_4$ contributes $(-1)^(2 j_2)$ per field. In a nonzero vacuum word the number $F$ of odd fields is even; the sign of graded order reversal is $(-1)^(F(F-1)/2)=i^F$. Weak local commutativity is this signed reversal relation at Jost points. Factoring the sign by field yields the stated phase (Greenberg, *Why is CPT fundamental?*, Sec. 5, Eq. (26)).
]

#theorem("Spin\u{2013}Statistics theorem (Pauli, L\u{00FC}ders\u{2013}Zumino, Burgoyne)")[
  Let $phi$ be a Wightman field transforming in the irreducible $(j_1, j_2)$ representation of $op("SL")(2, CC)$. If $phi$ has integer spin ($j_1 + j_2 in ZZ$) and obeys spacelike anticommutativity (${phi_alpha(x), phi_beta^*(y)} = 0$ for $(x - y)^2 < 0$), or has half-integer spin ($j_1 + j_2 in ZZ + frac(1, 2)$) and obeys spacelike commutativity ($[phi_alpha(x), phi_beta^*(y)] = 0$ for $(x - y)^2 < 0$), then $phi(f) Omega = 0$ for all $f in cal(S)(RR^4)$ and consequently $phi = 0$ identically.
] <p8-lqa-thm-spin-stat>

#proof[
  Define the two-point distributions $F_(alpha beta)(y - x) := chevron.l Omega, phi_alpha(x) phi_beta^*(y) Omega chevron.r$ and $G_(beta alpha)(x - y) := chevron.l Omega, phi_beta^*(y) phi_alpha(x) Omega chevron.r$. By the BHW theorem, both extend to $cal(L)_+(CC)$-covariant holomorphic functions on the extended tube $T'_1$, whose real slice contains all spacelike vectors $xi in RR^(1, 3)$ ($xi^2 < 0$).

  The complexification of $op("SL")(2, CC)$ is $op("SL")(2, CC)_L times op("SL")(2, CC)_R$, where a spacetime vector $X = x^mu sigma_mu$ transforms by $X |-> A X B^T$. The element $(A, B) = (+I_2, -I_2) in op("SL")(2, CC)_L times op("SL")(2, CC)_R$ (note $det(-I_2) = +1$) implements total inversion $X |-> -X$, i.e., $Lambda(A, B) = -I_4 in cal(L)_+(CC)$. On the irreducible $(j_1, j_2)$ representation, $(+I_2, -I_2)$ acts by the scalar $(-1)^(2 j_2)$, while on the conjugate field $phi^*$ (which transforms in $(j_2, j_1)$) it acts by $(-1)^(2 j_1)$. Hence the bilinear two-point function transforms under $-I_4$ as
  $
    G_(beta alpha)(-zeta) = (-1)^(2(j_1 + j_2)) G_(beta alpha)(zeta) quad (zeta in T'_1).
  $
  Now suppose $phi$ obeys the *wrong* statistics: $phi_alpha(x) phi_beta^*(y) + (-1)^(2(j_1 + j_2)) phi_beta^*(y) phi_alpha(x) = 0$ for $(x - y)^2 < 0$ (anticommutator for integer spin, commutator for half-integer spin). Taking the vacuum expectation value at spacelike $xi = y - x$ yields
  $
    0 = F_(alpha beta)(xi) + (-1)^(2(j_1 + j_2)) G_(beta alpha)(-xi) = F_(alpha beta)(xi) + G_(beta alpha)(xi).
  $
   Since spacelike points form an open real subset of $T'_1$, uniqueness of analytic continuation forces $F_(alpha beta)(zeta) + G_(beta alpha)(zeta) = 0$ there and hence on the whole extended tube. Taking forward-tube distributional boundary values gives $F_(alpha beta)(y-x) + G_(beta alpha)(y-x) = 0$. In this last formula $G_(beta alpha)(y-x)$ is the vacuum matrix element of $phi_beta^*(x) phi_alpha(y)$. Pairing the diagonal identity with $overline(f(x)) f(y)$ therefore gives
   $
     ||phi_alpha^*(f) Omega||^2 + ||phi_alpha(f) Omega||^2 = 0.
   $
   Thus $phi_alpha(f) Omega=0$ for all Schwartz tests. For compactly supported $f$, use locality and the separating part of @p8-lqa-thm-reeh-schlieder on a bounded region containing its support. The smeared field is closable because its adjoint is defined on $cal(D)$; thus it vanishes there. Schwartz density and temperedness extend the result to all Schwartz tests.
]

== Haag--Kastler Algebraic QFT, Haag's Theorem, and Bisognano--Wichmann <p8-lqa-sec-aqft>

Under the usual equivalence-theorem hypotheses, perturbatively invertible local changes of field variables (with consistently transformed observables and one-particle normalization) leave the scattering matrix unchanged. Haag and Kastler (1964) axiomatized QFT directly as a covariant net of bounded local observable algebras, without choosing interpolating fields.

#definition("Haag\u{2013}Kastler axioms for algebraic quantum field theory (AQFT)")[
  A *Haag--Kastler net* on $MM^(1, 3)$ assigns to every open bounded region (in particular, every causal double cone) $cal(O) subset.eq MM^(1, 3)$ a von Neumann algebra $cal(A)(cal(O)) subset.eq cal(B)(cal(H))$ (#part-ref(<p6-note-modular-qinfo>, [Part VI, Extended Note 9])) on a Hilbert space $cal(H)$, satisfying:
  + *(Isotony)* $cal(O)_1 subset.eq cal(O)_2 => cal(A)(cal(O)_1) subset.eq cal(A)(cal(O)_2)$ (generating the quasilocal $C^*$-algebra $cal(A) := overline(union.big_(cal(O)) cal(A)(cal(O)))^(||dot.c||)$).
  + *(Einstein causality / locality)* If $cal(O)_1 subset.eq cal(O)_2'$ (spacelike separated), then $cal(A)(cal(O)_1) subset.eq cal(A)(cal(O)_2)'$.
   + *(Poincar#("\u{00E9}") covariance)* There is a strongly continuous unitary representation $U(a,A)$ of the covering group $cal(P)_+^arrow.t$ such that $U(a,A) cal(A)(cal(O)) U(a,A)^(-1) = cal(A)(Lambda(A) cal(O)+a)$.
   + *(Spectrum condition and vacuum)* $op("supp")(E_P) subset.eq overline(V)_+$, and there is a unique (up to phase) $U$-invariant unit vector $Omega in cal(H)$ with $overline(cal(A) Omega) = cal(H)$. Global cyclicity alone does not replace a local cyclicity or weak additivity hypothesis in an abstract-net proof of Reeh--Schlieder.
   + *(Time-slice axiom / primitive causality)* For an unbounded open region $cal(O)$ use the von Neumann algebra generated by the algebras of bounded subregions. If $cal(O) subset.eq cal(O)_1$ contains a neighborhood in the globally hyperbolic region $cal(O)_1$ of a Cauchy surface for $cal(O)_1$, require $cal(A)(cal(O)) = cal(A)(cal(O)_1)$ (for instance, for a time slab around a Minkowski Cauchy surface).
] <p8-lqa-def-haag-kastler>

In finite-dimensional quantum mechanics, the Stone--von Neumann theorem guarantees that all irreducible representations of the canonical commutation relations (CCR) are unitarily equivalent (#part-ref(<p6-qms-sec-stone-vn>, [Part VI, Extended Note 11])). In QFT, infinitely many degrees of freedom shatter this uniqueness and rule out the naive *interaction picture* in infinite spatial volume.

#theorem("Haag\u{2013}Hall\u{2013}Wightman theorem (non-existence of the interaction picture)")[
   Let $(cal(H)_j,U_j,Omega_j,phi_j)$, $j=1,2$, be two Poincar#("\u{00E9}")-covariant Hermitian scalar Wightman theories for which the sharp time-zero restriction exists on the field polynomial domain and induces the equal-time vacuum two-point distribution. Let $phi_1$ be a free scalar field of mass $m>0$. Suppose a unitary $V: cal(H)_1 -> cal(H)_2$ intertwines the sharp time-zero fields and spatial translations:
   $
     V phi_1(0,f) V^(-1) = phi_2(0,f), quad V U_1((0,bold(a)),I) V^(-1) = U_2((0,bold(a)),I),
   $
   for spatial tests $f$ and translations $bold(a)$. Then $V Omega_1 = c Omega_2$ with $|c|=1$, the two-point Wightman distributions coincide, and $phi_2$ is free of mass $m$ by the Jost--Schroer theorem. In particular an equal-time field intertwiner satisfying this spatial covariance cannot identify a free field with a nontrivially interacting field.
] <p8-lqa-thm-haag>

#proof[
  We prove vacuum coincidence, full two-point equality, and the Klein--Gordon equation $(square.stroked + m^2) phi_2 = 0$, invoking the Jost--Schroer theorem (Streater--Wightman, Theorem 4-15) only for the final deduction that a scalar Wightman field with free two-point function is free.

  *Step 1 (Uniqueness of spatially translation-invariant vectors).* Consider the joint spectral projection $E_(P_2)$ of the energy-momentum operator $P_2 = (H_2, bold(P)_2)$ on $cal(H)_2$. Any vector $v in ker(bold(P)_2)$ has spectral support inside the half-line $L := { (p^0, bold(0)) : p^0 >= 0 } subset.eq overline(V)_+$. Let $L_+ := L without {0}$. Under one-parameter Lorentz boosts $Lambda_1(s)$ along the $x^1$-axis, the images $Lambda_1(s)(L_+)$ ($s in RR$) are pairwise disjoint, so the spectral projections $Q_s := E_(P_2)(Lambda_1(s)(L_+))$ are mutually orthogonal. By Lorentz covariance, $Q_s = U_2(Lambda_1(s)) Q_0 U_2(Lambda_1(s))^(-1)$ all have identical rank. Since $cal(H)_2$ is separable, an uncountable family of nonzero mutually orthogonal projections cannot exist; hence $Q_0 = E_(P_2)(L_+) = 0$ and $ker(bold(P)_2) = ker(P_2) = CC dot.c Omega_2$.

  *Step 2 (Vacuum coincidence and equal-time matching).* Because $V$ intertwines spatial translations $U_2(0, bold(a)) = V U_1(0, bold(a)) V^(-1)$ and $U_1(0, bold(a)) Omega_1 = Omega_1$, the unit vector $V Omega_1$ belongs to $ker(bold(P)_2) = CC dot.c Omega_2$, so $V Omega_1 = c Omega_2$ with $|c| = 1$. Therefore, for all spatial test functions $f, g in cal(S)(RR^3)$,
  $
    chevron.l Omega_2, phi_2(0, f) phi_2(0, g) Omega_2 chevron.r = chevron.l V Omega_1, V phi_1(0, f) phi_1(0, g) V^(-1) V Omega_1 chevron.r = chevron.l Omega_1, phi_1(0, f) phi_1(0, g) Omega_1 chevron.r,
  $
  so $W_2^((2))(0, bold(x)) = W_2^((1))(0, bold(x))$ for all $bold(x) != 0$.

  *Step 3 (Analytic continuation and triviality).* Every equal-time separation $(0, bold(x))$ with $bold(x) != 0$ is strictly spacelike, hence lies in the real Jost set of the extended tube $T'_1$, and the union of the Lorentz orbits of all those equal-time separations is the entire open spacelike region. By Lorentz invariance and BHW analytic continuation, $W_2^((2))(zeta) = W_2^((1))(zeta)$ on all of $T'_1$, hence as tempered distributions on all of $MM^(1, 3)$. Since $phi_1$ is a free field of mass $m$, $(square.stroked + m^2) W_2^((2)) = (square.stroked + m^2) W_2^((1)) = 0$. Writing $psi_f := (square.stroked + m^2) phi_2(f) Omega_2 = phi_2((square.stroked + m^2) f) Omega_2$, we obtain
  $
    ||psi_f||^2 = chevron.l W_2^((2)), ((square.stroked + m^2) overline(f)) times.o ((square.stroked + m^2) f) chevron.r = 0,
  $
  so $(square.stroked + m^2) phi_2(f) Omega_2 = 0$ for all $f in cal(S)(RR^4)$. By the separating property of Reeh--Schlieder (@p8-lqa-thm-reeh-schlieder), $(square.stroked + m^2) phi_2 = 0$ as an operator; by the Jost--Schroer theorem, $phi_2$ is a free field.
]

The deepest bridge between Lorentzian spacetime geometry and operator-algebraic modular theory (#part-ref(<p6-mq-thm-tomita-takesaki>, [Part VI, Extended Note 9])) arises on the *right Rindler wedge*
$
  W_R := { x = (x^0, x^1, x^2, x^3) in MM^(1, 3) : x^1 > |x^0| },
$
whose causal complement is the left wedge $W_L = W_R' = { x : x^1 < -|x^0| }$. Let $Lambda_1(s)$ ($s in RR$) denote the one-parameter group of Lorentz boosts preserving $W_R$,
$
  Lambda_1(s)(x^0, x^1, x^2, x^3) := (x^0 cosh s + x^1 sinh s, x^0 sinh s + x^1 cosh s, x^2, x^3),
$
represented by $U(Lambda_1(s)) = exp(i s K_1)$ with self-adjoint $K_1$. For the scalar Wightman net below, the operator-domain version of Reeh--Schlieder gives a cyclic and separating vacuum for $cal(A)(W_R)$. Tomita--Takesaki theory (#part-ref(<p6-mq-def-tomita>, [Part VI, Extended Note 9])) defines $S=J Delta^(1/2)$ as the closure of the antilinear map $A Omega |-> A^* Omega$ on $cal(A)(W_R) Omega$.

#theorem("Bisognano\u{2013}Wichmann theorem (1975)")[
   Let $cal(A)(cal(O))$ be the local von Neumann net generated by a Hermitian scalar Wightman field, with the domain and affiliation hypotheses of the scalar Bisognano--Wichmann theorem. Let $(Delta,J)$ be the modular operator and conjugation of $(cal(A)(W_R),Omega)$. (For graded field algebras the corresponding conjugation and duality include a statistics twist.)
  + *(Geometric modular flow)* The modular operator is $Delta = exp(-2 pi K_1)$, so for every $t in RR$,
    $
      Delta^(i t) = exp(-2 pi i t K_1) = U(Lambda_1(-2 pi t))
    $
    (equivalently $Delta^(i t) = U(tilde(Lambda)_1(2 pi t))$ under the reversed boost parameterization $tilde(Lambda)_1(s) := Lambda_1(-s)$).
  + *(Geometric modular conjugation)* $J = U(R_1(pi)) Theta$, where $Theta$ is the antiunitary PCT operator (@p8-lqa-thm-pct) and $R_1(pi)(x^0, x^1, x^2, x^3) = (x^0, x^1, -x^2, -x^3)$ is a spatial $pi$-rotation about the $x^1$-axis (so $J$ reflects $(x^0, x^1) |-> (-x^0, -x^1)$ and preserves $(x^2, x^3)$).
  + *(Wedge Haag duality)* $cal(A)(W_R)' = J cal(A)(W_R) J = cal(A)(W_L) = cal(A)(W_R')$.
] <p8-lqa-thm-bisognano-wichmann>

#proof-sketch[
   We outline the scalar proof of Bisognano--Wichmann, *J. Math. Phys.* 16 (1975), 985--1007; see also Witten, arXiv:1803.04993, Sec. 5.3. Put $J_0=U(R_1(pi))Theta$ and $j(x)=(-x^0,-x^1,x^2,x^3)$. The scalar PCT transformation gives $J_0^2=I$ and $J_0 phi(f) J_0=phi(overline(f) compose j)$. For $0<theta<pi$,
   $
     op("Im")(Lambda_1(i theta)x) = (x^1 sin theta,x^0 sin theta,0,0),
   $
   which belongs to the open forward cone for $x in W_R$. To use the vacuum-field tube, choose ordered compact supports in the wedge with $x_1 in W_R$ and $x_(k+1)-x_k in W_R$ for every tuple from those supports. The last condition, stronger than pairwise spacelike separation, ensures the imaginary parts of the *successive differences* also lie in the forward cone. The complex boost of the smeared vacuum word is then holomorphic in $0 < op("Im")(s) < pi$; the upper boundary is reached by applying $j$ to the supports.
   For such a field word $A=phi(f_1) dots phi(f_n)$, locality permits reversal at the reflected spacelike supports. Consequently the upper boundary relation is $exp(-pi K_1) A Omega = J_0 A^* Omega$. The graph-core step of the scalar Bisognano--Wichmann theorem extends this relation to an equality of closed operators $S=J_0 exp(-pi K_1)$; Hilbert-space density of field words alone would not suffice. Polar decomposition now gives $J=J_0$ and $Delta=exp(-2 pi K_1)$. Finally $J_0$ takes the right-wedge field algebra to the left-wedge field algebra, and the Tomita commutant theorem identifies this with $cal(A)(W_R)'$.
]

#corollary("Unruh thermal equilibrium")[
  Let an observer move along the uniformly accelerated Rindler worldline $x(tau) = (a^(-1) sinh(a tau), a^(-1) cosh(a tau), x^2, x^3) subset.eq W_R$ with constant proper acceleration $a > 0$ and proper time $tau$. Then the Heisenberg evolution along the observer's proper time is $alpha_tau(A) = U(Lambda_1(a tau)) A U(Lambda_1(a tau))^(-1) = sigma_(-a tau / (2 pi))^Omega(A)$, and the restriction of the Minkowski vacuum state $omega(A) := chevron.l Omega, A Omega chevron.r$ to $cal(A)(W_R)$ is a *KMS thermal equilibrium state* (#part-ref(<p6-mq-thm-tomita-takesaki>, [Part VI, Extended Note 9])) with respect to $alpha_tau$ at inverse temperature $beta_U = 2 pi / a$, i.e., at the *Unruh temperature*
  $
    T_U = (a) / (2 pi).
  $
] <p8-lqa-cor-unruh>

#proof[
  Since $Lambda_1(a tau)(0, a^(-1), x^2, x^3) = (a^(-1) sinh(a tau), a^(-1) cosh(a tau), x^2, x^3)$, proper-time translation along the worldline is generated by $H_R := a K_1$, giving $alpha_tau(A) = e^(i tau H_R) A e^(-i tau H_R) = U(Lambda_1(a tau)) A U(Lambda_1(a tau))^(-1)$. By @p8-lqa-thm-bisognano-wichmann, the Tomita--Takesaki modular automorphism group is $sigma_t^Omega(A) = Delta^(i t) A Delta^(-i t) = U(Lambda_1(-2 pi t)) A U(Lambda_1(-2 pi t))^(-1) = alpha_(-2 pi t / a)(A)$. By #part-ref(<p6-mq-thm-tomita-takesaki>, [Part VI, Extended Note 9]), for all $A, B in cal(A)(W_R)$ the function $F(t) := omega(A sigma_t^Omega(B))$ is analytic on $-1 < op("Im")(t) < 0$, continuous on the closure, and obeys $F(t - i) = omega(sigma_t^Omega(B) A)$. Changing variable to $tau := -2 pi t / a$ maps the strip $-1 <= op("Im")(t) <= 0$ to $0 <= op("Im")(tau) <= 2 pi / a$, so $G(tau) := omega(A alpha_tau(B))$ is analytic on $0 < op("Im")(tau) < 2 pi / a$ and satisfies the KMS boundary condition $G(tau + i (2 pi / a)) = omega(alpha_tau(B) A)$ at inverse temperature $beta_U = 2 pi / a$ and temperature $T_U = beta_U^(-1) = a / (2 pi)$.
]

#remark("Hawking temperature and local algebra type")[
   Near the bifurcation surface of an eternal Schwarzschild black hole, the metric in the normal directions has the leading Rindler form, with surface gravity $kappa=(4 G M)^(-1)$ for the Killing time normalized at infinity. The curved-spacetime Hartle--Hawking--Israel state restricted to the exterior is KMS for that Killing flow at $T_H=kappa/(2 pi)=(8 pi G M)^(-1)$ (#part-ref(<p9-mgr-sec-sing-bh>, [Part IX, Extended Note 10])). This is not an exact local isometry to flat spacetime or a direct application of the flat-space theorem. Separately, many standard QFT models have type $"III"_1$ local factors. That classification requires a statement about the Connes invariant (or a model-specific theorem), not the spectrum of the modular operator for one state. For type III algebras the restricted state has no intrinsic reduced density matrix, while relative entropy and modular generators remain meaningful.
] <p8-lqa-rem-hawking-type3>

== Quantum Anomalies: Chiral, Gauge, and 't Hooft Anomaly Matching <p8-lqa-sec-anomalies>

A *quantum anomaly* is an obstruction to realizing the relevant classical symmetry in the quantum Ward identities after allowed local counterterms. This section concerns chiral and gauge anomalies governed by index densities or descent, and global-symmetry obstructions preserved by RG flow; not every quantum anomaly is an index or a quantized topological invariant.

Consider a massless four-dimensional Dirac fermion $psi$ in a representation $R$ with a background anti-Hermitian gauge connection $A$ and curvature $F=dif A+A and A$. On Euclidean $RR^4$ use $D_mu=partial_mu+A_mu$; on a spin four-manifold include the spin connection. With Hermitian Euclidean gamma matrices, use the self-adjoint elliptic Dirac operator $D_A=i gamma^mu D_mu$ and chirality $gamma_5=-gamma^1 gamma^2 gamma^3 gamma^4$ in oriented orthonormal frames. Its chiral block is $D_A^+$ from positive to negative chirality. The infinitesimal axial change given by $psi |-> e^(i alpha(x) gamma_5/2) psi$ and $overline(psi) |-> overline(psi) e^(i alpha(x) gamma_5/2)$ varies the Euclidean action $integral overline(psi) gamma^mu D_mu psi$ by $-i integral alpha nabla_mu J_5^mu dif V$, where $J_5^mu=frac(1,2) overline(psi) gamma^mu gamma_5 psi$. Fujikawa's calculation computes the corresponding change of Berezin measure.

#theorem("Adler\u{2013}Bell\u{2013}Jackiw chiral anomaly via Fujikawa\u{2013}Atiyah\u{2013}Singer")[
   For a massless Dirac fermion in $R$, the anomalous term $cal(A)_4$ in the axial Ward identity for the half-normalized current $J_5^mu=frac(1,2) overline(psi) gamma^mu gamma_5 psi$ is the four-form
   $
     cal(A)_4 = -(1)/(8 pi^2) op("Tr")_R(F and F) - (dim R)/(24) p_1(nabla^(T M)).
   $
   Here $p_1(nabla^(T M))$ is the first Pontryagin form of the Levi-Civita connection. On flat spacetime this leaves the gauge term $+(8 pi^2)^(-1) op("Tr")_R(F^H and F^H)$ for $F^H=i F$. For the unhalved current the flat-space anomaly density in components is $(16 pi^2)^(-1) epsilon^(mu nu rho sigma) op("Tr")_R(F_(mu nu)^H F_(rho sigma)^H)$. On a closed spin four-manifold
   $
     integral_M cal(A)_4 = op("ind")(D_A^+) = dim ker D_A^+ - dim ker (D_A^+)^* in ZZ.
   $
   Vanishing of the Pontryagin *class* suffices to drop the integrated gravitational term, not the local density. The integrated statement is about the anomaly form, not an ordinary integral of a smooth divergence.
] <p8-lqa-thm-abj-fujikawa>

#proof[
  First work on a closed spin manifold and expand $psi(x) = sum_n a_n phi_n(x)$ and $overline(psi)(x) = sum_n overline(b)_n phi_n(x)^dagger$ in an $L^2$-orthonormal eigenbasis of the self-adjoint operator $D_A$ ($D_A phi_n = lambda_n phi_n$), with Grassmann coefficients $a_n, overline(b)_n$. Under the infinitesimal chiral transformation $delta psi = i alpha(x) (gamma_5 / 2) psi$, $delta overline(psi) = i alpha(x) overline(psi) (gamma_5 / 2)$, the basis coefficients transform linearly by $a'_m = sum_n C_(m n) a_n$ with $C_(m n) = delta_(m n) + i integral alpha(x) phi_m(x)^dagger (gamma_5 / 2) phi_n(x) dif V$, and identically for $overline(b)_m$. By the transformation law of Berezin integration (#part-ref(<p11-qr-def-berezin>, [Part XI, Extended Note 5])), the Grassmann measure picks up the *inverse* Jacobian determinant for both $a$ and $overline(b)$:
  $
    cal(D) psi' cal(D) overline(psi)' = (det C)^(-2) cal(D) psi cal(D) overline(psi) = exp(-i integral_M alpha(x) cal(A)(x) dif V) cal(D) psi cal(D) overline(psi),
  $
  where the unregularized anomaly density $sum_n phi_n(x)^dagger gamma_5 phi_n(x)$ is regulated in a gauge-invariant manner via the heat kernel $e^(-t D_A^2)$ ($t > 0$):
  $
    cal(A)(x) := lim_(t -> 0^+) sum_n phi_n(x)^dagger gamma_5 e^(-t lambda_n^2) phi_n(x) = lim_(t -> 0^+) op("tr")_("spin", R)(gamma_5 K_t(x, x)).
  $
   The variation of the action and the Jacobian insert the covariant divergence $nabla_mu J_5^mu$ minus the scalar density $cal(A)(x)$ into the change-of-variables identity. In a correlation function there are also contact terms from the variation of the inserted operators. Equivalently, a mass regulator gives an additional explicit mass variation. This formulation does not divide by the massless partition function in a background with zero modes: when the index is nonzero, the fermion determinant vanishes and the normalized vacuum one-point function is not defined.

   Define $cal(A)_4=cal(A)(x) dif V$. On a closed spin manifold the integral of the density is the McKean--Singer supertrace (#part-ref(<p9-ih-thm-mckean-singer>, [Part IX, Extended Note 7])):
   $
     integral_M cal(A)_4 = lim_(t -> 0^+) op("Tr")(gamma_5 e^(-t D_A^2)) = op("Str")(e^(-t D_A^2)) = op("ind")(D_A^+).
   $
  To evaluate $cal(A)(x)$ locally on flat $RR^4$, use the Lichnerowicz identity $D_A^2 = -D_mu D^mu - frac(1, 2) gamma^mu gamma^nu F_(mu nu)$ and insert a plane-wave basis $e^(i k dot.c x)$:
  $
    cal(A)(x) = lim_(t -> 0^+) integral_(RR^4) (dif^4 k) / ((2 pi)^4) e^(-t k^2) op("tr")_("spin", R)(gamma_5 exp(t D^2 + 2 i t k dot.c D + frac(t, 2) gamma^mu gamma^nu F_(mu nu))).
  $
  Because $op("tr")_("spin")(gamma_5) = op("tr")_("spin")(gamma_5 gamma^mu gamma^nu) = 0$ while $op("tr")_("spin")(gamma_5 gamma^mu gamma^nu gamma^rho gamma^sigma) = -4 epsilon^(mu nu rho sigma)$, the first nonvanishing term in the $t$-expansion comes from the quadratic curvature term $frac(1, 2!) (frac(t, 2) gamma^mu gamma^nu F_(mu nu))^2$, while all higher powers carry positive net powers of $t$ after rescaling $k |-> k / sqrt(t)$ and vanish as $t -> 0^+$. Evaluating the Gaussian integral $integral_(RR^4) (dif^4 k) / (2 pi)^4 e^(-t k^2) = (16 pi^2 t^2)^(-1)$ cancels $t^2$ identically:
  $
    cal(A)(x) = (1) / (16 pi^2 t^2) dot.c (t^2) / (8) dot.c (-4 epsilon^(mu nu rho sigma)) op("Tr")_R(F_(mu nu) F_(rho sigma)) = -(1) / (32 pi^2) epsilon^(mu nu rho sigma) op("Tr")_R(F_(mu nu) F_(rho sigma)).
  $
   Since $F and F = frac(1,4) epsilon^(mu nu rho sigma)F_(mu nu)F_(rho sigma) dif^4 x$, this yields the displayed gauge term. On a curved spin manifold the local index form is the degree-four component of $hat(A)(T M) and op("ch")(E_R)$ (#part-ref(<p9-ih-sec-index>, [Part IX, Extended Note 7])); its gravitational term is $-dim(R) p_1(nabla^(T M))/24$. On $RR^4$ a globally rapidly decaying gauge potential has zero integral of $op("Tr")(F and F)$ by the Chern--Simons identity and Stokes' theorem. A nonzero instanton number instead requires nontrivial asymptotic or bundle data; the compact index statement is not automatically a Fredholm statement on $RR^4$.
]

The ABJ anomaly concerns a *global* axial symmetry coupled to a background field. Its Ward identity enters the explanation of $pi^0 -> gamma gamma$ and the $op("U")(1)_A$ problem. An uncancelled anomaly of a *dynamical* gauge symmetry instead obstructs a consistent quantum gauge theory. Perturbative local gauge anomalies are governed by BRST cohomology (#part-ref(<p11-qr-sec-berezin-brst>, [Part XI, Extended Note 5]); #part-ref(<p9-bvq-sec-bv>, [Part IX, Extended Note 8])); global gauge anomalies need separate tests.

Let $c in Omega^0(M, frak(g))$ be the Grassmann-odd Faddeev--Popov ghost of ghost number $+1$, and assign total degree $deg = "form degree" + "ghost number"$ (so $A$, $c$, $dif$, and the BRST differential $s$ all have total degree $1$, with $dif^2 = s^2 = dif s + s dif = 0$). Define the BRST transformations
$
  s A = -dif c - [A, c] = -D_A c, quad s c = -c^2 = -frac(1, 2) [c, c], quad s F = -[c, F],
$
where brackets are graded Lie commutators ($[A, c] = A c + c A$). For a quantum effective action $Gamma[A]$, the *consistent gauge anomaly* $G[c, A] := s Gamma[A]$ (local, linear in $c$) must obey the *Wess--Zumino consistency condition* $s G[c, A] = s^2 Gamma[A] = 0$, and is nontrivial precisely when $[G] != 0$ in local BRST cohomology at ghost number one and top form degree (i.e., $G$ cannot be written as $s Delta Gamma_("loc")[A]$). Remarkably, Stora and Zumino showed that perturbative gauge anomalies associated to invariant curvature polynomials descend in $2 n$ dimensions from $(2 n + 2)$-dimensional Chern--Weil characteristic polynomials.

#theorem("BRST Wess\u{2013}Zumino consistency and Stora\u{2013}Zumino descent equations")[
  Let $P(F) := op("Tr")(F^(n + 1))$ be a $G$-invariant symmetric polynomial of degree $n + 1$ in $F$, and let $omega_(2 n + 1)^0(A)$ be its Chern--Simons $(2 n + 1)$-form satisfying $dif omega_(2 n + 1)^0(A) = P(F)$. Expanding $omega_(2 n + 1)^0(A + c)$ (with $dif$ replaced by $hat(dif) := dif + s$) by ghost number $k$ as $omega_(2 n + 1)^0(A + c) = sum_(k = 0)^(2 n + 1) omega_(2 n + 1 - k)^k(A, c)$ yields the *Stora--Zumino descent equations*:
  $
    dif omega_(2 n + 1)^0 = P(F), quad s omega_(2 n + 1 - k)^k + dif omega_(2 n - k)^(k + 1) = 0 quad (0 <= k <= 2 n), quad s omega_0^(2 n + 1) = 0.
  $
  In particular, for any closed $2 n$-manifold $M$, the local functional $G[c, A] := kappa integral_M omega_(2 n)^1(A, c)$ automatically satisfies the *Wess--Zumino consistency condition* $s G[c, A] = 0$. In $2 n = 4$ dimensions ($n = 2$), starting from $P(F) = op("Tr")(F^3)$ and $omega_5^0(A) = op("Tr")(A (dif A)^2 + frac(3, 2) A^3 dif A + frac(3, 5) A^5)$, the consistent non-Abelian gauge anomaly is proportional to
  $
    omega_4^1(A, c) = op("Tr")(c dif(A dif A + frac(1, 2) A^3)).
  $
] <p8-lqa-thm-wz-descent>

#proof[
  Introduce the combined connection $hat(A) := A + c$ and combined differential $hat(dif) := dif + s$ (so $hat(dif)^2 = 0$). Computing the combined curvature $hat(F) := hat(dif) hat(A) + hat(A)^2$ by ghost number yields
  $
    hat(F) = (dif A + A^2) + (s A + dif c + A c + c A) + (s c + c^2) = F + 0 + 0 = F
  $
  (the *Russian formula* of Stora and Zumino). Since $omega_(2 n + 1)^0(A)$ is a differential polynomial in $A$ and $dif A$ satisfying the universal algebraic identity $dif omega_(2 n + 1)^0(A) = P(dif A + A^2)$, substituting $(A, dif) |-> (hat(A), hat(dif))$ immediately produces
  $
    (dif + s) sum_(k = 0)^(2 n + 1) omega_(2 n + 1 - k)^k(A, c) = P(hat(F)) = P(F) = dif omega_(2 n + 1)^0(A).
  $
  Equating terms of ghost number $k + 1$ ($0 <= k <= 2 n$) gives $s omega_(2 n + 1 - k)^k + dif omega_(2 n - k)^(k + 1) = 0$, and ghost number $2 n + 2$ gives $s omega_0^(2 n + 1) = 0$. For $k = 1$, integrating $s omega_(2 n)^1 + dif omega_(2 n - 1)^2 = 0$ over a closed $2 n$-manifold $M$ kills the exact form $dif omega_(2 n - 1)^2$ by Stokes' theorem, proving $s G[c, A] = kappa integral_M s omega_(2 n)^1 = 0$.

  For $n = 2$, direct differentiation using graded cyclicity of $op("Tr")$ (where $op("Tr")(A (dif A) A (dif A)) = 0$ and $op("Tr")(A^6) = 0$) confirms $dif omega_5^0(A) = op("Tr")((dif A)^3 + 3 A^2 (dif A)^2 + 3 A^4 dif A) = op("Tr")(F^3)$. Extracting the component linear in $c$ from $omega_5^0(hat(A))$ with $hat(dif) hat(A) = dif A - (A c + c A) - c^2$ cancels the $c A^4$ terms identically ($-3 + 3 = 0$) and leaves
  $
    omega_4^1(A, c) = op("Tr")(c (dif A)^2 + frac(1, 2) c ((dif A) A^2 - A (dif A) A + A^2 (dif A))) = op("Tr")(c dif(A dif A + frac(1, 2) A^3)).
  $
]

In four dimensions, the invariant cubic polynomial $P(F) = op("Tr")_(R_L)(F^3) - op("Tr")_(R_R)(F^3)$ is controlled by the totally symmetric cubic *anomaly coefficient*
$
  cal(A)^(a b c)(R_L, R_R) := op("Tr")_(R_L)(T^a {T^b, T^c}) - op("Tr")_(R_R)(T^a {T^b, T^c}).
$
Equivalently, writing every right-handed Weyl fermion as a left-handed charge-conjugate Weyl fermion in the dual representation $overline(R)_R$, cancellation of all perturbative four-dimensional gauge anomalies requires $op("Tr")_("all " L)(T^a {T^b, T^c}) = 0$, while cancellation of the mixed gauge--gravitational anomaly (from $hat(A)(T M) and op("ch")(E)$ in $6$ dimensions) requires $op("Tr")_("all " L)(T^a) = 0$.

#proposition("Gauge and gravitational anomaly cancellation in the Standard Model")[
   One generation of Standard Model left-handed Weyl fermions has the following representations of $op("SU")(3)_C$ and $op("SU")(2)_L$ and hypercharges $Y$ (use integer-normalized charge $6Y$ for the usual circle of period $2 pi$). These data suffice for the local anomaly computation without specifying a quotient of the global gauge group:
  $
    Q_L tilde.op (3, 2)_(+1 / 6), quad u_R^c tilde.op (overline(3), 1)_(-2 / 3), quad d_R^c tilde.op (overline(3), 1)_(+1 / 3), quad L_L tilde.op (1, 2)_(-1 / 2), quad e_R^c tilde.op (1, 1)_(+1)
  $
  (with an optional sterile neutrino $nu_R^c tilde.op (1, 1)_0$). Every perturbative cubic gauge anomaly and mixed gauge--gravitational anomaly cancels identically per generation, and Witten's global $op("SU")(2)_L$ anomaly ($pi_4(op("SU")(2)) = ZZ_2$) vanishes because there is an even number of $op("SU")(2)_L$ doublets.
] <p8-lqa-prop-sm-anomaly>

#proof[
  We verify all six independent anomaly traces directly (any mixed trace containing a single $op("SU")(3)_C$ or $op("SU")(2)_L$ generator vanishes automatically because $frak(s u)(N)$ is traceless):
  + *$op("SU")(3)_C^3$:* $Q_L$ supplies $2$ color triplets ($3$) and $u_R^c, d_R^c$ supply $2$ anti-triplets ($overline(3)$); since $cal(A)(overline(3)) = -cal(A)(3)$, the net anomaly is $(2 - 1 - 1) cal(A)(3) = 0$.
  + *$op("SU")(2)_L^3$:* All representations of $op("SU")(2)$ are real or pseudoreal ($op("Tr")(sigma^a {sigma^b, sigma^c}) = 2 delta^(b c) op("Tr")(sigma^a) = 0$), so the perturbative cubic anomaly vanishes identically. Moreover, $Q_L$ ($3$ color states) and $L_L$ ($1$ state) provide $3 + 1 = 4$ (even) left-handed doublets, avoiding Witten's global $ZZ_2$ anomaly.
  + *$op("SU")(3)_C^2 times op("U")(1)_Y$:* Proportional to $sum_("triplets") Y = 2(frac(1, 6)) + (-frac(2, 3)) + (frac(1, 3)) = 0$.
  + *$op("SU")(2)_L^2 times op("U")(1)_Y$:* Proportional to $sum_("doublets") Y = 3(frac(1, 6)) + (-frac(1, 2)) = 0$ (interlocking quark color $N_c = 3$ with lepton hypercharge).
  + *$op("U")(1)_Y^3$:* Summing $Y^3$ over all $15$ left-handed Weyl states gives
    $
      sum Y^3 = 6 (frac(1, 6))^3 + 3 (-frac(2, 3))^3 + 3 (frac(1, 3))^3 + 2 (-frac(1, 2))^3 + 1 (1)^3 = frac(1, 36) - frac(7, 9) - frac(1, 4) + 1 = (1 - 28 - 9 + 36) / (36) = 0.
    $
  + *$"grav"^2 times op("U")(1)_Y$:* Summing $Y$ over all $15$ states gives $6(frac(1, 6)) + 3(-frac(2, 3)) + 3(frac(1, 3)) + 2(-frac(1, 2)) + 1(1) = 1 - 2 + 1 - 1 + 1 = 0$.
]

While anomalies of *dynamical* gauge symmetries are fatal, anomalies of *global* flavor symmetries $G_F$ (detected upon coupling $G_F$ to nondynamical background gauge fields) are entirely consistent and provide one of the sharpest nonperturbative constraints on strongly coupled renormalization group flows.

#theorem("'t Hooft anomaly matching across renormalization group scales (1979 lectures, 1980 publication)")[
   Let a four-dimensional QFT have continuous global symmetry $G_F$ and let $cal(A)^(a b c)$ be its perturbative cubic 't Hooft anomaly coefficient. Along a symmetry-preserving RG flow the IR background-field effective theory must reproduce the same anomaly class modulo local counterterms. In particular, in a common normalization,
   $
     cal(A)_"IR"^(a b c) = cal(A)_"UV"^(a b c).
   $
   A nonzero class forbids a trivially gapped symmetry-preserving infrared vacuum. Realizations include gapless fermions or other gapless degrees of freedom, and spontaneous breaking with a Goldstone effective action carrying the requisite Wess--Zumino term. This is not an exhaustive classification of IR phases.
] <p8-lqa-thm-thooft-matching>

#proof[
   Couple the symmetry to a nondynamical background connection. A background gauge variation of the microscopic generating functional defines the anomaly, with changes by variations of local background counterterms considered equivalent. Integrating out short-distance modes leaves the generating functional for the same background unchanged when all induced terms are retained; regulator choices and local subtractions may shift the representative by a local variation, not change its class. Therefore the infrared description must reproduce the original class. A trivially gapped symmetric vacuum has only a local background response at sufficiently low energy, up to gauge-invariant terms that cannot supply a nontrivial perturbative anomaly. The argument needs no dynamical gauging of $G_F$; cancellation of the cubic coefficient alone would not ensure such gauging is consistent.
]

#remark("Anomaly matching and chiral symmetry in massless QCD")[
   In $N_c=3$ QCD with $N_f>=3$ massless quarks, the continuous flavor Lie algebra contains the two chiral $frak(s u)(N_f)$ factors and baryon number. In units of one left-handed flavor fundamental the $op("SU")(N_f)_L^3$ anomaly is $N_c=3$. Thus an unbroken phase cannot have a trivial mass gap. More restrictive no-go arguments use anomaly matching together with persistent-mass constraints and hypotheses on the available color-singlet massless composites; see Ciambriello et al., arXiv:2212.02930, Sec. V. The anomaly alone does not prove chiral symmetry breaking from confinement. In the conventional breaking pattern $op("SU")(N_f)_L times op("SU")(N_f)_R -> op("SU")(N_f)_V$, the pion action matches the chiral anomaly through a Wess--Zumino--Witten term at level $N_c$.
] <p8-lqa-rem-qcd-chsb>

#reference-note[
  Perturbative QFT, LSZ reduction, dimensional regularization, Callan--Symanzik, and non-Abelian asymptotic freedom follow Peskin--Schroeder, *An Introduction to Quantum Field Theory* (Chs. 4, 7, 12, 16) and Weinberg, *The Quantum Theory of Fields*, Vols. 1--2; BPHZ renormalization follows Zimmermann (1969) and Collins, *Renormalization*. Wightman axioms, Reeh--Schlieder, PCT, Spin--Statistics, and Haag's theorem follow Streater--Wightman, *PCT, Spin and Statistics, and All That*; AQFT and Bisognano--Wichmann follow Haag, *Local Quantum Physics* (Chs. III, V) and Witten, *APS Medal for Exceptional Achievement in Research: Invited article on entanglement properties of quantum field theory* (*Rev. Mod. Phys.* 90, 2018). Fujikawa's anomaly derivation, Stora--Zumino descent, and 't Hooft matching follow Weinberg (Vol. 2, Ch. 22), Bertlmann, *Anomalies in Quantum Field Theory*, and Fujikawa--Suzuki, *Path Integrals and Quantum Anomalies*.
] <p8-lqa-ref-note>

== Exercises <p8-lqa-sec-exercises>

#exercise("Retarded, Wightman, and commutator distributions of the free Klein--Gordon field")[
  Using the contour-integration method of @p8-lqa-prop-feynman-prop, define the *retarded propagator* $Delta_R(x) := lim_(epsilon -> 0^+) integral (dif^4 p) / (2 pi)^4 (i e^(-i p dot.c x)) / ((p^0 + i epsilon)^2 - omega_(bold(p))^2)$. First show that the contours give future-time support. Use Klein--Gordon finite propagation, or show proper orthochronous Lorentz invariance of the retarded prescription, to sharpen this to $op("supp")(Delta_R) subset.eq overline(V)_+$. Prove that $(square.stroked + m^2) Delta_R = -i delta_0$, and $Delta_F(x) = Delta_R(x) + W_2(-x)$. Deduce that the Pauli--Jordan commutator distribution $i Delta(x - y) := [phi_0(x), phi_0(y)] = W_2(x - y) - W_2(y - x)$ vanishes identically whenever $(x - y)^2 < 0$.
] <p8-lqa-exer-propagator>

#exercise("No localized vacuum-annihilating particle counters")[
  Let $cal(O) subset.eq MM^(1, 3)$ be a bounded open region (so $cal(O)'$ has nonempty interior) in a Haag--Kastler net satisfying the Reeh--Schlieder theorem (@p8-lqa-thm-reeh-schlieder). Suppose $N in cal(A)(cal(O))$ is a bounded detector effect ($0 <= N <= I$) strictly localized in $cal(O)$ with zero vacuum expectation value: $chevron.l Omega, N Omega chevron.r = 0$. Prove that $N = 0$ identically (hint: consider $N^(1 / 2) Omega$). Explain why a nonzero strictly localized detector effect cannot have zero vacuum click probability.
] <p8-lqa-exer-reeh-schlieder>

#exercise("Rindler coordinates and Euclidean periodicity at the Unruh temperature")[
  Parameterize the right Rindler wedge $W_R = { x^1 > |x^0| }$ by Rindler coordinates $(tau, rho, x^2, x^3)$ with $rho > 0$ via $x^0 = rho sinh(a tau)$, $x^1 = rho cosh(a tau)$ ($a > 0$).
  + Pull back the Minkowski metric $dif s^2 = (dif x^0)^2 - (dif x^1)^2 - (dif x^2)^2 - (dif x^3)^2$ to show $dif s^2 = a^2 rho^2 dif tau^2 - dif rho^2 - (dif x^2)^2 - (dif x^3)^2$, and verify that the curve $rho = a^(-1)$, $x^2 = x^3 = 0$ has unit proper-time speed and constant proper acceleration $||dif^2 x / dif tau^2|| = a$.
  + Wick-rotate $tau = -i tau_E$ ($x^0 = -i x_E^4$) to obtain the Euclidean metric $dif s_E^2 = a^2 rho^2 dif tau_E^2 + dif rho^2 + (dif x^2)^2 + (dif x^3)^2$. Show that the conical singularity at the horizon $rho = 0$ disappears if and only if $tau_E$ has fundamental period $beta = 2 pi / a$, recovering the Unruh temperature $T_U = a / (2 pi)$ of @p8-lqa-cor-unruh.
] <p8-lqa-exer-unruh-rindler>

#exercise("Two-dimensional Chern--Simons descent and consistent gauge anomaly")[
  Consider the Chern--Simons $3$-form $omega_3^0(A) := op("Tr")(A dif A + frac(2, 3) A^3)$ for a $frak(g)$-valued connection $1$-form $A$ with curvature $F = dif A + A^2$.
  + Using graded cyclicity of $op("Tr")$, verify directly that $dif omega_3^0(A) = op("Tr")(F^2)$.
  + Apply the Stora--Zumino descent procedure (@p8-lqa-thm-wz-descent) by expanding $omega_3^0(A + c)$ with $dif |-> dif + s$ to extract $omega_2^1(A, c) = op("Tr")(c dif A)$ (up to a $dif$-exact term) and $omega_1^2(A, c)$.
  + Verify directly from $s A = -dif c - [A, c]$ and $s c = -c^2$ that $G[c, A] := integral_(Sigma_2) op("Tr")(c dif A)$ obeys the Wess--Zumino consistency condition $s G[c, A] = 0$ on every closed oriented surface $Sigma_2$.
] <p8-lqa-exer-anomaly-descent>
