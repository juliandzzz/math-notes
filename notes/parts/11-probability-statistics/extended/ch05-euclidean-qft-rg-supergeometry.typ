#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Euclidean Quantum Field Theory, Renormalization Group, and Supergeometry/BRST <p11-note-qft-rg-super>

Part XI Extended Note 1 (#part-ref(<ps-xa-sec-fields>, [Part XI, Extended Note 1])) introduced Gaussian random fields, SPDEs, and Gibbs statistical mechanics. Rotating Minkowski time to imaginary Euclidean time ($t = -i tau$) motivates a Euclidean formulation of quantum field theory (QFT). Suitable real bosonic theories admit a probability measure on distributions; this is not automatic, and Grassmann-valued fermion integration is not an ordinary probability measure. The distinctions are essential in relating Gaussian integration and Osterwalder--Schrader reflection positivity to Wilsonian Renormalization Group (RG) flows and Berezin/BRST quantization.

== Gaussian Free Field, Wick's Theorem, and Connected Generating Functionals <p11-qr-sec-wick>

In finite dimensions (the lattice or UV-regulated Euclidean field theory on $RR^N$), a free bosonic field $phi in RR^N$ with positive-definite symmetric covariance $C = A^(-1)$ ($A = (-Delta + m^2)$) is distributed according to the centered Gaussian measure $dif mu_C(phi) = (2 pi)^(-N / 2) (det C)^(-1 / 2) exp(-frac(1, 2) phi^T C^(-1) phi) dif phi$, with generating functional
$
  Z[J] := integral_(RR^N) e^(chevron.l J, phi chevron.r) dif mu_C(phi) = exp(frac(1, 2) chevron.l J, C J chevron.r).
$

#theorem("Wick's theorem (Isserlis theorem) for Gaussian moments")[
  Let $phi tilde cal(N)(0, C)$ in $RR^N$. Then every odd moment vanishes, and for every even number $2 k$ of indices $i_1, dots, i_(2 k) in {1, dots, N}$,
  $
    EE[phi_(i_1) phi_(i_2) dots phi_(i_(2 k))] = sum_(pi in cal(P)_2(2 k)) product_({a, b} in pi) C_(i_a, i_b),
  $
  where the sum runs over all $(2 k - 1)!! = (2 k)! / (2^k k!)$ perfect matchings (pairings) $pi$ of ${1, dots, 2 k}$.
] <p11-qr-thm-wick>

#proof[
  Differentiating $Z[J] = exp(frac(1, 2) sum_(a, b) J_a C_(a b) J_b)$ with respect to $J_(i_1), dots, J_(i_m)$ at $J = 0$ yields $EE[phi_(i_1) dots phi_(i_m)] = partial_(J_(i_1)) dots partial_(J_(i_m)) Z[J]|_(J = 0)$. Expanding the power series $Z[J] = sum_(k = 0)^infinity frac(1, 2^k k!) (sum_(a, b) J_a C_(a b) J_b)^k$, only the degree-$2 k$ term survives $2 k$ derivatives at $J = 0$ (so odd moments vanish!). Applying the product rule to $2 k$ derivatives acting on $k$ quadratic factors $(sum_(a, b) J_a C_(a b) J_b)$ assigns the $2 k$ derivatives into $k$ unordered pairs across the $k$ factors: there are $k!$ ways to permute the $k$ identical factors and $2^k$ ways to order the two indices within each symmetric pair $C_(i_a, i_b) = C_(i_b, i_a)$, canceling the prefactor $frac(1, 2^k k!)$ *exactly* and leaving one term $product_({a, b} in pi) C_(i_a, i_b)$ per perfect matching $pi in cal(P)_2(2 k)$!
]

Perturbing the free Gaussian measure by an interaction $e^(-lambda V(phi))$ (e.g., $V(phi) = frac(1, 4!) sum_x phi_x^4$) and expanding formally in powers of $lambda$ expresses every correlation function via @p11-qr-thm-wick as a sum over *Feynman diagrams* (with edges carrying propagator $C$ and vertices carrying $-lambda$). Taking the logarithm $W[J] := ln Z[J]$ eliminates all disconnected vacuum bubbles (*Linked-Cluster Theorem*: $W[J]$ generates *connected* Feynman diagrams), and, when the real generating functional is well defined, the Legendre transform $Gamma[Phi] := sup_J (chevron.l J, Phi chevron.r - W[J])$ (#part-ref(<oc-unit-duality-kkt>, [Part XIV])) generates *1-particle-irreducible* (1PI) effective action vertices. In perturbation theory the corresponding Legendre transform is interpreted formally.

== Osterwalder--Schrader Axioms and Reflection Positivity <p11-qr-sec-os>

When does a Euclidean probability measure $mu$ on field configurations $cal(S)'(RR^d)$ genuinely correspond to a unitary *relativistic quantum field theory* in Minkowski signature? Osterwalder and Schrader (1973) identified the positivity condition needed for Hilbert-space reconstruction: *reflection positivity*. Reconstructing a relativistic theory also requires further Osterwalder--Schrader hypotheses, including Euclidean covariance and suitable regularity of the Schwinger functions.

#definition("Time reflection and Osterwalder\u{2013}Schrader reflection positivity")[
  Let $Theta : RR^d -> RR^d$ reflect Euclidean time: $Theta(tau, bold(x)) := (-tau, bold(x))$, inducing an action $(Theta F)(phi) := F(phi compose Theta)$ on functionals of the field. Let $cal(F)_+$ be the algebra of bounded measurable functionals depending only on positive times $tau > 0$. A Euclidean measure $mu$ is *reflection positive* if for every $F in cal(F)_+$,
  $
    chevron.l F, F chevron.r_("OS") := integral overline((Theta F)(phi)) F(phi) dif mu(phi) >= 0.
  $
] <p11-qr-def-os>

#theorem("Osterwalder\u{2013}Schrader Hilbert space and Hamiltonian reconstruction")[
  Suppose a time-translation-invariant Euclidean probability measure $mu$ on the cylinder sigma-algebra of $cal(S)'$ satisfies reflection positivity (@p11-qr-def-os). Let $cal(N) := { F in cal(F)_+ | chevron.l F, F chevron.r_("OS") = 0 }$. Then:
  + The completion $cal(H) := overline(cal(F)_+ / cal(N))$ with respect to $chevron.l F, G chevron.r_("OS") := integral overline(Theta F) G dif mu$ is a Hilbert space (with vacuum state $|Omega chevron.r := [1]$);
  + For every $t >= 0$, the Euclidean time-shift $T_t$ on $cal(F)_+$ descends to a *self-adjoint contraction semigroup* $P_t = e^(-t H)$ ($t >= 0$) on $cal(H)$ with a nonnegative self-adjoint *physical Hamiltonian* $H >= 0$ satisfying $H |Omega chevron.r = 0$!
] <p11-qr-thm-os>

#proof[
  Because $chevron.l dot, dot chevron.r_("OS")$ is a positive semidefinite Hermitian form on $cal(F)_+$, Cauchy--Schwarz shows $cal(N)$ is a linear subspace and $chevron.l dot, dot chevron.r_("OS")$ descends to a genuine inner product on $cal(F)_+ / cal(N)$. For any $t >= 0$, $T_t$ maps $cal(F)_+$ into itself, and because time reflection reverses time shifts ($Theta T_t = T_(-t) Theta$) while $mu$ is time-translation invariant,
  $
    chevron.l T_t F, G chevron.r_("OS") = integral overline(Theta T_t F) G dif mu = integral overline(T_(-t) Theta F) G dif mu = integral overline(Theta F) (T_t G) dif mu = chevron.l F, T_t G chevron.r_("OS"),
  $
  proving $T_t$ is *symmetric*! Iterating Cauchy--Schwarz $k$ times gives $||T_t F||_("OS") <= ||F||_("OS")^(1 - 2^(-k)) ||T_(2^k t) F||_("OS")^(2^(-k))$; since $||T_s F||_("OS") <= ||F||_(L^infinity)$ is uniformly bounded, letting $k -> infinity$ yields the contraction bound $||T_t F||_("OS") <= ||F||_("OS")$! In particular $T_t(cal(N)) subset.eq cal(N)$, so $T_t$ extends to a symmetric contraction $P_t$ on $cal(H)$. The induced operators satisfy $P_0 = I$, $P_s P_t = P_(s+t)$, and $P_t = P_(t/2)^2 >= 0$.

   To see strong continuity, use the usual cylinder sigma-algebra on $cal(S)'$. Translations are pointwise continuous on bounded continuous cylindrical functions, since translating a Schwartz test function varies continuously in the Schwartz topology. Dominated convergence gives continuity in $L^2(mu)$ on those functions; they are dense in $L^2(mu)$ and translations are isometries by stationarity, so this continuity extends to every $F in L^2(mu)$. For bounded $F in cal(F)_+$ and $D_t = T_t F - F$, one has $||D_t||_("OS")^2 <= 2 ||F||_(L^infinity) ||D_t||_(L^2(mu))$ by the uniform bound on $Theta D_t$ (here $||F||_(L^infinity)$ denotes the pointwise supremum). Hence $P_t$ is strongly continuous at $0$ on a dense subspace, and therefore on $cal(H)$ by contraction. By the spectral theorem for strongly continuous symmetric contraction semigroups (Part VI, Extended Note 4), $P_t = e^(-t H)$ for a unique self-adjoint $H >= 0$, and $T_t(1) = 1 => H |Omega chevron.r = 0$.
]

== Wilsonian Renormalization Group (RG) and Effective Field Theory <p11-qr-sec-rg>

Naive continuum QFT suffers from UV divergences ($|k| -> infinity$) because point-wise products of random distributions are ill-defined. Kenneth Wilson resolved this conceptually via *scale-by-scale integration*:
- In a finite-volume regularization, impose a UV momentum cutoff $|k| <= Lambda$ and split the field $phi = phi_< + phi_>$ into low-momentum modes ($|k| <= Lambda / b$, $b > 1$) and a high-momentum shell ($Lambda / b < |k| <= Lambda$). Integrating out $phi_>$ defines the *Wilsonian effective action* $e^(-S_(Lambda / b)[phi_<]) := integral e^(-S_Lambda[phi_< + phi_>]) dif phi_>$, followed by rescaling momenta $k' = b k$ and fields back to cutoff $Lambda$.
- Linearizing the RG map $cal(R)_b$ around a fixed point $S^*$ classifies local operators $cal(O)_i$ by their scaling dimension $Delta_i$ (eigenvalue $b^(d - Delta_i)$): *relevant* ($Delta_i < d$, grow in the IR), *marginal* ($Delta_i = d$), and *irrelevant* ($Delta_i > d$, vanish in the IR, explaining *universality* of critical exponents across microscopically distinct systems!).
- Infinitesimally ($b = e^ell$), running couplings $g_i(mu)$ obey the *Callan--Symanzik $"beta"$-function ODE* $mu frac(dif g_i, dif mu) = beta_i(g)$: in $4$D $op("SU")(N_c)$ Yang--Mills theory with $N_f$ Dirac flavors in the fundamental representation and $N_f < 11 N_c / 2$, $beta(g) = -b_0 g^3 + O(g^5)$ with $b_0 > 0$ drives $g(mu) -> 0$ at high energies (*asymptotic freedom*, Gross--Wilczek--Politzer), whereas near the Gaussian fixed point of $4$D $phi^4$ theory, the perturbative $beta(lambda) = c lambda^2 + O(lambda^3)$ with $c > 0$ drives small positive couplings toward zero at low energies (IR triviality).

== Grassmann Algebras, Berezin Integration, and BRST Cohomology <p11-qr-sec-berezin-brst>

Fermionic fields anticommute ($psi_i psi_j = -psi_j psi_i$), so their path integral cannot use Lebesgue measure; instead it uses *Berezin integration* on the exterior (Grassmann) algebra $Lambda_n = Lambda(theta_1, dots, theta_n)$ over $CC$.

#definition("Berezin integral on a Grassmann algebra")[
  Let $Lambda_n$ be the exterior algebra generated by anticommuting generators $theta_1, dots, theta_n$ ($theta_i theta_j + theta_j theta_i = 0$). The *Berezin integral* $integral dif theta_n dots dif theta_1 : Lambda_n -> CC$ is the unique linear functional extracting the top-degree coefficient:
  $
    integral dif theta_n dots dif theta_1 (sum_(I subset.eq [n]) c_I theta_I) := c_({1, dots, n}),
  $
  equivalently defined iteratively by $integral dif theta_i dot.c 1 = 0$ and $integral dif theta_i dot.c theta_i = 1$.
] <p11-qr-def-berezin>

Remarkably, while a bosonic Gaussian integral produces $(det A)^(-1 / 2)$, a fermionic Gaussian Berezin integral produces $+det A$ in the *numerator*; this numerator is used in the Faddeev--Popov determinant representation. The sign of a closed fermion loop comes from the anticommutation of the Grassmann fields.

#theorem("Fermionic Gaussian Berezin integral")[
  Let $overline(psi)_1, dots, overline(psi)_n, psi_1, dots, psi_n$ be $2 n$ independent Grassmann generators and let $A in M_n(CC)$. Then
  $
    integral dif overline(psi)_1 dif psi_1 dots dif overline(psi)_n dif psi_n exp(-sum_(i, j = 1)^n overline(psi)_i A_(i j) psi_j) = det(A).
  $
] <p11-qr-thm-berezin-gauss>

#proof[
  Because the bilinear element $Q := -sum_(i, j) overline(psi)_i A_(i j) psi_j$ has even Grassmann degree, its terms commute and $exp(Q) = sum_(k = 0)^n frac(1, k!) Q^k$ terminates at $k = n$. Only the $k = n$ term has top degree $2 n$ in all $2 n$ Grassmann variables:
  $
    frac((-1)^n, n!) (sum_(i, j) overline(psi)_i A_(i j) psi_j)^n = frac((-1)^n, n!) sum_(sigma, tau in S_n) (product_(k=1)^n A_(sigma(k), tau(k))) overline(psi)_(sigma(1)) psi_(tau(1)) dots overline(psi)_(sigma(n)) psi_(tau(n)).
  $
  Moving each pair $(overline(psi)_(sigma(k)), psi_(tau(k)))$ is an even permutation; reordering the $overline(psi)$'s into $overline(psi)_1 dots overline(psi)_n$ and the $psi$'s into $psi_1 dots psi_n$ multiplies by $"sgn"(sigma) "sgn"(tau)$ (while matching the sign convention $(-1)^n$ of ordering $dif overline(psi)_1 dif psi_1 dots dif overline(psi)_n dif psi_n$ against $overline(psi)_1 psi_1 dots overline(psi)_n psi_n$---indeed $integral dif overline(psi) dif psi (-overline(psi) a psi) = +a$ since swapping $dif psi$ past $overline(psi)$ contributes $-1$!). Summing over the $n!$ permutations $sigma$ cancels $1 / n!$ and yields $sum_(rho in S_n) "sgn"(rho) product_(k=1)^n A_(k, rho(k)) = det(A)$!
]

Finally, in non-Abelian gauge theory (Yang--Mills), gauge fixing introduces anticommuting *Faddeev--Popov ghost fields* $c, overline(c)$ whose Berezin integral reproduces the gauge-fixing Jacobian determinant. Becchi, Rouet, Stora, and Tyutin discovered a residual global fermionic symmetry---the *BRST differential* $Q$ satisfying $Q^2 = 0$ and $[Q, H] = 0$---turning gauge quantization directly into *homological algebra* (Part V, Chapter 5): physical states are precisely the *zero-ghost-number cohomology* $cal(H)_("phys") = H^0(Q) = ker(Q : cal(H)^0 -> cal(H)^1) / "im"(Q : cal(H)^(-1) -> cal(H)^0)$! The *Batalin--Vilkovisky (BV) formalism* extends BRST to arbitrary gauge algebras (including supergravity and string field theory) by pairing every field $Phi^A$ with an opposite-parity antifield $Phi_A^*$ carrying an odd symplectic *antibracket* $(dot, dot)$ and solving the *Quantum Master Equation* $frac(1, 2)(S, S) = i planck Delta_("BV") S$.

#reference-note[
  Gaussian fields, Wick's theorem, and Osterwalder--Schrader reflection positivity follow Glimm--Jaffe, *Quantum Physics: A Functional Integral Point of View* (Springer, Chs. 1--6); Wilsonian RG follows Peskin--Schroeder (Ch. 12) and Costello, *Renormalization and Effective Field Theory* (AMS 2011); Berezin integration, supermanifolds, and BRST/BV follow Deligne--Morgan (*Quantum Fields and Strings: A Course for Mathematicians*, IAS/AMS) and Henneaux--Teitelboim, *Quantization of Gauge Systems*.
]

== Exercises <p11-qr-sec-exercises>

#exercise("4-point Gaussian moment from Wick's theorem")[
  Apply @p11-qr-thm-wick to compute $EE[phi_1 phi_2 phi_3 phi_4]$ for a centered Gaussian vector with covariance $C$, and verify that the connected $4$-point cumulant $kappa_4 := partial_(J_1) partial_(J_2) partial_(J_3) partial_(J_4) ln Z[J]|_(J = 0)$ vanishes identically for any Gaussian measure.
] <p11-qr-exer-wick4>

#exercise("Berezin Gaussian integral for antisymmetric matrices (Pfaffian)")[
  For $2 n$ Grassmann variables $theta_1, dots, theta_(2 n)$ and a skew-symmetric $2 n times 2 n$ matrix $M$, show that $integral dif theta_(2 n) dots dif theta_1 exp(frac(1, 2) sum_(i, j) theta_i M_(i j) theta_j) = "Pf"(M)$ (the Pfaffian of $M$, satisfying $"Pf"(M)^2 = det M$).
] <p11-qr-exer-pfaffian>
