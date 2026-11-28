#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Several Complex Variables, Hormander L2 Estimates, and Kahler Geometry <p7-note-scv-kahler>

One-variable complex analysis (#part-ref(<cha-c01>, [Part VII Chapter 1])--#part-ref(<cha-c03>, [Chapter 3]) and #part-ref(<p7-note-riemann-surfaces>, [Extended Note 5])) is remarkably flexible at the level of domains: every open subset of $CC$ supports a holomorphic function that cannot extend past any boundary point, and every simply connected proper subdomain is biholomorphic to the unit disc. Passing from $CC$ to $CC^n$ ($n >= 2$) triggers an abrupt phase transition. The Cauchy--Riemann equations become an *overdetermined* PDE system, forcing automatic analytic continuation across compact holes with connected complement (*Hartogs' phenomenon*) and tying holomorphic extendability to a subtle boundary curvature condition (*pseudoconvexity*). One approach to this *Levi problem* turns the inhomogeneous $overline(partial)$-equation into weighted $L^2$ Hilbert-space analysis---H#("\u{00F6}")rmander's method---in which strict plurisubharmonicity of the weight supplies the coercive positivity needed for existence. Globalizing the same analytic-geometric interplay onto compact complex manifolds equipped with a K#("\u{00E4}")hler metric (#part-ref(<dg-extC-sec-kahler>, [Part IX, Extended Note 3])) produces the K#("\u{00E4}")hler identities, the Hodge decomposition and Hard Lefschetz theorem (#part-ref(<p9-ih-thm-hodge>, [Part IX, Extended Note 7])), Kodaira's vanishing and projective embedding theorems, and Yau's existence of Ricci-flat Calabi--Yau metrics via the complex Monge--Amp#("\u{00E8}")re equation.

== Holomorphic Functions in $CC^n$, Hartogs' Phenomenon, and Pseudoconvexity <p7-skg-sec-scv-hartogs>

#definition([Holomorphic functions on $CC^n$ and the $overline(partial)$-system])[
  Write $z = (z_1, dots, z_n) in CC^n$ with $z_j = x_j + i y_j$, and define the Wirtinger operators
  $
    frac(partial, partial z_j) := frac(1, 2) (frac(partial, partial x_j) - i frac(partial, partial y_j)), quad
    frac(partial, partial overline(z)_j) := frac(1, 2) (frac(partial, partial x_j) + i frac(partial, partial y_j))
    quad (j = 1, dots, n).
  $
  On an open set $Omega subset.eq CC^n$, the exterior derivative of a $C^1$ function $f : Omega -> CC$ splits as $dif f = partial f + overline(partial) f$, where $partial f := sum_(j=1)^n (partial f / partial z_j) dif z_j$ and $overline(partial) f := sum_(j=1)^n (partial f / partial overline(z)_j) dif overline(z)_j$. A $C^1$ function $f : Omega -> CC$ is *holomorphic* (written $f in cal(O)(Omega)$) if it satisfies the *Cauchy--Riemann system*
  $
    overline(partial) f = 0, quad "i.e., " frac(partial f, partial overline(z)_j) = 0 " for all " j = 1, dots, n.
  $
  (By Hartogs' theorem on separate analyticity, merely assuming that $f$ is holomorphic in each coordinate $z_j$ separately already forces $f$ to be jointly smooth and holomorphic; here we assume $C^1$ or continuity to keep the local integral theory elementary.)
] <p7-skg-def-holomorphic>

For $a in CC^n$ and a polyradius $r = (r_1, dots, r_n) in (0, infinity)^n$, the *open polydisc* is $Delta(a, r) := { z in CC^n : |z_j - a_j| < r_j " for " 1 <= j <= n }$, whose *distinguished boundary* (Shilov boundary) is the $n$-torus $T(a, r) := { z in CC^n : |z_j - a_j| = r_j " for " 1 <= j <= n }$ of real dimension $n$---strictly smaller than the $(2 n - 1)$-dimensional topological boundary $partial Delta(a, r)$ whenever $n >= 2$.

#theorem("Polydisc Cauchy integral formula and power-series expansion")[
  Let $Omega subset.eq CC^n$ be open, let $overline(Delta(a, r)) subset.eq Omega$, and let $f in cal(O)(Omega)$. Then for every $z in Delta(a, r)$,
  $
    f(z) = frac(1, (2 pi i)^n) integral_(|zeta_1 - a_1| = r_1) dots.c integral_(|zeta_n - a_n| = r_n) frac(f(zeta_1, dots, zeta_n), (zeta_1 - z_1) dots.c (zeta_n - z_n)) dif zeta_1 dots.c dif zeta_n.
  $
  Consequently, $f$ is $C^infinity$ on $Omega$ and expands on $Delta(a, r)$ as an absolutely and locally uniformly convergent multi-index power series $f(z) = sum_(alpha in NN^n) c_alpha (z - a)^alpha$ with $c_alpha = (partial^alpha f(a)) / alpha!$ (where $partial^alpha$ denotes the iterated Wirtinger derivatives in the $z$ coordinates), satisfying the Cauchy estimates $|partial^alpha f(a)| <= alpha! M / r^alpha$ where $M := sup_(T(a, r)) |f|$. In particular, the *identity theorem* holds: if $Omega$ is connected and $f in cal(O)(Omega)$ vanishes on a nonempty open subset of $Omega$, then $f equiv 0$.
] <p7-skg-thm-polydisc-cauchy>

#proof[
  Fix $z in Delta(a, r)$ and apply the one-variable Cauchy integral formula (#part-ref(<cha-c02>, [Part VII Chapter 2])) successively in $z_1, dots, z_n$, holding the remaining coordinates fixed; continuity of $f$ on the compact torus $T(a, r)$ justifies Fubini's theorem. For $z in Delta(a, rho)$ with $rho_j < r_j$ and $zeta in T(a, r)$, each factor expands uniformly as
  $
    frac(1, zeta_j - z_j) = sum_(k_j = 0)^infinity frac((z_j - a_j)^(k_j), (zeta_j - a_j)^(k_j + 1)),
  $
  because $|z_j - a_j| / |zeta_j - a_j| <= rho_j / r_j < 1$. Multiplying over $j = 1, dots, n$ and integrating term by term over $T(a, r)$ yields $f(z) = sum_(alpha in NN^n) c_alpha (z - a)^alpha$ with
  $
    c_alpha = frac(1, (2 pi i)^n) integral_(T(a, r)) frac(f(zeta), (zeta - a)^(alpha + bold(1))) dif zeta_1 dots.c dif zeta_n,
  $
  where $bold(1) = (1, dots, 1)$. Differentiating term by term gives $c_alpha = (partial^alpha f(a)) / alpha!$, and bounding the integrand by $M / r^(alpha + bold(1))$ over the $n$-torus of measure $(2 pi)^n r^bold(1)$ yields $|partial^alpha f(a)| <= alpha! M / r^alpha$. For the identity theorem, the set $E := { z in Omega : partial^alpha f(z) = 0 " for all " alpha in NN^n }$ is closed by continuity of derivatives, open by local power-series expansion, and nonempty by hypothesis, hence $E = Omega$ when $Omega$ is connected.
]

The codimension-$n$ distinguished boundary already hints that boundary values in $CC^n$ ($n >= 2$) are vastly overdetermined. The first dramatic manifestation is that holomorphic functions in dimension $n >= 2$ can have no isolated singularities---and, more generally, extend across compact holes with connected complement.

#theorem("Hartogs' extension theorem")[
  Let $n >= 2$, let $Omega subset.eq CC^n$ be a connected open set, and let $K subset.eq Omega$ be a compact subset such that $Omega without K$ is connected. Then every $f in cal(O)(Omega without K)$ extends uniquely to a holomorphic function $F in cal(O)(Omega)$.
] <p7-skg-thm-hartogs>

#proof[
  Choose a smooth cutoff $chi in C_c^infinity (Omega)$ with $chi equiv 1$ on an open neighborhood $U$ of $K$ satisfying $overline(U) subset.eq Omega$. Define $f_0 in C^infinity (Omega)$ by $f_0 := (1 - chi) f$ on $Omega without K$ and $f_0 := 0$ on $U$, and set $g := overline(partial) f_0 = -f overline(partial) chi$ on $Omega without K$, extended by $0$ on $U union (CC^n without Omega)$. Because $op("supp")(overline(partial) chi) subset.eq Omega without U$ is compact and $overline(partial) f = 0$ there, $g = sum_(j=1)^n g_j dif overline(z)_j$ is a compactly supported smooth $(0, 1)$-form on $CC^n$ satisfying the compatibility condition $overline(partial) g = 0$, i.e.,
  $
    frac(partial g_j, partial overline(z)_k) = frac(partial g_k, partial overline(z)_j) quad (1 <= j, k <= n).
  $
  Write $z = (z_1, z')$ with $z' in CC^(n - 1)$ and define $u : CC^n -> CC$ by the one-variable Cauchy transform in $z_1$:
  $
    u(z_1, z') := frac(1, 2 pi i) integral.double_CC frac(g_1 (zeta, z'), zeta - z_1) dif zeta and dif overline(zeta) = -frac(1, pi) integral.double_(RR^2) frac(g_1 (z_1 + w, z'), w) dif A(w),
  $
  where we used $dif zeta and dif overline(zeta) = -2 i dif A(zeta)$ and shifted $zeta = z_1 + w$. Since $1 / w in L_("loc")^1 (CC)$ and $g_1 in C_c^infinity (CC^n)$, differentiating under the integral sign shows $u in C^infinity (CC^n)$. To verify $partial u / partial overline(z)_1 = g_1$, fix $(z_1, z')$, choose $R > 0$ so $g_1 (z_1 + w, z') = 0$ for $|w| >= R$, and apply Stokes' theorem (#part-ref(<dg-ch02>, [Part IX Chapter 2])) on the annulus $epsilon < |w| < R$ to the $1$-form $(g_1 (z_1 + w, z') / w) dif w$. Since $dif ((g_1 / w) dif w) = (partial_(overline(w)) g_1 / w) dif overline(w) and dif w = (2 i / w) (partial_(overline(w)) g_1) dif A(w)$ for $w != 0$,
  $
    frac(partial u, partial overline(z)_1)(z_1, z') = -lim_(epsilon -> 0^+) frac(1, pi) integral.double_(epsilon < |w| < R) frac(partial_(overline(w)) g_1 (z_1 + w, z'), w) dif A(w) = lim_(epsilon -> 0^+) frac(1, 2 pi i) integral_(|w| = epsilon) frac(g_1 (z_1 + w, z'), w) dif w = g_1 (z_1, z').
  $
  For every $k >= 2$, differentiating under the integral sign and applying $partial_(overline(z)_k) g_1 = partial_(overline(z)_1) g_k$ together with the same Cauchy--Pompeiu identity for the compactly supported function $zeta |-> g_k (zeta, z')$ yields
  $
    frac(partial u, partial overline(z)_k)(z_1, z') = -frac(1, pi) integral.double_(RR^2) frac(partial_(overline(w)) g_k (z_1 + w, z'), w) dif A(w) = g_k (z_1, z').
  $
  Hence $overline(partial) u = g$ on $CC^n$. Now choose $R > 0$ such that $op("supp")(chi) subset.eq { |z_1| < R, |z'| < R }$. Because $n >= 2$, the open region ${ |z'| > R }$ is nonempty, lies in the unbounded connected component $W$ of $CC^n without op("supp")(g)$, and satisfies $g_1 (zeta, z') = 0$ for all $zeta in CC$, whence $u equiv 0$ on ${ |z'| > R }$. Since $overline(partial) u = g = 0$ on $W$, the identity theorem (@p7-skg-thm-polydisc-cauchy) forces $u equiv 0$ on all of $W$.

  Finally, set $F := f_0 - u$ on $Omega$. Then $overline(partial) F = g - g = 0$, so $F in cal(O)(Omega)$. We claim that $W$ meets the open set $Omega without op("supp")(chi)$. If $Omega$ is unbounded, points of $Omega$ with norm exceeding $sqrt(2) R$ lie in the connected exterior of that radius, hence in $W without op("supp")(chi)$. If $Omega$ is bounded, choose $p in partial Omega$ maximizing $|z|$ on $overline(Omega)$; the ray ${ t p : t > 1 }$ avoids $overline(Omega)$ and goes to infinity, so it lies in $W$, and because $op("supp")(chi) subset.eq Omega$ is compact, a small ball $B(p, delta)$ avoids $op("supp")(chi) supset.eq op("supp")(g)$ and therefore lies inside $W$, so $B(p, delta) inter Omega$ is a nonempty open subset of $W inter (Omega without op("supp")(chi))$. On that nonempty open set, $chi = 0$ and $u = 0$, giving $F = f$. Because $Omega without K$ is connected, the identity theorem implies $F equiv f$ on $Omega without K$, and uniqueness follows by the identity theorem on $Omega$.
]

#remark([Contrast with $n = 1$ and the Hartogs shell])[
  The proof of @p7-skg-thm-hartogs pinpoints exactly why Hartogs' phenomenon fails in $n = 1$: without auxiliary coordinates $z' in CC^(n - 1)$, the Cauchy transform $u(z) = (2 pi i)^(-1) integral.double_CC g(zeta) / (zeta - z) dif zeta and dif overline(zeta)$ has expansion $-z^(-1) (2 pi i)^(-1) integral.double g(zeta) dif zeta and dif overline(zeta) + O(|z|^(-2))$ as $|z| -> infinity$, so a compactly supported solution of $overline(partial) u = g$ exists iff all holomorphic moments $integral.double zeta^m g dif zeta and dif overline(zeta)$ vanish. Indeed $f(z) = 1 / z in cal(O)(CC without {0})$ has no extension across $0$. Geometrically, in $CC^2$, the *Hartogs shell* $H_epsilon := { |z_1| < 1, 1 - epsilon < |z_2| < 1 } union { |z_1| < epsilon, |z_2| < 1 }$ ($0 < epsilon < 1$) already forces extension to the full bidisc $Delta(0, 1)$ by gluing the one-variable Cauchy integrals $F(z_1, z_2) := (2 pi i)^(-1) integral_(|zeta_2| = r) f(z_1, zeta_2) / (zeta_2 - z_2) dif zeta_2$ ($max(1 - epsilon, |z_2|) < r < 1$); see @p7-skg-exer-hartogs-shell.
] <p7-skg-rem-hartogs-n1>

Hartogs' theorem immediately raises the fundamental geometric question of several complex variables: *which domains $Omega subset.eq CC^n$ are natural domains of existence for holomorphic functions?* Answering this requires complex analogues of convexity and subharmonicity (#part-ref(<cha-c03>, [Part VII Chapter 3])).

#definition("Domain of holomorphy, plurisubharmonic functions, and the Levi form")[
  Let $Omega subset.eq CC^n$ be a domain (connected open set).
  + $Omega$ is a *domain of holomorphy* if there do not exist nonempty open sets $U_1, U_2 subset.eq CC^n$ with $U_2$ connected, $U_1 subset.eq U_2 inter Omega$, and $U_2 without Omega != emptyset$, such that for every $f in cal(O)(Omega)$ there exists $tilde(f) in cal(O)(U_2)$ with $tilde(f)|_(U_1) = f|_(U_1)$.
  + An upper semicontinuous function $phi : Omega -> [-infinity, infinity)$ (not identically $-infinity$) is *plurisubharmonic* (psh) if its restriction $zeta |-> phi(a + zeta b)$ to every complex line $a + CC b$ ($b != 0$) is subharmonic on each component of ${ zeta in CC : a + zeta b in Omega }$, allowing the restriction to be identically $-infinity$ on a component. When $phi in C^2 (Omega, RR)$, this is equivalent to positive semidefiniteness of the *complex Hessian* (Levi matrix):
    $
      sum_(j, k = 1)^n frac(partial^2 phi, partial z_j partial overline(z)_k)(z) w_j overline(w)_k >= 0 quad (forall z in Omega, w in CC^n).
    $
    If the inequality is strict for all $w != 0$, then $phi$ is *strictly plurisubharmonic*.
  + $Omega$ is *pseudoconvex* if it admits a continuous psh exhaustion function $psi : Omega -> RR$ (meaning ${ z in Omega : psi(z) < c }$ is relatively compact in $Omega$ for all $c in RR$).
  + Suppose $Omega$ has $C^2$ boundary with a *defining function* $rho in C^2 (U, RR)$ on a neighborhood $U$ of $overline(Omega)$ such that $Omega = { rho < 0 }$, $partial Omega = { rho = 0 }$, and $nabla rho != 0$ on $partial Omega$. At $p in partial Omega$, the *complex tangent space* is $T_p^(1, 0) (partial Omega) := { w in CC^n : sum_(j=1)^n (partial rho / partial z_j)(p) w_j = 0 }$, and the *Levi form* of $rho$ at $p$ is the Hermitian form
    $
      cal(L)_rho (p; w) := sum_(j, k = 1)^n frac(partial^2 rho, partial z_j partial overline(z)_k)(p) w_j overline(w)_k quad (w in T_p^(1, 0) (partial Omega)).
    $
    The boundary $partial Omega$ is *Levi pseudoconvex* if $cal(L)_rho (p; w) >= 0$ for all $p in partial Omega$ and $w in T_p^(1, 0)(partial Omega)$, and *strictly pseudoconvex* if $cal(L)_rho (p; w) > 0$ for all $w != 0$ in $T_p^(1, 0)(partial Omega)$. Replacing $rho$ by $tilde(rho) = h rho$ ($h > 0$) scales $cal(L)_rho$ by $h(p)$ on $T_p^(1, 0)(partial Omega)$, so these conditions are independent of the defining function and preserved by biholomorphic coordinate changes defined near the boundary.
] <p7-skg-def-psh-levi>

The bridge between function theory and boundary geometry is summarized by the landmark characterization of domains of holomorphy (Cartan--Thullen 1932; Oka 1942/1953, Bremermann 1954, Norguet 1954; H#("\u{00F6}")rmander 1965). For a compact $K subset.eq Omega$, define its *holomorphic hull* $hat(K)_(cal(O)(Omega)) := { z in Omega : |f(z)| <= sup_K |f| " for all " f in cal(O)(Omega) }$.

#theorem("Equivalence of pseudoconvexity and domains of holomorphy")[
  For any domain $Omega subset.eq CC^n$, the following conditions are equivalent:
  + $Omega$ is a domain of holomorphy (in fact, a single $f in cal(O)(Omega)$ is unbounded in every neighborhood of every boundary point);
  + $Omega$ is *holomorphically convex*: $hat(K)_(cal(O)(Omega))$ is compact for every compact $K subset.eq Omega$;
  + $Omega$ is pseudoconvex, equivalently it admits a smooth strictly psh exhaustion. For $Omega != CC^n$, this is also equivalent to $-log op("dist")(z, partial Omega)$ being psh on $Omega$.
  When $partial Omega$ is $C^2$, these are further equivalent to Levi pseudoconvexity of $partial Omega$.
] <p7-skg-thm-levi-equiv>

#remark("Sources for the general Levi problem")[
  The full equivalence is cited, not proved here. The domain-of-holomorphy and holomorphic-convexity equivalence (Cartan--Thullen), including the single unbounded function, is Demailly, *Complex Analytic and Differential Geometry* (2012), Thm. I.6.11. Holomorphic convexity implies existence of a psh exhaustion by Thm. I.6.14; the distance, smoothing, and boundary Levi criteria are Thms. I.7.2 and I.7.12. The converse from pseudoconvexity to domains of holomorphy is the general *Levi problem*; for the $L^2$ solution via Skoda division see Thm. VIII.9.11(a). We give a direct weighted $L^2$ proof in the bounded smooth strictly pseudoconvex case below (@p7-skg-prop-levi-solution).
]

== H#("\u{00F6}")rmander's Weighted $L^2$ Method for the $overline(partial)$-Equation <p7-skg-sec-hormander>

In @p7-skg-thm-hartogs, solving $overline(partial) u = g$ glued local holomorphic data into a global holomorphic function. On a general pseudoconvex domain $Omega subset.eq CC^n$, explicit integral kernels are unavailable; instead, H#("\u{00F6}")rmander's method places $overline(partial)$ in a weighted Hilbert space $L^2 (Omega, e^(-phi))$ and extracts existence from a single integration-by-parts identity whose curvature term is the complex Hessian of $phi$.

Throughout this section, for a real-valued weight $phi in C^2 (Omega)$ and an open set $Omega subset.eq CC^n$, we let $L^2 (Omega, e^(-phi))$ be the Hilbert space of measurable functions with squared norm $||u||_phi^2 := integral_Omega |u|^2 e^(-phi) dif V$ (where $dif V$ is Lebesgue measure on $CC^n tilde.equiv RR^(2 n)$). For $(0, q)$-forms $f = sum'_(|J| = q) f_J dif overline(z)_J$ (summed over strictly increasing multi-indices $J = (j_1 < dots.c < j_q)$), we use the Euclidean coordinate norm $|f|^2 := sum'_(|J| = q) |f_J|^2$ and inner product $chevron.l f, g chevron.r_phi := integral_Omega sum'_(|J| = q) f_J overline(g)_J e^(-phi) dif V$, defining the Hilbert space $L^2_(0, q)(Omega, e^(-phi))$. (Up to a harmless constant factor $2^q$, this agrees with the Riemannian form norm in @p7-skg-def-kahler.) The operator $overline(partial) : L^2_(0, q)(Omega, e^(-phi)) -> L^2_(0, q + 1)(Omega, e^(-phi))$ is taken in the sense of distributions (#part-ref(<cha-c06>, [Part VII Chapter 6])) on its maximal domain $op("Dom")(overline(partial)) := { f in L^2_(0, q) : overline(partial) f in L^2_(0, q + 1) }$; it is closed and densely defined, and therefore possesses a closed densely defined Hilbert-space adjoint $overline(partial)_phi^* : L^2_(0, q + 1)(Omega, e^(-phi)) -> L^2_(0, q)(Omega, e^(-phi))$.

#lemma([Formal adjoint, $overline(partial)$-Neumann boundary condition, and commutator])[
  Let $Omega = { rho < 0 } subset.eq CC^n$ be a bounded smooth domain with defining function $rho in C^infinity (overline(Omega))$ normalized so that $|nabla rho| = 1$ on $partial Omega$, and let $phi in C^2 (overline(Omega), RR)$. Define the weighted differentiation operators
  $
    delta_j := e^phi frac(partial, partial z_j) (e^(-phi) dot.c) = frac(partial, partial z_j) - frac(partial phi, partial z_j) quad (j = 1, dots, n).
  $
  Then for every smooth $(0, 1)$-form $f = sum_(j=1)^n f_j dif overline(z)_j in C^infinity_(0, 1)(overline(Omega))$:
  + $f in op("Dom")(overline(partial)_phi^*)$ if and only if $f$ satisfies the *$overline(partial)$-Neumann boundary condition*
    $
      sum_(j=1)^n f_j frac(partial rho, partial z_j) = 0 quad "on " partial Omega,
    $
    in which case $overline(partial)_phi^* f = -sum_(j=1)^n delta_j f_j$.
  + The commutator of $delta_j$ and $overline(partial)_k := partial / partial overline(z)_k$ is multiplication by the complex Hessian of $phi$:
    $
      [delta_j, overline(partial)_k] = frac(partial^2 phi, partial z_j partial overline(z)_k) quad (1 <= j, k <= n).
    $
] <p7-skg-lem-adjoint-comm>

#proof[
  Since the outward unit normal on $partial Omega$ is $nu = nabla rho$, the divergence theorem gives, for any $u, v in C^infinity (overline(Omega))$,
  $
    integral_Omega (overline(partial)_j u) overline(v) dif V = -integral_Omega u overline((partial_j v)) dif V + integral_(partial Omega) u overline(v) (overline(partial)_j rho) dif S,
  $
  where $dif S$ is Euclidean surface measure on $partial Omega$. Applying this with $v$ replaced by $e^(-phi) f_j$ and summing over $j = 1, dots, n$ gives, for every $u in C^infinity (overline(Omega))$,
  $
    chevron.l overline(partial) u, f chevron.r_phi = -integral_Omega u overline((sum_(j=1)^n delta_j f_j)) e^(-phi) dif V + integral_(partial Omega) u overline((sum_(j=1)^n f_j partial_j rho)) e^(-phi) dif S.
  $
  If $sum_j f_j partial_j rho = 0$ on $partial Omega$, the boundary integral vanishes and density of $C^infinity (overline(Omega))$ in $op("Dom")(overline(partial))$ (via mollification) shows $f in op("Dom")(overline(partial)_phi^*)$ with $overline(partial)_phi^* f = -sum_j delta_j f_j$. Conversely, if $f in op("Dom")(overline(partial)_phi^*)$, testing first against $u in C_c^infinity (Omega)$ identifies $overline(partial)_phi^* f = -sum_j delta_j f_j$, and then testing against arbitrary $u in C^infinity (overline(Omega))$ forces $integral_(partial Omega) u overline((sum_j f_j partial_j rho)) e^(-phi) dif S = 0$, hence $sum_j f_j partial_j rho = 0$ on $partial Omega$. For the commutator, for any $u in C^2 (Omega)$,
  $
    (delta_j overline(partial)_k - overline(partial)_k delta_j) u = (partial_j overline(partial)_k u - (partial_j phi) overline(partial)_k u) - (overline(partial)_k partial_j u - (overline(partial)_k partial_j phi) u - (partial_j phi) overline(partial)_k u) = (partial_j overline(partial)_k phi) u.
  $
]

#theorem("Morrey\u{2013}Kohn\u{2013}H\u{00F6}rmander basic identity")[
  Let $Omega = { rho < 0 } subset.eq CC^n$ be a bounded smooth domain with $|nabla rho| = 1$ on $partial Omega$, and let $phi in C^2 (overline(Omega), RR)$. For every $f = sum_(j=1)^n f_j dif overline(z)_j in C^infinity_(0, 1)(overline(Omega)) inter op("Dom")(overline(partial)_phi^*)$,
  $
    ||overline(partial) f||_phi^2 + ||overline(partial)_phi^* f||_phi^2 = sum_(j, k = 1)^n ||overline(partial)_j f_k||_phi^2 + integral_Omega sum_(j, k = 1)^n frac(partial^2 phi, partial z_j partial overline(z)_k) f_j overline(f)_k e^(-phi) dif V + integral_(partial Omega) sum_(j, k = 1)^n frac(partial^2 rho, partial z_j partial overline(z)_k) f_j overline(f)_k e^(-phi) dif S.
  $
  In particular, if $Omega$ is Levi pseudoconvex, both the first and third terms on the right are nonnegative, yielding the a priori estimate
  $
    ||overline(partial) f||_phi^2 + ||overline(partial)_phi^* f||_phi^2 >= integral_Omega sum_(j, k = 1)^n frac(partial^2 phi, partial z_j partial overline(z)_k) f_j overline(f)_k e^(-phi) dif V.
  $
] <p7-skg-thm-mkh>

#proof[
  Since $overline(partial) f = sum_(j < k) (overline(partial)_j f_k - overline(partial)_k f_j) dif overline(z)_j and dif overline(z)_k$, expanding the squared modulus gives
  $
    |overline(partial) f|^2 = frac(1, 2) sum_(j, k = 1)^n |overline(partial)_j f_k - overline(partial)_k f_j|^2 = sum_(j, k = 1)^n |overline(partial)_j f_k|^2 - sum_(j, k = 1)^n (overline(partial)_k f_j) overline((overline(partial)_j f_k)).
  $
  By @p7-skg-lem-adjoint-comm, $|overline(partial)_phi^* f|^2 = sum_(j, k = 1)^n (delta_j f_j) overline((delta_k f_k))$, so
  $
    ||overline(partial) f||_phi^2 + ||overline(partial)_phi^* f||_phi^2 = sum_(j, k = 1)^n ||overline(partial)_j f_k||_phi^2 + sum_(j, k = 1)^n integral_Omega ((delta_j f_j) overline((delta_k f_k)) - (overline(partial)_k f_j) overline((overline(partial)_j f_k))) e^(-phi) dif V.
  $
  Integrate each of the two pieces in the last sum by parts. First, since $integral_Omega (delta_j u) overline(v) e^(-phi) dif V = -integral_Omega u overline((overline(partial)_j v)) e^(-phi) dif V + integral_(partial Omega) u overline(v) (partial_j rho) e^(-phi) dif S$,
  $
    sum_(j, k) integral_Omega (delta_j f_j) overline((delta_k f_k)) e^(-phi) dif V = -sum_(j, k) integral_Omega f_j overline((overline(partial)_j delta_k f_k)) e^(-phi) dif V + sum_k integral_(partial Omega) (sum_j f_j partial_j rho) overline((delta_k f_k)) e^(-phi) dif S,
  $
  and the boundary integral vanishes identically by the $overline(partial)$-Neumann boundary condition $sum_j f_j partial_j rho = 0$ on $partial Omega$. Second, integrating $overline(partial)_k$ by parts in the other term yields
  $
    -sum_(j, k) integral_Omega (overline(partial)_k f_j) overline((overline(partial)_j f_k)) e^(-phi) dif V = sum_(j, k) integral_Omega f_j overline((delta_k overline(partial)_j f_k)) e^(-phi) dif V - sum_(j, k) integral_(partial Omega) f_j overline((overline(partial)_j f_k)) (overline(partial)_k rho) e^(-phi) dif S.
  $
  Combining the two interior integrals and invoking @p7-skg-lem-adjoint-comm ($delta_k overline(partial)_j - overline(partial)_j delta_k = partial_k overline(partial)_j phi$, whose complex conjugate for real $phi$ is $partial_j overline(partial)_k phi$) produces exactly the weight-curvature integral $integral_Omega sum_(j, k) (partial_j overline(partial)_k phi) f_j overline(f)_k e^(-phi) dif V$.

  To evaluate the remaining boundary integral, observe that because $sum_j f_j partial_j rho = 0$ on $partial Omega$ and $rho$ is real, the $(1, 0)$ vector field $L := sum_(j=1)^n f_j partial_j$ is *tangent to $partial Omega$* (both its real and imaginary parts annihilate $rho$ on $partial Omega$). Moreover, the complex-conjugate function $h := sum_(k=1)^n overline(f)_k overline(partial)_k rho$ vanishes identically on $partial Omega$. Therefore its tangential derivative $L(h)$ vanishes identically on $partial Omega$:
  $
    0 = sum_(j=1)^n f_j partial_j (sum_(k=1)^n overline(f)_k overline(partial)_k rho) = sum_(j, k = 1)^n f_j overline((overline(partial)_j f_k)) (overline(partial)_k rho) + sum_(j, k = 1)^n frac(partial^2 rho, partial z_j partial overline(z)_k) f_j overline(f)_k quad "on " partial Omega.
  $
  Substituting $-sum_(j, k) f_j overline((overline(partial)_j f_k)) (overline(partial)_k rho) = sum_(j, k) (partial_j overline(partial)_k rho) f_j overline(f)_k$ into the boundary integral completes the proof of the identity. Finally, since $w := (f_1 (p), dots, f_n (p))$ belongs to $T_p^(1, 0)(partial Omega)$ at every $p in partial Omega$, Levi pseudoconvexity gives $cal(L)_rho(p; w) >= 0$, making the boundary integral nonnegative.
]

Notice the structural beauty of @p7-skg-thm-mkh: it is the flat-domain prototype of the *Bochner--Kodaira--Nakano identity* (@p7-skg-thm-bkn-kodaira), splitting the energy of $overline(partial) + overline(partial)_phi^*$ into an interior Sobolev gradient term, an interior bundle/weight curvature term, and a boundary Levi-curvature term. Abstract Hilbert-space duality now converts the a priori estimate immediately into an existence theorem with sharp $L^2$ control.

#theorem([H#("\u{00F6}")rmander's weighted $L^2$ existence theorem])[
  Let $Omega subset.eq CC^n$ be a pseudoconvex domain and let $phi in C^2 (Omega, RR)$ be strictly plurisubharmonic with lowest complex-Hessian eigenvalue bounded below by a continuous positive function $c : Omega -> (0, infinity)$, i.e.,
  $
    sum_(j, k = 1)^n frac(partial^2 phi, partial z_j partial overline(z)_k)(z) w_j overline(w)_k >= c(z) |w|^2 quad (forall z in Omega, w in CC^n).
  $
  Then for every $(0, 1)$-form $g in L^2_(0, 1)(Omega, e^(-phi))$ satisfying $overline(partial) g = 0$ (in the sense of distributions) and $integral_Omega |g|^2 c^(-1) e^(-phi) dif V < infinity$, there exists $u in L^2 (Omega, e^(-phi))$ such that $overline(partial) u = g$ and
  $
    ||u||_phi^2 = integral_Omega |u|^2 e^(-phi) dif V <= integral_Omega |g|^2 c^(-1) e^(-phi) dif V.
  $
  (The higher-degree version in H#("\u{00F6}")rmander (1965) holds for $overline(partial)$-closed $(0, q)$-forms $g$ ($1 <= q <= n$) with $c(z)$ replaced by the sum of the $q$ smallest eigenvalues of $(partial_j overline(partial)_k phi)(z)$, yielding a $(0, q - 1)$-form $u$ solving $overline(partial) u = g$.)
] <p7-skg-thm-hormander>

#proof[
  First suppose $Omega$ is bounded with smooth Levi-pseudoconvex boundary and $phi in C^2 (overline(Omega))$. Let $T := overline(partial) : L^2 (Omega, e^(-phi)) -> L^2_(0, 1)(Omega, e^(-phi))$ and $S := overline(partial) : L^2_(0, 1)(Omega, e^(-phi)) -> L^2_(0, 2)(Omega, e^(-phi))$ be the maximal closed densely defined extensions. By the graph-core density lemma for the $overline(partial)$-Neumann problem (H#("\u{00F6}")rmander (1965), Prop. 1.2.4), $C^infinity_(0, 1)(overline(Omega)) inter op("Dom")(T^*)$ is dense in $op("Dom")(S) inter op("Dom")(T^*)$ under the graph norm $f |-> (||f||_phi^2 + ||S f||_phi^2 + ||T^* f||_phi^2)^(1 / 2)$. Passing to the limit in @p7-skg-thm-mkh therefore gives
  $
    integral_Omega c |f|^2 e^(-phi) dif V <= ||S f||_phi^2 + ||T^* f||_phi^2 quad (forall f in op("Dom")(S) inter op("Dom")(T^*)).
  $
  Since $overline(partial)^2 = 0$, we have $op("im")(T) subset.eq ker(S)$, hence $(ker S)^perp subset.eq (op("im") T)^perp = ker(T^*) subset.eq op("Dom")(T^*)$. Given any $f in op("Dom")(T^*)$, write its orthogonal decomposition in $L^2_(0, 1)(Omega, e^(-phi))$ as $f = f_1 + f_2$ with $f_1 in ker(S)$ and $f_2 in (ker S)^perp$. Then $f_1 = f - f_2 in op("Dom")(T^*) inter ker(S)$, $S f_1 = 0$, and $T^* f_1 = T^* f$. Because $g in ker(S)$, we have $chevron.l f_2, g chevron.r_phi = 0$, so Cauchy--Schwarz and the basic estimate give
  $
    |chevron.l f, g chevron.r_phi|^2 = |chevron.l f_1, g chevron.r_phi|^2 <= (integral_Omega |g|^2 c^(-1) e^(-phi) dif V) (integral_Omega c |f_1|^2 e^(-phi) dif V) <= M^2 ||T^* f||_phi^2,
  $
  where $M := (integral_Omega |g|^2 c^(-1) e^(-phi) dif V)^(1 / 2)$. Consequently, the $CC$-linear functional $ell(T^* f) := chevron.l f, g chevron.r_phi$ is well-defined and bounded on $op("im")(T^*) subset.eq L^2 (Omega, e^(-phi))$ with $||ell|| <= M$. Extending $ell$ continuously to $overline(op("im")(T^*))$ and by $0$ on its orthogonal complement and invoking the Riesz representation theorem (#part-ref(<co4-unit-functional>, [Part VI Chapter 8])) produces $u in L^2 (Omega, e^(-phi))$ with $||u||_phi <= M$ satisfying
  $
    chevron.l T^* f, u chevron.r_phi = chevron.l f, g chevron.r_phi quad (forall f in op("Dom")(T^*)).
  $
  Because $T$ is closed and densely defined, $(T^*)^* = T$, so this identity means precisely $u in op("Dom")(T)$ and $T u = g$, with $||u||_phi^2 <= M^2$.

  For an arbitrary pseudoconvex domain $Omega$ and $phi in C^2 (Omega)$, take a smooth strictly psh exhaustion function $psi : Omega -> RR$ by Demailly, Thm. I.7.2 and exhaust $Omega$ by bounded smooth strictly pseudoconvex sublevel sets $Omega_nu := { psi < c_nu }$ ($overline(Omega_nu) subset.eq Omega$ compact) ($c_nu -> infinity$, choosing regular values via Sard's theorem). Solving $overline(partial) u_nu = g|_(Omega_nu)$ on each $Omega_nu$ yields solutions bounded uniformly by $||u_nu||_(L^2 (Omega_nu, e^(-phi)))^2 <= M^2$. Extending $u_nu$ by $0$ outside $Omega_nu$, weak compactness of closed balls in the Hilbert space $L^2 (Omega, e^(-phi))$ extracts a weak subsequential limit $u$ with $||u||_phi^2 <= M^2$ by weak lower semicontinuity. Any compactly supported test form is supported in $Omega_nu$ for all sufficiently large $nu$; testing there and passing to the weak limit proves $overline(partial) u = g$ on $Omega$.
]

Here is the direct application of @p7-skg-thm-hormander to the bounded smooth strictly pseudoconvex case of the Levi problem.

#proposition("Solution of the Levi problem on smooth strictly pseudoconvex domains")[
  Every bounded smooth strictly pseudoconvex domain $Omega = { rho < 0 } subset.eq CC^n$ is a domain of holomorphy: for every boundary point $p in partial Omega$, there exists $F in cal(O)(Omega)$ that cannot extend holomorphically across $p$. Smoothness makes the domain locally connected on the inner side of the boundary, so these pointwise obstructions rule out a common extension as in @p7-skg-def-psh-levi.
] <p7-skg-prop-levi-solution>

#proof[
  Fix $p in partial Omega$ and write the second-order Taylor expansion of $rho$ at $p$:
  $
    rho(z) = 2 op("Re") P_p (z) + sum_(j, k = 1)^n frac(partial^2 rho, partial z_j partial overline(z)_k)(p) (z_j - p_j) overline((z_k - p_k)) + o(|z - p|^2),
  $
  where the holomorphic quadratic *Levi polynomial* is
  $
    P_p (z) := sum_(j=1)^n frac(partial rho, partial z_j)(p) (z_j - p_j) + frac(1, 2) sum_(j, k = 1)^n frac(partial^2 rho, partial z_j partial z_k)(p) (z_j - p_j)(z_k - p_k).
  $
  If $P_p(z) = 0$, the normal component of $z-p$ relative to the complex tangent has size $O(|z-p|^2)$, since the nonzero complex linear part of $P_p$ vanishes precisely on that tangent. The mixed Hessian term in the Taylor formula is therefore bounded below by a positive multiple of $|z-p|^2$ for all such $z != p$ sufficiently close to $p$, by strict tangential positivity. (For $n=1$, the only nearby zero of $P_p$ is $p$.) Thus $rho(z)>0$ at every such $z != p$ in some ball $B(p,r)$. Hence $P_p(z) != 0$ on $overline(Omega) inter B(p, r) without {p}$. Choose $chi in C_c^infinity (B(p, r))$ with $chi equiv 1$ on $B(p, r / 2)$, and define the $(0, 1)$-form $g := overline(partial) (chi / P_p^n) = (overline(partial) chi) / P_p^n$ on $Omega inter B(p, r)$, extended by $0$ on $Omega without B(p, r)$. Because $op("supp")(overline(partial) chi)$ avoids $p$, $g$ is smooth and bounded on $overline(Omega)$ with $overline(partial) g = 0$. Applying @p7-skg-thm-hormander with the strictly psh weight $phi(z) := |z|^2$ (for which $c equiv 1$ and $e^(-phi)$ is bounded above and below on bounded $Omega$) gives $u in L^2 (Omega)$ solving $overline(partial) u = g$. Then $F := chi / P_p^n - u$ satisfies $overline(partial) F = g - g = 0$, so $F in cal(O)(Omega)$ (by elliptic regularity of $overline(partial)$ on functions, or Weyl's lemma since $Delta F = 4 sum_j partial_j overline(partial)_j F = 0$). However, since $|P_p(z)| <= C |z - p|$ on $B(p, r / 2)$, we have $|P_p(z)|^(-2 n) >= C^(-2 n) |z - p|^(-2 n)$, whose integral over an interior solid cone at $p$ contained in $Omega inter B(p, epsilon)$ diverges in real dimension $2 n$. Thus $chi / P_p^n in.not L^2 (Omega inter B(p, epsilon))$ while $u in L^2 (Omega)$, forcing $F in.not L^2 (Omega inter B(p, epsilon))$. Hence $F$ is unbounded near $p$ and cannot extend holomorphically across $p$.
]

A much stronger extension result allows weighted square-integrable data on a hyperplane to be extended with a uniform norm bound. The sharp form below is cited from B#("\u{0142}")ocki, *Invent. Math.* 193 (2013), Thm. 1, taking the planar domain there to be the disc of radius $R$.

#theorem([Ohsawa--Takegoshi $L^2$ extension theorem])[
  Let $Omega subset.eq CC^n$ be a bounded pseudoconvex domain contained in ${ |z_n| < R }$, let $H := { z in CC^n : z_n = 0 }$, and let $phi$ be a plurisubharmonic function on $Omega$. Then for every holomorphic function $f in cal(O)(Omega inter H)$ with $integral_(Omega inter H) |f|^2 e^(-phi) dif V' < infinity$ (where $dif V'$ is Lebesgue measure on $CC^(n - 1)$), there exists $F in cal(O)(Omega)$ such that $F|_(Omega inter H) = f$ and
  $
    integral_Omega |F|^2 e^(-phi) dif V <= pi R^2 integral_(Omega inter H) |f|^2 e^(-phi) dif V'.
  $
] <p7-skg-thm-ohsawa-takegoshi>

#remark("Mechanism of the Ohsawa--Takegoshi estimate and applications")[
  Even locally in a product chart, a naive cutoff of the extension $f(z')$ has a $overline(partial)$-error of size $O(1 / epsilon)$ on a transverse annulus of radius $epsilon$. A singular weight containing $2 log |z_n|$ forces a holomorphic correction to vanish on $H$, but with nonzero data and a smooth original weight the naive error bound diverges. The extension argument needs a refined weighted inequality (see B#("\u{0142}")ocki, Thm. 2), not merely @p7-skg-thm-hormander applied with the singular weight. The sharp coefficient $pi R^2$ is forced already on a product domain with zero weight and constant data, by the mean-value inequality in the normal disc. Applications of extension estimates include Siu's invariance of plurigenera and Suita's conjecture for Bergman kernels.
] <p7-skg-rem-ot>

== Complex Manifolds, Dolbeault Cohomology, and K#("\u{00E4}")hler Identities <p7-skg-sec-kahler-identities>

We now globalize complex analysis from domains in $CC^n$ to complex manifolds, building on smooth manifolds, differential forms, and Riemannian geometry (#part-ref(<dg-ch02>, [Part IX Chapter 2]), #part-ref(<dg-ch04>, [Chapter 4]), #part-ref(<dg-extC-sec-kahler>, [Extended Note 3])).

#definition("Almost complex structures, Nijenhuis tensor, and complex manifolds")[
  A *complex manifold* of complex dimension $n$ is a smooth $2 n$-dimensional manifold $X$ equipped with a maximal atlas of charts $phi_alpha : U_alpha -> V_alpha subset.eq CC^n$ whose transition maps $phi_beta compose phi_alpha^(-1)$ are biholomorphic. Multiplication by $i$ on each coordinate tangent space glues to a smooth *almost complex structure* $J in op("End")(T X)$ with $J^2 = -op("id")$, decomposing the complexified tangent bundle into $(plus.minus i)$-eigenbundles:
  $
    T_CC X := T X times.o_RR CC = T^(1, 0) X plus.o T^(0, 1) X, quad T^(0, 1) X = overline(T^(1, 0) X).
  $
  For any smooth almost complex structure $J$ on a $2 n$-manifold $X$, its *Nijenhuis tensor* is the skew-symmetric $(1, 2)$-tensor
  $
    N_J (U, V) := [J U, J V] - [U, V] - J[J U, V] - J[U, J V] quad (U, V in Gamma(T X)).
  $
] <p7-skg-def-complex-manifold>

#theorem("Newlander\u{2013}Nirenberg integrability theorem")[
  An almost complex structure $J$ on a smooth $2 n$-manifold $X$ is *integrable* (induced by a complex manifold atlas) if and only if $N_J equiv 0$. Equivalently, $[Gamma(T^(1, 0) X), Gamma(T^(1, 0) X)] subset.eq Gamma(T^(1, 0) X)$, or on complexified $1$-forms $d(Omega^(1, 0)(X)) subset.eq Omega^(2, 0)(X) plus.o Omega^(1, 1)(X)$.
] <p7-skg-thm-newlander-nirenberg>

#remark("Analytic depth of integrability")[
  The algebraic equivalences with the bracket and differential-form conditions follow by projecting brackets onto the two eigenbundles and using the formula for $d$ of a $1$-form. The passage from an involutive eigenspace distribution to complex charts in the smooth category is the deep direction, cited from A. Newlander and L. Nirenberg, *Ann. of Math.* 65 (1957), 391--404; see also Demailly, Thm. VIII.11.8. In real dimension two the complex eigenbundles have rank one, so involutivity is automatic. In higher dimension it need not hold; for instance, the octonionic almost complex structure on $S^6$ is not integrable.
] <p7-skg-rem-nn>

#definition([$(p, q)$-forms and Dolbeault cohomology])[
  On a complex $n$-manifold $X$, the dual splitting $T_CC^* X = Lambda^(1, 0) T^* X plus.o Lambda^(0, 1) T^* X$ induces the bidegree decomposition of smooth complex-valued $k$-forms:
  $
    Omega^k (X; CC) = plus.o.big_(p + q = k) Omega^(p, q)(X), quad Omega^(p, q)(X) := Gamma(X, Lambda^p (T^(1, 0) X)^* times.o Lambda^q (T^(0, 1) X)^*).
  $
  By integrability (@p7-skg-thm-newlander-nirenberg), the exterior derivative splits into bidegree-$(1, 0)$ and $(0, 1)$ pieces $d = partial + overline(partial)$, where $partial : Omega^(p, q) -> Omega^(p + 1, q)$ and $overline(partial) : Omega^(p, q) -> Omega^(p, q + 1)$. Expanding $0 = d^2 = partial^2 + (partial overline(partial) + overline(partial) partial) + overline(partial)^2$ by bidegree yields
  $
    partial^2 = 0, quad overline(partial)^2 = 0, quad partial overline(partial) + overline(partial) partial = 0.
  $
  For each fixed $p in {0, dots, n}$, $(Omega^(p, bullet)(X), overline(partial))$ is the *Dolbeault complex*, and its cohomology
  $
    H_(overline(partial))^(p, q)(X) := frac(ker(overline(partial) : Omega^(p, q)(X) -> Omega^(p, q + 1)(X)), op("im")(overline(partial) : Omega^(p, q - 1)(X) -> Omega^(p, q)(X)))
  $
  is the *$(p, q)$-Dolbeault cohomology* of $X$. By the $overline(partial)$-Poincar#("\u{00E9}") lemma on polydiscs (Demailly, Lem. I.3.29) and fine-sheaf resolution theory (#part-ref(<p5-note-derived>, [Part V, Extended Note 3])), there is a canonical *Dolbeault isomorphism* $H_(overline(partial))^(p, q)(X) tilde.equiv H^q (X, Omega_X^p)$, where $Omega_X^p$ is the sheaf of holomorphic $p$-forms.
] <p7-skg-def-dolbeault>

#definition([Hermitian and K#("\u{00E4}")hler metrics])[
  A *Hermitian metric* on a complex manifold $X$ is a $J$-invariant Riemannian metric $g$ ($g(J U, J V) = g(U, V)$). Its *fundamental $(1, 1)$-form* is defined by $omega(U, V) := g(J U, V)$ (#part-ref(<dg-extC-sec-kahler>, [Part IX, Extended Note 3])), and the associated sesquilinear Hermitian tensor is $h := g - i omega$. In local holomorphic coordinates $(z_1, dots, z_n)$,
  $
    h = sum_(j, k = 1)^n g_(j overline(k)) dif z_j times.o dif overline(z)_k, quad omega = frac(i, 2) sum_(j, k = 1)^n g_(j overline(k)) dif z_j and dif overline(z)_k,
  $
  where $(g_(j overline(k))(z))$ is a smooth positive-definite Hermitian matrix ($g_(j overline(k)) = 2 g(partial / partial z_j, partial / partial overline(z)_k)$ for the $CC$-bilinear extension of $g$, so the standard Euclidean metric $g = sum_j (dif x_j^2 + dif y_j^2)$ has $g_(j overline(k)) = delta_(j k)$ and $omega = sum_j dif x_j and dif y_j = (i / 2) sum_j dif z_j and dif overline(z)_j$). The metric is *K#("\u{00E4}")hler* if $dif omega = 0$.
] <p7-skg-def-kahler>

Key examples of K#("\u{00E4}")hler manifolds include $CC^n$, every complex torus $CC^n / Lambda$, complex projective space $PP^n (CC)$ equipped with the *Fubini--Study metric* $omega_("FS") = (i / (2 pi)) partial overline(partial) log(|Z_0|^2 + dots.c + |Z_n|^2)$ (in homogeneous coordinates), and *every complex submanifold* $Y subset.eq X$ of a K#("\u{00E4}")hler manifold $(X, omega)$ (because the pullback $iota^* omega$ remains a positive closed $(1, 1)$-form)---in particular, every smooth projective algebraic variety (#part-ref(<ag-unit-projective>, [Part X Chapter 8])) is compact K#("\u{00E4}")hler.
The Fubini--Study expression in homogeneous coordinates means its pullback along any local holomorphic lift to $CC^(n+1) without {0}$: changing the lift adds the logarithm of the squared modulus of a nonvanishing holomorphic function to the potential, which $partial overline(partial)$ annihilates.

#lemma([K#("\u{00E4}")hler normal coordinates])[
  A Hermitian metric $h = sum_(j, k) g_(j overline(k)) dif z_j times.o dif overline(z)_k$ on $X$ is K#("\u{00E4}")hler if and only if around every point $p in X$ there exist local holomorphic coordinates $(w_1, dots, w_n)$ centered at $p$ in which the metric agrees with the flat Euclidean metric to first order:
  $
    g_(j overline(k)) (w) = delta_(j k) + O(|w|^2).
  $
] <p7-skg-lem-normal-coords>

#proof[
  If $g_(j overline(k))(w) = delta_(j k) + O(|w|^2)$, then all first derivatives of $g_(j overline(k))$ vanish at $p$, so $dif omega(p) = 0$. Conversely, suppose $dif omega = 0$, which is equivalent to $partial omega = 0$ (and its conjugate $overline(partial) omega = 0$), i.e., $partial g_(j overline(k)) / partial z_ell = partial g_(ell overline(k)) / partial z_j$ for all $j, k, ell$. Applying a constant $op("GL")(n, CC)$ change of coordinates centered at $p$, we may assume $g_(j overline(k))(0) = delta_(j k)$. Expanding to first order and using Hermiticity $g_(j overline(k)) = overline(g_(k overline(j)))$ gives
  $
    g_(j overline(k))(z) = delta_(j k) + sum_(ell = 1)^n (a_(j overline(k) ell) z_ell + overline(a_(k overline(j) ell)) overline(z)_ell) + O(|z|^2),
  $
  where the K#("\u{00E4}")hler condition at $0$ is precisely the symmetry $a_(j overline(k) ell) = a_(ell overline(k) j)$. Define new holomorphic coordinates near $0$ by
  $
    w_k := z_k + frac(1, 2) sum_(j, ell = 1)^n a_(j overline(k) ell) z_j z_ell quad (k = 1, dots, n).
  $
  By the symmetry $a_(j overline(k) ell) = a_(ell overline(k) j)$, we have $dif w_k = dif z_k + sum_(j, ell) a_(j overline(k) ell) z_ell dif z_j$, so
  $
    sum_(m=1)^n dif w_m times.o dif overline(w)_m = sum_(j, k = 1)^n (delta_(j k) + sum_(ell = 1)^n (a_(j overline(k) ell) z_ell + overline(a_(k overline(j) ell)) overline(z)_ell)) dif z_j times.o dif overline(z)_k + O(|z|^2) = h + O(|z|^2).
  $
  Thus in the $w$-coordinates $h$ has matrix $delta_(j k) + O(|w|^2)$.
]

On any Hermitian manifold $(X, g, omega)$, the Riemannian metric $g$ induces a pointwise Hermitian inner product $chevron.l alpha, beta chevron.r_g$ on $Omega^(p, q)(X)$ (linear in $alpha$, conjugate-linear in $beta$) and a global $L^2$ inner product $chevron.l alpha, beta chevron.r := integral_X chevron.l alpha, beta chevron.r_g dif V_g$ (with $dif V_g = omega^n / n!$). Define the *Lefschetz operator* $L : Omega^(p, q)(X) -> Omega^(p + 1, q + 1)(X)$ by $L alpha := omega and alpha$, its pointwise Hermitian adjoint *dual Lefschetz operator* $Lambda := L^* : Omega^(p, q)(X) -> Omega^(p - 1, q - 1)(X)$, the formal $L^2$ adjoints $d^*, partial^*, overline(partial)^*$, and the three Hodge Laplacians
$
  Delta_d := d d^* + d^* d, quad Delta_partial := partial partial^* + partial^* partial, quad Delta_(overline(partial)) := overline(partial) overline(partial)^* + overline(partial)^* overline(partial).
$

#theorem([The K#("\u{00E4}")hler identities and equality of Laplacians])[
  On any K#("\u{00E4}")hler manifold $(X, omega)$, the operators $L, Lambda, partial, overline(partial)$ and their formal adjoints satisfy the *K#("\u{00E4}")hler identities*
  $
    [Lambda, overline(partial)] = -i partial^*, quad [Lambda, partial] = i overline(partial)^*, quad [L, overline(partial)^*] = -i partial, quad [L, partial^*] = i overline(partial).
  $
  Consequently, the cross-anticommutators vanish ($partial overline(partial)^* + overline(partial)^* partial = 0$ and $overline(partial) partial^* + partial^* overline(partial) = 0$), and the three Laplacians coincide up to a factor of $2$:
  $
    Delta_d = 2 Delta_partial = 2 Delta_(overline(partial)).
  $
] <p7-skg-thm-kahler-identities>

#proof[
  The last two K#("\u{00E4}")hler identities are the formal $L^2$ adjoints of the first two (since $L^* = Lambda$ and $i^* = -i$). Fix an arbitrary point $p in X$ and choose K#("\u{00E4}")hler normal coordinates $(z_1, dots, z_n)$ centered at $p$ (@p7-skg-lem-normal-coords) so that $g_(j overline(k))(z) = delta_(j k) + O(|z|^2)$. Because $Lambda$ depends only on $g$ (zeroth order), while $partial^*, overline(partial)^*$ and the first-order commutators $[Lambda, overline(partial)], [Lambda, partial]$ depend at $p$ only on $g(p)$ and the first derivatives $dif g(p) = 0$, it suffices to prove the identities on flat Euclidean $CC^n$ with $g = sum_(j=1)^n (dif x_j^2 + dif y_j^2)$ and $omega = (i / 2) sum_(j=1)^n dif z_j and dif overline(z)_j$.

  On flat $CC^n$, ${dif x_j, dif y_j}$ is an orthonormal coframe, so $chevron.l dif z_j, dif z_k chevron.r_g = chevron.l dif overline(z)_j, dif overline(z)_k chevron.r_g = 2 delta_(j k)$ and $chevron.l dif z_j, dif overline(z)_k chevron.r_g = 0$. Let $e_j := dif z_j and (-)$ and $overline(e)_j := dif overline(z)_j and (-)$, with pointwise Hermitian adjoints $e_j^*, overline(e)_j^*$. Then $e_j^* (dif z_k) = 2 delta_(j k)$ (so $e_j^* = 2 iota_(partial_j)$ and $overline(e)_j^* = 2 iota_(overline(partial)_j)$), yielding the canonical anticommutation relations
  $
    {e_j, e_k^*} = 2 delta_(j k), quad {overline(e)_j, overline(e)_k^*} = 2 delta_(j k),
  $
  while every other anticommutator among ${e_j, e_k^*, overline(e)_j, overline(e)_k^*}$ vanishes. Since $L = (i / 2) sum_j e_j overline(e)_j$, taking the adjoint yields $Lambda = -(i / 2) sum_j overline(e)_j^* e_j^*$. In flat $L^2 (CC^n, dif V)$, integration by parts gives $(partial_j)^* = -overline(partial)_j$ and $(overline(partial)_j)^* = -partial_j$; writing $partial = sum_k partial_k e_k$ and $overline(partial) = sum_k overline(partial)_k overline(e)_k$ therefore gives $partial^* = -sum_k overline(partial)_k e_k^*$ and $overline(partial)^* = -sum_k partial_k overline(e)_k^*$.

  Using the algebra identity $[A B, C] = A {B, C} - {A, C} B$ with $A = overline(e)_j^*$, $B = e_j^*$, we find $[overline(e)_j^* e_j^*, overline(e)_k] = 0 - 2 delta_(j k) e_j^* = -2 delta_(j k) e_j^*$ and $[overline(e)_j^* e_j^*, e_k] = 2 delta_(j k) overline(e)_j^* - 0 = 2 delta_(j k) overline(e)_j^*$. Since the constant-coefficient derivatives $partial_k, overline(partial)_k$ commute with $e_j^*, overline(e)_j^*$,
  $
    [Lambda, overline(partial)] = -frac(i, 2) sum_(j, k = 1)^n overline(partial)_k [overline(e)_j^* e_j^*, overline(e)_k] = i sum_(j=1)^n overline(partial)_j e_j^* = -i (-sum_(j=1)^n overline(partial)_j e_j^*) = -i partial^*,
  $
  $
    [Lambda, partial] = -frac(i, 2) sum_(j, k = 1)^n partial_k [overline(e)_j^* e_j^*, e_k] = -i sum_(j=1)^n partial_j overline(e)_j^* = i (-sum_(j=1)^n partial_j overline(e)_j^*) = i overline(partial)^*.
  $
  This proves the K#("\u{00E4}")hler identities at $p$, hence globally on $X$.

  For the Laplacians, substitute $overline(partial)^* = -i [Lambda, partial]$ and use $partial^2 = 0$:
  $
    i (partial overline(partial)^* + overline(partial)^* partial) = partial (Lambda partial - partial Lambda) + (Lambda partial - partial Lambda) partial = partial Lambda partial - partial^2 Lambda + Lambda partial^2 - partial Lambda partial = 0,
  $
  and taking adjoints gives $overline(partial) partial^* + partial^* overline(partial) = 0$. Next, using $partial^* = i [Lambda, overline(partial)]$, $overline(partial)^* = -i [Lambda, partial]$, and $partial overline(partial) = -overline(partial) partial$,
  $
    Delta_partial = i (partial Lambda overline(partial) - partial overline(partial) Lambda + Lambda overline(partial) partial - overline(partial) Lambda partial)
    = -i (overline(partial) Lambda partial - overline(partial) partial Lambda + Lambda partial overline(partial) - partial Lambda overline(partial)) = Delta_(overline(partial)).
  $
  Finally, expanding $Delta_d = (partial + overline(partial))(partial^* + overline(partial)^*) + (partial^* + overline(partial)^*)(partial + overline(partial)) = Delta_partial + Delta_(overline(partial)) + (partial overline(partial)^* + overline(partial)^* partial) + (overline(partial) partial^* + partial^* overline(partial))$ gives $Delta_d = Delta_partial + Delta_(overline(partial)) = 2 Delta_partial = 2 Delta_(overline(partial))$.
]

== Hodge Decomposition, Hard Lefschetz, and Kodaira Vanishing and Embedding <p7-skg-sec-hodge-kodaira>

Because $Delta_d = 2 Delta_(overline(partial))$ preserves bidegree $(p, q)$, harmonic analysis on a compact K#("\u{00E4}")hler manifold locks complex-analytic invariants rigidly to de Rham topology (#part-ref(<dg-ch07>, [Part IX Chapter 7])).

#theorem([Hodge decomposition, symmetries, and the $partial overline(partial)$-lemma])[
  Let $(X, omega)$ be a compact K#("\u{00E4}")hler manifold of complex dimension $n$. Write $cal(H)^(p, q)(X) := ker(Delta_(overline(partial))|_(Omega^(p, q)))$ and $h^(p, q)(X) := dim_CC H_(overline(partial))^(p, q)(X)$. Then:
  + *(Hodge decomposition)* Every complex de Rham cohomology group splits canonically (independently of the choice of K#("\u{00E4}")hler metric $omega$) as
    $
      H^k (X; CC) tilde.equiv plus.o.big_(p + q = k) H_(overline(partial))^(p, q)(X),
    $
    with $H_(overline(partial))^(p, q)(X) tilde.equiv cal(H)^(p, q)(X)$ finite-dimensional.
  + *(Hodge symmetry and Serre duality)* Complex conjugation gives $H^(p, q)(X) = overline(H^(q, p)(X))$, hence $h^(p, q) = h^(q, p)$, and integration induces the Serre duality pairing between $H_(overline(partial))^(p, q)(X)$ and $H_(overline(partial))^(n-p, n-q)(X)$, so $h^(p, q) = h^(n - p, n - q)$.
  + *(Topological obstructions)* Every odd Betti number $b_(2 k + 1)(X) = 2 sum_(p < q, p + q = 2 k + 1) h^(p, q)$ is *even*, and every even Betti number $b_(2 k)(X) >= 1$ for $0 <= k <= n$.
  + *($partial overline(partial)$-lemma)* If a $d$-closed form $alpha in Omega^(p, q)(X)$ is $d$-exact, $partial$-exact, or $overline(partial)$-exact, then $alpha = partial overline(partial) beta$ for some $beta in Omega^(p - 1, q - 1)(X)$. (If $alpha$ is a real $d$-exact $(1, 1)$-form, $alpha = i partial overline(partial) u$ for a real $u in C^infinity (X, RR)$ unique up to an additive constant on each component.)
] <p7-skg-thm-hodge-decomp>

#proof[
  By the Riemannian Hodge theorem (#part-ref(<p9-ih-thm-hodge>, [Part IX, Extended Note 7])) applied to the elliptic self-adjoint Laplacians $Delta_d$ and $Delta_(overline(partial))$, we have $H^k (X; CC) tilde.equiv cal(H)^k (X) := ker(Delta_d|_(Omega^k))$ and $H_(overline(partial))^(p, q)(X) tilde.equiv cal(H)^(p, q)(X)$. Since $Delta_d = 2 Delta_(overline(partial))$ (@p7-skg-thm-kahler-identities) commutes with projection onto $(p, q)$-components, a $k$-form $alpha = sum_(p + q = k) alpha^(p, q)$ is $Delta_d$-harmonic iff every $alpha^(p, q)$ is $Delta_(overline(partial))$-harmonic; hence $cal(H)^k (X) = plus.o.big_(p + q = k) cal(H)^(p, q)(X)$. The decomposition is independent of $omega$ because $H^(p, q)(X) subset.eq H^k (X; CC)$ is characterized intrinsically as the subspace of de Rham classes representable by a $d$-closed $(p, q)$-form: any $d$-closed $(p, q)$-form $alpha$ has harmonic part $H_d (alpha)$ of pure type $(p, q)$ (since $Delta_d$ preserves type), and if $alpha = d gamma$ is $d$-exact then $H_d (alpha) = 0$. A pure $d$-closed form and its harmonic part also have the same Dolbeault class by the Dolbeault Hodge decomposition, so the identification with Dolbeault cohomology is intrinsic.

  Because $Delta_d$ is a real operator, $overline(cal(H)^(p, q)) = cal(H)^(q, p)$, proving $h^(p, q) = h^(q, p)$ and immediately forcing $b_(2 k + 1) = sum_(p + q = 2 k + 1) h^(p, q)$ to be even (the pairs $(p, q)$ and $(q, p)$ are distinct when $p + q$ is odd). The $CC$-linear Hodge star $star : Omega^(p, q) -> Omega^(n - q, n - p)$ commutes with $Delta_d$ and combines with conjugation to give the antilinear harmonic isomorphism $alpha |-> star overline(alpha)$ to type $(n-p,n-q)$. The integration pairing $([alpha],[beta]) |-> integral_X alpha and beta$ descends to Dolbeault classes by Stokes and is perfect: a nonzero harmonic $alpha$ pairs positively with $star overline(alpha)$. Since $dif omega = 0$ and $integral_X omega^n = n! op("Vol")_g (X) > 0$, the cohomology class $[omega]^k in H^(2 k)(X; CC)$ is nonzero for every $0 <= k <= n$ (its cup product with $[omega]^(n - k)$ integrates to $n! op("Vol")_g(X) > 0$), so $b_(2 k)(X) >= 1$.

  For the $partial overline(partial)$-lemma, suppose $alpha in Omega^(p, q)(X)$ is $d$-closed and $overline(partial)$-exact (the $d$-exact and $partial$-exact cases are likewise orthogonal to the common harmonic space and hence $overline(partial)$-exact by the $overline(partial)$-Hodge decomposition). Then $alpha$ is orthogonal to $cal(H)^(p, q) = ker Delta_partial$. By the $partial$-Hodge decomposition $Omega^(p, q) = cal(H)^(p, q) plus.o op("im")(partial) plus.o op("im")(partial^*)$ and $partial alpha = 0$, we have $alpha = partial eta$ for some $eta in Omega^(p - 1, q)$. Decompose $eta = h_eta + overline(partial) beta + overline(partial)^* gamma$ using $Delta_(overline(partial))$. Since $h_eta in ker Delta_(overline(partial)) = ker Delta_partial subset.eq ker partial$, we have $partial h_eta = 0$. Moreover, $partial overline(partial)^* gamma = -overline(partial)^* partial gamma$ by @p7-skg-thm-kahler-identities, so $overline(partial)^* (partial gamma) = partial overline(partial) beta - alpha in op("im")(overline(partial)) inter op("im")(overline(partial)^*) = {0}$. Thus $alpha = partial overline(partial) beta$. For real $d$-exact $(1, 1)$-forms $alpha = partial overline(partial) beta$, taking the imaginary part of $beta$ gives $alpha = i partial overline(partial) u$ with $u := op("Im") beta in C^infinity (X, RR)$, since $overline(partial overline(partial) beta) = -partial overline(partial) overline(beta)$. If $i partial overline(partial) u = 0$, taking the trace in K#("\u{00E4}")hler normal coordinates gives $Delta_d u = 0$; compactness then makes $u$ constant on each component.
]

#example("A compact complex non-K\u{00E4}hler manifold: the Hopf surface")[
  Let $Gamma := { 2^m dot.c op("id") : m in ZZ }$ act freely and properly discontinuously by biholomorphisms on $CC^2 without {0}$. The quotient $X := (CC^2 without {0}) / Gamma$ is a compact complex surface diffeomorphic to $S^1 times S^3$ (via $z |-> (log_2 |z| mod 1, z / |z|)$). By the K#("\u{00FC}")nneth formula, its first Betti number is $b_1 (X) = 1$, which is odd; by @p7-skg-thm-hodge-decomp, $X$ admits *no* K#("\u{00E4}")hler metric and cannot be embedded into any $PP^N (CC)$.
] <p7-skg-ex-hopf>

The Lefschetz operators $(L, Lambda)$ generate an $frak(s l)_2 (CC)$-action on harmonic forms, placing K#("\u{00E4}")hler cohomology inside finite-dimensional Lie-algebra representation theory (#part-ref(<co4-xe-sec-su2>, [Part IX, Extended Note 6])).

#theorem([The $frak(s l)_2(CC)$-representation and Hard Lefschetz theorem])[
  Let $(X, omega)$ be a compact K#("\u{00E4}")hler manifold of complex dimension $n$, and define the degree-counting operator $H$ on $Omega^k (X; CC)$ by $H|_k := (k - n) op("id")$. Then:
  + $(L, Lambda, H)$ forms an $frak(s l)_2 (CC)$-triple on $Omega^bullet (X; CC)$:
    $
      [H, L] = 2 L, quad [H, Lambda] = -2 Lambda, quad [L, Lambda] = H.
    $
  + All three operators commute with $Delta_d$, hence preserve $cal(H)^bullet (X) tilde.equiv H^bullet (X; CC)$.
  + *(Hard Lefschetz)* For every $0 <= k <= n$, the map $L^(n - k) : H^k (X; CC) -> H^(2 n - k)(X; CC)$ is an isomorphism (compatible with the Hodge decomposition, mapping $H^(p, q) tilde.equiv H^(n - q, n - p)$).
  + *(Lefschetz primitive decomposition)* Setting $P^k (X) := ker(Lambda : cal(H)^k -> cal(H)^(k - 2)) = ker(L^(n - k + 1) : cal(H)^k -> cal(H)^(2 n - k + 2))$ for $0 <= k <= n$, every cohomology group decomposes as
    $
      H^k (X; CC) = plus.o.big_(max(0, k - n) <= r <= floor(k / 2)) L^r P^(k - 2 r)(X).
    $
    In particular, the Betti numbers satisfy $b_k <= b_(k + 2)$ for $0 <= k < n$ (with equality at $k = n - 1$).
] <p7-skg-thm-hard-lefschetz>

#proof[
  Because $L$ raises form degree by $2$ and $Lambda$ lowers it by $2$, $[H, L] = 2 L$ and $[H, Lambda] = -2 Lambda$ are immediate. Since $[L, Lambda]$ is algebraic (zeroth order), we verify $[L, Lambda] = H$ pointwise in an orthonormal coframe on flat $CC^n$. Set $a_j := (1 / sqrt(2)) e_j$ and $b_j := (1 / sqrt(2)) overline(e)_j$, so ${a_j, a_k^*} = {b_j, b_k^*} = delta_(j k)$ and all cross-anticommutators vanish. Then $L = i sum_j a_j b_j$ and $Lambda = -i sum_j b_j^* a_j^*$, and terms with $j != l$ commute, giving $[L, Lambda] = sum_(j=1)^n [a_j b_j, b_j^* a_j^*]$. Letting $N_(a, j) := a_j a_j^*$ and $N_(b, j) := b_j b_j^*$ denote the $(1, 0)$- and $(0, 1)$-occupation number operators in coordinate $j$ (so $a_j^* a_j = 1 - N_(a, j)$ and $b_j^* b_j = 1 - N_(b, j)$), we compute
  $
    [a_j b_j, b_j^* a_j^*] = a_j N_(b, j) a_j^* - b_j^* (1 - N_(a, j)) b_j = N_(a, j) N_(b, j) - (1 - N_(a, j))(1 - N_(b, j)) = N_(a, j) + N_(b, j) - 1.
  $
  Summing over $j = 1, dots, n$ yields $[L, Lambda] = (p + q - n) op("id") = H$ on $Omega^(p, q)(X)$.

  Next, because $dif omega = 0$ implies $overline(partial) omega = 0$, we have $[L, overline(partial)] = 0$; combining this with $[L, overline(partial)^*] = -i partial$ (@p7-skg-thm-kahler-identities) gives
  $
    [L, Delta_d] = 2 [L, overline(partial) overline(partial)^* + overline(partial)^* overline(partial)] = 2 (overline(partial) [L, overline(partial)^*] + [L, overline(partial)^*] overline(partial)) = -2 i (overline(partial) partial + partial overline(partial)) = 0.
  $
  Taking formal adjoints gives $[Lambda, Delta_d] = 0$, so $[H, Delta_d] = 0$ too. The finite-dimensional harmonic space is an $frak(s l)_2 (CC)$-module, with weight $m$ equal to degree $n+m$. On an irreducible summand of highest weight $d$, the weights are $-d,-d+2,dots,d$ and the raising maps between successive weights are nonzero (#part-ref(<co4-xe-sec-su2>, [Part IX, Extended Note 6])). Thus $L^(n-k)$ is an isomorphism between the weights $k-n$ and $n-k$ in every summand containing them, and both spaces vanish in the other summands. It shifts bidegree by $(n-k,n-k)$, which gives the stated Hodge compatibility.

  A weight $m <= 0$ lies in $ker Lambda$ exactly at the bottom $m=-d$ of a string, equivalently when the raising power $L^(1-m)$ kills it. Every weight $k-n$ vector in a string is a power $L^r$ of its bottom vector, of degree $k-2r$; the string runs from that degree to $2n-(k-2r)$. This gives $max(0,k-n) <= r <= floor(k/2)$ and the direct decomposition. Below weight zero every raising map is injective, giving the inequalities.
]

Now twist the Dolbeault complex by a *holomorphic line bundle* $L -> X$ equipped with a smooth Hermitian metric $h$ (#part-ref(<dg-ch03>, [Part IX Chapter 3])). In any local holomorphic trivialization $s$ of $L$ over $U subset.eq X$, write $|s(z)|_h^2 = e^(-phi(z))$ with $phi in C^infinity (U, RR)$. The unique *Chern connection* $nabla = partial_h + overline(partial)_L$ compatible with both the holomorphic structure ($nabla^(0, 1) = overline(partial)_L$) and the metric $h$ acts in this frame by $partial_h = partial - partial phi$ and $overline(partial)_L = overline(partial)$. Its curvature $2$-form
$
  Theta_h := nabla^2 = partial_h overline(partial)_L + overline(partial)_L partial_h = partial overline(partial) phi in Omega^(1, 1)(X, i RR)
$
is globally well-defined, $i Theta_h = i partial overline(partial) phi$ is a real closed $(1, 1)$-form, and the *first Chern class* (#part-ref(<dg-extE-sec-holonomy-classes>, [Part IX, Extended Note 5])) has real image $c_1 (L)_RR = [(i / (2 pi)) Theta_h] in H^2 (X; RR)$, of Hodge type $(1,1)$ if $X$ is compact K#("\u{00E4}")hler. The line bundle $L$ is called *positive* (in the sense of Kodaira) if it admits a Hermitian metric $h$ for which $i Theta_h$ is a positive $(1, 1)$-form (i.e., $phi$ is strictly psh in every local holomorphic trivialization).

#theorem("Bochner\u{2013}Kodaira\u{2013}Nakano identity and Kodaira vanishing")[
  Let $(X, omega)$ be a K#("\u{00E4}")hler manifold of complex dimension $n$ and let $(L, h)$ be a Hermitian holomorphic line bundle on $X$ with Chern connection $nabla = partial_h + overline(partial)_L$ and curvature $Theta_h$. Then on $L$-valued $(p, q)$-forms $Omega^(p, q)(X, L)$,
  $
    Delta_(overline(partial)_L) - Delta_(partial_h) = [i Theta_h, Lambda],
  $
  where $Delta_(overline(partial)_L) := overline(partial)_L overline(partial)_L^* + overline(partial)_L^* overline(partial)_L$, $Delta_(partial_h) := partial_h partial_h^* + partial_h^* partial_h$, and $i Theta_h$ acts by exterior multiplication. Consequently, if $X$ is compact and $L$ is positive:
  + *(Kodaira--Akizuki--Nakano vanishing)* $H^q (X, Omega_X^p times.o L) tilde.equiv H_(overline(partial))^(p, q)(X, L) = 0$ for all $p + q > n$.
  + *(Kodaira vanishing)* Letting $K_X := Omega_X^n = Lambda^n (T^(1, 0) X)^*$ be the canonical line bundle, $H^q (X, K_X times.o L) = 0$ for all $q > 0$.
] <p7-skg-thm-bkn-kodaira>

#proof[
  Fix $p in X$, choose K#("\u{00E4}")hler normal coordinates centered at $p$ (@p7-skg-lem-normal-coords), and rescale a local holomorphic frame $s$ of $L$ by $tilde(s)(z) := exp(phi(0)/2 + sum_(j=1)^n (partial_j phi(0)) z_j) s(z)$ so that the new weight $tilde(phi)$ satisfies $tilde(phi)(0) = 0$ and $dif tilde(phi)(0) = 0$. At $p$, both the metric $g$ and the bundle metric $h$ agree with flat constant metrics to first order, so the twisted K#("\u{00E4}")hler identities $[Lambda, overline(partial)_L] = -i partial_h^*$ and $[Lambda, partial_h] = i overline(partial)_L^*$ hold at $p$ (hence globally) by @p7-skg-thm-kahler-identities. Expanding the difference of Laplacians gives
  $
    Delta_(overline(partial)_L) - Delta_(partial_h) = -i (overline(partial)_L [Lambda, partial_h] + [Lambda, partial_h] overline(partial)_L + partial_h [Lambda, overline(partial)_L] + [Lambda, overline(partial)_L] partial_h).
  $
  The four terms with $Lambda$ in the middle cancel pairwise ($overline(partial)_L Lambda partial_h - overline(partial)_L Lambda partial_h = 0$ and $-partial_h Lambda overline(partial)_L + partial_h Lambda overline(partial)_L = 0$), leaving
  $
    Delta_(overline(partial)_L) - Delta_(partial_h) = -i (Lambda (partial_h overline(partial)_L + overline(partial)_L partial_h) - (partial_h overline(partial)_L + overline(partial)_L partial_h) Lambda) = -i [Lambda, Theta_h] = [i Theta_h, Lambda].
  $
  Now suppose $X$ is compact and $(L, h)$ is positive. Choose the K#("\u{00E4}")hler metric on $X$ to be $omega := i Theta_h$ itself! Then exterior multiplication by $i Theta_h$ is the Lefschetz operator $L_omega$, so $[i Theta_h, Lambda] = [L_omega, Lambda] = (p + q - n) op("id")$ on $Omega^(p, q)(X, L)$ by @p7-skg-thm-hard-lefschetz. Taking the $L^2$ inner product with any $alpha in Omega^(p, q)(X, L)$ gives
  $
    ||overline(partial)_L alpha||^2 + ||overline(partial)_L^* alpha||^2 = ||partial_h alpha||^2 + ||partial_h^* alpha||^2 + (p + q - n) ||alpha||^2 >= (p + q - n) ||alpha||^2.
  $
  When $p + q > n$, every $Delta_(overline(partial)_L)$-harmonic form $alpha$ satisfies $(p + q - n) ||alpha||^2 <= 0$, hence $alpha = 0$. By Hodge theory for the elliptic operator $Delta_(overline(partial)_L)$ and the twisted Dolbeault isomorphism, $H^q (X, Omega_X^p times.o L) tilde.equiv ker(Delta_(overline(partial)_L)|_(Omega^(p, q)(X, L))) = 0$. Setting $p = n$ yields Kodaira vanishing $H^q (X, K_X times.o L) = 0$ for all $q > 0$.
]

Kodaira vanishing is the decisive engine behind the characterization of projective algebraic manifolds inside the world of compact complex manifolds.

#theorem("Kodaira embedding theorem")[
  A compact complex manifold $X$ embeds holomorphically as a closed submanifold of $PP^N (CC)$ for some $N >= 1$ if and only if $X$ admits a positive holomorphic line bundle $L -> X$ (equivalently, $X$ is a *Hodge manifold*, meaning $X$ admits a K#("\u{00E4}")hler metric $omega$ whose cohomology class $[omega] in H^2 (X; RR)$ lies in the image of $H^2 (X; ZZ)$). By Chow's theorem, the image is a smooth projective algebraic variety (#part-ref(<ag-unit-projective>, [Part X Chapter 8])).
] <p7-skg-thm-kodaira-embedding>

#proof-sketch[
  This is Kodaira's theorem; see Demailly, Thm. VII.14.1. For necessity, the bundle $iota^* cal(O)_(PP^N)(1)$ has curvature $i Theta_h = 2 pi iota^* omega_("FS")$ and hence is positive. Conversely, a positive bundle gives the integral K#("\u{00E4}")hler class $c_1(L)_RR$. If $[omega]$ is integral to start with, the Lefschetz $(1,1)$ theorem (Demailly, Thm. V.13.9) yields a line bundle with this real Chern class. Rescaling its metric by $e^(-u)$ adds $i partial overline(partial) u$ to the curvature, so the $partial overline(partial)$-lemma realizes the positive curvature $2 pi omega$.

  For sufficiency, the zero-dimensional case is immediate, so assume $n >= 1$. Write $L^k$ for the $k$th tensor power. Fix a point or a pair of distinct points $A subset.eq X$, blow up $A$ by $pi : tilde(X) -> X$, and let $E$ be the exceptional divisor. By the blow-up positivity estimate (Demailly, Prop. VII.12.4 and Lem. VII.13.2), for each fixed $b in {1,2}$ the bundle $pi^* L^k times.o cal(O)_(tilde(X))(-b E) times.o K_(tilde(X))^(-1)$ is positive for $k$ sufficiently large. The estimate uses $K_(tilde(X)) tilde.equiv pi^* K_X times.o cal(O)_(tilde(X))((n-1) E)$ and a metric on $cal(O)_(tilde(X))(-E)$ whose curvature is positive in the directions collapsed by $pi$. Kodaira vanishing gives $H^1(tilde(X), pi^* L^k times.o cal(O)_(tilde(X))(-b E)) = 0$. The degree-one Leray edge injection then gives $H^1(X,L^k times.o frak(m)_A^b)=0$, since functions vanishing to order $b$ along $E$ descend to the ideal $frak(m)_A^b$ of order-$b$ vanishing at the centers. The ideal exact sequence now gives surjectivity of evaluation on the fibers ($b=1$) or first jets ($b=2$) at $A$.

  For a fixed power, jet surjectivity at a single point is open, and it persists under further tensor powers: multiply sections by a suitable power of a section nonzero at that point. A finite cover and a common multiple of its exponents therefore yield a basepoint-free power $L^k$ whose Kodaira map $x |-> [op("ev")_x] in PP(H^0(X,L^k)^*)$ is an immersion (trivializing the target fiber of evaluation changes only the representative of the projective point). The immersion is locally injective, so it separates all off-diagonal pairs in a neighborhood of the diagonal of $X times X$. The remaining pairs form a compact set. At each such pair, surjective fiber evaluation is open and persists under taking powers (raise sections that vanish at just one of the two points to powers). Another finite cover and common multiple, also divisible by $k$, give a single power that separates all points and first jets. Its Kodaira map is an injective immersion, hence a holomorphic embedding by compactness. Chow's theorem (Demailly, Thm. II.8.10) then gives the algebraic conclusion.
]

== Calabi--Yau Manifolds and Yau's Solution of the Complex Monge--Amp#("\u{00E8}")re Equation <p7-skg-sec-calabi-yau>

On a K#("\u{00E4}")hler manifold $(X, omega)$ with $omega = (i / 2) sum_(j, k) g_(j overline(k)) dif z_j and dif overline(z)_k$, the Hermitian tangent metric with coefficients $g_(j overline(k))$ induces a metric on the anticanonical line bundle $K_X^(-1) = Lambda^n T^(1, 0) X$ with local squared norm $|partial / partial z_1 and dots.c and partial / partial z_n|^2 = det(g_(j overline(k)))$ (so local weight $phi = -log det(g_(j overline(k)))$).

#definition("Ricci form and Calabi\u{2013}Yau manifolds")[
  The *Ricci form* of a K#("\u{00E4}")hler metric $omega = (i / 2) sum_(j, k) g_(j overline(k)) dif z_j and dif overline(z)_k$ is the real closed $(1, 1)$-form
  $
    op("Ric")(omega) := i Theta_(K_X^(-1)) = -i partial overline(partial) log det(g_(j overline(k))) = i sum_(j, k = 1)^n R_(j overline(k)) dif z_j and dif overline(z)_k,
  $
  whose cohomology class is $[op("Ric")(omega)] = 2 pi c_1 (X) := 2 pi c_1 (K_X^(-1)) in H^2 (X; RR)$---independent of the choice of K#("\u{00E4}")hler metric. A *Calabi--Yau manifold* is a compact K#("\u{00E4}")hler manifold with $c_1 (X) = 0$ in $H^2 (X; RR)$ (often strengthened to trivial canonical bundle $K_X tilde.equiv cal(O)_X$, equivalently existence of a nowhere-vanishing holomorphic $n$-form $Omega in H^0 (X, K_X)$).
] <p7-skg-def-calabi-yau>

For compact connected $X$, Calabi asked the converse of the Chern--Weil constraint $[op("Ric")(omega)] = 2 pi c_1 (X)$: *is every smooth real $(1, 1)$-form $R in 2 pi c_1 (X)$ realized as the Ricci form of a unique K#("\u{00E4}")hler metric in a prescribed K#("\u{00E4}")hler class $[omega]$?* By the $partial overline(partial)$-lemma (@p7-skg-thm-hodge-decomp), writing $R - op("Ric")(omega) = -i partial overline(partial) F$ (with $F in C^infinity (X, RR)$ normalized so that $integral_X e^F omega^n = integral_X omega^n$) and parametrizing any K#("\u{00E4}")hler metric in $[omega]$ as $omega_phi := omega + (i / 2) partial overline(partial) phi > 0$, the equation $op("Ric")(omega_phi) = R$ is equivalent to $-i partial overline(partial) log(omega_phi^n / omega^n) = -i partial overline(partial) F$, which by compactness, connectedness, and equality of the total volumes reduces to the *complex Monge--Amp#("\u{00E8}")re equation*:
$
  (omega + frac(i, 2) partial overline(partial) phi)^n = e^F omega^n, quad "i.e., " det(g_(i overline(j)) + partial_i overline(partial)_j phi) = e^F det(g_(i overline(j))).
$

#theorem("Calabi conjecture and Yau's theorem (1978)")[
  Let $(X, omega)$ be a compact connected K#("\u{00E4}")hler manifold of complex dimension $n >= 1$, and let $F in C^infinity (X, RR)$ satisfy $integral_X e^F omega^n = integral_X omega^n$. Then there exists a unique smooth function $phi in C^infinity (X, RR)$ normalized by $integral_X phi omega^n = 0$ such that $omega_phi := omega + (i / 2) partial overline(partial) phi > 0$ and
  $
    det(g_(i overline(j)) + partial_i overline(partial)_j phi) = e^F det(g_(i overline(j))).
  $
  Consequently, every real $(1, 1)$-form $R in 2 pi c_1 (X)$ is the Ricci form of a unique K#("\u{00E4}")hler metric in $[omega]$. In particular, on every Calabi--Yau manifold ($c_1 (X) = 0$), every K#("\u{00E4}")hler class contains a unique *Ricci-flat* K#("\u{00E4}")hler metric (whose restricted holonomy lies in $op("SU")(n)$ because the induced connection on $K_X$ is flat). If $K_X$ is holomorphically trivial, a nowhere-vanishing holomorphic volume form has constant norm by compactness and flatness, hence is parallel; then the full holonomy lies in $op("SU")(n)$.
] <p7-skg-thm-yau>

Existence is Yau's theorem, cited from *Comm. Pure Appl. Math.* 31 (1978), 339--411, DOI `10.1002/cpa.3160310304`. We prove uniqueness and outline, rather than prove, the existence estimates.

#proposition("Uniqueness of prescribed-volume K\u{00E4}hler metrics (Calabi, 1957)")[
  If $omega_1, omega_2$ are K#("\u{00E4}")hler metrics on a compact connected K#("\u{00E4}")hler manifold $X$ in the same K#("\u{00E4}")hler class ($omega_2 = omega_1 + (i / 2) partial overline(partial) psi$) with equal volume forms $omega_2^n = omega_1^n$, then $psi$ is constant and $omega_2 = omega_1$.
] <p7-skg-prop-calabi-unique>

#proof[
  Factor $0 = omega_2^n - omega_1^n = (omega_2 - omega_1) and eta = (i / 2) partial overline(partial) psi and eta$, where $eta := sum_(k = 0)^(n - 1) omega_2^k and omega_1^(n - 1 - k)$ is a closed strictly positive $(n - 1, n - 1)$-form. Multiplying by $psi$ and integrating by parts over closed $X$ (using $d(psi overline(partial) psi and eta) = partial psi and overline(partial) psi and eta + psi partial overline(partial) psi and eta$, since $d eta = 0$) gives
  $
    0 = integral_X psi frac(i, 2) partial overline(partial) psi and eta = -integral_X frac(i, 2) partial psi and overline(partial) psi and eta.
  $
  At each point $(i / 2) partial psi and overline(partial) psi$ is a positive semidefinite $(1,1)$-form, with coefficient matrix proportional to the rank-at-most-one outer product of the first derivatives. Each summand of $eta$ pairs nonnegatively with it; the summand $omega_1^(n-1)$ pairs strictly positively wherever $partial psi != 0$. The integral can therefore vanish only if $partial psi equiv 0$, hence $d psi equiv 0$ since $psi$ is real. Connectedness gives the result.
]

#proof-sketch[
  *(Yau's existence proof via the continuity method).* Consider the one-parameter family of complex Monge--Amp#("\u{00E8}")re equations for $t in [0, 1]$:
  $
    (omega + frac(i, 2) partial overline(partial) phi_t)^n = c_t e^(t F) omega^n, quad integral_X phi_t omega^n = 0, quad c_t := frac(integral_X omega^n, integral_X e^(t F) omega^n).
  $
  Let $I subset.eq [0, 1]$ be the set of $t$ for which a smooth K#("\u{00E4}")hler solution $phi_t$ exists; clearly $0 in I$ with $phi_0 equiv 0$.
  + *Openness of $I$:* Apply the implicit function theorem to $Phi(phi) := log(omega_phi^n / omega^n)$ with target $C^(k,alpha)(X) / RR$ and source the $C^(k+2,alpha)$ potentials of zero $omega^n$-mean in the open positivity set ($k >= 2$, $0 < alpha < 1$). At a solution its derivative is the complex trace $op("tr")_(omega_(phi_t)) ((i/2) partial overline(partial) dot(phi)) = -(1/4) Delta_(d,omega_(phi_t)) dot(phi)$. The Poisson equation gives an isomorphism onto the quotient: choose the representative of the right-hand side with zero $omega_(phi_t)^n$-mean, and fix the kernel of constants by the source normalization. Solving for the class $[t F]$ solves the original equation, because Stokes fixes the total volume and hence the omitted constant $log c_t$. Elliptic regularity makes the nearby solutions smooth.
  + *Closedness of $I$ (Yau's a priori estimates, cited):* In a standard presentation (Joyce, *Compact Manifolds with Special Holonomy*, Ch. 5), the uniform bounds proceed in stages:
    (i) *$C^0$ estimate:* The volume difference factors as in @p7-skg-prop-calabi-unique, with right-hand side $(c_t e^(t F) - 1) omega^n$. Testing that identity against $phi_t |phi_t|^(p-2)$, $p >= 2$, yields the energy estimate used with the Sobolev inequality and Moser iteration to bound the normalized potential.
    (ii) *Laplacian estimate:* A maximum-principle bound on $log op("tr")_omega (omega_(phi_t)) - A phi_t$, using the background bisectional curvature and bounded derivatives of $F$, controls $op("tr")_omega(omega_(phi_t))$. The determinant equation then gives $C^(-1) omega <= omega_(phi_t) <= C omega$ uniformly.
    (iii) *Higher estimates:* Calabi's third-order quantity bounds third derivatives of the potential (first derivatives of the metric) in Yau's argument. The resulting regularity and uniform ellipticity allow Schauder bootstrapping to bound all higher derivatives.
  By Arzel#("\u{00E0}")--Ascoli, $I$ is closed as well as open and nonempty in $[0, 1]$, so $I = [0, 1]$ and $phi_1$ solves the equation.
]

#example("Elliptic curves, K3 surfaces, and quintic Calabi--Yau threefolds")[
  By the adjunction formula, a smooth hypersurface $X_d subset.eq PP^(n + 1)(CC)$ of degree $d$ has canonical bundle $K_(X_d) tilde.equiv cal(O)_(X_d)(d - n - 2)$. Setting $d = n + 2$ yields $K_(X_d) tilde.equiv cal(O)_(X_d)$, hence $c_1 (X_d) = 0$: smooth plane cubics ($n = 1$, elliptic curves), smooth quartic surfaces in $PP^3 (CC)$ ($n = 2$, *K3 surfaces*, simply connected by the Lefschetz hyperplane theorem), and smooth quintic threefolds in $PP^4 (CC)$ ($n = 3$, with $h^(1, 1) = 1$ by the Lefschetz hyperplane theorem and $h^(2, 1) = 125-24 = 101$ via the normal and Euler sequences). By @p7-skg-thm-yau, every such hypersurface carries a unique Ricci-flat K#("\u{00E4}")hler metric in each K#("\u{00E4}")hler class---in complex dimension three, such metrics give six-real-dimensional internal geometries for string compactification and examples for mirror symmetry (#part-ref(<p9-ih-sec-hodge>, [Part IX, Extended Note 7]), #part-ref(<p9-mfm-sec-moduli>, [Part IX, Extended Note 9])).
] <p7-skg-ex-cy>

#key-idea[
  *Positivity of the complex Hessian $i partial overline(partial) phi$ is the single organizing principle linking analysis and geometry in several complex variables.* On open domains $Omega subset.eq CC^n$, positive semidefiniteness of the boundary Levi form and strict plurisubharmonicity of the weight $phi$ power H#("\u{00F6}")rmander's $L^2$ method for $overline(partial)$ (@p7-skg-thm-mkh, @p7-skg-thm-hormander) and solve the bounded smooth strictly pseudoconvex case of the Levi problem. On compact K#("\u{00E4}")hler manifolds, positivity of the bundle curvature $i Theta_h = i partial overline(partial) phi$ drives the Bochner--Kodaira--Nakano identity (@p7-skg-thm-bkn-kodaira) to prove Kodaira vanishing and, via blow-ups and separation of jets, projective embedding (@p7-skg-thm-kodaira-embedding). Finally, deforming a K#("\u{00E4}")hler form by $omega |-> omega + (i / 2) partial overline(partial) phi$ reduces prescribed Ricci curvature to Yau's complex Monge--Amp#("\u{00E8}")re equation (@p7-skg-thm-yau).
] <p7-skg-key-synthesis>

#reference-note[
  Source locations used here: J.-P. Demailly, *Complex Analytic and Differential Geometry*, version June 21, 2012 (#link("https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf")[online text]); in addition to the cited results above, see Ch. VI, secs. 6--8 for K#("\u{00E4}")hler identities, Serre duality and Hard Lefschetz, and Cor. VII.1.3 and sec. VII.3 for the curvature identity and vanishing. The graph-core density input and the higher-degree weighted estimate are from L. H#("\u{00F6}")rmander, *$L^2$ estimates and existence theorems for the $overline(partial)$ operator*, Acta Math. 113 (1965), 89--152, DOI `10.1007/BF02391775` (Prop. 1.2.4 for the density input).

  For hyperplane extension, see T. Ohsawa and K. Takegoshi, *On the extension of $L^2$ holomorphic functions*, Invent. Math. 87 (1987), 539--546, and Z. B#("\u{0142}")ocki, *Suita conjecture and the Ohsawa--Takegoshi extension theorem*, Invent. Math. 193 (2013), 149--158, Thm. 1, DOI `10.1007/s00222-012-0423-2`. For the prescribed-volume equation, see S.-T. Yau, *On the Ricci curvature of a compact K#("\u{00E4}")hler manifold and the complex Monge--Amp#("\u{00E8}")re equation, I*, Comm. Pure Appl. Math. 31 (1978), 339--411, DOI `10.1002/cpa.3160310304`; D. Joyce, *Compact Manifolds with Special Holonomy* (2000), Ch. 5, gives an exposition.
] <p7-skg-ref-sources>

== Exercises <p7-skg-sec-exercises>

#exercise("Direct Cauchy extension on the Hartogs shell")[
  For $0 < epsilon < 1$, let $H_epsilon := { (z_1, z_2) in CC^2 : |z_1| < 1, 1 - epsilon < |z_2| < 1 } union { |z_1| < epsilon, |z_2| < 1 }$ be the Hartogs shell inside the unit bidisc $Delta = { |z_1| < 1, |z_2| < 1 }$.
  + Given $f in cal(O)(H_epsilon)$ and $r in (1 - epsilon, 1)$, show that $F(z_1, z_2) := (2 pi i)^(-1) integral_(|zeta_2| = r) f(z_1, zeta_2) / (zeta_2 - z_2) dif zeta_2$ defines a holomorphic function on ${ |z_1| < 1, |z_2| < r }$ independent of $r$ that agrees with $f$ on ${ |z_1| < epsilon, |z_2| < r }$, and conclude by the identity theorem that $f$ extends uniquely to $cal(O)(Delta)$.
  + Compute the Levi form on the smooth inner face $epsilon < |z_1| < 1$, $|z_2| = 1 - epsilon$ (take $rho = (1-epsilon)^2 - |z_2|^2$). Show that although this face is Levi-flat, the shell is not pseudoconvex: for $1-epsilon < r < 1$, consider the closed analytic discs $lambda |-> (s,r lambda)$, $0 <= s < epsilon$, $|lambda| <= 1$. Their boundary circles lie in a common compact subset of $H_epsilon$ while their centers tend to $(epsilon,0) in partial H_epsilon$. Apply the subharmonic maximum principle to a hypothetical psh exhaustion.
] <p7-skg-exer-hartogs-shell>

#exercise("Levi forms, the Siegel half-space, and non-biholomorphicity of ball and bidisc")[
  + Compute the Levi form of the unit ball $B^n = { |z|^2 - 1 < 0 } subset.eq CC^n$ and of the Siegel upper half-space $cal(U)_n := { z in CC^n : op("Im") z_n > sum_(j=1)^(n - 1) |z_j|^2 }$, verifying that both are strictly pseudoconvex, and show that the Cayley transform $(z', z_n) |-> (2 z' / (z_n + i), (z_n - i) / (z_n + i))$ maps $cal(U)_n$ biholomorphically onto $B^n$.
  + Prove Poincar#("\u{00E9}")'s theorem (1907): for $n >= 2$, the unit polydisc $Delta(0, 1) subset.eq CC^n$ is *not* biholomorphic to the unit ball $B^n$ (contrasting sharply with the Riemann mapping theorem in $n = 1$). Hint: normalize a proposed biholomorphism to send $0$ to $0$. Apply the one-variable Schwarz lemma on lines (and to the inverse map) to show its derivative would be a linear isometry between the maximum norm and the Euclidean norm. Compare the boundaries of their unit balls.
] <p7-skg-exer-levi-ball-polydisc>

#exercise([Constructing holomorphic functions with prescribed jets via H#("\u{00F6}")rmander's theorem])[
  Let $Omega subset.eq CC^n$ be a bounded pseudoconvex domain and fix $a in Omega$ and an integer $k >= 0$. Choose $chi in C_c^infinity (Omega)$ with $chi equiv 1$ on $B(a, delta) subset.eq Omega$, and consider the singular plurisubharmonic weight $phi_0 (z) := |z|^2 + 2 (n + k) log |z - a|$ (approximated from above by smooth strictly psh weights $phi_epsilon (z) := |z|^2 + (n + k) log(|z - a|^2 + epsilon^2)$). Using @p7-skg-thm-hormander with $g := overline(partial)(chi P)$ for a polynomial $P(z)$, prove that there exists $F in cal(O)(Omega) inter L^2 (Omega)$ having the same Taylor polynomial of degree $k$ as $P$ at $a$.
  Hint: The right-hand sides in the estimates for the smooth weights are uniformly bounded because $g$ is supported away from $a$. Take a weak $L^2$ limit of the correction terms, first bound its norm for each fixed regularization, then use monotone convergence to pass to the singular weight. Near $a$ the correction is holomorphic; test the singular weighted integral by its first nonzero homogeneous Taylor term.
] <p7-skg-exer-hormander-jets>

#exercise("Fubini\u{2013}Study Ricci curvature and Hodge diamonds of projective space and tori")[
  + On the affine chart $U_0 = { Z_0 != 0 } tilde.equiv CC^n$ of $PP^n (CC)$ with coordinates $w_j = Z_j / Z_0$, compute the matrix $(g_(j overline(k)))$ of the Fubini--Study metric $omega_("FS") := (i / (2 pi)) partial overline(partial) log(1 + |w|^2)$, show that $det(g_(j overline(k))) = pi^(-n) (1 + |w|^2)^(-(n + 1))$, and deduce $op("Ric")(omega_("FS")) = 2 pi (n + 1) omega_("FS")$ and $c_1 (PP^n (CC)) = (n + 1) [omega_("FS")]$.
  + Compute the complete Hodge numbers $h^(p, q)$ of $PP^n (CC)$ and of a complex $n$-torus $T^n = CC^n / Lambda$ (using constant-coefficient harmonic forms on $T^n$), and verify Hodge symmetry, Serre duality, and the Hard Lefschetz isomorphisms in both cases.
] <p7-skg-exer-fubini-study-hodge>
