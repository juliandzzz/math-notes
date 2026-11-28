#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide

= de Rham cohomology and topology <dg-ch07>

By the Poincar#("\u{00E9}") lemma (@dg-thm-poincare), every closed differential form of positive degree $omega$ ($dif omega = 0$) is *locally* exact ($omega = dif eta$) on any star-shaped coordinate domain. Yet on the punctured plane $RR^2 without {0}$, the smooth closed $1$-form $dif theta = (-y dif x + x dif y) / (x^2 + y^2)$ has period $2 pi$ around the unit circle and cannot equal $dif f$ for any global smooth function $f$.

How do we turn this failure of global exactness into a computable, homotopy-invariant algebraic invariant $H^k_"dR" (M)$ of a manifold $M$---and how does this smooth invariant built from derivatives and integrals compare with the topological singular cohomology of Part V?

#prerequisites[
  - *Formal Part IX Chapters 1, 3, & 7:* Smooth manifolds and smooth partitions of unity (@dg-def-atlas, @dg-ch01-thm-partition-unity); differential forms, pullbacks, exterior calculus ($dif^2 = 0$), Poincar#("\u{00E9}") lemma, and Stokes' theorem (@dg-def-form, @dg-thm-exterior-calculus, @dg-thm-poincare, @dg-thm-stokes); Cartan's homotopy formula (@dg-thm-cartan).
  - *Formal algebraic topology and homological algebra (Part V):* Cochain complexes, short exact sequences, and the long exact cohomology sequence from Part V (#part-ref(<co4-unit-homalg>, [Homological Algebra and Exactness])); singular homology, singular cohomology, homotopy invariance, and cup products from Part V (#part-ref(<co4-unit-homology>, [Homology and Cohomology])).
  - *Informal intuition (for motivation only):* Winding numbers and conservative versus non-conservative vector fields in $RR^2 without {0}$ motivate de Rham cohomology without entering Core proofs.
]

#reading-guide((
  (
    [The de Rham complex and homotopy invariance],
    [Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 17, pp. 440--453; Bott--Tu, Ch. 1, #("\u{00A7}")1 & #("\u{00A7}")4],
    [@dg-ch07-sec-complex],
  ),
  (
    [Mayer--Vietoris sequence for de Rham cohomology],
    [Lee, Ch. 17, pp. 454--466; Bott--Tu, Ch. 1, #("\u{00A7}")2],
    [@dg-thm-de-rham-mayer-vietoris],
  ),
  (
    [Integration pairing and the de Rham comparison theorem],
    [Lee, Ch. 18, pp. 467--489; Bott--Tu, Ch. 2; MIT OCW 18.965, L32--34],
    [@dg-ch07-sec-comparison],
  ),
))

== The de Rham complex <dg-ch07-sec-complex>

#recall("Nilpotency and Poincar\u{00E9} lemma")[
  By @dg-thm-exterior-calculus, the exterior derivative satisfies $dif^2 = 0$ and commutes with pullbacks ($dif(f^* omega) = f^* (dif omega)$); by @dg-thm-poincare, every closed positive-degree form on a star-shaped domain in $RR^n$ is exact.
]

Because $dif(dif omega) = 0$, the space of exact $k$-forms $B^k (M) = op("im")(dif : Omega^(k-1)(M) -> Omega^k (M))$ is always a linear subspace of the space of closed $k$-forms $Z^k (M) = ker(dif : Omega^k (M) -> Omega^(k+1)(M))$. Measuring how many closed forms fail to be exact produces the de Rham cohomology groups.

#definition("de Rham cohomology")[
  Since $dif^2 = 0$, the spaces of smooth forms assemble into a cochain complex, the *de Rham complex*
  $
    0 -> Omega^0 (M) ->^(dif) Omega^1 (M) ->^(dif) Omega^2 (M) ->^(dif) dots.c,
  $
  whose $k$-th cohomology space is the real vector space
  $
    H^k_"dR" (M) = (ker(dif : Omega^k (M) -> Omega^(k+1)(M))) / (op("im")(dif : Omega^(k-1)(M) -> Omega^k (M))),
  $
  with $Omega^(-1)(M) = 0$. Elements of $ker dif$ are *closed forms*, elements of $op("im") dif$ are *exact forms*, and the quotient class of a closed form $omega$ is written $[omega]$:
  $
    omega "is closed" &<=> dif omega = 0, \
    omega "is exact" &<=> exists eta in Omega^(k-1)(M), quad omega = dif eta, \
    [omega_1] = [omega_2] "in" H^k_"dR" (M) &<=> exists eta in Omega^(k-1)(M), quad omega_1 - omega_2 = dif eta.
  $
  By naturality $dif compose f^* = f^* compose dif$, any smooth map $f : M -> N$ induces a linear pullback homomorphism $f^* : H^k_"dR" (N) -> H^k_"dR" (M)$ satisfying $(g compose f)^* = f^* compose g^*$ and $"id"_M^* = "id"$.
] <dg-def-de-rham>

Furthermore, the wedge product of two closed forms is closed ($dif(alpha and beta) = dif alpha and beta plus.minus alpha and dif beta = 0$), and the wedge product of a closed form with an exact form is exact ($alpha and dif eta = (-1)^p dif(alpha and eta)$ when $dif alpha = 0$), so $H^bullet_"dR" (M) = plus.o.big_(k >= 0) H^k_"dR" (M)$ inherits a graded-commutative algebra structure preserved by $f^*$.

#example("Degree zero and the punctured plane")[
  + *Degree zero:* Since $Omega^(-1)(M) = 0$, $H^0_"dR" (M) = {f in C^oo (M) : dif f = 0}$ is the space of locally constant real functions on $M$ (constant on each connected component). Thus $H^0_"dR" (M) tilde.equiv RR$ whenever $M$ is nonempty and connected, whereas for a disconnected space such as $M = RR union.sq RR$, $H^0_"dR" (M) tilde.equiv RR^2$.
  + *Non-exactness in degree one:* On $RR^2 without {0}$, the $1$-form $dif theta = (-y dif x + x dif y) / (x^2 + y^2)$ satisfies $dif(dif theta) = 0$, yet $integral_(S^1) dif theta = 2 pi != 0$ (@dg-ex-polar-form), so $[dif theta] != 0$ in $H^1_"dR" (RR^2 without {0})$.
] <dg-ex-h0-and-punctured>

Just like singular cohomology in Part V, de Rham cohomology cannot distinguish manifolds that smoothly deform into one another.

#theorem("Homotopy invariance of de Rham cohomology")[
  If $f_0, f_1 : M -> N$ are smoothly homotopic smooth maps, then they induce the identical homomorphism on de Rham cohomology:
  $
    (exists F : [0, 1] times M -> N "smooth", \
      quad forall p in M, F(0, p) = f_0 (p) and F(1, p) = f_1 (p)) \
    ==> quad forall k >= 0, quad f_0^* = f_1^* : H^k_"dR" (N) -> H^k_"dR" (M).
  $
] <dg-thm-de-rham-homotopy>

*Proof strategy.* Given a smooth homotopy $F : [0, 1] times M -> N$, integrate contraction with $partial_t$ along the interval $[0, 1]$ to build a cochain homotopy $K : Omega^k (N) -> Omega^(k-1)(M)$ satisfying $dif K omega + K dif omega = f_1^* omega - f_0^* omega$. When $dif omega = 0$, the difference $f_1^* omega - f_0^* omega = dif(K omega)$ is exact.

#proof[
  Let $F : [0, 1] times M -> N$ be a smooth map with $F(0, p) = f_0 (p)$ and $F(1, p) = f_1 (p)$ (smoothness on $[0, 1] times M$ means smooth extension to $(-epsilon, 1 + epsilon) times M$). For $s in [0, 1]$, denote the slice inclusion $j_s : M -> [0, 1] times M$, $j_s (p) = (s, p)$, so $F compose j_s = f_s$. Define $h : Omega^k ([0, 1] times M) -> Omega^(k-1)(M)$ by
  $
    (h eta)_p (v_1, ..., v_(k-1)) = integral_0^1 eta_((t, p)) (partial_t, v_1, ..., v_(k-1)) dif t,
  $
  with $h = 0$ on $0$-forms.

  We verify $dif(h eta) + h(dif eta) = j_1^* eta - j_0^* eta$ locally in a chart $(x^1, ..., x^n)$ on $M$, where every form is a sum of $f(t, x) dif t and dif x^I$ ($|I| = k - 1$) and $g(t, x) dif x^J$ ($|J| = k$). On $eta = f(t, x) dif t and dif x^I$, $j_s^* eta = 0$ and
  $
    dif(h eta) &= sum_j (integral_0^1 partial_(x^j) f(t, x) dif t) dif x^j and dif x^I, \
    h(dif eta) &= h(sum_j (partial_(x^j) f) dif x^j and dif t and dif x^I) = -sum_j (integral_0^1 partial_(x^j) f(t, x) dif t) dif x^j and dif x^I,
  $
  so $dif(h eta) + h(dif eta) = 0 = j_1^* eta - j_0^* eta$. On $eta = g(t, x) dif x^J$, $h eta = 0$ and the spatial derivatives in $dif eta$ vanish under $h$, leaving
  $
    h(dif eta) #pdf-math-align = h((partial_t g) dif t and dif x^J) = (integral_0^1 partial_t g(t, x) dif t) dif x^J #pdf-math-break
    #pdf-math-align = (g(1, x) - g(0, x)) dif x^J = j_1^* eta - j_0^* eta.
  $
  Setting $K = h compose F^* : Omega^k (N) -> Omega^(k-1)(M)$ and using $dif compose F^* = F^* compose dif$ gives
  $
    dif(K omega) + K(dif omega) = j_1^* F^* omega - j_0^* F^* omega = f_1^* omega - f_0^* omega.
  $
  If $dif omega = 0$, then $f_1^* omega - f_0^* omega = dif(K omega)$, so $[f_1^* omega] = [f_0^* omega]$ in $H^k_"dR" (M)$.
]

#corollary("Contractible manifolds")[
  If $M$ is smoothly contractible and nonempty, then
  $H^0_"dR" (M) tilde.equiv RR$ and $H^k_"dR" (M) = 0$ for all $k > 0$.
] <dg-cor-contractible>

#proof[
  A smooth contraction is a smooth homotopy between $"id"_M$ and a constant map $c : M -> {p_0} subset.eq M$. By @dg-thm-de-rham-homotopy, $"id" = c^*$ on $H^k_"dR" (M)$, and $c^*$ factors through $H^k_"dR" ({p_0}) = 0$ for $k > 0$. Contractible manifolds are connected, so $H^0_"dR" (M) tilde.equiv RR$.
]

#example("Deformation retraction and punctured Euclidean space")[
  Whenever $A subset.eq M$ is a *smooth deformation retract* of $M$, the inclusion $iota : A arrow.hook M$ has a smooth homotopy inverse $r : M -> A$ ($r compose iota = "id"_A$ and $iota compose r tilde.eq "id"_M$), so @dg-thm-de-rham-homotopy forces $iota^* : H^k_"dR" (M) tilde.equiv H^k_"dR" (A)$ for every $k >= 0$. In particular, for $n >= 1$ the radial map $F : [0, 1] times (RR^n without {0}) -> RR^n without {0}$ given by $F(t, x) = (1 - t) x + t x / |x|$ smoothly retracts punctured space onto $S^(n-1)$, giving
  $
    H^k_"dR" (RR^n without {0}) tilde.equiv H^k_"dR" (S^(n-1)) quad (k >= 0).
  $
  Combined with the Mayer--Vietoris sphere computation below, $H^1_"dR" (RR^2 without {0}) tilde.equiv RR$ (spanned by $[dif theta]$), whereas $H^1_"dR" (RR^3 without {0}) = 0$ and instead $H^2_"dR" (RR^3 without {0}) tilde.equiv RR$.
] <dg-ex-punctured-rn>

To compute $H^k_"dR" (M)$ on non-contractible spaces built by gluing two open pieces $M = U union V$, we need a Mayer--Vietoris long exact sequence. Unlike singular cochains---which can be restricted or extended arbitrarily across subsets without continuity---smooth forms require a *smooth partition of unity* to split a form supported on $U inter V$ into pieces extending smoothly by zero onto $U$ and $V$.

#recall("Short exact sequences of cochain complexes")[
  By #part-ref(<co4-unit-homalg>, [Part V, Chapter 5 (Homological Algebra)]), any short exact sequence $0 -> A^bullet -> B^bullet -> C^bullet -> 0$ of cochain complexes induces a natural long exact sequence in cohomology $dots.c -> H^k (A) -> H^k (B) -> H^k (C) ->^(delta) H^(k+1)(A) -> dots.c$ via the snake lemma.
]

#theorem("Mayer\u{2013}Vietoris sequence for de Rham cohomology")[
  Let $M = U union V$ be an open cover. The sequence of cochain complexes
  $
    0 -> Omega^bullet (M) ->^(i) Omega^bullet (U) plus.o Omega^bullet (V) ->^(j) Omega^bullet (U inter V) -> 0,
  $
  where $i(omega) = (omega|_U, omega|_V)$ and $j(alpha, beta) = alpha|_(U inter V) - beta|_(U inter V)$, is short exact. It induces a long exact sequence natural under pullback along any smooth map $f : N -> M$ to $(f^(-1)(U), f^(-1)(V))$:
  $
    dots.c -> H^k_"dR" (M) -> H^k_"dR" (U) plus.o H^k_"dR" (V) -> H^k_"dR" (U inter V) ->^(delta) H^(k+1)_"dR" (M) -> dots.c.
  $
] <dg-thm-de-rham-mayer-vietoris>

*Proof strategy.* Exactness at $Omega^bullet (M)$ and at $Omega^bullet (U) plus.o Omega^bullet (V)$ is the sheaf property of smooth forms (agreement on $U$ and $V$ patches uniquely). Surjectivity of $j$ splits any $omega in Omega^k (U inter V)$ as $(rho_V omega, -rho_U omega)$ using a partition of unity $rho_U + rho_V = 1$, and Part V's snake lemma generates the connecting homomorphism $delta$.

#proof-sketch[
  If $(omega|_U, omega|_V) = (0, 0)$ then $omega = 0$, so $i$ is injective. Clearly $j compose i = 0$, and if $alpha|_((U inter V)) = beta|_((U inter V))$, then $alpha$ and $beta$ patch smoothly into a global form $omega in Omega^k (M)$ with $i(omega) = (alpha, beta)$. For surjectivity of $j$, choose a smooth partition of unity $rho_U + rho_V = 1$ subordinate to ${U, V}$ (@dg-ch01-thm-partition-unity). Given $omega in Omega^k (U inter V)$, $op("supp")(rho_V) subset.eq V$ makes $rho_V omega$ vanish near $U without V$, so it extends smoothly by zero to $alpha in Omega^k (U)$; likewise $-rho_U omega$ extends smoothly by zero to $beta in Omega^k (V)$, and $alpha - beta = (rho_V + rho_U) omega = omega$ on $U inter V$. Applying #part-ref(<co4-unit-homalg>, [Part V Chapter 5's long exact cohomology construction]) gives the connecting map $delta([omega]) = [dif(rho_V omega)] = [-dif(rho_U omega)]$ (which agrees on $U$ and $V$ and glues to a closed global $(k+1)$-form); the full snake-lemma diagram chase and pullback naturality appear in Bott--Tu, Ch. 1, #("\u{00A7}")2, and Lee, Ch. 17.
]

#example("Mayer\u{2013}Vietoris computation of the circle")[
  Cover $S^1$ by two contractible open arcs $U = S^1 without {(1, 0)}$ and $V = S^1 without {(-1, 0)}$ whose intersection $U inter V = I_+ union.sq I_-$ consists of the open upper and lower semicircles. Because $H^k_"dR" (U) = H^k_"dR" (V) = 0$ and $H^k_"dR" (U inter V) = 0$ for all $k > 0$ (@dg-cor-contractible), the Mayer--Vietoris sequence in degrees $0$ and $1$ reduces to
  $
    0 -> H^0_"dR" (S^1) -> RR plus.o RR ->^(j) RR^2 ->^(delta) H^1_"dR" (S^1) -> 0,
  $
  where $j(a, b) = (a - b, a - b)$ on $(I_+, I_-)$. Its kernel is the diagonal copy $RR$ ($H^0_"dR" (S^1) tilde.equiv RR$), and its image is the $1$-dimensional diagonal in $RR^2$, making $delta$ induce $RR^2 slash op("im")(j) tilde.equiv H^1_"dR" (S^1) tilde.equiv RR$. Explicitly, pick a smooth partition of unity $rho_U + rho_V = 1$ subordinate to ${U, V}$ and represent $(1, 0) in H^0_"dR" (I_+ union.sq I_-)$ by the locally constant $0$-form $f$ equal to $1$ on $I_+$ and $0$ on $I_-$. Splitting $f = rho_V f - (-rho_U f)$ gives $delta(1, 0) = [eta]$ where $eta|_U = dif(rho_V f)$ and $eta|_V = -dif(rho_U f)$; since $dif f = 0$, $eta$ is supported inside $I_+$ and equals $dif rho_V$ there. Integrating counterclockwise around $S^1$ yields
  $
    integral_(S^1) eta = integral_0^pi (rho_V (e^(i theta)))' dif theta = rho_V (-1, 0) - rho_V (1, 0) = 0 - 1 = -1 != 0,
  $
  proving directly that $delta(1, 0)$ generates $H^1_"dR" (S^1)$. Higher groups vanish.
] <dg-ex-mayer-vietoris-circle>

#example("Mayer\u{2013}Vietoris computation of the sphere")[
  Let $U = S^2 without {N}$ and $V = S^2 without {S}$ be the complements of opposite poles in $S^2$. Each is diffeomorphic to $RR^2$ and hence contractible, while $U inter V = S^2 without {N, S} tilde.equiv S^1 times (-1, 1)$ smoothly deformation retracts onto the equator $S^1$. For $k >= 2$, $H^(k-1)_"dR" (U) plus.o H^(k-1)_"dR" (V) = 0 = H^k_"dR" (U) plus.o H^k_"dR" (V)$, so Mayer--Vietoris makes the connecting homomorphism
  $
    delta : H^(k-1)_"dR" (U inter V) ->^tilde.equiv H^k_"dR" (S^2)
  $
  an isomorphism for all $k >= 2$ (while $H^1_"dR" (S^2) = 0$ because $RR plus.o RR -> RR$ is surjective). Thus $H^0_"dR" (S^2) tilde.equiv H^2_"dR" (S^2) tilde.equiv RR$ and $H^1_"dR" (S^2) = 0$. Inductively on $S^n = (S^n without {N}) union (S^n without {S})$ with overlap $tilde.eq S^(n-1)$ ($n >= 2$), $H^0_"dR" (S^n) tilde.equiv H^n_"dR" (S^n) tilde.equiv RR$ and all other degrees vanish.
] <dg-ex-mayer-vietoris-sphere>

== The comparison theorem <dg-ch07-sec-comparison>

#recall("Singular cohomology and cup products")[
  By #part-ref(<co4-unit-homology>, [Part V, Chapter 4]), singular cohomology $H^k_"sing" (M; RR)$ is the cohomology of the cochain complex $op("Hom")(C_bullet (M), RR)$ on singular simplices $sigma : Delta^k -> M$, carrying a natural graded-commutative cup product.
]

How does the smooth de Rham cohomology $H^k_"dR" (M)$ relate to the purely topological invariant $H^k_"sing" (M; RR)$? Replacing continuous singular simplices by smooth singular simplices (which yields the same homology by smooth approximation, Lee Ch. 18), integration pairs any $k$-form $omega in Omega^k (M)$ with a smooth singular $k$-chain $c = sum_i a_i sigma_i$ via
$ cal(I)(omega)(c) = sum_i a_i integral_(Delta^k) sigma_i^* omega. $
For a smooth $(k+1)$-chain $c$, simplex Stokes on each $(k+1)$-simplex (with the alternating induced orientations on its faces) gives
$
  cal(I)(dif omega)(c) = cal(I)(omega)(partial c) = (delta_"sing" cal(I)(omega))(c):
$
$cal(I)$ is a cochain map sending closed forms to singular cocycles and exact forms to singular coboundaries, descending to the *de Rham homomorphism* $cal(I) : H^k_"dR" (M) -> H^k_"sing" (M; RR)$.

#theorem("de Rham's theorem")[
  For every finite-dimensional, Hausdorff, second-countable smooth manifold
  $M$ without boundary and every $k >= 0$, integration over smooth singular
  $k$-cycles induces a natural isomorphism
  $
    cal(I) : H^k_"dR" (M) tilde.equiv H^k_"sing" (M; RR).
  $
  It respects ring structure: wedge product corresponds
  to the singular cup product under the comparison isomorphism.
] <dg-thm-de-rham>

#reference-note[
  This theorem is cited without proof. One standard proof verifies that smooth approximation makes smooth singular cohomology agree with $H^k_"sing" (M; RR)$ and then compares both Mayer--Vietoris systems across a good open cover (or via sheaf resolutions). See Bott--Tu, *Differential Forms in Algebraic Topology*, Chs. 1--2, or Lee, *Introduction to Smooth Manifolds*, Ch. 18 (pp. 467--489). Part V's algebraic-topology chapters supply the singular cohomology side, while the present course proves the local exactness and homotopy formula used by the comparison argument.
]

#example("The circle and its period")[
  On $S^1$, the $1$-form $alpha = (x dif y - y dif x) / (2 pi)$ is smooth, closed, and has period $integral_(S^1) alpha = 1$. If $alpha$ were exact ($dif f$), Stokes' theorem on the closed loop $S^1$ would force $integral_(S^1) dif f = 0$, a contradiction. Under the de Rham isomorphism, $alpha$ pairs to $1$ on the fundamental cycle $[S^1] in H_1 (S^1; RR)$, spanning $H^1_"dR" (S^1) tilde.equiv RR$.
] <dg-ex-circle-cohomology>

#example("The torus")[
  Write $T^n = (S^1)^n$ and let $dif theta_i$ denote the pullback of the period-$1$ angular $1$-form from the $i$-th circle factor. Each $dif theta_i$ is closed, and for every ordered $k$-element subset $I = {i_1 < ... < i_k} subset.eq {1, ..., n}$, integrating $dif theta_I := dif theta_(i_1) and ... and dif theta_(i_k)$ over the embedded coordinate $k$-subtorus $T_J = {(theta_1, ..., theta_n) : theta_r = 0 "for" r in.not J} tilde.equiv (S^1)^k$ ($|J| = k$) gives $integral_(T_J) dif theta_I = delta_(I, J)$. Since Stokes' theorem makes every exact $k$-form integrate to $0$ over each closed submanifold $T_J$, the $binom(n, k)$ classes $[dif theta_I]$ are linearly independent in $H^k_"dR" (T^n)$. Meanwhile, de Rham's theorem (@dg-thm-de-rham) together with the singular-cohomology K#("\u{00FC}")nneth formula over $RR$ (#part-ref(<co4-unit-homology>, [Part V, Chapter 4])\; Hatcher #("\u{00A7}")3.2, giving $H^bullet_"sing" (T^n; RR) tilde.equiv H^bullet_"sing" (S^1; RR)^(times.o n)$) establishes the Betti-number count $dim H^k_"dR" (T^n) = dim H^k_"sing" (T^n; RR) = binom(n, k)$ in every degree $0 <= k <= n$, ruling out any additional classes in intermediate degrees. Hence the $binom(n, k)$ independent wedge classes span $H^k_"dR" (T^n)$ for every $k$, giving the graded-algebra isomorphism
  $
    H^bullet_"dR" (T^n) tilde.equiv Lambda_RR ([dif theta_1], ..., [dif theta_n]),
  $
  matching the singular cohomology ring of $T^n$ under de Rham's theorem.
] <dg-ex-torus-cohomology>

#example("Top-degree non-exactness and no smooth retraction D^n -> S^(n-1)")[
  On any nonempty compact oriented smooth $n$-manifold $M$ without boundary ($n >= 1$), choose a volume form $omega$ positive for the given orientation. Then $integral_M omega > 0$. By Stokes' theorem (@dg-thm-stokes), $integral_M dif eta = integral_(emptyset) eta = 0$ for every $(n-1)$-form $eta$, so $omega$ is closed ($Omega^(n+1)(M) = 0$) but not exact; hence $H^n_"dR" (M) != 0$. As a consequence, no smooth retraction $r : D^n -> S^(n-1)$ ($r|_(S^(n-1)) = "id"$) can exist: pulling back a volume form $omega$ positive for the boundary orientation on $S^(n-1)$ would give
  $
    0 < integral_(S^(n-1)) omega = integral_(partial D^n) r^* omega = integral_(D^n) r^* (dif omega) = 0,
  $
  a contradiction.
] <dg-ex-no-retraction>

#remark("What the comparison does not say")[
  The de Rham theorem identifies cohomology groups and their multiplicative ring structures; it does not identify individual differential forms with singular cochains, nor does it capture torsion invariants such as $H_1 (op("SO")(3); ZZ) tilde.equiv ZZ slash 2 ZZ$ (which vanishes upon tensoring with $RR$).
]

de Rham cohomology closes the circle from local calculus to global topology: $dif^2 = 0$ turns differential forms into a cochain complex whose cohomology vanishes locally in positive degrees by the Poincar#("\u{00E9}") lemma, yet detects global holes via homotopy invariance, Mayer--Vietoris patching, and integration against singular cycles.

#key-idea[
  *de Rham cohomology* $H^k_"dR" (M) = ker(dif_k) slash op("im")(dif_(k-1))$ turns the gap between closed and exact forms into a contravariant, homotopy-invariant graded algebra computable via the *Mayer--Vietoris* sequence. Integrating forms over smooth singular simplices produces *de Rham's isomorphism* $H^bullet_"dR" (M) tilde.equiv H^bullet_"sing" (M; RR)$, showing that smooth differential calculus recovers all real topological cohomology. In Chapter 9, we step back to synthesize all functorial invariants across Parts IV--VI and Part IX.
]

== Exercises <dg-ch07-sec-exercises>

#exercise("Periods on the torus")[
  On $T^2$, write $alpha = a dif theta_1 + b dif theta_2$. Determine its two fundamental periods
  and prove that $alpha$ is exact precisely when $a = b = 0$. Identify its de Rham
  class under the basis from the example.
] <dg-exer-torus-periods>

#exercise("A top-degree obstruction")[
  Let $omega$ be the standard area form on $S^2$, normalized so that
  $
    integral_(S^2) omega = 1.
  $
  Prove that $omega$ is not exact. Use the de Rham theorem to state
  $H^k_"dR" (S^2)$ for all $k$.
] <dg-exer-sphere-top>
