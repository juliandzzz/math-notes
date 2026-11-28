#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Morse-Floer Theory, Moduli Spaces, Toric Mirror Symmetry, and Geometric Flows <p9-note-morse-floer-moduli>

The core chapters of Part IX developed manifolds, differential forms, connections, curvature, and de Rham cohomology, while the preceding Extended Notes introduced symplectic and K#("\u{00E4}")hler structures, Lorentzian spinors, Hodge theory, and Yang--Mills instantons. This note develops four modern geometric-analytic engines that govern global topology, moduli problems, mirror symmetry, and nonlinear geometric evolution: *Morse--Witten--Floer theory*, *deformation theory and moduli spaces* (Kodaira--Spencer, Teichm#("\u{00FC}")ller, Deligne--Mumford, and ADHM instantons), *toric geometry and Homological Mirror Symmetry*, and *nonlinear geometric PDEs* (harmonic maps, Hamilton--Perelman Ricci flow, and Lorentzian vector-field multiplier estimates).

== Morse Theory, Witten Deformation, and Floer Homology <p9-mfm-sec-morse-floer>

Morse theory extracts the global topology of a smooth manifold from the local second-order behavior of a generic smooth function and the global dynamics of its gradient flow. Witten recast this construction in spectral-analytic terms via a deformed Hodge Laplacian, and Floer extended the gradient-flow chain complex to infinite-dimensional variational problems where classical indices diverge.

#definition("Morse function and Morse index")[
  Let $M$ be a closed smooth $n$-manifold and $f in C^infinity (M)$. A critical point $p in op("Crit")(f)$ (where $dif f_p = 0$) is *nondegenerate* if its Hessian $op("Hess")_p f : T_p M times T_p M -> RR$, defined unambiguously on critical points by $(op("Hess")_p f)(X_p, Y_p) := X_p (Y f)$, is a nondegenerate symmetric bilinear form. The function $f$ is a *Morse function* if every critical point is nondegenerate. The *Morse index* $op("ind")(p) in {0, 1, dots, n}$ is the maximal dimension of a subspace of $T_p M$ on which $op("Hess")_p f$ is negative definite. For each $k$, set $c_k (f) := |{p in op("Crit")(f) : op("ind")(p) = k}|$.
] <p9-mfm-def-morse>

#lemma("Morse lemma")[
  Let $p in op("Crit")(f)$ be a nondegenerate critical point of index $lambda$ on an $n$-manifold $M$. Then there exist local coordinates $(y^1, dots, y^n)$ centered at $p$ in which
  $
    f(y) = f(p) - (y^1)^2 - dots.c - (y^lambda)^2 + (y^(lambda + 1))^2 + dots.c + (y^n)^2.
  $
  In particular, nondegenerate critical points are isolated, so $op("Crit")(f)$ is finite whenever $f$ is a Morse function (every critical point nondegenerate) on a compact manifold.
] <p9-mfm-lem-morse-lemma>

#proof[
  Choose any chart $x = (x^1, dots, x^n)$ centered at $p$ on a convex neighborhood $U subset.eq RR^n$, and subtract $f(p)$ so that $f(0) = 0$ and $partial_i f(0) = 0$. Applying the fundamental theorem of calculus twice along radial segments yields Hadamard's representation
  $
    f(x) = sum_(i, j = 1)^n x^i x^j h_(i j)(x), quad h_(i j)(x) := integral_0^1 (1 - s) (partial_i partial_j f)(s x) dif s,
  $
  where $h_(i j) = h_(j i) in C^infinity (U)$ and $h_(i j)(0) = (1 / 2) partial_i partial_j f(0)$ is nondegenerate. We diagonalize $h_(i j)(x)$ smoothly by induction on $r in {1, dots, n}$. Suppose $f(x) = sum_(i = 1)^(r - 1) epsilon_i (x^i)^2 + sum_(i, j >= r) x^i x^j h_(i j)(x)$ with $epsilon_i in {plus.minus 1}$ and the lower-right $(n - r + 1) times (n - r + 1)$ symmetric matrix $H_r (0) := (h_(i j)(0))_(i, j >= r)$ nondegenerate. After a constant linear change of $(x^r, dots, x^n)$ we may ensure $h_(r r)(0) != 0$. On a smaller neighborhood where $h_(r r)(x) != 0$, set $epsilon_r := op("sgn")(h_(r r)(0))$ and complete the square by defining
  $
    tilde(x)^r := |h_(r r)(x)|^(1 / 2) (x^r + sum_(j = r + 1)^n (h_(r j)(x)) / (h_(r r)(x)) x^j), quad tilde(x)^i := x^i " for " i != r.
  $
  The Jacobian $partial tilde(x) / partial x$ at $0$ is upper-triangular with diagonal entry $|h_(r r)(0)|^(1 / 2) != 0$ in slot $r$ and $1$ elsewhere, so the inverse function theorem makes $tilde(x)$ a smooth local chart near $0$ in which $f$ splits as $sum_(i = 1)^r epsilon_i (tilde(x)^i)^2 + sum_(i, j >= r + 1) tilde(x)^i tilde(x)^j tilde(h)_(i j)(tilde(x))$ with $tilde(h)_(i j) = h_(i j) - h_(i r) h_(r j) / h_(r r)$. At $0$, the remaining $(n - r) times (n - r)$ block $(tilde(h)_(i j)(0))_(i, j >= r + 1)$ is the Schur complement of $h_(r r)(0)$ in $H_r (0)$, so $det(tilde(h)(0)) = det(H_r (0)) / h_(r r)(0) != 0$ and the induction closes cleanly. After $n$ steps, Sylvester's law of inertia implies that exactly $lambda = op("ind")(p)$ signs equal $-1$; permuting coordinates puts them first.
]

The Morse lemma controls how the sublevel sets $M^a := f^(-1)((-infinity, a])$ change as $a$ crosses critical values.

#theorem("Sublevel homotopy and handle attachment")[
  Let $f : M -> RR$ be a Morse function on a closed $n$-manifold $M$ and let $a < b$.
  + If $f^(-1)([a, b])$ contains no critical points, then $M^a$ is a strong deformation retract of $M^b$ (and $M^a$ is diffeomorphic to $M^b$).
  + If $f^(-1)([a, b])$ contains a unique critical point $p$, with $f(p) in (a, b)$ and $op("ind")(p) = lambda$, then $M^b$ is diffeomorphic (after smoothing corners) to $M^a$ with a $lambda$-handle $D^lambda times D^(n - lambda)$ attached along $S^(lambda - 1) times D^(n - lambda) subset.eq partial M^a$, and hence $M^b$ is homotopy equivalent to the cell complex $M^a union_(partial D^lambda) D^lambda$.
] <p9-mfm-thm-handle>

#proof-sketch[
  Equip $M$ with a Riemannian metric $g$ (#part-ref(<dg-ch04>, [Part IX, Riemannian metrics])). In part (1), $||nabla f||_g$ is bounded away from zero on the compact set $f^(-1)([a, b])$, so multiplying $-nabla f / ||nabla f||_g^2$ by a compactly supported bump function $rho$ equal to $1$ on $f^(-1)([a, b])$ (and supported in a critical-point-free neighborhood) yields a complete vector field (#part-ref(<dg-ch06>, [Part IX, flows])) whose flow $phi_t$ satisfies $dif f(dot(phi)_t) = -1$ on $f^(-1)([a, b])$. The fixed-time map $phi_(b - a)$ restricts to a diffeomorphism $M^b tilde.equiv M^a$ (though not a retraction, since it moves points in $M^a$ where $rho > 0$); stopping each $x in M^b without M^a$ at its arrival time $max(f(x) - a, 0)$ via $H(s, x) := phi_(s dot.c max(f(x) - a, 0))(x)$ ($s in [0, 1]$) gives a strong deformation retraction of $M^b$ onto $M^a$. In part (2), work in a Morse chart $(y_-, y_+) in RR^lambda times RR^(n - lambda)$ where $f = c - ||y_-||_2^2 + ||y_+||_2^2$. Following Milnor, subtract a smooth radial bump $mu(||y_-||_2^2 + 2 ||y_+||_2^2)$ with $-1 < mu' <= 0$ supported in a small ball around $p$ so that $F <= f$ introduces no new critical points, agrees with $f$ outside the ball (hence $F^(c + epsilon) = M^(c + epsilon)$), and pushes $F(p)$ below $c - epsilon$. Part (1) gives diffeomorphisms (and deformation retractions) $M^b tilde.equiv M^(c + epsilon) = F^(c + epsilon) tilde.equiv F^(c - epsilon)$ and $M^(c - epsilon) tilde.equiv M^a$, while $F^(c - epsilon)$ is $M^(c - epsilon)$ with a thickened descending handle $D^lambda times D^(n - lambda)$ attached along $S^(lambda - 1) times D^(n - lambda) subset.eq partial M^(c - epsilon)$. Smoothing corners produces the handle-attachment diffeomorphism, and collapsing the fiber disk $D^(n - lambda)$ to the core $D^lambda times {0}$ yields the homotopy equivalence $M^b tilde.eq M^a union_(partial D^lambda) D^lambda$.
]

To assemble critical points into an algebraic complex, fix a Riemannian metric $g$ and consider the negative gradient flow $dot(gamma)(s) = -nabla f(gamma(s))$. For each $p in op("Crit")(f)$, the *unstable* and *stable manifolds* $W^u (p) := {x in M : lim_(s -> -infinity) phi_s (x) = p}$ and $W^s (p) := {x in M : lim_(s -> +infinity) phi_s (x) = p}$ are smoothly embedded open disks of dimensions $op("ind")(p)$ and $n - op("ind")(p)$. The pair $(f, g)$ is *Morse--Smale* if $W^u (p)$ and $W^s (q)$ intersect transversely for all $p, q in op("Crit")(f)$ (a Baire-generic condition on $g$). When $(f, g)$ is Morse--Smale and $p != q$, the space of unparametrized flow lines $hat(cal(M))(p, q) := (W^u (p) inter W^s (q)) slash RR$ is a smooth manifold of dimension $op("ind")(p) - op("ind")(q) - 1$.

Choosing orientations of the unstable manifolds $W^u (p)$ induces orientations on every $hat(cal(M))(p, q)$. For $op("ind")(p) - op("ind")(q) = 1$, compactness of the trajectory space implies that $hat(cal(M))(p, q)$ is a finite signed set; let $n(p, q) in ZZ$ be its signed count. Define the *Morse--Smale--Witten chain complex* $(C_bullet (f, g), partial)$ by
$
  C_k (f, g) := plus.o.big_(p in op("Crit")_k (f)) ZZ chevron.l p chevron.r, quad partial_k (p) := sum_(q in op("Crit")_(k - 1)(f)) n(p, q) q.
$
For $op("ind")(p) - op("ind")(r) = 2$, the $1$-manifold $hat(cal(M))(p, r)$ admits a compactification as a compact oriented $1$-manifold with boundary whose boundary points correspond bijectively (with signs) to once-broken trajectories $union.sq_(op("ind")(q) = k - 1) hat(cal(M))(p, q) times hat(cal(M))(q, r)$. Because the signed count of boundary points of a compact oriented $1$-manifold is zero, $sum_q n(p, q) n(q, r) = 0$, proving $partial_(k - 1) compose partial_k = 0$. Moreover, the resulting *Morse homology* is canonically isomorphic to singular homology (#part-ref(<co4-unit-homology>, [Part V, homology])): $H_k (C_bullet (f, g), partial) tilde.equiv H_k (M; ZZ)$.

#theorem("Strong and weak Morse inequalities")[
  Let $f : M -> RR$ be a Morse function on a closed $n$-manifold $M$, and for any field $FF$ let $b_j (M) := dim_FF H_j (M; FF)$ be its $j$-th Betti number. Then for every $k in {0, 1, dots, n}$,
  $
    sum_(j = 0)^k (-1)^(k - j) c_j (f) >= sum_(j = 0)^k (-1)^(k - j) b_j (M),
  $
  with equality at $k = n$ giving the Euler characteristic $chi(M) = sum_(j = 0)^n (-1)^j c_j (f) = sum_(j = 0)^n (-1)^j b_j (M)$. In particular, $c_k (f) >= b_k (M)$ for every $k$.
] <p9-mfm-thm-morse-ineq>

#proof[
  Choose a generic Riemannian metric $g$ making $(f, g)$ Morse--Smale and form the chain complex $(C_bullet (f, g; FF), partial)$ with $dim_FF C_j = c_j (f)$ and $dim_FF H_j (C_bullet, partial) = b_j (M)$. Set $z_j := dim_FF ker(partial_j)$ and $r_j := dim_FF op("im")(partial_j)$, with $r_0 = r_(n + 1) = 0$. By rank-nullity, $c_j (f) = z_j + r_j$, while $partial_(j) compose partial_(j + 1) = 0$ gives $b_j (M) = z_j - r_(j + 1)$. Subtracting yields $c_j (f) - b_j (M) = r_j + r_(j + 1)$ for all $0 <= j <= n$. Taking the alternating sum telescopes:
  $
    sum_(j = 0)^k (-1)^(k - j) (c_j (f) - b_j (M)) = sum_(j = 0)^k (-1)^(k - j) (r_j + r_(j + 1)) = r_(k + 1) + (-1)^k r_0 = r_(k + 1) >= 0.
  $
  At $k = n$, $r_(n + 1) = 0$ gives exact equality for $chi(M)$. Finally, adding the strong inequality at $k$ and at $k - 1$ (with the $k = -1$ sum understood as $0$) yields $c_k (f) - b_k (M) = r_(k + 1) + r_k >= 0$.
]

In 1982, Witten gave a purely analytic realization of the Morse inequalities by conjugating the de Rham complex (#part-ref(<dg-ch07>, [Part IX, de Rham cohomology])) with an exponential weight.

#proposition("Witten deformation and the Witten Laplacian")[
  Let $(M, g)$ be a closed oriented Riemannian $n$-manifold, $f in C^infinity (M)$, and $t >= 0$. Define the deformed exterior derivative $d_t := e^(-t f) d e^(t f) : Omega^k (M) -> Omega^(k + 1)(M)$, its $L^2$-formal adjoint $d_t^* := e^(t f) d^* e^(-t f)$, and the *Witten Laplacian* $Delta_t := d_t d_t^* + d_t^* d_t$. Then:
  + $d_t = d + t (dif f) and dot.c$ and $d_t^* = d^* + t iota_(nabla f)$, with $d_t^2 = 0$; multiplication by $e^(-t f)$ is a cochain isomorphism $(Omega^bullet (M), d) -> (Omega^bullet (M), d_t)$, so $dim_RR ker(Delta_t|_(Omega^k)) = b_k (M; RR) := dim_RR H_("dR")^k (M)$ (the real / characteristic-zero Betti number, which may be strictly smaller than $dim_FF H_k (M; FF)$ in @p9-mfm-thm-morse-ineq when $H_bullet (M; ZZ)$ has torsion, as for $RR PP^3$ over $FF_2$) for all $t >= 0$.
  + The Witten Laplacian satisfies the Bochner-type identity
    $
      Delta_t = Delta + t^2 |dif f|_g^2 + t (cal(L)_(nabla f) + cal(L)_(nabla f)^*),
    $
    where $cal(L)_(nabla f) + cal(L)_(nabla f)^*$ is a zeroth-order symmetric bundle endomorphism of $Lambda^bullet T^* M$. At a critical point $p in op("Crit")(f)$, if ${e_1, dots, e_n}$ is a $g_p$-orthonormal eigenbasis of $op("Hess")_p f$ with eigenvalues $lambda_1, dots, lambda_n$ and dual coframe ${e^1, dots, e^n}$, then on $e^I := e^(i_1) and dots.c and e^(i_k)$ ($I subset.eq {1, dots, n}$),
    $
      (cal(L)_(nabla f) + cal(L)_(nabla f)^*)_p (e^I) = (sum_(i in I) lambda_i - sum_(i in.not I) lambda_i) e^I.
    $
] <p9-mfm-prop-witten>

#proof[
  For any $omega in Omega^k (M)$, $d_t omega = e^(-t f) d(e^(t f) omega) = d omega + t dif f and omega$, and $d_t^2 = e^(-t f) d^2 e^(t f) = 0$. Since $chevron.l (dif f) and alpha, beta chevron.r_(L^2) = chevron.l alpha, iota_(nabla f) beta chevron.r_(L^2)$ pointwise, taking formal adjoints gives $d_t^* = d^* + t iota_(nabla f)$. Because $omega |-> e^(-t f) omega$ intertwines $d$ and $d_t$, the cohomology of $(Omega^bullet (M), d_t)$ equals $H_("dR")^bullet (M)$; by Hodge theory for the elliptic operator $Delta_t$ (whose principal symbol equals that of $Delta$, #part-ref(<p9-ih-thm-hodge>, [Part IX, Hodge decomposition])), $ker(Delta_t|_(Omega^k)) tilde.equiv H_("dR")^k (M)$ has dimension $b_k (M; RR)$.

  Expanding $Delta_t = (d + t epsilon_(dif f))(d^* + t iota_(nabla f)) + (d^* + t iota_(nabla f))(d + t epsilon_(dif f))$, where $epsilon_(dif f) omega := dif f and omega$, yields three powers of $t$. The $t^0$ term is $Delta = d d^* + d^* d$. The $t^2$ term is the anticommutator $epsilon_(dif f) iota_(nabla f) + iota_(nabla f) epsilon_(dif f) = iota_(nabla f)(dif f) op("id") = |dif f|_g^2 op("id")$. For the $t^1$ term, Cartan's magic formula $cal(L)_(nabla f) = d iota_(nabla f) + iota_(nabla f) d$ (#part-ref(<dg-ch06>, [Part IX, Cartan's formula])) and its $L^2$-adjoint $cal(L)_(nabla f)^* = epsilon_(dif f) d^* + d^* epsilon_(dif f)$ directly give
  $
    d iota_(nabla f) + iota_(nabla f) d + epsilon_(dif f) d^* + d^* epsilon_(dif f) = cal(L)_(nabla f) + cal(L)_(nabla f)^*.
  $
  To see that $A_f := cal(L)_(nabla f) + cal(L)_(nabla f)^*$ has order zero, note that $cal(L)_(nabla f)$ is a first-order differential operator with principal symbol $i chevron.l xi, nabla f chevron.r op("id")$; its formal adjoint has opposite principal symbol $-i chevron.l xi, nabla f chevron.r op("id")$, so the first-order parts cancel identically. Computing in geodesic normal coordinates $(x^1, dots, x^n)$ centered at $p in op("Crit")(f)$ aligned with the eigenbasis ${e_i}$, we have $nabla f = sum_i lambda_i x^i partial_i + O(|x|^2)$, so $cal(L)_(nabla f)(phi e^I) = ((nabla f) phi) e^I + phi (sum_(i in I) lambda_i) e^I + O(|x|)$. Integrating by parts against $dif "vol"_g = (1 + O(|x|^2)) dif x$ sends $(nabla f) phi$ to $-(nabla f) phi - (op("div") nabla f) phi$ while leaving the symmetric zeroth-order factor unchanged. Evaluating at $p$ (where $nabla f|_p = 0$ and $op("div")(nabla f)|_p = sum_(j = 1)^n lambda_j$) gives
  $
    (cal(L)_(nabla f) + cal(L)_(nabla f)^*)_p (e^I) = (2 sum_(i in I) lambda_i - sum_(j = 1)^n lambda_j) e^I = (sum_(i in I) lambda_i - sum_(i in.not I) lambda_i) e^I.
  $
]

#remark("Supersymmetric quantum mechanics and instanton tunneling")[
  Assume $f$ is a Morse function (and $(f, g)$ is Morse--Smale for the differential comparison below). In Witten's physical interpretation, $H_t := Delta_t$ is the Hamiltonian of $N = 2$ supersymmetric quantum mechanics on $M$ with supercharges $Q_1 = d_t + d_t^*$, $Q_2 = i(d_t - d_t^*)$ satisfying $Q_1^2 = Q_2^2 = H_t$, $Q_1 Q_2 + Q_2 Q_1 = 0$, and fermion-number grading $(-1)^F = (-1)^k$ on $Omega^k (M)$. As $t -> +infinity$, the potential $t^2 |dif f|_g^2$ confines low-lying eigenforms to shrinking balls around $p in op("Crit")(f)$. Near $p$, $Delta_t$ is approximated by the $n$-dimensional harmonic oscillator $-sum_i partial_i^2 + t^2 sum_i lambda_i^2 (x^i)^2 + t (sum_(i in I) lambda_i - sum_(i in.not I) lambda_i)$, whose lowest eigenvalue on $e^I$ is $t (sum_i |lambda_i| + sum_(i in I) lambda_i - sum_(i in.not I) lambda_i) >= 0$. Equality holds if and only if $I$ is the unique set ${i : lambda_i < 0}$ of negative-eigenvalue indices; in particular, $|I| = op("ind")(p)$ is necessary (not sufficient alone for a general subset $I$), and each critical point of index $k$ contributes a unique perturbative zero-mode in $Omega^k (M)$, giving $dim Omega_("small")^k (t) = c_k (f)$ for large $t$. Because $d_t$ is cohomological (raising degree from $k - 1$ to $k$), its non-perturbative WKB matrix element from a critical point $q$ of index $k - 1$ to $p$ of index $k$ is governed by tunneling along negative-gradient trajectories flowing from $p$ down to $q$ (equivalently, positive-gradient trajectories from $q$ up to $p$). In an orthonormal eigenbasis of $Omega_("small")^bullet (t)$, these instanton matrix elements carry a $(t / pi)^(1 / 2)$ prefactor multiplying the exponential tunneling rate $e^(-t (f(p) - f(q)))$, and after rescaling recover the Morse--Smale--Witten cochain complex (established rigorously via semiclassical analysis by Helffer--Sj#("\u{00F6}")strand).
] <p9-mfm-rem-susy-tunneling>

#key-idea[
  In infinite-dimensional variational problems such as the symplectic action functional or the Chern--Simons functional, the Hessian at every critical point has *infinitely many* positive and negative eigenvalues, so absolute Morse indices and handle attachments are undefined. Floer's breakthrough was to observe that the *relative* index along a path between two critical points (measured by spectral flow of the Hessian) remains finite---though in general path-dependent, yielding a periodic relative grading rather than an endpoint-defined integer---and that the formal $L^2$-gradient flow equation becomes a *first-order elliptic PDE* (in gauge theories, elliptic modulo gauge after slice fixing) whose solution spaces form finite-dimensional moduli spaces. Counting rigid trajectories between critical points of relative index $1$ then defines *Floer homology* directly.
] <p9-mfm-key-floer>

The two foundational realizations of Floer homology govern symplectic dynamics and $3$-manifold gauge theory:

- *Symplectic Floer homology and the Arnold conjecture:* Let $(M^(2 n), omega)$ be a closed symplectic manifold (#part-ref(<dg-extC-sec-symplectic>, [Part IX, symplectic geometry])) and $H : S^1 times M -> RR$ a smooth $1$-periodic Hamiltonian with time-dependent Hamiltonian vector field $X_(H_t)$ ($iota_(X_(H_t)) omega = -dif H_t$). On the covering space of capped contractible loops $(gamma, overline(gamma))$ (or directly on the loop space $cal(L)_0 M$ as a single-valued functional when $[omega]|_(pi_2(M)) = 0$), the *symplectic action functional* is
  $
    cal(A)_H (gamma, overline(gamma)) := -integral_(D^2) overline(gamma)^* omega + integral_0^1 H(t, gamma(t)) dif t,
  $
  where $overline(gamma) : D^2 -> M$ caps $gamma$. Its critical points are precisely the contractible $1$-periodic orbits of $dot(gamma)(t) = X_(H_t)(gamma(t))$. Choosing an $omega$-compatible almost complex structure $J$ (giving the metric $g_J (dot.c, dot.c) = omega(dot.c, J dot.c)$), the formal negative $L^2$-gradient flow of $cal(A)_H$ for a cylinder $u : RR times S^1 -> M$ is the *Floer (perturbed Cauchy--Riemann) equation*
  $
    partial_s u + J(u) (partial_t u - X_(H_t)(u)) = 0.
  $
- *Chern--Simons instanton Floer homology:* Let $Y$ be an oriented integral homology $3$-sphere with trivial principal $"SU"(2)$-bundle. On the affine space $cal(A)(Y) = Omega^1(Y, frak(s u)(2))$ of connections (#part-ref(<dg-extE-sec-principal>, [Part IX, principal bundles])), the *Chern--Simons functional*
  $
    op("CS")(A) := 1 / (8 pi^2) integral_Y op("tr")(A and dif A + (2 / 3) A and A and A) in RR slash ZZ
  $
  has critical points precisely at flat connections ($F_A = 0$), modulo gauge equivalence corresponding to conjugacy classes of representations $pi_1(Y) -> "SU"(2)$. With the positive-definite $L^2$ pairing $chevron.l a, b chevron.r_(L^2) := -integral_Y op("tr")(a and star_3 b)$, the first variation $delta op("CS")(A)[a] = (1 / (4 pi^2)) integral_Y op("tr")(a and F_A)$ gives $op("grad")_(L^2) op("CS")(A) = -(1 / (4 pi^2)) star_3 F_A$. Thus in temporal gauge $A_s = 0$ on the $4$-cylinder $RR times Y$, the rescaled *positive* $L^2$-gradient flow of $op("CS")$ (equivalently, the negative gradient flow of $-op("CS")$), namely $partial_s A = -star_3 F_A$, is literally the *anti-self-dual Yang--Mills instanton equation* $star_4 F_A = -F_A$ (#part-ref(<p9-ih-thm-bogomolnyi>, [Part IX, Bogomol'nyi bound])). Adding a small holonomy perturbation to achieve nondegeneracy and transversality, counting index-$1$ perturbed ASD instantons interpolating between irreducible perturbed critical points defines Floer's $ZZ slash 8 ZZ$-graded *instanton Floer homology* $I_bullet (Y)$, whose Euler characteristic equals twice the Casson invariant of $Y$.

#theorem("Floer's theorem and the Arnold conjecture")[
  Let $(M^(2 n), omega)$ be a closed symplectically aspherical manifold ($[omega]|_(pi_2(M)) = 0$ and $c_1(T M)|_(pi_2(M)) = 0$), and let $H : S^1 times M -> RR$ be a $1$-periodic Hamiltonian all of whose contractible $1$-periodic orbits are nondegenerate (meaning $1$ is not an eigenvalue of the linearized return map $dif phi_1^H$). Then the Hamiltonian Floer homology $op("HF")_bullet (M, H; ZZ_2)$ is well-defined, independent of $(H, J)$, and canonically isomorphic to singular homology:
  $
    op("HF")_k (M, H; ZZ_2) tilde.equiv H_(k + n)(M; ZZ_2).
  $
  Consequently, the number of $1$-periodic orbits of $X_(H_t)$ is at least $sum_(k = 0)^(2 n) b_k (M; ZZ_2)$.
] <p9-mfm-thm-arnold>

#proof-sketch[
  Grade the generators $op("Crit")(cal(A)_H)$ by their Conley--Zehnder index $mu_("CZ")(gamma) in ZZ$ (well-defined because $c_1(T M)|_(pi_2(M)) = 0$). For a generic $1$-periodic time-dependent compatible family $J_t$, the linearized Floer operator $D_u$ is Fredholm of index $mu_("CZ")(gamma_-) - mu_("CZ")(gamma_+)$ and surjective; quotienting nonconstant Floer cylinders by the free $RR$-translation action makes $hat(cal(M))(gamma_-, gamma_+)$ a smooth manifold of dimension $mu_("CZ")(gamma_-) - mu_("CZ")(gamma_+) - 1$. The energy identity $E(u) = integral_(RR times S^1) |partial_s u|_(J_t)^2 dif s dif t = cal(A)_H (gamma_-) - cal(A)_H (gamma_+)$ bounds energy uniformly; asphericity rules out bubbling of $J_t$-holomorphic spheres, so Gromov--Floer compactness and gluing show that the boundary of $1$-dimensional moduli spaces consists of once-broken cylinders, giving $partial^2 = 0$. Homotopies $(H_s, J_(s, t))$ induce chain-level *continuation maps* between different pairs $(H, J)$ that are inverses up to chain homotopy, hence inducing canonical isomorphisms on $op("HF")_bullet$. Choosing a $C^2$-small autonomous Morse function $H = epsilon f$ and a time-independent compatible $J$ such that $(f, g_J)$ is Morse--Smale, every $1$-periodic orbit is constant at $p in op("Crit")(f)$ with $mu_("CZ")(p) = op("ind")(p) - n$, and by Floer's small-Hamiltonian $t$-independence theorem every finite-energy Floer cylinder is $t$-independent for small $epsilon > 0$, identifying the Floer complex with the Morse--Smale--Witten complex of $f$ shifted by $n$. The orbit lower bound then follows immediately from $dim op("CF")_bullet >= dim op("HF")_bullet$.
]

== Moduli Spaces and Deformation Theory <p9-mfm-sec-moduli>

Classifying geometric structures up to equivalence leads to *moduli spaces*, whose local tangent-obstruction structure is governed by differential graded Lie algebras (DGLAs) and elliptic Hodge theory.

#definition("Kodaira\u{2013}Spencer map and Maurer\u{2013}Cartan equation")[
  Let $pi : cal(X) -> (B, 0)$ be a smooth proper holomorphic submersion of complex manifolds with compact central fiber $X = pi^(-1)(0)$ (#part-ref(<dg-extC-sec-kahler>, [Part IX, K#("\u{00E4}")hler structures])). Covering a neighborhood of $X$ by product charts $U_i tilde.equiv V_i times B$ with holomorphic transition maps $z_i = f_(i j)(z_j, t)$, differentiating along $v in T_0 B$ defines a #("\u{010C}")ech $1$-cocycle
  $
    theta_(i j)(v) := sum_(alpha = 1)^n (v(f_(i j)^alpha))|_(t = 0) partial / (partial z_i^alpha) in Z^1(cal(U), T_X).
  $
  Its cohomology class defines the *Kodaira--Spencer map* $rho : T_0 B -> H^1(X, T_X)$. Equivalently, identifying nearby complex structures on the fixed smooth manifold $X$ via small Beltrami differentials $mu(t) in Omega^(0, 1)(X, T_X^(1, 0))$ (so the deformed $(0, 1)$-bundle is $op("graph")(mu(t)) subset.eq T_X^(0, 1) plus.o T_X^(1, 0)$), the Newlander--Nirenberg integrability condition is the *Maurer--Cartan equation*
  $
    overline(partial) mu + (1 / 2) [mu, mu] = 0,
  $
  where $[dot.c, dot.c]$ is the wedge-Lie bracket on $Omega^(0, bullet)(X, T_X^(1, 0))$. Differentiating at $t = 0$ gives $overline(partial) (partial_v mu|_0) = 0$, whose Dolbeault class $[partial_v mu|_0] in H^(0, 1)(X, T_X^(1, 0)) tilde.equiv H^1(X, T_X)$ equals $rho(v)$.
] <p9-mfm-def-ks>

#proposition("Perturbative obstruction hierarchy")[
  Let $mu(t) = sum_(m = 1)^infinity t^m mu_m in Omega^(0, 1)(X, T_X^(1, 0))[[t]]$ be a formal power series. Then $mu(t)$ satisfies the Maurer--Cartan equation $overline(partial) mu + (1 / 2)[mu, mu] = 0$ if and only if $overline(partial) mu_1 = 0$ and, for every $m >= 2$,
  $
    overline(partial) mu_m = -(1 / 2) sum_(j = 1)^(m - 1) [mu_j, mu_(m - j)].
  $
  Whenever the equations hold up to order $m - 1$, the right-hand side $Phi_m := -(1 / 2) sum_(j = 1)^(m - 1) [mu_j, mu_(m - j)] in Omega^(0, 2)(X, T_X^(1, 0))$ is automatically $overline(partial)$-closed. In particular, the primary obstruction to lifting a class $[mu_1] in H^1(X, T_X)$ to second order is the well-defined cohomology class $[(1 / 2)[mu_1, mu_1]] in H^2(X, T_X)$.
] <p9-mfm-prop-kuranishi>

#proof[
  Equating coefficients of $t^m$ in $overline(partial) mu + (1 / 2)[mu, mu] = 0$ immediately gives $overline(partial) mu_1 = 0$ and $overline(partial) mu_m = Phi_m$ for $m >= 2$; set $Phi_1 := 0$. On $Omega^(0, bullet)(X, T_X^(1, 0))$, the bracket satisfies graded symmetry $[alpha, beta] = -(-1)^(p q) [beta, alpha]$ for $(0, p)$- and $(0, q)$-forms, the graded Leibniz rule $overline(partial)[alpha, beta] = [overline(partial) alpha, beta] + (-1)^p [alpha, overline(partial) beta]$, and the graded Jacobi identity. For $p = q = 1$, $[alpha, beta] = [beta, alpha]$ and $overline(partial)[alpha, beta] = [overline(partial) alpha, beta] - [alpha, overline(partial) beta]$. Assuming $overline(partial) mu_j = Phi_j$ for $1 <= j <= m - 1$, we compute
  $
    -2 overline(partial) Phi_m = sum_(j = 1)^(m - 1) ([overline(partial) mu_j, mu_(m - j)] - [mu_j, overline(partial) mu_(m - j)]) = 2 sum_(j = 2)^(m - 1) [Phi_j, mu_(m - j)] = -sum_(a + b + c = m) [[mu_a, mu_b], mu_c] = 0,
  $
  where the final sum vanishes identically by the graded Jacobi identity for degree-$1$ elements: $[[alpha, beta], gamma] + [[beta, gamma], alpha] + [[gamma, alpha], beta] = 0$. At $m = 2$, replacing $mu_1$ by $mu_1 + overline(partial) eta$ changes $[mu_1, mu_1]$ by $2[mu_1, overline(partial) eta] + [overline(partial) eta, overline(partial) eta] = overline(partial)(-2[mu_1, eta] + [eta, overline(partial) eta])$, which is $overline(partial)$-exact; hence $[(1 / 2)[mu_1, mu_1]] in H^2(X, T_X)$ depends only on $[mu_1]$, and vanishes if and only if $overline(partial) mu_2 = -(1 / 2)[mu_1, mu_1]$ has a solution $mu_2$.
]

#theorem("Kuranishi's versal deformation theorem")[
  Choose a Hermitian metric on a compact complex manifold $X$, and let $H$ and $G$ denote the harmonic projection and Green operator of the $overline(partial)$-Laplacian on $Omega^(0, bullet)(X, T_X^(1, 0))$ (#part-ref(<p9-ih-thm-hodge>, [Part IX, Hodge decomposition])). Then there exists a small neighborhood $U$ of $0$ in $H^1(X, T_X)$ and a holomorphic *Kuranishi obstruction map* $op("ob") : U -> H^2(X, T_X)$ vanishing to second order at $0$ (with quadratic jet $alpha |-> (1 / 2)[alpha, alpha]$) such that the analytic germ $op("ob")^(-1)(0)$ parametrizes a semi-universal (versal) family of deformations of $X$. When $H^2(X, T_X) = 0$, deformations are unobstructed and smooth of dimension $dim_CC H^1(X, T_X)$. Moreover, by the *Bogomolov--Tian--Todorov theorem*, if $X$ is a compact K#("\u{00E4}")hler Calabi--Yau manifold ($K_X tilde.equiv cal(O)_X$), then $op("ob") equiv 0$ even when $H^2(X, T_X) != 0$.
] <p9-mfm-thm-kuranishi>

#proof-sketch[
  Fix the Coulomb gauge $overline(partial)^* mu = 0$. By the implicit function theorem in Sobolev spaces, the map $F(mu) := mu + (1 / 2) overline(partial)^* G [mu, mu]$ is a local diffeomorphism near $0$, so each harmonic $alpha in U subset.eq cal(H)^(0, 1)(X, T_X^(1, 0))$ determines a unique smooth $mu(alpha)$ solving $mu = alpha - (1 / 2) overline(partial)^* G [mu, mu]$ (elliptic regularity guarantees smoothness since $Delta_(overline(partial)) mu + (1 / 2) overline(partial)^* [mu, mu] = 0$). Setting $psi := overline(partial) mu + (1 / 2)[mu, mu]$, Hodge decomposition and $overline(partial) mu = -(1 / 2) overline(partial) overline(partial)^* G [mu, mu]$ show $psi = (1 / 2) H([mu, mu]) + (1 / 2) overline(partial)^* overline(partial) G [mu, mu]$, while the Bianchi-type identity $overline(partial) psi = [psi, mu]$ yields an estimate $||psi|| <= C ||mu|| dot.c ||psi|| + (1 / 2) ||H([mu, mu])||$. For sufficiently small $mu$, $psi = 0$ holds on this slice if and only if $op("ob")(alpha) := (1 / 2) H([mu(alpha), mu(alpha)]) = 0$. Full versality (local completeness) additionally uses Kuranishi's gauge-slice theorem showing that every sufficiently nearby integrable complex structure is diffeomorphic to one in the Coulomb slice $overline(partial)^* mu = 0$.
]

The cleanest non-trivial moduli space is that of complex structures on a compact Riemann surface $C$ of genus $g >= 2$ (#part-ref(<p7-note-riemann-surfaces>, [Part VII, Riemann surfaces])).

#proposition("Dimension of Teichm\u{00FC}ller space")[
  Let $Sigma_g$ be a closed oriented surface of genus $g >= 2$. The *Teichm#("\u{00FC}")ller space* $cal(T)_g$ of marked complex structures on $Sigma_g$ (equivalently, marked hyperbolic metrics up to isotopy) is a smooth complex manifold of complex dimension $3 g - 3$, hence real dimension $6 g - 6$. More generally, the moduli stack $cal(M)_(g, n)$ of smooth $n$-pointed genus-$g$ curves with $2 g - 2 + n > 0$ has complex dimension $3 g - 3 + n$.
] <p9-mfm-prop-teichmuller>

#proof[
  For any compact Riemann surface $C$ of genus $g >= 2$, $dim_CC C = 1$ implies $H^2(C, T_C) = 0$ automatically, so by @p9-mfm-thm-kuranishi the deformation space is smooth and unobstructed with tangent space $T_([C]) cal(T)_g tilde.equiv H^1(C, T_C)$. Because the canonical bundle $K_C = T_C^*$ has degree $2 g - 2 > 0$, $deg(T_C) = 2 - 2 g < 0$, which forces $H^0(C, T_C) = 0$ (no nonzero holomorphic vector fields, hence discrete automorphism group and locally universal Kuranishi family). By Serre duality, $T_([C])^* cal(T)_g tilde.equiv H^1(C, T_C)^* tilde.equiv H^0(C, K_C^(times.o 2))$, the space of holomorphic quadratic differentials. Applying Riemann--Roch to $L = K_C^(times.o 2)$ (degree $4 g - 4$) gives
  $
    dim_CC H^0(C, K_C^(times.o 2)) - dim_CC H^1(C, K_C^(times.o 2)) = (4 g - 4) + 1 - g = 3 g - 3.
  $
  By Serre duality again, $H^1(C, K_C^(times.o 2)) tilde.equiv H^0(C, K_C^(-1))^* = H^0(C, T_C)^* = 0$. Therefore $dim_CC cal(T)_g = dim_CC H^1(C, T_C) = 3 g - 3$ and $dim_RR cal(T)_g = 6 g - 6$. For $n$ distinct marked points $D = p_1 + dots.c + p_n$ with $2 g - 2 + n > 0$, infinitesimal deformations preserving the markings are classified by $H^1(C, T_C (-D)) tilde.equiv H^0(C, K_C^(times.o 2)(D))^*$, and since $deg(K_C^(times.o 2)(D)) = 4 g - 4 + n > 2 g - 2$, the same Riemann--Roch calculation gives $dim_CC cal(M)_(g, n) = 3 g - 3 + n$.
]

The coarse moduli orbit space $M_(g, n) = cal(T)_(g, n) slash op("Mod")_(g, n)$ (underlying the Deligne--Mumford quotient stack $cal(M)_(g, n) = [cal(T)_(g, n) slash op("Mod")_(g, n)]$, which retains finite automorphism stabilizers) is non-compact whenever $dim_CC cal(M)_(g, n) = 3 g - 3 + n > 0$ (whereas $cal(M)_(0, 3)$ is a single point): a family of hyperbolic surfaces can pinch one or more disjoint simple closed geodesics to length zero. Including these nodal degenerations yields the Deligne--Mumford compactification.

#definition("Stable curves and the Deligne\u{2013}Mumford compactification")[
  Fix integers $g, n >= 0$ with $2 g - 2 + n > 0$. An *$n$-pointed stable curve* $(C; p_1, dots, p_n)$ of arithmetic genus $g$ is a connected projective algebraic curve $C$ with at worst ordinary double points (nodes) and $n$ distinct smooth marked points $p_1, dots, p_n$ such that $op("Aut")(C; p_1, dots, p_n)$ is finite---equivalently, every irreducible component of normalization genus $0$ carries at least $3$ special points (marked points or preimages of nodes), and every genus-$1$ component carries at least $1$. By the *Deligne--Mumford--Knudsen theorem*, the moduli stack $overline(cal(M))_(g, n)$ of $n$-pointed stable curves is a smooth, proper Deligne--Mumford stack (with projective coarse moduli space) of complex dimension $3 g - 3 + n$, containing $cal(M)_(g, n)$ as a dense open substack whose boundary $partial overline(cal(M))_(g, n) := overline(cal(M))_(g, n) without cal(M)_(g, n)$ is a normal-crossings divisor whose strata parametrize dual graphs of nodal curves.
] <p9-mfm-def-dm>

Moduli spaces of solutions to nonlinear gauge-theoretic PDEs can sometimes be described completely by finite-dimensional linear algebra. The archetype is the *ADHM construction* (Atiyah--Drinfeld--Hitchin--Manin, 1978) of anti-self-dual (ASD) $"SU"(N)$ Yang--Mills instantons on $S^4 = RR^4 union {infinity}$ (#part-ref(<p9-ih-thm-bogomolnyi>, [Part IX, Bogomol'nyi bound])).

#theorem("ADHM construction of SU(N) instantons on Euclidean four-space")[
  Fix integers $N >= 2$ and $k >= 1$. Let $(B_1, B_2, I, J)$ be linear maps $B_1, B_2 in op("End")(CC^k)$, $I in op("Hom")(CC^N, CC^k)$, $J in op("Hom")(CC^k, CC^N)$ satisfying the complex and real *ADHM equations*
  $
    mu_CC := [B_1, B_2] + I J = 0, quad mu_RR := [B_1, B_1^dagger] + [B_2, B_2^dagger] + I I^dagger - J^dagger J = 0,
  $
  and the nondegeneracy condition that for every $z = (z_1, z_2) in CC^2 tilde.equiv RR^4$, the $2 k times (2 k + N)$ block operator $tau_z := (Q(z), K) : (CC^2 times.o CC^k) plus.o CC^N -> CC^2 times.o CC^k$, where
  $
    Q(z) := mat(B_1, B_2; -B_2^dagger, B_1^dagger) + A(z) times.o op("id")_k, quad A(z) := mat(-z_1, -z_2; overline(z)_2, -overline(z)_1), quad K := mat(I; -J^dagger),
  $
  is surjective. Let $E_z := ker(tau_z) subset.eq (CC^2 times.o CC^k) plus.o CC^N$ be the induced rank-$N$ Hermitian bundle with unitary frame $Psi(z) : CC^N -> E_z$ ($Psi^dagger Psi = op("id")_N$, $tau_z Psi = 0$). Then the induced unitary connection $A := Psi^dagger dif Psi$ is an *anti-self-dual* connection ($star F_A = -F_A$) with $op("tr")(F_A) = 0$ that extends smoothly to a framed $"SU"(N)$ instanton on $S^4$ (taking $Psi$ determinant-parallel) of topological charge $c_2(E) = k$. Conversely, every framed charge-$k$ $"SU"(N)$ instanton on $S^4$ arises uniquely up to the free action $g dot.c (B_1, B_2, I, J) = (g B_1 g^(-1), g B_2 g^(-1), g I, J g^(-1))$ of $"U"(k)$, realizing the framed moduli space as a smooth hyper-K#("\u{00E4}")hler quotient
  $
    cal(M)_(N, k)^"fr" tilde.equiv {(B_1, B_2, I, J) : mu_CC = 0, mu_RR = 0, " nondegenerate"} slash "U"(k), quad dim_RR cal(M)_(N, k)^"fr" = 4 k N.
  $
] <p9-mfm-thm-adhm>

#proof[
  We prove directly that $A = Psi^dagger dif Psi$ is anti-self-dual with $op("tr")(F_A) = 0$, extends smoothly to $S^4$ with $c_2(E) = k$, and yields $dim_RR cal(M)_(N, k)^"fr" = 4 k N$; the converse surjectivity relies on twistor correspondence (Ward) and Beilinson's spectral sequence on $CC PP^3$. First compute the $2 times 2$ block matrix $tau_z tau_z^dagger = Q(z) Q(z)^dagger + K K^dagger$ in $op("End")(CC^2 times.o CC^k)$:
  - The $(1, 1)$ block is $F_z := (B_1 - z_1)(B_1 - z_1)^dagger + (B_2 - z_2)(B_2 - z_2)^dagger + I I^dagger$.
  - The $(2, 2)$ block is $(B_2 - z_2)^dagger (B_2 - z_2) + (B_1 - z_1)^dagger (B_1 - z_1) + J^dagger J = F_z - mu_RR = F_z$.
  - The $(1, 2)$ block is $-(B_1 - z_1)(B_2 - z_2) + (B_2 - z_2)(B_1 - z_1) - I J = -mu_CC = 0$, and the $(2, 1)$ block is $-mu_CC^dagger = 0$.
  Because $tau_z$ is surjective, $F_z$ is Hermitian positive definite and $tau_z tau_z^dagger = op("id")_2 times.o F_z$, with inverse $op("id")_2 times.o F_z^(-1)$. The orthogonal projection onto $ker(tau_z)^perp = op("im")(tau_z^dagger)$ is $op("id")_(2 k + N) - Psi Psi^dagger = tau_z^dagger (op("id")_2 times.o F_z^(-1)) tau_z$. Using $Psi^dagger Psi = op("id")_N$ and differentiating $tau_z Psi = 0$ to obtain $tau_z dif Psi = -(dif tau_z) Psi$, the curvature $F_A = dif A + A and A$ simplifies to
  $
    F_A = dif Psi^dagger and (op("id") - Psi Psi^dagger) dif Psi = Psi^dagger (dif tau_z^dagger) (op("id")_2 times.o F_z^(-1)) and (dif tau_z) Psi.
  $
  Since $dif tau_z = (dif A(z) times.o op("id")_k, 0)$, the inner product $(dif tau_z^dagger)(op("id")_2 times.o F_z^(-1)) and (dif tau_z)$ has top-left block $(dif A(z)^dagger and dif A(z)) times.o F_z^(-1)$ (and zero elsewhere), so the $2$-form entries of $F_A$ are linear combinations of the entries of
  $
    dif A(z)^dagger and dif A(z) = mat(-(dif z_1 and dif overline(z)_1 - dif z_2 and dif overline(z)_2), 2 dif overline(z)_1 and dif z_2; 2 dif overline(z)_2 and dif z_1, dif z_1 and dif overline(z)_1 - dif z_2 and dif overline(z)_2).
  $
  With $z_1 = x_1 + i x_2$, $z_2 = x_3 + i x_4$ and orientation $dif x_1 and dif x_2 and dif x_3 and dif x_4$, we have $dif z_1 and dif overline(z)_1 - dif z_2 and dif overline(z)_2 = -2 i (dif x_1 and dif x_2 - dif x_3 and dif x_4)$ and $dif overline(z)_1 and dif z_2 = (dif x_1 and dif x_3 + dif x_2 and dif x_4) + i (dif x_1 and dif x_4 - dif x_2 and dif x_3)$, all of which lie in $Omega_-^2(RR^4)$ ($star omega = -omega$), proving $star F_A = -F_A$. To extend across $infinity in S^4$, note that $A(z)^dagger A(z) = |z|^2 op("id")_2$, so for large $|z|$ the operator $Q(z) = (A(z) times.o op("id")_k)(op("id")_(2 k) + O(|z|^(-1)))$ is invertible and $E_z = ker(tau_z)$ is the graph ${(-Q(z)^(-1) K v, v) : v in CC^N}$. In inverted coordinates $y := z / |z|^2$ near $y = 0$, $-Q(z)^(-1) K = -(A(y)^dagger times.o op("id")_k)(op("id")_(2 k) + O(|y|)) K$ is smooth and vanishes at $y = 0$, giving a smooth framed bundle $E -> S^4$ with $E_infinity = {0} plus.o CC^N$. Its trace curvature $op("tr")(F_A)$ is then a closed ($d op("tr")(F_A) = 0$) and anti-self-dual (hence harmonic) $2$-form on $S^4$, forcing $op("tr")(F_A) = 0$ since $H^2(S^4; RR) = 0$; choosing $Psi$ determinant-parallel makes $A$ an $frak(s u)(N)$-connection. For the complementary bundle $E^perp = op("im")(tau_z^dagger)$, the clutching map on a large $3$-sphere $|z| = R >> 1$ is homotopic to $(A(z)^dagger / |z|) times.o op("id")_k : S^3 -> "U"(2 k)$, which is $k$ copies of a degree-$plus.minus 1$ map $S^3 -> "SU"(2)$; since $E plus.o E^perp tilde.equiv CC^(2 k + N)$ is trivial, the Whitney sum formula yields $c_2(E) = -c_2(E^perp) = k$. Finally, $(B_1, B_2, I, J)$ spans a flat hyper-K#("\u{00E4}")hler vector space of real dimension $4 k^2 + 4 k N$ with complex structures $(I_1, I_2, I_3)$ and hyper-K#("\u{00E4}")hler moment map $mu = (mu_1, mu_2, mu_3)$ encoding $(mu_RR, op("Re") mu_CC, op("Im") mu_CC)$. At any nondegenerate $x in mu^(-1)(0)$, equivariance of $mu$ implies $g(I_a X_xi, I_b X_eta) = omega_c (X_xi, X_eta) = chevron.l [eta, mu_c (x)], xi chevron.r = 0$ for cyclic $(a, b, c)$, so the three subspaces $I_a (T_x ("U"(k) dot.c x))$ ($a = 1, 2, 3$) are mutually orthogonal; freeness of the $"U"(k)$-action therefore makes $(dif mu)_x^T : (xi_1, xi_2, xi_3) |-> sum_a I_a X_(xi_a)$ injective, proving $dif mu_x$ is surjective ($3 k^2$ regular constraints) and leaving $dim_RR cal(M)_(N, k)^"fr" = 4 k^2 + 4 k N - 3 k^2 - k^2 = 4 k N$.
]

#remark("Donaldson and Seiberg--Witten invariants")[
  Let $X$ be a closed oriented smooth four-manifold. A homology orientation orients
  $H^1(X; RR) plus.o H_g^+(X)$, where $H_g^+(X)$ is the space of harmonic self-dual two-forms
  and $b_2^+(X) = dim H_g^+(X)$.
  - *Donaldson:* Fix an $"SO"(3)$ bundle $P$ and an integral lift of $w_2(P)$ for signs;
    take the moduli space of $F_A^+ = 0$ modulo gauge. Its Uhlenbeck compactification
    allows ideal instantons: lower-charge ASD connections together with unordered
    bubbling points counted with multiplicity. In the regular, irreducible setup, cut the
    moduli space by generic representatives of Donaldson $mu$-classes, obtained by
    slanting $-p_1 / 4$ of the universal adjoint bundle against cycles in $X$. Their
    total degree matches the expected dimension; the signed count avoids bubbling strata.
    Bundle choices and generic metric paths must also control reducibles for the
    parametrized count to give an oriented cobordism. See `[DK]`.
  - *Seiberg--Witten:* For a fixed $"Spin"^c$ structure with determinant line $L$, take
    gauge classes of a connection $A$ on $L$ and a positive spinor $psi$ satisfying
    $D_A psi = 0$ and $F_A^+ = q(psi) + i eta$, with $q$ the quadratic self-dual form
    and $eta$ a self-dual perturbation. The moduli space is compact without adding
    bubbles. For regular perturbations without reducibles, the expected dimension is
    $(c_1(L)^2 - 2 chi(X) - 3 sigma(X)) / 4$. In dimension zero take the signed count;
    in positive dimension pair degree-matching cohomology classes with the fundamental
    class. See `[Witten-SW]`.
  When $b_2^+(X) > 1$, generic paths can avoid reducible walls in the usual invariant
  constructions; when $b_2^+(X) = 1$, the invariants can depend on a chamber.
]

== Toric Varieties and Homological Mirror Symmetry <p9-mfm-sec-toric-hms>

Toric geometry encodes a rich class of algebraic and symplectic varieties purely in convex lattice polyhedra, providing the primary testing ground for Batyrev's mirror Calabi--Yau duality and Kontsevich's Homological Mirror Symmetry.

#definition("Cones, fans, and toric varieties")[
  Let $N tilde.equiv ZZ^n$ be a rank-$n$ lattice, $M := op("Hom")_ZZ (N, ZZ)$ its dual lattice with pairing $chevron.l m, u chevron.r in ZZ$, $N_RR := N times.o_ZZ RR$, and $M_RR := M times.o_ZZ RR$.
  + A *strongly convex rational polyhedral cone* $sigma subset.eq N_RR$ is a cone $sigma = op("Cone")(u_1, dots, u_r) := {sum_i a_i u_i : a_i >= 0}$ generated by finitely many $u_i in N$ with $sigma inter (-sigma) = {0}$. Its *dual cone* is $sigma^or := {m in M_RR : chevron.l m, u chevron.r >= 0 " for all " u in sigma}$. By Gordan's lemma, $S_sigma := sigma^or inter M$ is a finitely generated saturated commutative monoid, defining the normal *affine toric variety* $U_sigma := op("Spec") CC[S_sigma]$ (#part-ref(<ag-unit-schemes>, [Part X, affine schemes])), which contains the algebraic torus $T_N := op("Spec") CC[M] tilde.equiv (CC^*)^n$ as a dense open orbit.
  + A *fan* $Sigma$ in $N_RR$ is a finite collection of strongly convex rational polyhedral cones closed under taking faces such that $sigma inter tau$ is a face of both $sigma$ and $tau$ for all $sigma, tau in Sigma$. Gluing ${U_sigma}_(sigma in Sigma)$ along the open subschemes $U_(sigma inter tau) subset.eq U_sigma, U_tau$ yields the *toric variety* $X_Sigma$.
] <p9-mfm-def-cone-fan>

#proposition("Combinatorial criteria for smoothness and compactness")[
  Let $Sigma$ be a fan in $N_RR$.
  + An affine chart $U_sigma$ is smooth if and only if $sigma$ is *regular* (its minimal ray generators extend to a $ZZ$-basis of $N$), in which case $U_sigma tilde.equiv CC^r times (CC^*)^(n - r)$ for $r = dim sigma$. Hence $X_Sigma$ is smooth if and only if every $sigma in Sigma$ is regular.
  + $X_Sigma$ is compact (complete) if and only if its support $|Sigma| := union.big_(sigma in Sigma) sigma$ equals $N_RR$.
  + There is an order-reversing bijection between $k$-dimensional cones $sigma in Sigma$ and $(n - k)$-dimensional $T_N$-orbits $O(sigma) subset.eq X_Sigma$.
] <p9-mfm-prop-toric-smooth>

#proof[
  We prove the smoothness criterion (1); completeness (2) follows from the valuative criterion for properness (limits $lim_(t -> 0) lambda_u (t)$ of $1$-parameter subgroups $u in N$ exist in $U_sigma$ iff $u in sigma$), and the orbit-cone bijection (3) sends $sigma$ to $O(sigma) = op("Spec") CC[sigma^perp inter M] subset.eq U_sigma$. If $sigma = op("Cone")(e_1, dots, e_r)$ for a $ZZ$-basis $(e_1, dots, e_n)$ of $N$ with dual basis $(e^1, dots, e^n)$ of $M$, then $S_sigma = NN e^1 + dots.c + NN e^r + ZZ e^(r + 1) + dots.c + ZZ e^n$, so $CC[S_sigma] tilde.equiv CC[x_1, dots, x_r, y_1^(plus.minus 1), dots, y_(n - r)^(plus.minus 1)]$ and $U_sigma tilde.equiv CC^r times (CC^*)^(n - r)$ is smooth. Conversely, write $M_sigma := sigma^perp inter M$ (rank $n - r$) and $overline(S)_sigma := S_sigma slash M_sigma$, a pointed saturated monoid giving $U_sigma tilde.equiv op("Spec") CC[overline(S)_sigma] times (CC^*)^(n - r)$. At the torus-fixed origin $gamma_sigma$ of $op("Spec") CC[overline(S)_sigma]$, the maximal ideal $frak(m) = plus.o.big_(m in overline(S)_sigma without {0}) CC chi^m$ has square $frak(m)^2$ spanned precisely by the decomposable nonzero elements of $overline(S)_sigma$, so the unique minimal generating set (Hilbert basis) $cal(H)$ of $overline(S)_sigma$ projects to a *vector-space basis* of the cotangent space $frak(m) slash frak(m)^2$. Smoothness of $U_sigma$ at $gamma_sigma$ therefore forces $|cal(H)| = dim_CC (frak(m) slash frak(m)^2) = r$. Thus the $r$ elements of $cal(H)$ form a $ZZ$-basis of $M slash M_sigma$ generating $overline(S)_sigma$, and dualizing shows that the minimal generators of $sigma$ form a $ZZ$-basis of $N inter op("span")_RR (sigma)$, which is saturated and hence extends to a $ZZ$-basis of $N$.
]

Just as $CC PP^n = (CC^(n + 1) without {0}) slash CC^*$ (#part-ref(<ag-unit-projective>, [Part X, projective space])), every toric variety without torus factors admits a global homogeneous coordinate quotient.

#theorem("Cox homogeneous coordinate quotient")[
  Let $Sigma$ be a fan in $N_RR$ whose rays $Sigma(1) = {rho_1, dots, rho_d}$ (with primitive lattice generators $u_rho in N$) span $N_RR$. Form the exact sequence defining the divisor class group $op("Cl")(X_Sigma)$:
  $
    0 -> M ->^phi ZZ^(Sigma(1)) -> op("Cl")(X_Sigma) -> 0, quad phi(m) := (chevron.l m, u_rho chevron.r)_(rho in Sigma(1)),
  $
  and apply $op("Hom")_ZZ (-, CC^*)$ to obtain the diagonalizable group $G := op("Hom")_ZZ (op("Cl")(X_Sigma), CC^*) = ker(phi^or : (CC^*)^d -> T_N)$. Define the irrelevant ideal $B(Sigma) := chevron.l product_(rho in.not sigma(1)) x_rho : sigma in Sigma chevron.r subset.eq CC[x_1, dots, x_d]$ and exceptional set $Z(Sigma) := V(B(Sigma)) subset.eq CC^d$. Then there is a natural categorical quotient
  $
    pi : CC^d without Z(Sigma) -> X_Sigma tilde.equiv (CC^d without Z(Sigma)) slash slash G,
  $
  which is a geometric quotient (every fiber is a single $G$-orbit) if and only if $Sigma$ is simplicial (in particular, whenever $X_Sigma$ is smooth).
] <p9-mfm-thm-cox>

#proof[
  For each cone $sigma in Sigma$, let $x^(hat(sigma)) := product_(rho in.not sigma(1)) x_rho$ and define the principal affine open set $U_(hat(sigma)) := {x in CC^d : x^(hat(sigma)) != 0} = op("Spec") CC[x_1, dots, x_d]_(x^(hat(sigma)))$. By definition of $Z(Sigma)$, the open sets ${U_(hat(sigma))}_(sigma in Sigma)$ cover $CC^d without Z(Sigma)$ and are $G$-invariant. Since $G$ is diagonalizable, the invariant ring $CC[U_(hat(sigma))]^G$ is spanned by Laurent monomials $x^a = product_(rho in Sigma(1)) x_rho^(a_rho)$ such that (i) $a_rho >= 0$ for every $rho in sigma(1)$ (regularity on $U_(hat(sigma))$) and (ii) $a in ker(ZZ^(Sigma(1)) -> op("Cl")(X_Sigma)) = op("im")(phi)$ ($G$-invariance). Condition (ii) writes $a = phi(m) = (chevron.l m, u_rho chevron.r)_rho$ for a unique $m in M$, and condition (i) then reads $chevron.l m, u_rho chevron.r >= 0$ for all $rho in sigma(1)$, which is equivalent to $m in sigma^or inter M = S_sigma$. Hence $CC[U_(hat(sigma))]^G tilde.equiv CC[S_sigma]$, proving $U_(hat(sigma)) slash slash G tilde.equiv U_sigma$. These isomorphisms agree on overlaps $U_(hat(sigma)) inter U_(hat(tau)) = U_(hat(sigma inter tau))$ and glue to the categorical quotient $pi : CC^d without Z(Sigma) -> X_Sigma$. When $Sigma$ is simplicial, the rays of each cone $sigma in Sigma$ are linearly independent, so every $G$-orbit in $U_(hat(sigma))$ has finite stabilizer and is closed in $U_(hat(sigma))$, making $pi$ a geometric quotient. Conversely, if $sigma in Sigma$ is non-simplicial ($dim sigma = r < |sigma(1)|$), pick a subset $S subset.eq sigma(1)$ of $r$ rays spanning $op("span")_RR (sigma)$ and define $x, y in U_(hat(sigma))$ by $x_rho = 0$ for $rho in S$ ($1$ otherwise) and $y_rho = 0$ for all $rho in sigma(1)$ ($1$ otherwise). For every $m in S_sigma$, $chevron.l m, u_rho chevron.r = 0$ for all $rho in S$ iff $chevron.l m, u_rho chevron.r = 0$ for all $rho in sigma(1)$, so every $G$-invariant monomial $x^(phi(m))$ takes the same value at $x$ and $y$; hence $pi(x) = pi(y)$, yet $x$ and $y$ have distinct zero loci and cannot lie in the same diagonal $G$-orbit, so $pi$ fails to be a geometric quotient.
]

Batyrev discovered that polar duality of lattice polytopes systematically generates mirror pairs of Calabi--Yau hypersurfaces inside toric ambient spaces.

#definition("Reflexive polytopes and Batyrev duality")[
  Let $Delta subset.eq M_RR$ be a full-dimensional lattice polytope containing $0$ in its interior. Its *polar dual* is
  $
    Delta^or := {u in N_RR : chevron.l m, u chevron.r >= -1 " for all " m in Delta}.
  $
  The polytope $Delta$ is *reflexive* if $Delta^or$ is also a lattice polytope (equivalently, every facet $F subset.eq Delta$ lies on a hyperplane $chevron.l m, u_F chevron.r = -1$ with $u_F in N$). Because $(Delta^or)^or = Delta$, reflexivity is symmetric between $Delta$ and $Delta^or$.
] <p9-mfm-def-reflexive>

#theorem("Batyrev's mirror Calabi\u{2013}Yau construction")[
  Let $(Delta, Delta^or)$ be a dual pair of $d$-dimensional reflexive polytopes ($d >= 4$), and let $PP_Delta$, $PP_(Delta^or)$ be the Gorenstein Fano toric varieties defined by the normal fans of $Delta$ and $Delta^or$. A generic anticanonical hypersurface $X subset.eq PP_Delta$ (cut out by a Laurent polynomial $sum_(m in Delta inter M) c_m chi^m = 0$) admits maximal projective crepant partial (MPCP) resolutions $hat(X)$ obtained from fine regular star triangulations of $Delta^or$, which are smooth Calabi--Yau $(d - 1)$-folds when $d = 4$ (and orbifolds with trivial canonical bundle in general). For $d = 4$, the Hodge numbers of the dual Calabi--Yau $3$-folds $(hat(X), hat(X)^or)$ satisfy the *mirror symmetry exchange*
  $
    h^(1, 1)(hat(X)) = h^(2, 1)(hat(X)^or), quad h^(2, 1)(hat(X)) = h^(1, 1)(hat(X)^or), quad chi(hat(X)) = -chi(hat(X)^or).
  $
] <p9-mfm-thm-batyrev>

#proof-sketch[
  Reflexivity implies that the anticanonical divisor $-K_(PP_Delta)$ is Cartier and ample with global sections $H^0(PP_Delta, -K_(PP_Delta)) = plus.o.big_(m in Delta inter M) CC chi^m$, so adjunction yields $K_X tilde.equiv cal(O)_X$. Crepant subdivisions of the normal fan preserve $K_(hat(X)) tilde.equiv cal(O)_(hat(X))$; in dimension $d = 4$, a fine regular star triangulation of $Delta^or$ produces a simplicial crepant ambient toric $4$-fold $hat(PP)_Delta$ that is smooth in codimension $<= 3$ (all cones of dimension $<= 3$ over empty lattice simplices of a reflexive $4$-polytope are regular), so a generic anticanonical hypersurface $hat(X) subset.eq hat(PP)_Delta$ avoids the $0$-dimensional singular torus-fixed orbits and is smooth. Batyrev's combinatorial Hodge formula expresses $h^(1, 1)(hat(X))$ by counting lattice points of $Delta^or$ (subtracting $d + 1$ and interior lattice points of codimension-$1$ faces, and adding the correction sum $sum_(op("codim") Theta^or = 2) l^*(Theta^or) l^*(Theta)$ over codimension-$2$ faces $Theta^or subset.eq Delta^or$ paired with their dual $1$-dimensional faces $Theta subset.eq Delta$), while $h^(2, 1)(hat(X))$ is given by the exact same expression with $Delta$ and $Delta^or$ interchanged; swapping $(Delta, Delta^or)$ therefore exchanges $h^(1, 1)$ and $h^(2, 1)$.
]

#remark("The quintic threefold and Kontsevich's Homological Mirror Symmetry")[
  For $PP^4$, the reflexive simplex $Delta^or = op("Conv")(e_1, e_2, e_3, e_4, -e_1 - e_2 - e_3 - e_4)$ yields the smooth quintic $3$-fold $X subset.eq PP^4$ with $h^(1, 1)(X) = 1$, $h^(2, 1)(X) = 101$, $chi(X) = -200$. Its polar dual $Delta$ corresponds to the Greene--Plesser orbifold $X_psi slash (ZZ slash 5 ZZ)^3$ formed from the $(ZZ slash 5 ZZ)^3$-invariant *Dwork-pencil quintics* $X_psi = {sum_(i = 0)^4 z_i^5 - 5 psi product_(i = 0)^4 z_i = 0} subset.eq PP^4$ (rather than an arbitrary generic quintic), whose crepant resolution $hat(X)^or$ has $h^(1, 1)(hat(X)^or) = 101$, $h^(2, 1)(hat(X)^or) = 1$, $chi(hat(X)^or) = +200$.

  To explain why mirror symmetry exchanges not only Hodge numbers but also enumerative Gromov--Witten invariants (A-model) with Picard--Fuchs period integrals (B-model), Kontsevich (1994) formulated *Homological Mirror Symmetry (HMS)*: for a mirror pair $(X, X^or)$ of Calabi--Yau manifolds, there should be an equivalence of triangulated ($A_infinity$-) categories
  $
    D^b (op("Coh")(X)) tilde.equiv D^pi (op("Fuk")(X^or)).
  $
  On the *B-model* side, $D^b (op("Coh")(X))$ is the bounded derived category of coherent sheaves on $X$ (#part-ref(<co4-unit-homalg>, [Part V, homological algebra]), #part-ref(<p5-note-derived>, [Part V, derived functors])), whose morphisms are $op("Ext")^bullet (cal(E), cal(F))$ and depend only on the complex structure. On the *A-model* side, $D^pi (op("Fuk")(X^or))$ is the split-closed (idempotent-completed) derived *Fukaya category* of $(X^or, omega^or)$: an $A_infinity$-category whose objects are *unobstructed* (e.g., graded, spin, bounding-cochain equipped) Lagrangian submanifolds carrying flat unitary local systems, whose morphism spaces are the Lagrangian Floer cochain complexes $op("CF")^bullet (L_0, L_1)$, and whose higher $A_infinity$-products $mu^k : op("CF")^bullet (L_(k - 1), L_k) times.o dots.c times.o op("CF")^bullet (L_0, L_1) -> op("CF")^(bullet + 2 - k)(L_0, L_k)$ count rigid $J$-holomorphic $(k + 1)$-gons bounded by $L_0, dots, L_k$ weighted by $q^(op("Area")(u))$. Combining HMS with the *closed--open* isomorphism $op("CO") : op("QH")^bullet (X^or) tilde.equiv op("HH")^bullet (op("Fuk")(X^or))$ and the Hochschild--Kostant--Rosenberg isomorphism $op("HH")^bullet (D^b (op("Coh")(X))) tilde.equiv H^bullet (X, Lambda^bullet T_X)$ identifies polyvector fields with quantum cohomology, matching complex deformations $H^1(X, T_X)$ with K#("\u{00E4}")hler deformations $H^(1, 1)(X^or)$. HMS has been proved for elliptic curves (Polishchuk--Zaslow), quartic K3 surfaces (Seidel), and higher-dimensional Calabi--Yau hypersurfaces including the quintic (Sheridan).
] <p9-mfm-rem-hms>

#remark("Gauged linear sigma models: quintic phases")[
  In Witten's two-dimensional $cal(N) = (2, 2)$ model, $"U"(1)$ acts on five fields
  $x_i$ of charge $1$ and one field $p$ of charge $-5$. Take the superpotential
  $W = p G_5(x)$ for a homogeneous quintic defining a smooth hypersurface. The
  classical Higgs vacua satisfy $sum_i |x_i|^2 - 5 |p|^2 = r$ and $dif W = 0$,
  modulo $"U"(1)$, where $r$ is the Fayet--Iliopoulos parameter.
  - For $r > 0$, $x != 0$; smoothness forces $p = 0$, and the vacuum quotient is
    the quintic $G_5 = 0$ in $CC PP^4$, the nonlinear sigma model target at large $r$.
  - For $r < 0$, $p != 0$ and the vacuum has $x = 0$, with residual fifth roots of
    unity. At large negative $r$, the light $x_i$ fields with effective superpotential
    proportional to $G_5$ give a Landau--Ginzburg orbifold, not just the vacuum point.
  For rational $r$ with the corresponding character (after scaling), affine
  Kempf--Ness identifies the ambient symplectic quotient with the geometric invariant
  theory quotient as topological spaces; the vacuum equations also impose $dif W = 0$.
  This classical statement does not identify full quantum theories across chambers.
  See `[Witten-GLSM]` (physical phases) and `[Hoskins-GIT]`, Theorem 4.2 (quotients).
]

== Nonlinear Geometric PDEs: Harmonic Maps, Ricci Flow, and Lorentzian Energy Estimates <p9-mfm-sec-geometric-pdes>

The final pillar connects variational geometry to elliptic, parabolic, and hyperbolic nonlinear PDEs on manifolds.

#definition("Harmonic maps and tension field")[
  Let $(M, g)$ and $(N, h)$ be Riemannian manifolds with $M$ *closed* (more generally, on a manifold with boundary or noncompact $M$, restrict to finite-energy maps---or the local energy on a compactly contained open domain---and variations compactly supported in $M without partial M$). The *Dirichlet energy* of a smooth map $u : M -> N$ is
  $
    E(u) := 1 / 2 integral_M |dif u|^2 dif "vol"_g = 1 / 2 integral_M g^(i j) h_(alpha beta)(u) (partial_i u^alpha) (partial_j u^beta) dif "vol"_g.
  $
  Let $nabla$ be the induced Levi-Civita connection on $T^* M times.o u^* T N$. The *tension field* of $u$ is $tau(u) := op("tr")_g (nabla dif u) in Gamma(u^* T N)$, written in local coordinates as
  $
    tau(u)^alpha = Delta_g u^alpha + g^(i j) ""^(N) Gamma^alpha_(beta gamma)(u) (partial_i u^beta) (partial_j u^gamma),
  $
  where $Delta_g u^alpha = (1 / sqrt(det g)) partial_i (sqrt(det g) g^(i j) partial_j u^alpha)$. A map $u$ is *harmonic* if $tau(u) = 0$.
] <p9-mfm-def-harmonic-map>

#proposition("First variation of harmonic map energy and 2D conformal invariance")[
  + For any smooth variation $u_s : M -> N$ with $u_0 = u$ and variation field $V := (partial_s u_s)|_(s = 0) in Gamma(u^* T N)$ compactly supported in $M without partial M$ (arbitrary smooth $V$ when $M$ is closed),
    $
      (dif / (dif s))|_(s = 0) E(u_s) = -integral_M chevron.l tau(u), V chevron.r_(u^* h) dif "vol"_g.
    $
    Thus $tau(u) = 0$ is the Euler--Lagrange equation of the *nonlinear sigma model* (#part-ref(<de-extF-title>, [Part VIII, calculus of variations])).
  + If $dim M = 2$, then $E(u)$ is invariant under conformal rescalings $tilde(g) = e^(2 phi) g$, so harmonicity depends only on the conformal structure of $M$.
] <p9-mfm-prop-first-var-harmonic>

#proof[
  In any local $g$-orthonormal frame ${e_i}_(i = 1)^m$ on $M$, the invariant tension field is $tau(u) = sum_(i = 1)^m (nabla_(e_i)^(u^* T N) (dif u(e_i)) - dif u(nabla_(e_i)^M e_i))$. Fix a point $p in M$ and choose ${e_i}$ to be a geodesic normal frame at $p$ (so $nabla_(e_i)^M e_j|_p = 0$, causing the second term to vanish at $p$). Treating $U(s, x) := u_s (x)$ as a map $(-epsilon, epsilon) times M -> N$, torsion-freeness of the Levi-Civita connection on $N$ gives $nabla_(partial_s)^(U^* T N) (dif U(e_i)) = nabla_(e_i)^(U^* T N) (dif U(partial_s))$. Differentiating under the integral and using metric compatibility of $h$ gives at $p$
  $
    (dif / (dif s))|_(s = 0) (1 / 2 |dif u_s|^2) = sum_(i = 1)^m chevron.l nabla_(e_i)^(u^* T N) V, dif u(e_i) chevron.r = op("div")_g X - chevron.l V, sum_(i = 1)^m (nabla_(e_i)^(u^* T N) (dif u(e_i)) - dif u(nabla_(e_i)^M e_i)) chevron.r = op("div")_g X - chevron.l V, tau(u) chevron.r,
  $
  where $X in frak(X)(M)$ is defined by $g(X, Y) := chevron.l V, dif u(Y) chevron.r_(u^* h)$ (so $op("div")_g X|_p = sum_i e_i g(X, e_i)|_p$). Since this pointwise identity is frame-independent, it holds everywhere on $M$. Integrating over $M$ and applying the divergence theorem (#part-ref(<dg-ch02>, [Part IX, Stokes' theorem])) eliminates $integral_M op("div")_g X dif "vol"_g = 0$ (since $M$ is closed or $X$ is compactly supported in $M without partial M$), proving (1). For (2), under $tilde(g) = e^(2 phi) g$ on an $m$-manifold, $tilde(g)^(i j) = e^(-2 phi) g^(i j)$ while $dif "vol"_(tilde(g)) = e^(m phi) dif "vol"_g$; when $m = 2$, the factors $e^(-2 phi)$ and $e^(2 phi)$ cancel identically.
]

By the *Eells--Sampson theorem* (1964), if $(M, g)$ is a *closed* Riemannian manifold and $(N, h)$ is compact with nonpositive sectional curvature ($op("sec")_N <= 0$), the *harmonic map heat flow* $partial_t u = tau(u)$ exists for all $t >= 0$ and converges subsequentially to a harmonic map in every homotopy class. When $op("sec")_N$ can be positive (for instance $N = S^2$), $2$-dimensional conformal invariance permits energy concentration and *bubbling* of harmonic $2$-spheres (Sacks--Uhlenbeck).

Evolving the Riemannian metric itself by its Ricci curvature produces the parabolic core of geometric topology.

#definition("Hamilton's Ricci flow")[
  A smooth one-parameter family of Riemannian metrics $g(t)$ on a manifold $M$ solves *Hamilton's Ricci flow* (1982) if
  $
    partial_t g = -2 op("Ric")(g).
  $
  In harmonic coordinates, $-2 op("Ric")(g)_(i j) = Delta_g g_(i j) + Q_(i j)(g, partial g)$, exhibiting Ricci flow as a nonlinear heat equation for the metric modulo diffeomorphism invariance (which makes the raw system weakly parabolic; adding a Lie derivative $cal(L)_W g$ via the *DeTurck trick* produces a strictly parabolic system and establishes short-time existence and uniqueness on any closed manifold).
] <p9-mfm-def-ricci-flow>

#theorem("Perelman's F-functional and monotonicity")[
  Let $(M, g)$ be a closed Riemannian manifold (with curvature conventions as in #part-ref(<dg-ch05>, [Part IX, curvature])) and $f in C^infinity (M)$. Define *Perelman's $cal(F)$-functional* (2002) by
  $
    cal(F)(g, f) := integral_M (R + |nabla f|_g^2) e^(-f) dif "vol"_g,
  $
  where $R$ is the scalar curvature of $g$. Under any smooth variation $partial_t g = h$, $partial_t f = phi$ preserving the weighted measure $dif mu := e^(-f) dif "vol"_g$ (meaning $phi = (1 / 2) op("tr")_g h$),
  $
    dif / (dif t) cal(F)(g, f) = -integral_M chevron.l h, op("Ric") + nabla^2 f chevron.r_g e^(-f) dif "vol"_g.
  $
  Consequently, along the modified Ricci flow $partial_t g = -2(op("Ric") + nabla^2 f)$, $partial_t f = -R - Delta f$---and equivalently, after pulling back by the diffeomorphisms generated by $nabla f$, along standard Ricci flow $partial_t g = -2 op("Ric")(g)$ coupled to the backward heat equation $partial_t f = -Delta f + |nabla f|_g^2 - R$---the functional is monotonically nondecreasing:
  $
    dif / (dif t) cal(F)(g, f) = 2 integral_M |op("Ric") + nabla^2 f|_g^2 e^(-f) dif "vol"_g >= 0,
  $
  with equality if and only if $(M, g, f)$ is a *steady gradient Ricci soliton* ($op("Ric") + nabla^2 f = 0$).
] <p9-mfm-thm-perelman>

#proof[
  Let $Delta = g^(i j) nabla_i nabla_j$ be the analyst's Laplacian. Under $partial_t g_(i j) = h_(i j)$, the standard first-variation formulas for volume and scalar curvature read $partial_t (dif "vol"_g) = (1 / 2) (op("tr")_g h) dif "vol"_g$ and $partial_t R = -Delta (op("tr")_g h) + nabla_i nabla_j h^(i j) - h^(i j) R_(i j)$. Setting $phi = (1 / 2) op("tr")_g h$ ensures $partial_t (e^(-f) dif "vol"_g) = ((1 / 2) op("tr")_g h - phi) e^(-f) dif "vol"_g = 0$. Moreover, $partial_t |nabla f|_g^2 = -h^(i j) nabla_i f nabla_j f + 2 chevron.l nabla f, nabla phi chevron.r_g$. Differentiating $cal(F)$ under the fixed measure $dif mu = e^(-f) dif "vol"_g$ yields
  $
    dif / (dif t) cal(F) = integral_M (-2 Delta phi + 2 chevron.l nabla f, nabla phi chevron.r_g + nabla_i nabla_j h^(i j) - h^(i j) nabla_i f nabla_j f - h^(i j) R_(i j)) e^(-f) dif "vol"_g.
  $
  Multiplied by the density $e^(-f)$, the first two terms form a pure divergence $(-2 Delta phi + 2 chevron.l nabla f, nabla phi chevron.r_g) e^(-f) = -2 op("div")(e^(-f) nabla phi)$, whose integral against $dif "vol"_g$ over closed $M$ vanishes by the divergence theorem. For the third term, integrating by parts twice against $e^(-f)$ gives
  $
    integral_M (nabla_i nabla_j h^(i j)) e^(-f) dif "vol"_g = integral_M (nabla_j h^(i j)) (nabla_i f) e^(-f) dif "vol"_g = integral_M h^(i j) (-nabla_i nabla_j f + nabla_i f nabla_j f) e^(-f) dif "vol"_g.
  $
  The quadratic term $+h^(i j) nabla_i f nabla_j f$ cancels $-h^(i j) nabla_i f nabla_j f$ identically, leaving
  $
    dif / (dif t) cal(F) = -integral_M h^(i j) (R_(i j) + nabla_i nabla_j f) e^(-f) dif "vol"_g = -integral_M chevron.l h, op("Ric") + nabla^2 f chevron.r_g e^(-f) dif "vol"_g.
  $
  Substituting $h = -2(op("Ric") + nabla^2 f)$ gives $phi = (1 / 2) op("tr")_g h = -(R + Delta f)$ and $dif / (dif t) cal(F) = 2 integral_M |op("Ric") + nabla^2 f|_g^2 e^(-f) dif "vol"_g >= 0$. Finally, let $psi_t$ be the family of diffeomorphisms generated by $nabla f$; since $cal(L)_(nabla f) g = 2 nabla^2 f$, the pulled-back pair $(tilde(g), tilde(f)) = (psi_t^* g, psi_t^* f)$ solves $partial_t tilde(g) = -2 op("Ric")(tilde(g))$ and $partial_t tilde(f) = -R - Delta tilde(f) + |nabla tilde(f)|^2$, while diffeomorphism invariance of $cal(F)$ preserves the monotonicity formula verbatim.
]

#remark("Perelman's W-entropy and Geometrization")[
  Introducing a scale parameter $tau > 0$, Perelman's scale-invariant *$cal(W)$-entropy* $cal(W)(g, f, tau) := integral_M (tau (R + |nabla f|^2) + f - n) (4 pi tau)^(-n / 2) e^(-f) dif "vol"_g$ is monotonically nondecreasing along Ricci flow $partial_t g = -2 op("Ric")(g)$ coupled to $partial_t tau = -1$ and the *conjugate heat equation* $partial_t f = -Delta f + |nabla f|_g^2 - R + n / (2 tau)$ (which preserves the probability constraint $integral_M (4 pi tau)^(-n / 2) e^(-f) dif "vol"_g = 1$), with stationary points at *shrinking gradient Ricci solitons* ($op("Ric") + nabla^2 f = (1 / (2 tau)) g$). Monotonicity of $cal(W)$ establishes Perelman's *no local collapsing theorem*, which rules out degenerate needle singularities and---combined with Hamilton's curvature pinching and surgery program---completes the proof of the Poincar#("\u{00E9}") and Thurston Geometrization conjectures in dimension $3$.
] <p9-mfm-rem-perelman-entropy>

On a Lorentzian spacetime $(cal(M), g)$ of signature $(-, +, dots, +)$ (#part-ref(<dg-extD>, [Part IX, relativistic spin geometry])), the hyperbolic counterpart of geometric energy methods is the *vector-field multiplier method* for the geometric wave equation $square_g phi := g^(mu nu) nabla_mu nabla_nu phi = 0$ (#part-ref(<de-extC-title>, [Part VIII, hyperbolic energy estimates])).

#definition("Energy-momentum tensor and modified multiplier currents")[
  For a smooth real scalar field $phi$ on a Lorentzian manifold $(cal(M), g)$, the *energy-momentum tensor* is
  $
    T_(mu nu)[phi] := partial_mu phi partial_nu phi - 1 / 2 g_(mu nu) g^(alpha beta) partial_alpha phi partial_beta phi.
  $
  Given a smooth vector field $X$ (the *multiplier*) and a smooth function $w$, define the *deformation tensor* $""^(X) pi_(mu nu) := (cal(L)_X g)_(mu nu) = nabla_mu X_nu + nabla_nu X_mu$ and the *modified energy current*
  $
    J_mu^(X, w)[phi] := T_(mu nu)[phi] X^nu + w phi partial_mu phi - 1 / 2 (partial_mu w) phi^2.
  $
] <p9-mfm-def-stress-energy>

#theorem("Lorentzian multiplier identity and energy conservation")[
  Let $(cal(M), g)$ be a time-oriented Lorentzian manifold of signature $(-, +, dots, +)$.
  + For every smooth scalar $phi$, vector field $X$, and weight $w$,
    $
      nabla^mu J_mu^(X, w)[phi] = (square_g phi)(X phi + w phi) + 1 / 2 T^(mu nu)[phi] ""^(X) pi_(mu nu) + w g^(mu nu) partial_mu phi partial_nu phi - 1 / 2 (square_g w) phi^2.
    $
  + *(Dominant energy condition and Killing conservation).* If $X$ is future-directed causal ($g(X, X) <= 0$) and $n_Sigma$ is the future-directed unit timelike normal to a spacelike hypersurface $Sigma$, then $T[phi](X, n_Sigma) >= 0$. On a globally hyperbolic spacetime with a future-directed timelike Killing field $T$ ($""^(T) pi = 0$), every spatially compact solution of $square_g phi = 0$ conserves the energy $E_T (Sigma) := integral_Sigma T[phi](T, n_Sigma) dif "vol"_Sigma$ across Cauchy slices.
] <p9-mfm-thm-multiplier>

#proof[
  Since $nabla$ is metric-compatible and torsion-free ($nabla_mu partial_nu phi = nabla_nu partial_mu phi$),
  $
    nabla^mu T_(mu nu)[phi] = (square_g phi) partial_nu phi + partial^alpha phi (nabla_alpha partial_nu phi) - partial^alpha phi (nabla_nu partial_alpha phi) = (square_g phi) partial_nu phi.
  $
  Symmetry of $T^(mu nu)$ gives $nabla^mu (T_(mu nu) X^nu) = (square_g phi)(X phi) + (1 / 2) T^(mu nu) (nabla_mu X_nu + nabla_nu X_mu)$. Differentiating the lower-order current gives
  $
    nabla^mu (w phi partial_mu phi - (1 / 2)(partial_mu w) phi^2) = w phi (square_g phi) + w g^(mu nu) partial_mu phi partial_nu phi - (1 / 2)(square_g w) phi^2,
  $
  as the cross-terms $plus.minus (partial^mu w) phi partial_mu phi$ cancel. Summing proves (1).

  For (2), choose a $g$-orthonormal frame $(e_0, e_1, dots, e_d)$ at a point of $Sigma$ with $e_0 = n_Sigma$ ($g(e_0, e_0) = -1$) and write $X = X^0 e_0 + sum_(a = 1)^d X^a e_a$. Future-directedness and causality mean $X^0 >= |bold(X)| := (sum_a (X^a)^2)^(1 / 2)$. Computing $T(e_0, e_0) = (1 / 2)((e_0 phi)^2 + |nabla_Sigma phi|^2)$ and $T(e_0, e_a) = (e_0 phi)(e_a phi)$, Cauchy--Schwarz and AM--GM yield
  $
    T[phi](X, e_0) = (X^0 / 2)((e_0 phi)^2 + |nabla_Sigma phi|^2) + (e_0 phi) sum_(a = 1)^d X^a (e_a phi) >= ((X^0 - |bold(X)|) / 2)((e_0 phi)^2 + |nabla_Sigma phi|^2) >= 0.
  $
  On a spacetime slab $cal(D)$ bounded in the past by $Sigma_1$ and in the future by $Sigma_2$, the Lorentzian divergence theorem with future-directed unit timelike normals reads
  $
    integral_(Sigma_2) J_mu n_(Sigma_2)^mu dif "vol"_(Sigma_2) + integral_(cal(D)) (nabla^mu J_mu) dif "vol"_g = integral_(Sigma_1) J_mu n_(Sigma_1)^mu dif "vol"_(Sigma_1)
  $
  (the sign reflects $g(n, n) = -1$, so $J^0 = -J_0 = -J_mu n^mu$). When $X = T$ is Killing, $w = 0$, and $square_g phi = 0$, part (1) gives $nabla^mu J_mu^(T, 0) = 0$, whence $E_T (Sigma_2) = E_T (Sigma_1)$.
]

Choosing a non-Killing radial multiplier turns the same divergence identity into an *integrated local energy decay* (Morawetz) estimate.

#proposition("Morawetz estimate on four-dimensional Minkowski space")[
  Let $phi$ be a smooth spatially compact solution of $square_eta phi = (-partial_t^2 + Delta_x) phi = 0$ on $RR^(1, 3)$ with conserved energy $E_0 := (1 / 2) integral_(RR^3) ((partial_t phi)^2 + |nabla phi|^2) dif x$. Then for every $R > 0$,
  $
    integral_0^infinity integral_(RR^3) (R / (2 (r + R)^2) ((partial_t phi)^2 + |nabla phi|^2) + r / ((r + R)^2) |nabla_(S^2) phi|^2 + R / (r (r + R)^3) phi^2) dif x dif t <= 6 E_0,
  $
  where $r = |x|$ and $|nabla_(S^2) phi|^2 := |nabla phi|^2 - (partial_r phi)^2$ is the angular gradient norm.
] <p9-mfm-prop-morawetz>

#proof[
  Because $X := f(r) partial_r = x / (r + R)$ and $w(r) := f(r) / r = 1 / (r + R)$ are smooth on $RR^3 without {0}$ but not differentiable at the origin $r = 0$, we apply @p9-mfm-thm-multiplier on the punctured region $[0, T] times (RR^3 without overline(B)_epsilon (0))$ for $epsilon > 0$ and then pass to $epsilon -> 0^+$. In spherical coordinates $(t, r, omega)$ with $eta = -dif t^2 + dif r^2 + r^2 g_(S^2)$, the nonzero components of $""^(X) pi$ are $""^(X) pi_(r r) = 2 f'(r)$ and $""^(X) pi_(A B) = 2 (f(r) / r) eta_(A B)$. Setting $L := -(partial_t phi)^2 + (partial_r phi)^2 + |nabla_(S^2) phi|^2$, we compute
  $
    1 / 2 T^(mu nu) ""^(X) pi_(mu nu) + w L = f'(r) (partial_r phi)^2 + (f(r) / r) |nabla_(S^2) phi|^2 + (w - (1 / 2) f'(r) - f(r) / r) L.
  $
  Because $w = f / r$, the factor multiplying $L$ reduces to $-(1 / 2) f'(r)$, yielding
  $
    1 / 2 T^(mu nu) ""^(X) pi_(mu nu) + w L = ((1 / 2) f'(r)) ((partial_t phi)^2 + (partial_r phi)^2) + (f(r) / r - (1 / 2) f'(r)) |nabla_(S^2) phi|^2.
  $
  For $f(r) = r / (r + R)$, $f'(r) = R / (r + R)^2$, $f(r) / r - (1 / 2) f'(r) = R / (2 (r + R)^2) + r / (r + R)^2$, and $square_eta w = Delta_x ((r + R)^(-1)) = w'' + (2 / r) w' = -2 R / (r (r + R)^3)$. Thus $nabla^mu J_mu^(X, w)[phi]$ equals the strictly nonnegative integrand of the proposition.

  Because $r^(-1) dif x = r dif r dif omega$ is locally integrable near $r = 0$ in $RR^3$, all bulk terms are integrable across the origin. On the inner cylindrical boundary $[0, T] times partial B_epsilon (0)$, the radial flux component $J_r^(X, w)[phi] = f(epsilon) T_(r r) + w(epsilon) phi partial_r phi - (1 / 2) w'(epsilon) phi^2$ is uniformly $O(1)$ as $epsilon -> 0^+$ (since $phi$ is smooth and $f(epsilon) = O(epsilon)$, $w(epsilon) = O(1)$, $w'(epsilon) = O(1)$), while the sphere area is $4 pi epsilon^2$, so the inner boundary integral vanishes as $O(epsilon^2)$ when $epsilon -> 0^+$. To bound the spacelike slices $Sigma_t = {t} times RR^3$ ($n = partial_t$), note that $J_mu^(X, w) n^mu = f(r) (partial_t phi)(partial_r phi) + w(r) phi (partial_t phi)$ (since $partial_t w = 0$). Using $0 <= f(r) < 1$ gives $|integral_(Sigma_t) f (partial_t phi)(partial_r phi) dif x| <= E_0$. For the second term, expanding $0 <= integral_(RR^3) |partial_r phi + phi / (2 r)|^2 dif x$ and integrating $(1 / (2 r)) partial_r (phi^2) r^2 dif r$ by parts yields the $3$-dimensional Hardy inequality $integral_(RR^3) (phi^2 / r^2) dif x <= 4 integral_(RR^3) |nabla phi|^2 dif x$. Since $0 < w(r) <= 1 / r$, Cauchy--Schwarz gives $|integral_(Sigma_t) w phi (partial_t phi) dif x| <= ||partial_t phi||_(L^2) ||phi / r||_(L^2) <= 2 ||partial_t phi||_(L^2) ||nabla phi||_(L^2) <= 2 E_0$. Hence $|integral_(Sigma_t) J_mu^(X, w) n^mu dif x| <= 3 E_0$ on every slice, and letting $epsilon -> 0^+$ and then $T -> infinity$ in @p9-mfm-thm-multiplier gives the bound $6 E_0$.
]

#remark("Black hole stability: red-shift, trapping, and superradiance")[
  Extending the vector-field multiplier method from Minkowski space to Schwarzschild and rotating Kerr black holes (Dafermos--Rodnianski, Klainerman--Szeftel) confronts three geometric phenomena absent in flat space:
  + *Event horizon degeneracy and the red-shift effect:* On Schwarzschild, the stationary Killing field $T = partial_t$ becomes null on the event horizon $cal(H)^+$ (so $E_T$ degenerates there). On rotating Kerr ($a != 0$), $T$ is neither tangent nor null on $cal(H)^+$---it already turns spacelike outside $cal(H)^+$ inside the *ergoregion* (making $E_T$ indefinite), while the null Killing generator of $cal(H)^+$ is the Hawking vector field $K := T + Omega_H Phi$ (with axial Killing field $Phi$ and horizon angular velocity $Omega_H$). Positive surface gravity $kappa > 0$ of subextremal black holes supplies a future-directed timelike *red-shift multiplier* $N$ transverse to $cal(H)^+$ whose bulk term $T^(mu nu) ""^(N) pi_(mu nu)$ is strictly positive near the horizon, restoring nondegenerate energy control.
  + *Trapped null geodesics:* On Schwarzschild, trapped null geodesics orbit the photon sphere $r = 3 M$, where a Morawetz radial weight $f(r)$ must vanish to yield *degenerate* integrated local energy decay. On rotating Kerr ($a != 0$), trapping is *frequency- and phase-space-dependent* (trapped radii vary with the Carter constant and azimuthal frequency rather than forming a single physical hypersurface), requiring frequency-localized or pseudodifferential Morawetz multipliers.
  + *Superradiance and $r^p$-weighted decay:* In rotating Kerr ($a != 0$), superradiant modes ($omega (omega - m Omega_H) < 0$) carry a *negative* $T$-energy flux across the event horizon $cal(H)^+$ (even when the initial slice energy is nonnegative) and couple to trapping, requiring frequency-localized Morawetz and horizon-flux estimates. Combining integrated local energy decay with the *Dafermos--Rodnianski $r^p$-weighted hierarchy* near future null infinity $cal(I)^+$ upgrades integrated decay to quantitative polynomial energy and pointwise decay (while separate late-time tail analysis for compactly supported or sufficiently decaying data yields Price's $t^(-3)$ law at bounded radius, rather than uniformly through $cal(I)^+$), providing the linear backbone for nonlinear stability of slowly rotating Kerr black holes.
] <p9-mfm-rem-bh-stability>

#reference-note[
  Morse theory and handle attachment follow Milnor, *Morse Theory*, and Schwarz, *Morse Homology*; Witten deformation follows Witten (1982), *Supersymmetry and Morse theory*, and Zhang, *Lectures on Chern--Weil Theory and Witten Deformations*; symplectic and instanton Floer homology follow McDuff--Salamon, *J-Holomorphic Curves and Symplectic Topology*, and Donaldson, *Floer Homology Groups in Yang--Mills Theory*. Deformation theory and moduli spaces follow Kodaira, *Complex Manifolds and Deformation of Complex Structures*, Huybrechts, *Complex Geometry*, Harris--Morrison, *Moduli of Curves*, and Donaldson--Kronheimer, *The Geometry of Four-Manifolds*. Toric geometry and Homological Mirror Symmetry follow Cox--Little--Schenck, *Toric Varieties*, Batyrev (1994), and Seidel, *Fukaya Categories and Picard--Lefschetz Theory*. Harmonic maps, Ricci flow, and Lorentzian multiplier estimates follow Eells--Sampson (1964), Topping, *Lectures on the Ricci Flow*, Perelman (2002), and Dafermos--Rodnianski, *Lectures on Black Holes and Linear Waves*.
] <p9-mfm-ref-note>

== Exercises <p9-mfm-sec-exercises>

#exercise("Perfect Morse function on complex projective space")[
  Fix real numbers $c_0 < c_1 < dots.c < c_n$ and define $f : CC PP^n -> RR$ by
  $
    f([z_0 : dots.c : z_n]) := (sum_(k = 0)^n c_k |z_k|^2) / (sum_(k = 0)^n |z_k|^2).
  $
  + Show that $f$ is a Morse function with exactly $n + 1$ critical points $p_0, dots, p_n$ (the coordinate points), and compute $op("ind")(p_k) = 2 k$ in standard affine charts.
  + Use the even-degree parity of the critical points ($c_(2 k + 1)(f) = 0$) to prove directly that $partial = 0$ in the Morse--Smale--Witten complex over $ZZ$, deduce $H_(2 k)(CC PP^n; ZZ) tilde.equiv ZZ$ ($0 <= k <= n$) and $H_(2 k + 1)(CC PP^n; ZZ) = 0$, and verify that every strong Morse inequality in @p9-mfm-thm-morse-ineq holds with equality.
] <p9-mfm-exer-morse-cpn>

#exercise("ADHM construction of the BPST one-instanton")[
  Set $N = 2$ and $k = 1$ in @p9-mfm-thm-adhm, so $B_1, B_2 in CC$, $I in op("Hom")(CC^2, CC)$, and $J in op("Hom")(CC, CC^2)$.
  + Solve the ADHM equations $mu_CC = I J = 0$ and $mu_RR = ||I||_2^2 - ||J||_2^2 = 0$ explicitly, showing that after quotienting by $"U"(1)$ and applying a suitable change of $"SU"(2)$ framing (whereas fixing a preassigned framing leaves an $"SO"(3) tilde.equiv "SU"(2) slash {plus.minus 1}$ family of gauge orientations), one can normalize $I = (rho, 0)$ and $J = (0, rho)^T$ for a scale parameter $rho > 0$, while $(B_1, B_2) = (z_1^0, z_2^0) in CC^2$ encodes the instanton center.
  + Compute $F_z = |z - z^0|^2 + rho^2$, construct an explicit orthonormal basis $Psi(z)$ of $ker(tau_z)$, and verify that $dim_RR cal(M)_(2, 1)^"fr" = 8$ (leaving $8 - dim "SO"(3) = 5$ unframed parameters $(z^0, rho) in RR^4 times RR_(> 0)$).
] <p9-mfm-exer-adhm-bpst>

#exercise("Hirzebruch surfaces via Cox quotients and reflexivity")[
  For an integer $a >= 0$, let $Sigma_a$ be the complete fan in $ZZ^2$ with rays $u_1 = (1, 0)$, $u_2 = (0, 1)$, $u_3 = (-1, a)$, $u_4 = (0, -1)$ and maximal cones spanned by adjacent pairs, defining the *Hirzebruch surface* $FF_a$.
  + Verify via @p9-mfm-prop-toric-smooth that $FF_a$ is smooth and compact.
  + Use @p9-mfm-thm-cox to show $op("Cl")(FF_a) tilde.equiv ZZ^2$, identify the irrelevant locus $Z(Sigma_a) = ({x_1 = x_3 = 0} union {x_2 = x_4 = 0}) subset.eq CC^4$, and write the $(CC^*)^2$-action explicitly.
  + Determine for which integers $a >= 0$ the convex hull $Delta^or := op("Conv")(u_1, u_2, u_3, u_4)$ is a reflexive polytope in the sense of @p9-mfm-def-reflexive.
] <p9-mfm-exer-toric-hirzebruch>

#exercise("Gaussian Ricci shrinker and conformal wave energy conservation")[
  + On Euclidean space $(RR^n, g_"Eucl")$ with $f(x) := ||x||_2^2 / (4 tau)$ ($tau > 0$), verify directly that $(RR^n, g_"Eucl", f, tau)$ satisfies the shrinking gradient Ricci soliton equation $op("Ric") + nabla^2 f = (1 / (2 tau)) g_"Eucl"$.
  + On Minkowski space $RR^(1, 3)$, let $K_0 := (t^2 + r^2) partial_t + 2 t r partial_r$ be the *Morawetz conformal vector field* and set $w := 2 t$. Verify that $""^(K_0) pi_(mu nu) = 4 t eta_(mu nu)$ and $square_eta w = 0$, and deduce from @p9-mfm-thm-multiplier that every spatially compact solution of $square_eta phi = 0$ conserves the conformal energy $E_(K_0)(t) := integral_(Sigma_t) J_mu^(K_0, 2 t)[phi] n^mu dif x$.
] <p9-mfm-exer-perelman-conformal>