#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Finite Element Exterior Calculus and Structure-Preserving Discretization <p13-note-feec>

In @na-unit-pdes, C#("\u{00E9}")a's lemma guarantees quasi-optimal finite-element approximation for *coercive* scalar elliptic problems such as the Poisson equation $-Delta u = f$. Mixed or vector equations such as Maxwell, Darcy, or Stokes need compatibility between discrete spaces; componentwise continuous Lagrange elements do not automatically guarantee stability or spectral correctness.

Arnold, Falk, and Winther's *Finite Element Exterior Calculus* (FEEC) explains one such compatibility mechanism, bridging #part-ref(<co4-unit-homalg>, [Part V Chapter 5 (Homological Algebra)]), #part-ref(<dg-ch07>, [Part IX Chapter 7 (de Rham Cohomology)]), and @na-unit-pdes. Differential operators such as $op("grad")$, $op("curl")$, and $op("div")$ form the $L^2$ de Rham Hilbert complex. Finite-element subcomplexes with uniformly bounded cochain projections transfer stability estimates to the discrete complex. Approximation and compactness are separate ingredients in spectral convergence.

== Hilbert Complexes and the L2 de Rham Complex <p13-feec-sec-hilbert-complex>

#definition("Hilbert complex and Hodge decomposition")[
  A *Hilbert complex* $(W^bullet, d^bullet)$ is a sequence of Hilbert spaces $W^k$ ($k in ZZ$) and closed, densely defined linear operators $d^k : D(d^k) subset.eq W^k -> W^(k+1)$ satisfying $op("im") d^k subset.eq D(d^(k+1))$ and $d^(k+1) compose d^k = 0$. The complex is *closed* if every differential has closed range. Equip each domain $V^k := D(d^k)$ with the graph inner product $lr(chevron.l u, v chevron.r)_(V^k) := lr(chevron.l u, v chevron.r)_(W^k) + lr(chevron.l d^k u, d^k v chevron.r)_(W^(k+1))$, making $(V^bullet, d^bullet)$ a *domain complex* of Hilbert spaces with bounded differentials $d^k : V^k -> V^(k+1)$.
  Write $Z^k := ker d^k$, $B^k := op("im") d^(k-1) subset.eq Z^k$, and the *harmonic space* $cal(H)^k := Z^k inter (B^k)^perp$. When $B^k$ is closed in $W^k$, we have the *Hodge decomposition*
  $
    W^k = B^k plus.o cal(H)^k plus.o (Z^k)^perp, quad cal(H)^k tilde.equiv Z^k slash B^k = H^k (V^bullet),
  $
  If $B^(k+1) = op("im") d^k$ is closed in $W^(k+1)$, there is also a *Poincar#("\u{00E9}") inequality*: there exists $c_P > 0$ such that $norm(u)_(W^k) <= c_P norm(d^k u)_(W^(k+1))$ for all $u in V^k inter (Z^k)^perp$. Indeed, the restriction of $d^k$ to $V^k inter (Z^k)^perp$ is a bounded bijection onto the closed range, so its inverse is bounded.
] <p13-feec-def-hilbert-complex>

#example("The 3D L2 de Rham complex")[
  On a bounded Lipschitz domain $Omega subset.eq RR^3$, identifying $0$- and $3$-forms with scalar functions and $1$- and $2$-forms with vector fields (#part-ref(<dg-ch02>, [Part IX Chapter 2])) turns the exterior derivative into the classical vector-calculus Hilbert complex:
  $
    0 -> H^1 (Omega) ->^(op("grad")) H(op("curl"), Omega) ->^(op("curl")) H(op("div"), Omega) ->^(op("div")) L^2 (Omega) -> 0.
  $
  Here $op("curl") compose op("grad") = 0$ and $op("div") compose op("curl") = 0$ express $d^2 = 0$, while the harmonic spaces $cal(H)^k$ have dimensions equal to the Betti numbers $b_k (Omega)$ (connected components, independent tunnels, and enclosed cavities of $Omega$, #part-ref(<dg-ch07>, [Part IX Chapter 7])).
] <p13-feec-ex-derham3d>

== Subcomplexes, Cochain Projections, and Cohomology Preservation <p13-feec-sec-projections>

A Galerkin discretization chooses finite-dimensional subspaces $V_h^k subset.eq V^k$. For the FEEC stability argument, approximation of each $V^k$ is supplemented by subcomplex and commuting-projection properties.

#definition("Discrete subcomplex and bounded cochain projection")[
  A family of closed subspaces $V_h^k subset.eq V^k$ forms a *subcomplex* if $d^k (V_h^k) subset.eq V_h^(k+1)$ for every $k$. A family of bounded linear operators $pi_h^k : V^k -> V_h^k$ is a *bounded cochain projection* if:
  + *(Projection)* $pi_h^k u_h = u_h$ for all $u_h in V_h^k$ (so $(pi_h^k)^2 = pi_h^k$);
  + *(Cochain / commuting diagram)* $d^k compose pi_h^k = pi_h^(k+1) compose d^k$ on $V^k$;
  + *(Uniform boundedness)* $norm(pi_h^k)_(V^k -> V^k) <= C$ independently of the mesh size $h$.
] <p13-feec-def-cochain-proj>

#theorem("Cohomology isomorphism and discrete Poincar\u{00E9} inequality")[
  Let $V_h^bullet subset.eq V^bullet$ be a subcomplex of a closed Hilbert complex admitting a bounded cochain projection $pi_h^bullet : V^bullet -> V_h^bullet$ with $norm(pi_h^k) <= C$. Then:
  + *(Surjectivity on cohomology)* The induced map $H^k (pi_h) : H^k (V^bullet) -> H^k (V_h^bullet)$ is surjective, with right inverse $H^k (iota_h)$ induced by inclusion $iota_h : V_h^bullet arrow.r.hook V^bullet$; hence $dim H^k (V_h^bullet) <= dim H^k (V^bullet)$ (no spurious discrete cohomology classes can appear!), and $H^k (iota_h)$ is an isomorphism whenever $V_h^bullet$ resolves $cal(H)^k$ (e.g. $norm(u - pi_h^k u) < norm(u)$ on $cal(H)^k without {0}$).
  + *(Uniform discrete Poincar#("\u{00E9}") inequality)* For every $u_h in V_h^k inter (Z_h^k)^perp$,
    $
      norm(u_h)_(W^k) <= C sqrt(1 + c_P^2) norm(d^k u_h)_(W^(k+1)),
    $
    where $c_P$ is the continuous Poincar#("\u{00E9}") constant and $C$ bounds $pi_h^k$ in the graph norm. If instead $norm(pi_h^k v)_(W^k) <= C_W norm(v)_(W^k)$, the prefactor can be replaced by $C_W c_P$.
] <p13-feec-thm-cohomology-iso>

#proof[
  For (1), since $pi_h^k compose iota_h^k = "id"_(V_h^k)$ as cochain maps, functoriality of cohomology (#part-ref(<co4-unit-homalg>, [Part V Chapter 5])) gives $H^k (pi_h) compose H^k (iota_h) = "id"_(H^k (V_h^bullet))$. Hence $H^k (pi_h)$ is surjective and $H^k (iota_h)$ is injective. For a harmonic representative $u$, if its class maps to zero then $pi_h^k u in B_h^k subset.eq B^k$, so $u perp pi_h^k u$ in $W^k$. The strict approximation condition $norm(u - pi_h^k u) < norm(u)$ thus forces $u = 0$. In this case $H^k(pi_h)$ and $H^k(iota_h)$ are inverse isomorphisms.

  For (2), take $u_h in V_h^k inter (Z_h^k)^perp$. Decompose $u_h = z + w$ with $z in Z^k$ and $w in V^k inter (Z^k)^perp$. Then $d^k w = d^k u_h$, so the continuous Poincar#("\u{00E9}") inequality gives $norm(w)_(W^k) <= c_P norm(d^k u_h)_(W^(k+1))$, and hence $norm(w)_(V^k) <= sqrt(1 + c_P^2) norm(d^k u_h)_(W^(k+1))$. Applying $pi_h^k$ gives $u_h = pi_h^k z + pi_h^k w$. Since $d^k (pi_h^k z) = pi_h^(k+1) (d^k z) = 0$, we have $pi_h^k z in Z_h^k$. Taking the $W^k$-inner product with $u_h$ kills $pi_h^k z$:
  $
    norm(u_h)_(W^k)^2 = lr(chevron.l u_h, pi_h^k w chevron.r)_(W^k) <= norm(u_h)_(W^k) norm(pi_h^k w)_(W^k),
  $
  whence $norm(u_h)_(W^k) <= norm(pi_h^k w)_(W^k) <= C norm(w)_(V^k)$. With the $W^k$ bound instead, $norm(pi_h^k w)_(W^k) <= C_W norm(w)_(W^k)$ gives the sharper estimate.
] <p13-feec-proof-cohomology-iso>

== Mixed Stability and the Periodic Table of Finite Elements <p13-feec-sec-stability>

#theorem("Discrete stability of the mixed Hodge Laplacian")[
  Consider the mixed formulation of the Hodge Laplacian $(d d^* + d^* d) u = f$: find $(sigma, u, p) in V^(k-1) times V^k times cal(H)^k$ solving
  $
    lr(chevron.l sigma, tau chevron.r) - lr(chevron.l u, d tau chevron.r) = 0, quad lr(chevron.l d sigma, v chevron.r) + lr(chevron.l d u, d v chevron.r) + lr(chevron.l p, v chevron.r) = lr(chevron.l f, v chevron.r), quad lr(chevron.l u, q chevron.r) = 0.
  $
  For a closed Hilbert complex and subcomplexes $V_h^bullet$ with uniformly bounded cochain projections, the discrete mixed form (using the discrete harmonic space) satisfies the Brezzi inf-sup condition uniformly. Convergence also needs approximation of the continuous solution and control of the mismatch between continuous and discrete harmonic spaces: $u perp cal(H)^k$ need not imply $u perp cal(H)_h^k$. Spectral convergence is a separate conclusion under additional assumptions. For example, compactness of the continuous solution operator and operator-norm convergence of the self-adjoint discrete solution operators imply spectral approximation away from zero in the spectrum of the solution operator. Uniformly bounded projections alone do not imply this convergence.
] <p13-feec-thm-mixed-stability>

#data-table(
  (
    ([$k = 0$], [$H^1 (Omega)$], [$op("grad")$], [Vertices], [Continuous Lagrange $P_r$]),
    ([$k = 1$], [$H(op("curl"), Omega)$], [$op("curl")$], [Oriented edges (tangential)], [N#("\u{00E9}")d#("\u{00E9}")lec edge elements]),
    ([$k = 2$], [$H(op("div"), Omega)$], [$op("div")$], [Oriented faces (normal)], [Raviart--Thomas / BDM face elements]),
    ([$k = 3$], [$L^2 (Omega)$], [$0$], [Cell integrals], [Discontinuous $P_(r-1)$]),
  ),
  columns: (0.55fr, 1.15fr, 0.7fr, 1.35fr, 1.45fr),
  header: ([Degree], [Continuous space], [Operator $d^k$], [Geometric DoFs], [Canonical FEEC family]),
  size: 9pt,
  inset: 4.5pt,
)

#remark("Why continuous Lagrange elements fail for Maxwell's equations")[
  Conformity in $H(op("curl"))$ by itself does not ensure spectral approximation. For example, gradients of continuous piecewise-linear scalar fields generally have jumps in their normal components across faces and do not lie in a componentwise continuous vector space. Without compatible discrete spaces, the discrete complement of the curl kernel can fail to approximate its continuous counterpart, leading to spurious nonzero eigenvalues. A vector of zero curl itself has zero curl--curl energy, not a nonzero eigenvalue. N#("\u{00E9}")d#("\u{00E9}")lec elements provide compatible spaces; spectral convergence also uses approximation and compactness estimates.
] <p13-feec-rem-maxwell>

#reference-note[
  See D. N. Arnold, R. S. Falk, and R. Winther, "Finite element exterior calculus, homological techniques, and applications," *Acta Numerica* 15 (2006), and D. N. Arnold, *Finite Element Exterior Calculus* (SIAM, 2018). The Lean 4 companion module `NumericalAnalysis.FiniteElementExteriorCalculus` formalizes abstract Hilbert cochain complexes, bounded cochain projections, cohomology surjectivity, and the discrete Poincar#("\u{00E9}") transfer (#ref(<p13-feec-def-hilbert-complex>)--@p13-feec-thm-cohomology-iso).
]

== Exercises <p13-feec-sec-exercises>

#exercise("Cochain map preserves cycles and boundaries")[
  Verify directly from $d^k compose pi_h^k = pi_h^(k+1) compose d^k$ that $pi_h^k (Z^k) subset.eq Z_h^k$ and $pi_h^k (B^k) subset.eq B_h^k$, so $pi_h^bullet$ induces a well-defined linear map $H^k (pi_h) : H^k (V^bullet) -> H^k (V_h^bullet)$.
] <p13-feec-exer-cochain>

#exercise("1D de Rham subcomplex with piecewise linears and constants")[
  On $Omega = (0, 1)$, take $V^0 = H^1 (0, 1) ->^(d slash d x) L^2 (0, 1) = V^1$, with $V_h^0$ continuous piecewise linear functions and $V_h^1$ piecewise constant functions on a mesh $0 = x_0 < dots < x_N = 1$. Show that the nodal interpolant $I_h^0 : H^1 -> V_h^0$ and the cell-average projection $I_h^1 : L^2 -> V_h^1$ satisfy the exact commuting diagram $(I_h^0 u)' = I_h^1 (u')$ (by the fundamental theorem of calculus on each subinterval!).
] <p13-feec-exer-1d>

#exercise("Hodge decomposition on a finite-dimensional cochain complex")[
  For any finite-dimensional Hilbert cochain complex $0 -> V^0 ->^(d^0) V^1 ->^(d^1) dots -> V^n -> 0$, prove directly on $V^k$ that $ker((d^k)^* d^k + d^(k-1) (d^(k-1))^*) = ker d^k inter ker (d^(k-1))^* = cal(H)^k$.
] <p13-feec-exer-hodge>
