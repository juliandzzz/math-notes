#import "/notes/common/template.typ": definition, theorem, proposition, corollary, example, exercise, remark, proof-sketch, reference-note

= Global consequences of curvature bounds <dg-extB>

Combining the Jacobi equation with geodesic completeness turns pointwise
curvature bounds into global metric and topological restrictions. A uniform
positive Ricci lower bound forces compactness, a diameter bound, and finite
fundamental group, whereas nonpositive sectional curvature on a simply connected
manifold makes $exp_p$ a global diffeomorphism. On a compact oriented surface,
integrating Gaussian curvature recovers the Euler characteristic. Their proofs use
second-variation and index-form methods cited rather than developed here, under
the curvature sign fixed in @dg-ch05.

#theorem("Bonnet\u{2013}Myers theorem")[
  Let $(M^n,g)$ be connected and geodesically complete, with $n >= 2$. If there
  is a constant $kappa>0$ such that
  $ op("Ric")(v,v) >= (n-1)kappa g(v,v) $
  for every tangent vector $v$, then $M$ is compact,
  $ op("diam")(M) <= pi/sqrt(kappa), $
  and its fundamental group is finite.
] <dg-extB-thm-bonnet-myers>

#reference-note[
  Cited theorem. See Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
  Ch. 6, "Geodesics and Distance," pp. 151--191, for the second-variation and
  diameter arguments; for the finite-fundamental-group conclusion see the
  curvature consequences in Ch. 7, pp. 193--224. The compactness conclusion
  uses Hopf--Rinow. In dimension $n = 1$, both $op("Ric")$ and $(n - 1) kappa g$
  vanish identically, so the inequality $op("Ric") >= (n - 1) kappa g$ degenerates
  to $0 >= 0$ and imposes no constraint---which is why $n >= 2$ is essential (the
  real line $RR$ is complete, connected, and noncompact with $op("Ric") = 0 = (1 - 1) kappa g$).
]

#corollary("No positive Ricci lower bound on a noncompact complete manifold")[A complete connected noncompact finite-dimensional Riemannian manifold $(M^n, g)$ without boundary of dimension $n >= 2$ cannot satisfy $op("Ric") >= (n-1)kappa g$ for a fixed $kappa>0$.]

#proof-sketch[
  Bonnet--Myers (@dg-extB-thm-bonnet-myers) would make it compact. The
  contrapositive preserves all hypotheses of the theorem---completeness,
  connectedness, finite-dimensionality with $n >= 2$, empty boundary, and a
  fixed constant $kappa > 0$ (whereas for $n = 1$, $(n - 1) kappa g = 0$ holds on $RR$).
]

#theorem("Cartan\u{2013}Hadamard theorem")[
  Let $(M,g)$ be connected, complete, and simply connected, and suppose every
  sectional curvature is nonpositive. For every $p in M$, the exponential map
  $ exp_p:T_p M->M $
  is a global diffeomorphism.
] <dg-extB-thm-cartan-hadamard>

#reference-note[
  Cited theorem. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Chs. 6--7
  (geodesic completeness, Jacobi fields, and curvature), pp. 151--224. The
  hypotheses are all essential to the standard global conclusion: without
  simple connectedness the exponential map need not be injective; without
  completeness it may not be defined on all tangent vectors.
]

#example("The hyperbolic plane")[
  The upper half-plane $y>0$ with metric
  $ g=(dif x^2+dif y^2)/y^2 $
  has constant
  sectional curvature $-1$ and is complete. It is simply connected, so
  Cartan--Hadamard identifies every point uniquely with a tangent vector at a
chosen base point via the exponential map. The conformal-curvature
formula of @dg-ch05 (@dg-exer-conformal-curvature) verifies $K=-1$ directly.
] <dg-extB-ex-hyperbolic>

For a compact oriented surface with boundary, orient each boundary component
so that the interior lies to its left (equivalently, outward normal followed by
the positive boundary tangent gives the surface orientation). Let $J$ denote
positive rotation by $pi/2$ in each oriented tangent plane. Along a positively
oriented unit-speed smooth boundary arc with tangent $T$, define the signed
geodesic curvature by $k_g=lr(chevron.l  nabla_T T,J T  chevron.r)$. At a corner, define the signed exterior
angle $theta_j in (-pi,pi)$ as the oriented turn from the incoming tangent to the
outgoing tangent; a left turn is positive, so a convex positively oriented
corner has positive exterior angle.

#theorem("Gauss\u{2013}Bonnet theorem")[
  Let $M$ be a compact oriented Riemannian surface without boundary, with
  Gaussian curvature $K$ and area form $dif A$. Then
  $ integral_M K dif A=2 pi chi(M), $
  where $chi(M)$ is the Euler characteristic. For a compact oriented surface
  with piecewise smooth boundary and ordinary corners (interior angles strictly
  between $0$ and $2 pi$), use the induced boundary orientation and signed
  quantities defined above:
  $ integral_M K dif A+integral_(partial M) k_g dif s+sum_j theta_j=2 pi chi(M). $
] <dg-extB-thm-gauss-bonnet>

#example("Gauss\u{2013}Bonnet on a planar disk")[
  Give the Euclidean disk of radius $R$ its standard orientation and orient its
  boundary counterclockwise. Then $K=0$, there are no corners, and the unit
  tangent satisfies $nabla_T T=J T/R$, so $k_g=1/R$. Therefore
  $ integral_(partial M) k_g dif s=(1/R)(2 pi R)=2 pi=2 pi chi(M), $
  since $chi(M)=1$. This checks both
  the boundary-orientation and sign conventions in the formula.
] <dg-extB-ex-gauss-bonnet-disk>

#reference-note[
  Cited theorem. See Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
  Gauss--Bonnet material, pp. 263--282, and do Carmo, *Differential Geometry of
  Curves and Surfaces*, Ch. 6. Part V defines the Euler characteristic via
  homology; Gauss--Bonnet identifies $2 pi chi(M)$ with the integral of the
  Levi-Civita curvature two-form $K dif A$ (together with boundary geodesic
  curvature and exterior turning angles), showing that total curvature is
  invariant under smooth deformations of the metric.
]

#remark("A local-to-global bridge")[Gauss--Bonnet equates a local scalar, $K$, integrated over the surface with a global topological invariant. It is not the de Rham comparison theorem: the latter identifies cohomology groups, whereas Gauss--Bonnet evaluates a specific characteristic class.]

#exercise("Curvature and topology")[
  Use Gauss--Bonnet to find the total curvature of a round sphere of radius $R$
  and of a flat torus. Explain why the sphere's pointwise curvature depends on
  $R$ but its total curvature does not.
] <dg-extB-exercise>
