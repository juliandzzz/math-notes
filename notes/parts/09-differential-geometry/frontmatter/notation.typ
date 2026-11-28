#import "/notes/common/template.typ": part-opening, remark
#import "/notes/common/tables.typ": guide-table

#part-opening([Notation and conventions]) <dg-sec-notation>

Unless a statement says otherwise, a smooth manifold is finite-dimensional,
Hausdorff, second-countable, and has no boundary. A manifold with boundary is
modeled on the closed half-space and all smoothness is understood up to the
boundary. Maps and tensor fields are $C^oo$; a $C^r$ atlas or map is explicitly
marked. Every manifold has a fixed dimension on each connected component. The
word *smooth* never means merely continuous or differentiable once.

#guide-table((
  ([$M^n$, $N^m$], [smooth manifolds of dimensions $n$ and $m$]),
  ([$(U, phi)$, $x^i$], [a chart $phi : U -> RR^n$ and its coordinate functions]),
  ([$T_p M$, $T^*M$], [tangent space at $p$ and cotangent bundle]),
  ([$d f_p$, $f^*$], [tangent map at $p$ and pullback; the latter acts on covariant tensors/forms]),
  ([$Omega^k (M)$, $d$, $i_X$], [$k$-forms, exterior derivative, contraction by a vector field]),
  ([$gradient_X Y$, $R(X,Y)Z$], [covariant derivative and curvature; sign convention fixed in Ch. 5]),
  ([$g$, $K$, $op("Ric")$, $op("Scal")$], [Riemannian metric, sectional, Ricci, and scalar curvature]),
  ([$H^k_"dR" (M)$, $H^k_"sing" (M; RR)$], [de Rham and singular cohomology with real coefficients]),
),
  columns: (1.3fr, 2.7fr),
  header: ([*Symbol*], [*Meaning*]),
  size: 9.3pt,
)

Coordinates use indices $i, j, k, ell$ from $1$ to $n$; repeated upper/lower
indices are summed when the Einstein convention is stated. The Euclidean
coordinate basis is $partial_i$, with dual $dif x^i$. A covariant derivative along a
curve is written $D_t V = nabla_(dot(gamma)) V$. The boundary orientation is *outward normal
first*: an oriented basis $(v_1, ..., v_(n-1))$ of $partial M$ is positive when
$(nu_"out", v_1, ..., v_(n-1))$ is positive in $M$.

#heading(level: 2, numbering: none, outlined: false)[Differentiability and regularity]

A $C^r$ manifold is specified by an atlas whose transition maps are $C^r$,
where $r >= 1$; a $C^r$ map is one whose coordinate representatives are $C^r$.
The inverse function and constant-rank theorems are used at the regularity
actually stated in each result. A $C^r$ Riemannian metric gives a $C^(r-1)$
Levi-Civita Christoffel field in coordinates; for the smooth course, all metric
and connection data are smooth. A geodesic requires a $C^2$ curve and a
connection with enough regularity for its geodesic ODE; curvature uses one
derivative of the connection coefficients (two derivatives of the metric for
the Levi-Civita connection). Exterior differentiation lowers
$C^r$ regularity by one, so $dif^2 omega = 0$ is asserted for $omega in C^r$, $r >= 2$ (or for
smooth forms). Integrals and Stokes are stated for smooth forms on compact
oriented manifolds, with the noncompact compact-support variant identified where
used.

#remark("Curvature sign")[
The convention is
$
  R(X,Y)Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_([X,Y]) Z.
$
For an orthonormal pair $u, v$, $K(u and v) = lr(chevron.l  R(u,v)v, u  chevron.r)$; the unit round sphere therefore has curvature $+1$.
]

#remark("Claim status")[Statements marked `#proof` are proved in full; `#proof-sketch` indicates a named omitted argument; and `#reference-note` records an advanced theorem used without proof. Lean code is separately identified as kernel-checked only after the declared verification command succeeds.]
