#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, remark, proof-sketch, reference-note

= Further geometric structures <dg-extC>

Combining differential forms, Lie-group bundle actions, and Riemannian metrics
under compatibility conditions produces three distinct geometries. Symplectic
and contact structures are governed by nondegenerate forms with no local
curvature invariants, while principal $G$-bundles carry equivariant connections
that induce covariant derivatives on associated vector bundles. K#("\u{00E4}")hler manifolds
pair a Riemannian metric, an integrable complex structure, and a closed two-form
that determine one another. Only the definitions and compatibility conditions
are stated here;
Lie-group theory remains in @co4-unit-lie.

== Symplectic and contact geometry <dg-extC-sec-symplectic>

#definition("Symplectic form")[
  A symplectic form on a smooth $2n$-manifold $M$ is a smooth two-form
  $omega in Omega^2(M)$ that is closed ($dif omega=0$) and nondegenerate
  ($omega^n$ is nowhere zero). A symplectic manifold is a pair $(M,omega)$.
] <dg-extC-def-symplectic>

#example("The canonical symplectic form")[
  On $T^* RR^n$ with coordinates $(q^i,p_i)$, the tautological one-form is
  $
    lambda = sum_i p_i dif q^i.
  $
  The canonical symplectic form is
  $ omega=-dif lambda=sum_i dif q^i and dif p_i. $
  It is closed because $dif^2=0$, and nondegenerate by
  the coordinate matrix pairing each $q^i$ direction with $p_i$.
] <dg-extC-ex-cotangent>

#theorem("Darboux theorem")[
  Near every point of a smooth symplectic $2n$-manifold, there are coordinates
  $(q^1, ..., q^n,p_1, ..., p_n)$ in which
  $ omega=sum_i dif q^i and dif p_i. $
] <dg-extC-thm-darboux>

#reference-note[
  Cited theorem. See Cannas da Silva, *Lectures on Symplectic Geometry*,
  Ch. 3, or McDuff--Salamon, *Introduction to Symplectic Topology*, Ch. 3.
  Darboux's theorem is local: unlike a Riemannian metric, a symplectic form has
  no local scalar curvature invariant distinguishing points.
]

A contact structure on a $(2n+1)$-manifold is a hyperplane distribution
$xi=ker alpha$ locally defined by a one-form with
$alpha and (dif alpha)^n$ nowhere zero. Replacing $alpha$ by a nowhere-zero multiple leaves $xi$
unchanged. The standard example on $RR^3$ is
$alpha=dif z - y dif x$; its contact condition is verified by the nonvanishing three-form
$alpha and dif alpha$. The nonvanishing of $alpha and (dif alpha)^n$ makes $dif alpha$
nondegenerate on each $2n$-dimensional hyperplane $xi$, ensuring that $xi$ is
maximally non-integrable rather than tangent to a foliation by hypersurfaces.

== Principal bundles and gauge fields <dg-extC-sec-principal>

#definition("Principal bundle and connection form")[
  A principal $G$-bundle is a smooth bundle $P->M$ with a free right action of
  a Lie group $G$ that is transitive on each fiber. A principal connection is
  a $op("Lie")(G)$-valued one-form $A$ on $P$ that is equivariant under the right
  action and reproduces vertical fundamental vector fields. In a local
  trivialization its curvature is
  $ F=dif A+1/2[A and A]. $
] <dg-extC-def-principal>

Through a representation of $G$, a principal connection induces covariant
derivatives on every associated vector bundle, using the smooth group actions of
@dg-ch06 (@dg-ch06-sec-actions). In a local trivialization, $A$ pulls back to a $op("Lie")(G)$-valued
one-form transforming inhomogeneously under gauge changes, whereas its curvature
$F$ transforms by the adjoint action (conjugation for matrix groups)---the bundle
identities underlying gauge potentials and field strengths.

#reference-note[
  For principal bundles and connections see Kobayashi--Nomizu, *Foundations of
  Differential Geometry*, Vol. I, Chs. II--III. For the basic relation between
  principal connections and vector-bundle covariant derivatives, see Lee,
  *Introduction to Riemannian Manifolds*, Ch. 4.
]

== Almost complex and K#("\u{00E4}")hler structures <dg-extC-sec-kahler>

An almost complex structure is a smooth bundle endomorphism $J:T M->T M$ with
$J^2=-"id"$; it forces the dimension to be even. A Riemannian metric is
$J$-compatible when $g(J X,J Y)=g(X,Y)$. The associated two-form
$omega(X,Y)=g(J X,Y)$ is skew-symmetric; if it is closed and $J$ is integrable,
$(M,g,J,omega)$ is K#("\u{00E4}")hler. Compatibility between $g$ and $J$ is pointwise
algebraic; the K#("\u{00E4}")hler condition adds two independent differential equations,
closedness $dif omega=0$ and integrability of $J$.

#remark("Integrability is a real condition")[The identity $J^2=-"id"$ is pointwise algebraic. Integrability requires local complex coordinates, equivalently vanishing of the Nijenhuis tensor for a smooth almost complex structure. The Newlander--Nirenberg theorem is a substantial analytic theorem and is cited rather than proved here.]

#reference-note[
  See Wells, *Differential Analysis on Complex Manifolds*, Chs. 1--2, for
  complex and K#("\u{00E4}")hler geometry; see McDuff--Salamon for symplectic geometry.
  The Newlander--Nirenberg theorem is treated in standard complex-geometry texts,
  including Wells, Ch. 1.
]

#exercise("Canonical form")[
  Verify directly that the canonical form on $T^* RR^n$ is
  $
    omega = sum_i dif q^i and dif p_i,
  $
  and is nondegenerate by
  showing that $i_v omega=0$ implies $v=0$. Compute the Liouville volume
  $omega^n / n!$ and compare it with the standard coordinate volume form in both
  the paired ordering $(q^1, p_1, ..., q^n, p_n)$ and the Darboux block ordering
  $(q^1, ..., q^n, p_1, ..., p_n)$.
] <dg-extC-exercise-symplectic>