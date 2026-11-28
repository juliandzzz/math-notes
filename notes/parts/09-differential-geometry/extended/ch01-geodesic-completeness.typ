#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, remark, recall, proof, proof-sketch, reference-note

= Geodesic completeness and Hopf--Rinow <dg-extA>

@dg-ch04 constructs geodesics locally. Completeness is the global condition
that removes finite escape time. Throughout this chapter, $M$ is a connected,
finite-dimensional Riemannian manifold without boundary, with its induced
length distance $d$.

#recall("Geodesic completeness")[
  From @dg-def-riemannian-metric and @dg-def-geodesic, $(M, d)$ carries the Riemannian length distance $d$ and a geodesic is complete when it extends for all $t in RR$; $M$ is *geodesically complete* when every maximal geodesic is defined for all $t in RR$.
] <dg-extA-def-completeness>

#definition("Metric completeness")[
  The metric space $(M, d)$ is *complete* if every Cauchy sequence in $(M, d)$ converges in $M$.
] <dg-extA-def-metric-completeness>

#theorem("Hopf\u{2013}Rinow theorem")[
  For a connected finite-dimensional Riemannian manifold without boundary,
  the following are equivalent: (i) the metric space $(M,d)$ is complete;
  (ii) every geodesic extends for all real time; and (iii) every closed
  bounded subset of $M$ is compact. Moreover, whenever any (hence all) of the
  equivalent completeness conditions (i)--(iii) holds, any two points of $M$ are
  joined by a length-minimizing geodesic.
] <dg-extA-thm-hopf-rinow>

#reference-note[
  Cited theorem, not proved. See John M. Lee, *Introduction to Riemannian
  Manifolds*, 2nd ed., Ch. 6, "Geodesics and Distance," pp. 151--191, especially
  the Hopf--Rinow theorem and its corollaries. The theorem depends on
  finite-dimensional local compactness; it is not a general result for
  infinite-dimensional Riemannian manifolds. This gives the full equivalence
  cited in the completeness remark of @dg-ch04-sec-geodesics and upgrades
  local radial minimization in normal balls (@dg-lem-radial-minimizing) to
  global length-minimizing geodesics between arbitrary points (without
  completeness, as on $RR^2 without {0}$, points such as $(-1, 0)$ and $(1, 0)$
  have distance $2$ achieved by no curve in $M$).
]

#example("A complete metric on a noncompact space")[
For $n >= 1$, Euclidean $RR^n$ is noncompact but complete: its geodesics are affine lines
  defined for all real time, so Hopf--Rinow also says its closed bounded sets
  are compact. By contrast, the open unit ball with its Euclidean metric is
  geodesically incomplete: a straight radial segment reaches the missing
  boundary in finite time. Boundedness of the underlying subset does not
  determine completeness: a metric on the open ball is complete only if every
  curve approaching the omitted boundary has infinite length.
] <dg-extA-ex-euclidean>

#recall("Compactness implies geodesic completeness")[
Every compact Riemannian manifold without boundary is geodesically complete: each connected component is compact, hence complete for its Riemannian length distance, so @dg-extA-thm-hopf-rinow applies.
] <dg-extA-prop-compact-complete>

#remark("Sphere-bundle bridge")[
  Because $T M$ itself has noncompact fibers, @dg-prop-compact-complete does not apply directly on $T M$. Instead, by @dg-def-geodesic every geodesic $gamma$ has constant speed $r = |dot(gamma)(0)|_g$, so $(gamma(t), dot(gamma)(t))$ remains in the fixed-speed sphere bundle $S_r M = \{ (p, v) in T M : |v|_g = r \}$, which is compact when $M$ is compact and invariant under the smooth geodesic spray; @dg-prop-compact-complete on $S_r M$ therefore extends $gamma$ to all $t in RR$. Equivalently, compact metric spaces are complete, so @dg-extA-thm-hopf-rinow applies (see Lee, Ch. 6).
] <dg-extA-rem-sphere-bundle>

#remark("Boundary caveat")[For manifolds with boundary, a geodesic may reach the boundary in finite time even when the metric space is complete under a suitable intrinsic distance. The boundaryless Hopf--Rinow statement above is not applied unchanged.]

#exercise("A warped end")[
  On $(0,oo) times S^1$ with metric $dif r^2+f(r)^2 dif theta^2$, explain why the curve
  $t |-> (r_0 - t, theta_0)$ reaches the missing end $r=0$ in finite length. Compare the
  distance to the other end $r -> oo$, and explain whether the function $f$ changes
  either radial distance test.
] <dg-extA-exercise-warped>
