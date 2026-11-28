#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 1 --- Convex Geometry

#solution(<oc-u1-exer-convex-hull>)[
  Let $H$ be the set of all finite convex combinations of points of $S$. If $u$ and $v$ lie in $H$ and $0<=t<=1$, write
  $
    u=sum_i alpha_i x_i quad v=sum_j beta_j y_j.
  $
  Then $(1-t)u + t v$ has coefficients $(1-t)alpha_i$ and $t beta_j$, all nonnegative and summing to $(1-t)+t=1$, so $(1-t)u+t v in H$ and $H$ is convex. Conversely, any convex set containing $S$ contains every finite convex combination by induction on the number of nonzero weights (splitting off one term as in the proof of Jensen's inequality), so it contains $H$.
]

#solution(<oc-u1-exer-support-line>)[
  The tangent line at $(a,a^2)$ is $y=2a x-a^2$. For any point $(x,y)$ in the epigraph,
  $ y-(2a x-a^2) >= x^2-2a x+a^2=(x-a)^2>=0. $
  Equality occurs at $x=a,y=a^2$, and the whole epigraph lies above the line.
]