#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 5 --- Linear Programming

#solution(<oc-u5-exer-standard-dual>)[
  With multiplier $y in RR^m$ for $b-A x=0$, the Lagrangian is
  $ L(x,y)=b^T y+(c-A^T y)^T x. $
  Its infimum over $x>=0$ is finite precisely when $c-A^T y>=0$, then equals $b^T y$. Thus the dual maximizes $b^T y$ subject to $A^T y<=c$. The primal nonnegativity constraint creates the dual inequality; the equality constraint has an unrestricted multiplier.
]

#solution(<oc-u5-exer-slackness>)[
  At $(x,y)=(2,2)$, the three primal slacks are $(0,0,1)$. For $(u,v,w)=(2,1,0)$, the two dual slacks are $(u+v-3,u+w-2)=(0,0)$. The nonzero primal variables meet tight dual constraints; the third primal inequality is slack with zero multiplier. Both objectives equal $10$, so weak duality proves optimality.
]