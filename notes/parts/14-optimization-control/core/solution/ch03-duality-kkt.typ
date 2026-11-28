#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 3 --- Duality and KKT

#solution(<oc-u3-exer-scalar-dual>)[
  Write the constraint as $b-x<=0$. For $lambda>=0$,
  $ q(lambda)=inf_x ((x-a)^2+lambda(b-x))=lambda(b-a)-lambda^2/4, $
  since the minimizing $x$ is $a+lambda/2$. The concave quadratic is maximized at $lambda^*=2(b-a)>0$ with value $(b-a)^2$. The primal minimizer is $x^*=b$, also with value $(b-a)^2$. Feasibility, stationarity $2(b-a)-lambda^*=0$, and complementary slackness verify KKT.
]

#solution(<oc-u3-exer-degenerate>)[
  The constraint $x^2<=0$ forces $x=0$, so the primal optimum is $0$ and the only feasible direction is $d=0$ ($T_(C)(0)={0}$, where $f'(0)d>=0$ holds trivially). However, $f'(0)=1$ and $g'(0)=0$, so KKT stationarity would require $1+lambda 0=0$, which has no solution: no strictly feasible point exists and the active constraint gradient fails to span $N_(C)(0)=RR$.
]