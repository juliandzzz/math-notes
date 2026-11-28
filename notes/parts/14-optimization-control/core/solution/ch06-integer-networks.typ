#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 6 --- Integer and Network Optimization

#solution(<oc-u6-exer-branch>)[
  The relaxation is $max x_1+x_2$ subject to $x_1+x_2<=5/2$ and $x_i>=0$, with value $5/2$. Branch on $x_1=5/4$: the children impose $x_1<=1$ and $x_1>=2$. In the first child $x_1+x_2<=5/2$ still bounds the value by $5/2$ (an integer incumbent, for example $(1,1)$, has value $2$); in the second child feasibility forces $x_2<=1/2$, so its LP value is at most $5/2$ as well. Further branching under unrounded LP bounds, or the cut $x_1+x_2<=2$, closes the gap; however, because the objective $x_1+x_2$ is integer-valued on $ZZ^2$, the root relaxation already supplies the global upper bound $floor(5/2)=2$, and $(1,1)$ attains it---so zero branches beyond the root are actually needed to certify optimality at $2$.
]

#solution(<oc-u6-exer-flow-cut>)[
  Send $3$ units on $s->a$, $2$ on $s->b$, then send $2$ on $a->t$, $1$ on $a->b$, and $3$ on $b->t$. Conservation holds at $a,b$, and the flow value is $5$. The cut with source side ${s}$ has capacity $3+2=5$. Max-flow min-cut certifies optimality.
]