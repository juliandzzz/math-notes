#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 7 --- Dynamic Programming

#solution(<oc-u7-exer-backward>)[
  The two possible costs are $1+6=7$ by way of $A$ and $3+c$ by way of $B$, where $c$ is the changed second-stage cost. Action $A$ is optimal when $7<3+c$, that is, $c>4$; action $B$ is optimal when $c<4$; at $c=4$ both are optimal. For $c=8$, the optimal value is $7$ and the policy chooses $A$.
]

#solution(<oc-u7-exer-stochastic>)[
  Action $A$ has expected cost $1+(0+4)/2=3$. Action $B$ costs $2+1=3$. Both actions are optimal and the optimal expected value is $3$.
]