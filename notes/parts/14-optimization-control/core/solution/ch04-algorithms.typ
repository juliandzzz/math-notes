#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 4 --- Algorithms

#solution(<oc-u4-exer-strong-rate>)[
  Here $f'(x)=mu x$ and the update is $x_(k+1)=(1-mu/L)x_k$, so $x_k=(1-mu/L)^k x_0$. Therefore the objective gap is multiplied by $(1-mu/L)^(2k)$, which is no larger than the theorem's looser bound $(1-mu/L)^k$ because the factor lies in $[0,1]$.
]

#solution(<oc-u4-exer-prox>)[
  The proximal minimization is
  $ min_(x>=0) (x-z)^2/(2tau). $
  Its unique minimizer is $max(z,0)$. The variational inequality is $(z-x^*)(y-x^*)<=0$ for every $y>=0$, which is exactly the normal-cone condition for projection onto the half-line.
]