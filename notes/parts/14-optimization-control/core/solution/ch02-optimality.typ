#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 2 --- Optimality

#solution(<oc-u2-exer-quartic>)[
  $f'(x)=4x(x^2-1)$, so the stationary points are $0,plus.minus 1$. Since $f''(x)=12x^2-4$, $f''(0)=-4$ identifies a strict local maximum and $f''(plus.minus 1)=8$ identifies strict local minima. The second-order test certifies only local minimality; rewriting $f(x)=(x^2-1)^2-1>=-1$ certifies that $plus.minus 1$ are the global minimizers with value $-1$.
]

#solution(<oc-u2-exer-tangent>)[
  At $(0,0)$ the feasible tangent cone is $T=[0,infinity)^2$. For $d=(d_1,d_2) in T$, the directional derivative is $nabla f(0,0)^T d=d_1+d_2>=0$. The point is a global minimizer because $x+y>=0$ throughout the feasible quadrant.
]