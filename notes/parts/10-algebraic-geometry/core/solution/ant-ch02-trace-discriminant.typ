// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 10 --- Trace, Discriminant, and Quadratic Fields])

#solution(<ant2-ex-index-sqrt5>)[
  Put $omega=(1+sqrt(5))/2$. It satisfies the monic equation $omega^2-omega-1=0$, and the quadratic integral-basis criterion gives $O_K=ZZ[omega]$. Since $sqrt(5)=2 omega-1$, the inclusion $ZZ[sqrt(5)] subset.eq O_K$ has index $2$: in the basis $(1,omega)$, its basis $(1,sqrt(5))$ has change-of-basis determinant $2$. Equivalently, its discriminant is $20$, while $D_K=5$, so the index-squared formula gives $[O_K:ZZ[sqrt(5)]]=2$. Finally, $omega$ has a nonzero half-integer coefficient in the basis $(1,sqrt(5))$, so $omega in.not ZZ[sqrt(5)]$.
]