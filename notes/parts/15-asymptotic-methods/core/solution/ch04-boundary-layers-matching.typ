#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Boundary layers and matching

#solution(<am15-u4-exer-locate>)[
  Setting $epsilon=0$ gives $2y'_0=0$, and the right boundary condition $y(1)=0$ fixes the outer constant $y_0=0$ (a layer at $x=1$ would give $Y''_0-2Y'_0=0$, whose nonconstant solutions blow up as $X->infinity$). Because $y_0=0$ fails $y(0)=1$, the boundary layer is at $x=0$. With $X=x/epsilon$, the leading inner equation is $Y''_0+2Y'_0=0$, with $Y_0(0)=1$ and $Y_0(infinity)=0$. Hence $Y_0=e^(-2X)$, the common part is $0$, and the leading composite is $e^(-2x/epsilon)$.
]

#solution(<am15-u4-exer-match>)[
  At $x = epsilon X$, the outer expansion re-expands as
  $ y_0(0) + epsilon (X y'_0(0) + y_1(0)) + dots.c. $
  At leading order, match $Y_0(X) -> y_0(0)$. To match through order $epsilon$, the difference
  $ Y_0(X) - y_0(0) + epsilon (Y_1(X) - X y'_0(0) - y_1(0)) $
  must be $o(epsilon)$ along the overlap. Term-by-term matching is sufficient if $Y_0(X) - y_0(0) = o(epsilon)$ there and $Y_1(X) - X y'_0(0) -> y_1(0)$ as $X -> infinity$. This difference limit, unlike ratio equivalence when $y'_0(0) != 0$, tests the constant $y_1(0)$. For example, fixed $eta > 0$ and $x = epsilon^gamma eta$ with $1/2 < gamma < 1$ give $X -> infinity$ and $epsilon X -> 0$, with the omitted Taylor terms $O(x^2 + epsilon x) = o(epsilon)$.
]

#solution(<am15-u4-exer-composite>)[
  As $X->infinity$, $Y_0(X)->1$, which is the common part of the outer value $y_0(0)=1$ and the inner profile. Thus the composite is $1+x+X e^(-X)$, with $X=x/epsilon$. At fixed $X$, as $epsilon->0$ it tends to $1+X e^(-X)$, the inner profile; at fixed $x>0$, $X->infinity$ and it tends to $1+x$, the outer profile.
]

#solution(<am15-u4-exer-uniform>)[
  For fixed $x>0$, $e^(-x/epsilon)->0$ and the exact solution tends to $1$; at $x=0$ it is always zero, so the outer approximation $1$ fails there and cannot converge uniformly. The composite differs from the exact solution by at most $e^(-1/epsilon)/(1-e^(-1/epsilon))$ on $[0,1]$, which tends to zero uniformly.
]
