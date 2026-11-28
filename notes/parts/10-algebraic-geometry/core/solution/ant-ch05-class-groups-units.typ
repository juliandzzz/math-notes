// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 14 --- Class Groups and Units])

#solution(<ant5-ex-ideal-norm-two>)[
  Write $r = sqrt(-5)$, so $O_K = ZZ[r]$. If $N(I) = 2$, then $O_K slash I$ is the field $FF_2$. The quotient
  map $ZZ[r] -> FF_2$ sends $r$ to an element $c$ satisfying $c^2 = -5 = 1$ in $FF_2$. The only such element
  is $c = 1$, so its kernel is $(2, r - 1) = (2, r + 1)$. Hence $I = (2, 1 + r)$. The characteristic-two
  identity $1 = -1$ is why the two possible signs give the same ideal here.
]