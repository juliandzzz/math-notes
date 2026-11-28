// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section(
  [Chapter 8 --- Projective Spaces and Elementary Projective Varieties],
)

#solution(<ag-c8-ex-line>)[
  The subset $X_2=0$ consists of points $[X_0:X_1:0]$ with
  $(X_0,X_1) != (0,0)$, modulo common nonzero scaling; it is therefore
  $P^1(k)$. The two standard opens are $X_0 != 0$ and $X_1 != 0$. Their
  coordinates are $t=X_1/X_0$ and $s=X_0/X_1$, respectively. On the overlap
  both are nonzero and $s=t^(-1)$.
]

#solution(<ag-c8-ex-conic>)[
  On the chart $X != 0$, the inverse is $[X:Y]$. If
  $[X:Y:Z]=[s^2:s t:t^2]$ with $s != 0$, then
  $[X:Y]=[s^2:s t]=[s:t]$. On $Z != 0$, the inverse is $[Y:Z]$, and for
  $t != 0$,
  $[Y:Z]=[s t:t^2]=[s:t]$. These charts cover the conic: if $X=Z=0$,
  the equation $X Z=Y^2$ forces $Y=0$, which is not a projective point.

  On their overlap, $X,Z != 0$ and $X Z=Y^2$, so
  $[X:Y]=[Y:Z]$ in $P^1(k)$: multiplying $(X,Y)$ by $Y/X$ gives
  $(Y,Y^2/X)=(Y,Z)$. Thus the inverse formulas agree, are regular on their
  respective affine charts, and compose with the parametrization to the
  identity. The parametrization is consequently an isomorphism onto the conic.
]