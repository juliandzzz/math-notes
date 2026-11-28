// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 7 --- Sheaves, Locally Ringed Spaces, and Affine Schemes])

#solution(<ag-c7-ex-stalk>)[
  The localization is
  $ R_p=k[t]_(t)={f/g : f,g in k[t], g(0) != 0}. $
  Its unique maximal ideal is $t k[t]_(t)$, and reduction modulo that ideal
  evaluates a fraction at $t=0$, giving residue field $k$. A fraction $f/g$
  is a unit exactly when $f(0) != 0$: the denominator is already a unit, and
  the numerator is a unit precisely when it lies outside $(t)$.
]

#solution(<ag-c7-ex-gluing>)[
  The overlap maps identify
  $D(t) subset upright("Spec")(k[t])$ with
  $D(s) subset upright("Spec")(k[s])$ by the ring isomorphism
  $k[s,s^(-1)] -> k[t,t^(-1)]$ sending $s$ to $t$. Thus every nonzero
  point of one affine line is identified with the point having the same
  coordinate on the other, while the two origins, omitted from the overlap,
  remain distinct. The result is the affine line with doubled origin. The
  projective line uses the different transition $s=t^(-1)$, so it is not this
  gluing.
]