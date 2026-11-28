#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note D --- Relativistic geometry and spinors])

#solution(<dg-extD-ex-local-causal-types>)[
  The squared norms are respectively $-4 + 1 + 1 + 1 = -1$, $-1 + 1 = 0$, and
  $-1 + 4 = 3$. Thus the first vector is timelike and future-directed because its
  time component is positive; the second is null and future-directed; and the
  third is spacelike, so it has no causal future/past classification.
]

#solution(<dg-extD-ex-causal-separated>)[
  The first endpoint has time separation $1$ and spatial separation $2$, so it
  lies outside the future cone and cannot be joined by a future causal curve.
  For $(2, 1, 1, 0)$, the time separation is $2$ and the spatial norm is
  $sqrt(2) < 2$; the straight segment has constant future timelike tangent and
  supplies the required curve.
]