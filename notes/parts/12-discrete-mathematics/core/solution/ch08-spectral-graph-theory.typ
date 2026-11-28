#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 8 --- Spectral Graph Theory and Expanders])

#solution(<dm-s-exer-family>)[
  The Cheeger bounds for a finite simple $4$-regular graph are
  $ lambda_2 / 2 <= h(G) <= sqrt(8 lambda_2) . $
  If $lambda_2(G_i) >= 0.08$, the lower Cheeger inequality gives
  $h(G_i) >= 0.08 / 2 = 0.04$ for every $i$.
  Conversely, if $h(G_i) >= 0.3$, the upper Cheeger inequality implies
  $ 0.3 <= sqrt(8 lambda_2(G_i)) , $
  and hence
  $
    lambda_2(G_i)
    &>= 0.3^2 / 8 \
    &= 0.09 / 8 \
    &= 9 / 800 \
    &= 0.01125
  $
  for every $i$.
  Both bounds are uniform because the hypotheses hold for the whole family
  with the same degree and constants.
]