#import "/notes/common/template.typ": part-opening
#import "/notes/common/references.typ": note-ref

#part-opening([Notation])

#set text(size: 9.5pt)
#set par(justify: false)
#table(
  columns: (1fr, 2.6fr),
  inset: 5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning*]),
  [$pi_n (X, x_0)$, $pi_n (X, A, x_0)$], [higher homotopy groups $pi_n (X, x_0)$ ($n >= 1$), relative homotopy groups $pi_n (X, A, x_0)$ ($n >= 2$; a pointed set for $n = 1$), and the set $pi_0 (X)$ of path components (pointed once a basepoint $x_0$ is chosen); #note-ref(<p5-note-higher-homotopy>, [Extended Note 1])],
  [$h_n : pi_n (X, x_0) -> H_n (X; ZZ)$], [the Hurewicz homomorphism sending $[f]$ to $H_n (f)(iota_n)$; #note-ref(<p5-note-higher-homotopy>, [Extended Note 1])],
  [$C_*^"CW" (X)$, $[M] frown alpha$], [cellular chain complex of a CW complex $X$, and the Poincar#("\u{00E9}") duality cap product with the fundamental class $[M]$; #note-ref(<p5-note-higher-homotopy>, [Extended Note 1])],
  [$L_i F$, $R^i F$], [left and right derived functors of an additive or left exact functor via projective or injective resolutions; #note-ref(<p5-note-derived>, [Extended Note 3])],
  [$(F^n, delta)$], [cohomological $delta$-functor with connecting morphisms $delta : F^n (C) -> F^(n+1)(A)$; #note-ref(<p5-note-derived>, [Extended Note 3])],
  [$F^p K^n$, $op("gr")^p K^n$], [decreasing filtration $F^(p+1) K^n subset.eq F^p K^n$ on a complex and its associated graded $F^p K^n \/ F^(p+1) K^n$; #note-ref(<p5-note-derived>, [Extended Note 3])],
  [$E_r^(p,q)$, $d_r$, $E_infinity$], [spectral sequence pages, differentials $d_r : E_r^(p,q) -> E_r^(p+r, q-r+1)$, and limit page $E_infinity = Z_infinity \/ B_infinity$ with convergence $E_r^(p,q) => H^(p+q)$; #note-ref(<p5-note-derived>, [Extended Note 3])],
  [$op("Tot")^n (K)$], [total complex $plus.o_(p+q=n) K^(p,q)$ of a double complex $K^(*,*)$ when the required coproducts exist; #note-ref(<p5-note-derived>, [Extended Note 3])],
  [$Pi_1 (X)$], [the fundamental groupoid of a space $X$, with points as objects and path classes rel endpoints as morphisms; #note-ref(<p5-note-categorical>, [Extended Note 4])],
  [$op("K")(A)$, $op("D")(A)$], [the homotopy category of complexes and the derived category $op("K")(A)[Q^(-1)]$ localized at quasi-isomorphisms; #note-ref(<p5-note-derived>, [Extended Note 3]) and #note-ref(<p5-note-categorical>, [Extended Note 4])],
  [$B G$, $[B G, op("Vect")_k]$], [one-object category associated to a group $G$ and its functor-category model of $k$-linear representations; #note-ref(<p5-note-categorical>, [Extended Note 4])],
  [$op("ProFin")$, $op("LightProFin")$, $op("Stonean")$], [categories of profinite (Stone) spaces, light (metrizable/countable-limit) profinite spaces, and extremally disconnected compact Hausdorff spaces; #note-ref(<p5-note-condensed>, [Extended Note 5])],
  [$op("Cond")(cal(C))$, $op("LightCond")(cal(C))$], [sheaves on $op("CompHaus")$ (equivalently $op("ProFin")$ or $op("Stonean")$) and on $op("LightProFin")$ for the coherent topology, with values in $cal(C)$; #note-ref(<p5-note-condensed>, [Extended Note 5])],
  [$underline(X)$, $(-)_"top"$], [the condensed set $S |-> C(S, X)$ of a topological space $X$ and its left adjoint equipping $F(*)$ with the coinduced topology; #note-ref(<p5-note-condensed>, [Extended Note 5])],
  [$R[S]^square.filled$, $M times.o^square.filled N$], [solidification $limits(lim)_(arrow.l.long_i) R[S_i]$ of the free condensed $R$-module on $S = limits(lim)_(arrow.l.long_i) S_i$, and the solid tensor product; #note-ref(<p5-note-condensed>, [Extended Note 5])],
)
