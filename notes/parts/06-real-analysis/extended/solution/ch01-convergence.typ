// Selected answers accompany the Extended Note exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-extA-ex-egorov>)[
  Set $r=min(delta/2,1/2)$ and choose $E=[1-r,1]$. Then $mu(E)=r<delta$.
  On the complement $[0,1-r)$, $0<=x^n<=(1-r)^n->0$ uniformly. For $f_n (x)=x^n$,
  the points of large error concentrate near the right endpoint $1$, so excising
  one fixed neighborhood $E$ controls all tolerances $1/m$ simultaneously; by contrast,
  Egorov's general proof (@ra-extA-thm-egorov) handles arbitrary spaces without a
  single accumulation boundary by choosing a separate tail index $k_m$ for each
  threshold $1/m$ ($mu(A_(m,k_m)) < delta 2^(-m-1)$) and taking the countable union
  $N union union.big_(m=1)^infinity A_(m,k_m)$ of small bad sets.
]
