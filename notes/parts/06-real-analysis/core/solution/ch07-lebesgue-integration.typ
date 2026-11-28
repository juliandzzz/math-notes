// Selected answers accompany the Core exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-u06-ex-zero>)[
  If $f=0$ a.e., each nonnegative simple $phi <= f$ vanishes outside a measurable
  null set, so $integral phi=0$. Taking the supremum gives $integral f=0$. Conversely,
  if $integral f=0$, then for every positive integer $k$,
  $
    0=integral f>=(1/k) mu({f>=1/k}),
  $
  so each set ${f>=1/k}$ is null. Their union is ${f>0}$; hence $f=0$ a.e.
]
