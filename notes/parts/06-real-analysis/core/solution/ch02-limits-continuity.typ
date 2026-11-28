// Selected answers accompany the Core exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-u02-ex-powers>)[
  The pointwise limit is $f(x)=0$ on $[0,1)$ and $f(1)=1$. For every $n$,
  $sup_(x in [0,1])|x^n-f(x)|=1$: values approach $1$ as $x$ approaches $1$
  from below, while $f(x)=0$ there. On $[0,r]$ with $r<1$, the limit is $0$
  everywhere and $sup_(x in [0,r])x^n=r^n->0$, so convergence is uniform.
]
