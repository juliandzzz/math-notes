// Selected answers accompany the Core exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-u04-ex-estimate>)[
  The inequality $f_n (x)<=f(x)+M$ and $f(x)<=f_n (x)+M$, where
  $M=sup_x|f_n (x)-f(x)|$, bounds upper and lower sums, and hence the integrals,
  by the same constant shift. Equivalently, the integral triangle inequality
  gives
  $
    |integral(f_n-f)|<=integral|f_n-f|<=(b-a)M.
  $
]
