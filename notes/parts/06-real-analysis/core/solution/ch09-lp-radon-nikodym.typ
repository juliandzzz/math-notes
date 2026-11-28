// Selected answers accompany the Core exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-u07-ex-holder-prob>)[
  Apply H#("\u{00F6}")lder with conjugate exponents $p$ and $q$, taking the second function
  to be the constant $1$. Its $L^q$ norm is
  $
    (integral 1^q dif mu)^(1/q)=mu(Omega)^(1/q)=1;
  $
  for $p=1$, use $norm(1)_infinity=1$. Therefore
  $
    integral |f| dif mu<=norm(f)_p.
  $
]