#import "/notes/common/template.typ": part-opening

#part-opening([Notation]) <de-sec-notation>

The tables collect the symbols used across the Core chapters of Part VIII. Each entry is introduced where it is first needed; this page is
a reference, not a definition.

#set text(size: 9.5pt)
#table(
  columns: (1.2fr, 3fr),
  inset: 4.5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning*]),
  [$dot(x) = F(t,x)$], [an autonomous or non-autonomous first-order system],
  [$C^(k)(I; RR^n)$], [functions on $I$ with continuous derivatives through order $k$],
  [$op("Lip")$, $L$], [local Lipschitz class and a Lipschitz constant],
  [$e^(t A)$], [the matrix exponential of a linear system],
  [$Phi_(t)(x)$], [the local flow of a vector field],
  [$omega(x)$, $alpha(x)$], [omega- and alpha-limit sets of an orbit],
  [$J F(a)$ or $D F(a)$], [the derivative (Jacobian) of a vector field at $a$],
  [$cal(L)(q, dot(q), t)$], [a Lagrangian],
  [$J[y]$], [a functional on an admissible class of curves],
  [$delta J$], [the first variation of a functional],
  [$H(p,q,t)$], [a Hamiltonian],
  [$nabla$], [the gradient; the Laplacian is defined by
  $
    Delta = sum_i partial_(x_i x_i)
  $
  ],
)

#v(0.8em, weak: true)

#table(
  columns: (1.2fr, 3fr),
  inset: 4.5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning*]),
  [$partial_t u$, $D u$, $D^2 u$], [time derivative, gradient, and Hessian],
  [$Delta u$], [the Laplacian $sum_i partial_(x_i x_i) u$; the elliptic operator is $-Delta$],
  [$alpha = (alpha_1, dots, alpha_n)$], [a multi-index; the associated derivative is
  $
    D^alpha = partial_(x_1)^(alpha_1) dots.c partial_(x_n)^(alpha_n)
  $
  ],
  [$C_c^(infinity)(Omega)$], [smooth functions with compact support in $Omega$],
  [$cal(D)'(Omega)$], [distributions on $Omega$],
  [$H^(s)(RR^n)$, $H_0^1(Omega)$], [Sobolev spaces; the subscript zero denotes closure of $C_c^infinity$],
  [$integral_Omega u v$], [the $L^2$ pairing, extended to distributions by duality],
  [$< u, phi >$], [the distributional pairing],
  [$G(x,y)$], [a Green function or fundamental solution],
  [$e^(t A)$, $S(t)$], [an evolution semigroup or propagator],
  [$cal(F)$, $hat(u)$], [the Fourier transform],
)
