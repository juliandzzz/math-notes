#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== WKB and turning points

#solution(<am15-u6-exer-transport>)[
  Differentiation gives
  $ h^2 psi'' + q psi=e^(i S/h)((q-(S')^2)A+i h(2 S' A'+S'' A)+h^2 A''). $
  The successive formal equations are $S'^2=q$ and $2 S' A'+S'' A=0$, equivalently $(A^2 S')'=0$. In an allowed interval $q>0$, choosing $S'=plus.minus sqrt(q)$ gives $A=C q^(-1/4)$ and oscillatory waves. This is formal matching of powers of $h$ unless a separate remainder theorem is invoked.
]

#solution(<am15-u6-exer-scaling>)[
  For $z=-kappa^(1/3) * (x-x_t)/h^(2/3)$, the chain rule gives $d^2/d x^2=kappa^(2/3) h^(-4/3) d^2/d z^2$ and $kappa * (x-x_t)=-kappa^(2/3) h^(2/3) z$. Both terms in the equation have the common factor $kappa^(2/3) h^(2/3)$, leaving $psi''(z)-z psi(z)=0$. The balance requires $x-x_t=O(h^(2/3))$.
]

#solution(<am15-u6-exer-factor>)[
  The decaying Airy asymptotic has coefficient $1/(2 sqrt(pi))$, while the oscillatory asymptotic has coefficient $1/sqrt(pi)$, so its allowed-side amplitude is twice the forbidden-side decaying amplitude. The growing Airy branch is an independent solution and has a cosine-type oscillatory continuation; it is not obtained by assigning the decaying branch's sine formula to both independent solutions.
]

#solution(<am15-u6-exer-regime>)[
  For $q(x)=x$ and $x != 0$, the diagnostic is $h/|x|^(3/2)$. It is of order one for $|x|$ comparable to $h^(2/3)$, precisely the Airy turning-point scale. The outer WKB amplitude $|x|^(-1/4)$ diverges at $x=0$, whereas the Airy solutions are smooth there.
]
