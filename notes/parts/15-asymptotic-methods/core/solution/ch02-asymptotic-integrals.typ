#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Asymptotic integrals

#solution(<am15-u2-exer-endpoint>)[
  Splitting the integral and evaluating each elementary term gives
  $ integral_0^1 e^(-lambda x)(1+x)dif x
  =(1-e^(-lambda))/lambda+(1-(lambda+1)e^(-lambda))/lambda^2
  =1/lambda+1/lambda^2+O(e^(-lambda)/lambda). $
  Its leading order is $lambda^(-1)$, whereas the interior Gaussian example has order $lambda^(-1/2)$ because its concentration width is $lambda^(-1/2)$ rather than $lambda^(-1)$.
]

#solution(<am15-u2-exer-two-stationary>)[
  The critical points solve $phi'(x) = x^2 - 1 = 0$, so they are $x = -1, 1$. Their phase and curvature data are
  $ phi(-1) = 2/3, quad phi''(-1) = -2, quad phi(1) = -2/3, quad phi''(1) = 2. $
  The leading sum is therefore
  $ sqrt(pi/lambda) (a(-1) e^(i(2 lambda/3 - pi/4)) + a(1) e^(i(-2 lambda/3 + pi/4))) + O(lambda^(-3/2)). $
  The two terms have equal order $lambda^(-1/2)$ but a $lambda$-dependent relative phase, so they may reinforce or cancel as $lambda$ varies. Taking an admissible cutoff $a in C_c^infinity (RR)$ with $a(-1) = a(1) = 1$ (for example, $a equiv 1$ on $[-3/2, 3/2]$) combines the leading sum into
  $ 2 sqrt(pi/lambda) cos(2 lambda/3 - pi/4) + O(lambda^(-3/2)). $
  Whenever $2 lambda/3 - pi/4 = pi/2 + k pi$ ($k in ZZ$), the leading $lambda^(-1/2)$ term vanishes identically, and the next-order $O(lambda^(-3/2))$ remainder estimate governs the size of the integral.
]

#solution(<am15-u2-exer-contour>)[
  The function $e^(-z^2)$ has no finite singularities, so a finite contour deformation does not cross a pole; one must still choose the connecting arcs so that their integrals vanish, which depends on the sectors where $Re(z^2)>0$. The function $1/(1+z^2)$ has simple poles at $z=plus.minus i$; a deformation that crosses either pole changes the integral by a residue and is not an equality of the original contour integrals. Any deformation to infinity also requires a separate decay estimate on its connecting pieces.
]
