#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Regular and singular perturbations

#solution(<am15-u3-exer-riccati>)[
  The coefficient of $epsilon^2$ satisfies
  $ y'_2+y_2=2y_0y_1=2e^(-2t)(1-e^(-t)), quad y_2(0)=0. $
  Multiplication by $e^t$ and integration give $y_2=e^(-t)(1-e^(-t))^2$. This is the $epsilon^2$ coefficient in the exact geometric expansion. After the terms through $y_2$ the exact remainder is
  $ R_2=epsilon^3 e^(-t)(1-e^(-t))^3/(1-epsilon(1-e^(-t))), $
  hence $sup_(t>=0)|R_2|<=2epsilon^3$ for $0<=epsilon<=1/2$.
]

#solution(<am15-u3-exer-boundary>)[
  The outer expansion begins $t-epsilon$. With $tau=t/epsilon$, write $Y(tau)=y(epsilon tau)$. At leading order, $Y'_0+Y_0=0$ with $Y_0(0)=0$, so $Y_0=0$; the first nonzero inner term is $Y=epsilon Y_1+dots.c$, where
  $ Y'_1+Y_1=tau, quad Y_1(0)=0, quad Y_1=tau-1+e^(-tau). $
  Its large-$tau$ common part is $epsilon(tau-1)$, agreeing with the outer expansion at $t=epsilon tau$. Subtracting this overlap gives the composite
  $t-epsilon+epsilon e^(-t/epsilon)$, which is the exact solution. Thus this composite is not merely formal for this problem.
]

#solution(<am15-u3-exer-resonance>)[
  With $u_0=cos(t)$, the first correction has forcing $-3/4 cos(t)-1/4 cos(3t)$. The cosine solvability condition fails because the resonant coefficient is nonzero. Introducing the corrected phase with $omega=1+epsilon omega_1$ changes the resonant coefficient to $2omega_1-3/4$, so $omega_1=3/8$. A bounded correction is $u_1=(cos(3tau)-cos(tau))/32$. This coefficient matching alone does not prove a uniform error bound on $t=O(epsilon^(-1))$; a long-time stability or averaging estimate is additionally needed.
]
