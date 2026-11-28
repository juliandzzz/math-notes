#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Resolvents, semigroups, and propagators

#solution(<de-extB-ex-scalar-resolvent>)[
  The difference quotient gives generator $A = -a I$, whose resolvent is $(lambda I - A)^(-1) = (lambda + a)^(-1) I$ on the full resolvent set $CC without {-a}$ over $CC$ and $RR without {-a}$ over $RR$ (for example, at $lambda = -a - 1$ the inverse is $-I$). For nonzero $x$, the Laplace integral converges precisely on the half-plane $Re(lambda) > -a$ (real $lambda > -a$ over $RR$), where
  $ integral_0^infinity e^(-lambda t) T(t)x dif t=x integral_0^infinity e^(-(lambda+a) t) dif t=x/(lambda+a), $
  matching the resolvent on its convergence domain.
]

#solution(<de-extB-ex-heat-resolvent>)[
  If $g$ has the eigenfunction expansion

  $
    g=sum_(n>=1)g_n e_n,
  $

  then
  $ v=sum_(n>=1) g_n/(lambda+mu_n) e_n, quad mu_n=kappa(n pi/L)^2. $
  For real $lambda>0$, Parseval gives $norm(v)_2 <= norm(g)_2 / (lambda+mu_1)$; the bound is sharp on the first mode. As $lambda$ approaches $-mu_n$, the $n$th multiplier has a pole, reflecting that $-mu_n$ is an eigenvalue of the generator and is outside its resolvent set.
]

#solution(<de-extB-ex-wave-forcing>)[
  Write $U_n=(u_n,u'_n)$, so $U'_n=M_n U_n+(0,F_n(t))$ with $M_n=mat(0,1;-omega_n^2,0)$ and $M_n^2=-omega_n^2 I$. Summing the even and odd terms in the exponential gives $e^(t M_n)=cos(omega_n t)I+(sin(omega_n t)/omega_n)M_n$. Take the first coordinate of the variation-of-constants formula with initial state $(a_n,b_n)$ to obtain
  $ u_(n)(t)=a_n cos(omega_n t)+b_n/omega_n sin(omega_n t)+integral_0^t sin(omega_(n)(t-s))/omega_n F_(n)(s)dif s. $
  The sine factor is the impulse response of the mode. It is the time-dependent coefficient in a spatial sine-mode decomposition of the retarded Dirichlet propagator; it is not a temporal Fourier mode. The full spatial kernel has finite propagation, as in the free-space cone formula of note A, but on the interval the kernel also accounts for the boundary reflections.
]
