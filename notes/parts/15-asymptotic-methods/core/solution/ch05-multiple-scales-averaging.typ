#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Multiple scales and averaging

#solution(<am15-u5-exer-secular>)[
  Solving with zero initial data gives $z(t)=(epsilon/2)(sin(t)-t cos(t))$. The secular part is $-(epsilon/2)t cos(t)$, whose envelope becomes order one on the scale $t=O(epsilon^(-1))$.
]

#solution(<am15-u5-exer-cubic>)[
  With $x_0=r(T)cos(theta)$ and $theta=t_0+phi(T)$, the resonant coefficients in the order-$epsilon$ equation are $2r'$ multiplying $sin(theta)$ and $2r phi'-3r^3/4$ multiplying $cos(theta)$. Their vanishing gives $r'=0$ and, for $r>0$, $phi'=3r^2/8$. For $r(0)=a>0$, the order-$epsilon$ coefficient in the fast-time frequency is $3a^2/8$.
]

#solution(<am15-u5-exer-hypotheses>)[
  Averaging $F(z,t)=1+z cos(t)$ over one period gives the averaged equation $z_"avg"'=epsilon$, with solution $z_"avg"(t)=z_0+epsilon t$. For $|z_0|<=Z$ and $0<=t<=T_0/epsilon$, the averaged trajectory satisfies $|z_"avg"(t)|<=Z+T_0$. The exact equation has integrating-factor formula:
  $
    z(t)=e^(epsilon sin(t))(z_0+epsilon integral_0^t e^(-epsilon sin(s))dif s).
  $
  For $epsilon<=1$ it obeys $|z(t)|<=e(Z+e T_0)$. Choose a compact interval strictly containing both bounds; there $F$ and its first derivatives are bounded, and the averaging theorem applies for the fixed $T_0$.
]

#solution(<am15-u5-exer-regime>)[
  The time $t=epsilon^(-3/2)$ has slow time $T=epsilon t=epsilon^(-1/2)$, which is not bounded as $epsilon->0$; the stated theorem only covers fixed $T_0$. If the Duffing frequency has expansion $1+c_1epsilon+c_2epsilon^2+O(epsilon^3)$, omitting $c_2epsilon^2$ creates a phase shift of order $epsilon^2t=epsilon^(1/2)$. That tends to zero formally, but the fixed-slow-time theorem does not establish uniform control on this growing interval; a longer-time phase estimate is needed. For an $O(epsilon)$ phase error at that time, include the second-order frequency correction and control its remainder.
]
