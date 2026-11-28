#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 2 --- Stochastic Processes])

#solution(<ps-u2-exer-stationary>)[
  Multiplication gives $(1/2,1/2)P=(1/2,1/2)$. Starting in state 0, the one-step probability of state 1 is the entry $P(0,1)=1/4$.
]

#solution(<ps-u2-exer-poisson>)[
  The event $T_1>t$ is exactly $N_t=0$, so $PP(T_1>t)=e^(-lambda t)$ for $t>=0$. Therefore $T_1$ has exponential distribution with rate $lambda$ and mean $1/lambda$. At rate $3$ and time $2$, $PP(N_2=0)=e^(-6)$.
]

#solution(<ps-u2-exer-generator>)[
  Write $pi=(p,1-p)$. The first coordinate of $pi Q=0$ is $-3p+2(1-p)=0$, hence $5p=2$. Thus $pi=(2/5,3/5)$, and its second coordinate equation is then also zero.
]

#solution(<ps-u2-exer-ito>)[
  Applying the Brownian It#("\u{00F4}") formula (@ps-u2-thm-ito) with $X_t = W_t$ ($b_s equiv 0$, $sigma_s equiv 1$, $W_0 = 0$) and $f(t, x) = x^2$ ($f_t = 0$, $f_x = 2x$, $f_(x x) = 2$) gives, up to indistinguishability,
  $ W_t^2 = 2 integral_0^t W_s d W_s + 1/2 integral_0^t 2 d s = 2 integral_0^t W_s d W_s + t. $
  Because $W$ is adapted with continuous paths, $H_s = 2 W_s$ is predictable, and Tonelli's theorem gives
  $ EE[integral_0^t W_s^2 d s] = integral_0^t EE[W_s^2] d s = integral_0^t s d s = t^2 / 2 < infinity, $
  so $EE[integral_0^t (2 W_s)^2 d s] = 2 t^2 < infinity$. By @ps-u2-thm-ito-integral and @ps-u2-thm-ito, the stochastic integral $2 integral_0^t W_s d W_s$ is therefore a true mean-zero square-integrable martingale (rather than merely a local martingale), whence $EE[integral_0^t W_s d W_s] = 0$ and $EE[W_t^2] = t$.
]