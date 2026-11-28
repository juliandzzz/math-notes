#import "/notes/common/template.typ": solution

== Chapter 4 #("\u{00B7}") Fourier series

#solution(<cha-ex-coeff>)[Using $cos(4 pi x)=(e_2+e_(-2))/2$ and
$2 sin(2 pi x)=-i e_1+i e_(-1)$, the only nonzero coefficients are
$c_2=c_(-2)=1/2$, $c_1=-i$, and $c_(-1)=i$.]

#solution(<cha-ex-fejer>)[The Fej#("\u{00E9}")r means $sigma_N f=K_N*f$ are trigonometric polynomials. The normalization is
$
  integral_0^1 K_N (t) dif t &= 1.
$
This brings $f(x)$ inside the convolution integral, and positivity $K_N>=0$ replaces $|K_N (t)|$ by $K_N (t)$, so the error is bounded by
$
  integral_0^1 K_N (t)|f(x-t)-f(x)| dif t.
$
This bound uses no growing $L^1$ norm factor (unlike the sign-changing Dirichlet kernel). For $0 < delta < 1/2$, splitting $[0, 1]$ into the near set $[0, delta) union (1 - delta, 1]$ (where $1$-periodicity makes $f(x - t) = f(x + (1 - t))$ close to $f(x)$ near $t = 1$) and the far set $[delta, 1 - delta]$---equivalently integrating over $[-1/2, 1/2]$ and splitting at $|t| < delta$---bounds the near part by uniform continuity of $f$ and sends the far part uniformly to zero by the uniform decay of $K_N$ on $[delta, 1 - delta]$.]

#solution(<cha-ex-zeta4>)[Parseval and the coefficients of $x^2$ give
$ 1/80=integral_(-1/2)^(1/2)x^4 dif x=|c_0|^2+2sum_(k=1)^infinity|c_k|^2
=1/144+1/(2 pi^4)sum_(k=1)^infinity 1/k^4 . $
Therefore
$ sum_(k=1)^infinity 1/k^4=2 pi^4(1/80-1/144)=pi^4/90 . $
]