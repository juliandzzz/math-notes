#import "/notes/common/template.typ": solution

#solution(<ps-xa-ex-1>)[At $0$, the orbit alternates $0,1,0,1,dots$, so for $n=2r$,
$ A_(2r)f(0)=A_(2r)f(1)=(a+b)/2. $
For $n=2r+1$,
$ A_(2r+1)f(0)=((r+1)a+r b)/(2r+1), quad A_(2r+1)f(1)=(r a+(r+1)b)/(2r+1). $
Invariance under swapping the two points restricts the fixed subspace to constant functions, so the orthogonal projection sends $f$ to its mean $(a+b)/2$; both subsequences converge to that projection, matching the mean ergodic limit.]

#solution(<ps-xa-ex-2>)[For a Bernoulli$(1/3)$ variable,
$ Lambda(theta)=ln((2+e^theta)/3), quad Lambda'(theta)=e^theta/(2+e^theta). $
The equation $Lambda'(theta)=1/2$ gives $e^theta=2$, hence $theta=ln 2$. The Legendre value is
$ I(1/2)=theta/2-Lambda(theta)=1/2 ln 2-ln(4/3)=1/2 ln(9/8). $
Substituting this optimizing $theta$ into the Chernoff estimate yields
$ PP(overline(X)_n>=1/2)<=exp(-n I(1/2))=(8/9)^(n/2). $]

#solution(<ps-xa-ex-4>)[The stochastic convolution has independent centered Gaussian coordinates in the eigenbasis, and the variance of its $j$th coordinate is
$ q_j integral_0^t e^(-2 lambda_(j)(t-r)) d r = cases(q_j (1-e^(-2 lambda_j t))/(2 lambda_j) & "if" lambda_j>0, q_j t & "if" lambda_j=0). $
Parseval and monotone convergence give
$ EE[norm(U_t)_H^2]=sum_j q_j (1-e^(-2 lambda_j t))/(2 lambda_j), $
with the summand interpreted as $q_j t$ at $lambda_j=0$. Since each term is at most $t q_j$, finiteness for every finite $t$ follows from the trace-class condition:
$
  sum_j q_j<infinity.
$
That condition is sufficient rather than necessary: because positive eigenvalues damp high-frequency modes in the denominator, weaker decay (or even no decay) of $q_j$ can keep the series finite for $t > 0$. For an explicit witness, enumerate the real orthonormal Fourier basis $(e_j)_(j >= 0)$ on the one-dimensional torus $TT^1 = RR slash (2 pi ZZ)$: the constant mode has $lambda_0 = 0$, and each integer frequency $k >= 1$ supplies a sine--cosine pair with $lambda_(2k-1) = lambda_(2k) = k^2$ (so $lambda_j asymp j^2$). Taking $q_j = 1$ ($Q = I$) makes $sum_j q_j$ diverge, yet for every $t > 0$,
$ EE[norm(U_t)_H^2] = t + sum_(k=1)^infinity (1 - e^(-2 k^2 t)) / k^2 <= t + sum_(k=1)^infinity 1 / k^2 = t + pi^2 / 6 < infinity. $
Here the mild stochastic convolution $integral_0^t S(t-r) d W_r$ is well-defined in $L^2(Omega; H)$, while the driving noise $W$ itself is not $H$-valued and must be interpreted as a cylindrical Wiener process (@ps-xa-def-cylindrical-wiener, @ps-xa-def-hilbert-ito).]