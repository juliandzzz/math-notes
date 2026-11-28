#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 8 --- Functional Analysis])

#solution(<co4-u4-exer-norms>)[
  (a) For every $t$, $abs(f(t)) <= norm(f)_infinity$; integrating over $[0,1]$
  gives $norm(f)_1 <= norm(f)_infinity$.

  (b) For $f_n (t) = t^n$ one has $norm(f_n)_infinity = 1$ and
  $
    norm(f_n)_1 = integral_0^1 t^n dif t = 1\/(n+1).
  $
  If $norm(f)_infinity <= C norm(f)_1$ held for all $f$, then
  $1 <= C\/(n+1)$, that is $C >= n+1$, for every $n$, which no fixed $C$
  satisfies. So no such $C$ exists.

  (c) By (a) and (b) the two norms are inequivalent, and the identity map
  $
    op("id") : (C[0,1], norm(dot)_infinity) -> (C[0,1], norm(dot)_1)
  $
  is bounded and bijective. Its inverse is not bounded, because
  $norm(f_n)_infinity \/ norm(f_n)_1 = n+1 -> infinity$.
  The space $(C[0,1], norm(dot)_infinity)$ is complete: a uniform limit of
  continuous functions is continuous. The space $(C[0,1], norm(dot)_1)$ is not
  complete; the functions $h_n$ of @co4-u4-ex-inverse-map are $norm(dot)_1$-Cauchy
  with no continuous limit. Thus the hypothesis of the inverse mapping theorem
  fails for the codomain.
]

#solution(<co4-u4-exer-projection>)[
  Write $P f = a + b x$. The orthogonality conditions
  $f - P f perp 1$ and $f - P f perp x$ give the normal equations
  $
    a + b\/2 = integral_0^1 f, quad a\/2 + b\/3 = integral_0^1 t f(t) dif t.
  $
  The Gram determinant is $1\/3 - 1\/4 = 1\/12$, so
  $
    a &= 4 integral_0^1 f - 6 integral_0^1 t f(t) dif t, \
    b &= -6 integral_0^1 f + 12 integral_0^1 t f(t) dif t.
  $
  Equivalently $P$ has the symmetric kernel
  $k(x, t) = 4 - 6 t - 6 x + 12 x t$, that is,
  $
    (P f)(x) = integral_0^1 k(x, t) f(t) dif t.
  $

  If $f(x) = a + b x$ already lies in $M$, then
  $
    integral_0^1 f = a + b\/2, quad integral_0^1 t f(t) dif t = a\/2 + b\/3,
  $
  and substitution gives $P f = a + b x = f$; hence $P^2 = P$. Since $k$ is real
  and symmetric in $x, t$,
  $
    lr(chevron.l  P f, g  chevron.r) = lr(chevron.l  f, P g  chevron.r),
  $
  so $P^* = P$. Finally $P$ is the orthogonal projection onto the nonzero closed
  subspace $M$, so @co4-u4-thm-projection gives $norm(P) <= 1$, while $P f = f$
  for nonzero $f in M$ gives $norm(P) >= 1$.
]

#solution(<co4-u4-exer-hb-distance>)[
  Put $N = M + K x$ and define $g(m + t x) = t d$ for $m in M$ and $t in K$. This is well
  defined: if $m + t x = m' + t' x$ with $t != t'$, then $x = (m - m')\/(t' - t) in M$,
  contrary to hypothesis; hence the representation $m + t x$ is unique and $g$ is
  $K$-linear on $N$. For $t != 0$, since $-m\/t in M$, we obtain
  $
    norm(m + t x) = abs(t) norm(x - (-m/t)) >= abs(t) d = abs(g(m + t x)),
  $
  while for $t = 0$, $abs(g(m)) = 0 <= norm(m)$. Hence $abs(g(n)) <= norm(n)$ for all
  $n in N$, so $g in N^*$ with $norm(g) <= 1$. On the other
  hand, for every $m in M$ the vector $n = x - m$ lies in $N$ and $g(n) = d$, so
  $norm(g) >= d \/ norm(x - m)$.
  For every $epsilon > 0$, choose $m in M$ with $norm(x - m) < d + epsilon$; then $norm(g) >= d \/ (d + epsilon)$, and letting $epsilon -> 0$ gives $norm(g) >= 1$.
  Therefore $norm(g) = 1$. By @co4-u4-cor-norming(a) there is $F in X^*$ with
  $F|_N = g$ and $norm(F) = norm(g) = 1$; in particular $F|_M = 0$ and
  $F(x) = d$.
]