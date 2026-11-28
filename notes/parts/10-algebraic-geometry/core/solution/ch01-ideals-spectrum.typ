// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

Solutions are given for the Core exercises marked with a filled diamond (#("\u{25C6}")) in each chapter.

#appendix-section([Chapter 1 --- Ideals, Prime Ideals, and the Spectrum])

#solution(<ag-c1-exer-integers>)[
  If $I$ is a nonzero ideal of $ZZ$, it contains a positive integer. Let $n$ be
  the least such integer. For any $a in I$, divide $a=q n+r$ with
  $0<=r<n$. Since $r=a-q n in I$, minimality forces $r=0$; hence $I=(n)$.
  The zero ideal is $(0)$. If $(m)=(n)$ for nonnegative $m,n$, each divides
  the other, so $m=n$ (including the case $m=n=0$).

  The quotient $ZZ/(n)$ is a domain exactly when $n=0$ or $n$ is a positive
  prime, and it is a field exactly when $n$ is a positive prime. Thus the prime
  ideals are $(0)$ and $(p)$ for prime integers $p$, while the maximal ideals
  are precisely $(p)$. Finally, the closure of a point $q$ in $upright("Spec")(ZZ)$ is
  $V(q)$. Since $V((0))=upright("Spec")(ZZ)$, the point $(0)$ is generic.
]

#solution(<ag-c1-exer-radicals>)[
  A prime containing $I$ also contains $sqrt(I)$: if $x^n in I$ for some $n >= 1$,
  primality implies that $x$ belongs to that prime. Since $I subset.eq sqrt(I)$,
  the primes containing $I$ and $sqrt(I)$ coincide, so $V(I)=V(sqrt(I))$.

  For any ideals $I,J$, membership gives
  $sqrt(I inter J)=sqrt(I) inter sqrt(J)$: $I inter J subset.eq I, J$ gives the
  forward inclusion, and conversely if $x^m in I$ and $x^n in J$, then
  $x^(m+n) in I inter J$ because ideals absorb ring multiplication.

  Since $I J subset.eq I inter J$, we have
  $sqrt(I J) subset.eq sqrt(I inter J)$. Conversely, if
  $x in sqrt(I) inter sqrt(J)$, choose $m,n>=1$ with $x^m in I$ and
  $x^n in J$. Then $x^(m+n)=x^m x^n in I J$, so
  $x in sqrt(I J)$. Combining the two inclusions proves
  $ sqrt(I J)=sqrt(I inter J)=sqrt(I) inter sqrt(J). $
]

#solution(<ag-c1-exer-nilpotent-spectrum>)[
  Every prime ideal contains each nilpotent element: if $x^n=0$ belongs to a
  prime $p$, repeated use of primality gives $x in p$. In
  $R=k[epsilon]/(epsilon^n)$, therefore, every prime contains $epsilon$.
  Modulo $(epsilon)$ the ring is $k$, whose only prime ideal is $(0)$, so the
  only prime of $R$ is $(epsilon)$. The spectrum is a one-point space. The
  class of $epsilon$ is nonzero for $n>=2$ but nilpotent, so the underlying
  topological space does not record all elements of the coordinate ring.
]
