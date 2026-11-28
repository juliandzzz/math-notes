// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 13 --- Prime Splitting in Number Fields])

#solution(<ant4-exer-index-condition>)[
  In $K=QQ(sqrt(5))$, let $alpha=sqrt(5)$ and $omega=(1+alpha)/2$. The integral basis is $(1,omega)$, and $alpha=2omega-1$, so $[O_K:ZZ[alpha]]=2$. Dedekind's polynomial criterion for $X^2-5$ therefore applies exactly at primes $ell != 2$.

  At $2$ that criterion for $alpha$ is unavailable. Instead use the integral generator $omega$, whose polynomial $X^2-X-1$ reduces modulo $2$ to the irreducible polynomial $X^2+X+1$. Thus $(2)$ remains prime and has norm $2^2$. At $3$, the criterion for $alpha$ applies: $X^2-5$ reduces to $X^2+1$, irreducible over $FF_3$, so $(3)$ remains prime with norm $3^2$. At $5$, it reduces to $X^2$, hence
  $ (5)=P^2, quad P=(5,sqrt(5)), $
  with $N(P)=5$. Thus $5$ ramifies. The field discriminant is $D_K=5$, so the discriminant criterion independently identifies $5$ as ramified and $2,3$ as unramified. In particular, the repeated factor at $5$ is justified by the index hypothesis, whereas the apparent repeated factor modulo $2$ for $X^2-5$ cannot be used because the index is divisible by $2$.
]