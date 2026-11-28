// Selected answers accompany the Extended Note exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-extC-ex-atom>)[
  The distribution function is $F(x)=0$ for $x<-1$, $F(x)=2(x+1)$ for
  $-1<=x<0$, and $F(x)=2(x+1)+3$ for $0<=x<1$, with the total mass $7$ for
  $x>=1$ if the measure is restricted to $[-1,1]$. Its derivative is $2$ on
  $(-1,0) union (0,1)$ and $0$ outside $[-1,1]$ almost everywhere; the atom
  contributes the jump of size $3$ at $0$. The decomposition is
  $ 2 lambda|_([-1,1])+3delta_0. $
]
