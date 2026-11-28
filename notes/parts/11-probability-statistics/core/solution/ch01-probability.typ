#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 1 --- Probability and Random Variables])

#solution(<ps-u1-ex-1>)[
  Accumulating the point masses gives $F_(X)(x)=0$ for $x < -1$, $1/4$ for $-1<=x<0$, $3/4$ for $0<=x<2$, and $1$ for $x>=2$. Directly,
  $ E[X]=(-1)(1/4)+0(1/2)+2(1/4)=1/4, $
  $ E[X^2]=1(1/4)+0+4(1/4)=5/4. $
  Hence
  $ op("Var")(X)=E[X^2]-(E[X])^2=5/4-1/16=19/16. $
  For $g(x)=x^2+1$, linearity gives $E[g(X)] = E[X^2] + 1 = 5/4 + 1 = 9/4$. Evaluating $g(X)$ directly gives
  $ E[g(X)]=(2)(1/4)+(1)(1/2)+(5)(1/4)=9/4, $
  and integrating against the discrete pushforward law via LOTUS yields the same sum:
  $ integral g dif P_X=(2)(1/4)+(1)(1/2)+(5)(1/4)=9/4. $
]

#solution(<ps-u1-ex-3>)[
  Because $Y=E[X|cal(G)]$ must be constant on the two atoms $A={1,2}$ and $B={3,4}$ (each of probability $1/2$), it takes their conditional means:
  $ E[X | A]=(1+2)/2=3/2 quad "and" quad E[X | B]=(3+4)/2=7/2. $
  Thus $Y$ equals $3/2$ on $A$ and $7/2$ on $B$. Checking the defining integral identity across the four events $emptyset,A,B,Omega$ of $cal(G)$: on $A$,
  $ integral_A Y dif P=(1/2)(3/2)=3/4=integral_A X dif P; $
  on $B$, both integrals equal $(1/2)(7/2)=7/4$; on $emptyset$, both give $0=0$; and additivity over the partition yields equality on $Omega$.
]

#solution(<ps-u1-ex-4>)[
  For each $n$, $P(X_n != 0)=op("Leb")([0,1/n])=1/n$ and $E[|X_n|]=1/n->0$, giving convergence to zero in $L^1$ and in probability, and hence in distribution.

  For every $u>0$, eventually $1/n<u$, so $1_([0,1/n])(u)=0$ for all large $n$; only at $u=0$ does the sequence remain one. Because that singleton has Lebesgue measure zero, $X_n->0$ almost surely.
]