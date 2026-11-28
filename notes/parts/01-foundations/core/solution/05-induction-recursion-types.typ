#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 5 --- Induction, Recursion and Types])

#solution(<co5-exer-odd-sums>)[
  The base case is $O_0=0=0^2$. Suppose $O_n=n^2$. Then
  $ O_(n+1)=O_n+2n+1=n^2+2n+1=(n+1)^2. $
  Induction proves the formula for every natural number.
]

#solution(<co5-exer-recursive-sequence>)[
  The recursion theorem applies with $A=NN$, $a=1$, and $g(n,x)=3x+2$, so exactly one sequence satisfies the equations. We prove the stated formula by induction. At $n=0$, $2 times 3^0-1=1=b_0$. If $b_n=2 times 3^n-1$, then
  $ b_(n+1)=3b_n+2=3(2 times 3^n-1)+2=2 times 3^(n+1)-1. $
  Thus the formula holds at every stage.
]

#solution(<co5-exer-list-length>)[
  Fix a list $m$ and induct on $l$. If $l="nil"$, then $"len"("nil"++m)="len"(m)=0+"len"(m)$. If $l="cons"(a,ell)$, the append and length equations give
  $ "len"("cons"(a,ell)++m)=1+"len"(ell++m). $
  By the induction hypothesis this is $1+("len"(ell)+"len"(m))$, which equals $(1+"len"(ell))+"len"(m)="len"("cons"(a,ell))+"len"(m)$. Both constructors have been handled, so structural induction proves the claim.
]

#solution(<co5-exer-sum-cases>)[
  The required function has type $(A+B) -> C$ and is specified by a function $f:A->C$ on the left case and $g:B->C$ on the right case. Its value at $"inl"(a)$ is $f(a)$, and its value at $"inr"(b)$ is $g(b)$; the tag determines which clause applies.

  For lists, take a motive $P:"List"(A)->"Type"$. The recursor has a value $p_0:P("nil")$ and a constructor case that, for every $a:A$, list $l$, and value $h:P(l)$, gives $p_c (a,l,h):P("cons"(a,l))$. It returns a value of type $P(l)$ for every list $l$. If $P$ is proposition-valued, this is list induction; if $P$ is data-valued, it defines a recursive function.
]