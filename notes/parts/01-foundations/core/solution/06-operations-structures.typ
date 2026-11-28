#import "/notes/common/template.typ": appendix-section, solution
#import "/notes/common/tables.typ": data-table

#appendix-section([Chapter 6 --- Operations and Algebraic Structures])

#solution(<co6-exer-max-table>)[
  The table is
  #data-table(
    (
      ([$0$], [$0$], [$1$], [$2$]),
      ([$1$], [$1$], [$1$], [$2$]),
      ([$2$], [$2$], [$2$], [$2$]),
    ),
    columns: 4,
    align: center,
    header: ([$"max"$], [$0$], [$1$], [$2$]),
  )
  Maximum is commutative because $max(a,b)=max(b,a)$, and it is idempotent because $max(a,a)=a$. It is associative: both $max(max(a,b),c)$ and $max(a,max(b,c))$ are the largest of the same three values. The element $0$ is an identity on $A$, since $max(0,a)=a=max(a,0)$ for $a in {0,1,2}$.
]

#solution(<co6-exer-two-sided-inverse>)[
  Associativity and the identity law give
  $
    b
 &= b star e \
    &= b star (a star c) \
    &= (b star a) star c \
    &= e star c \
    &= c.
$
  Thus any left inverse and right inverse of the same element agree.
]

#solution(<co6-exer-even-subgroup>)[
  The set $2 ZZ$ is nonempty because $0=2 dot 0$ belongs to it. If $a=2 m$ and $b=2 n$ belong to $2 ZZ$, then $a+b^(-1)=a-b=2(m-n)$ also belongs to $2 ZZ$. The subgroup criterion therefore gives $2 ZZ<=ZZ$.
]

#solution(<co6-exer-reduction-kernel>)[
  Each element of $ZZ slash n ZZ$ is a class $[a]$, which equals $q_n (a)$, so $q_n$ is surjective. Its kernel consists of the integers $a$ for which $q_n (a)=[0]$. By the definition of the equivalence classes, this is exactly the condition that $a-0$ is divisible by $n$, so $"ker"(q_n)=n ZZ$. Since $n>1$, the nonzero integer $n$ and $0$ are distinct but both map to $[0]$; hence $q_n$ is not injective.
]