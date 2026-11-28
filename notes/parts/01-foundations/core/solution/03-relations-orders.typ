#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Relations and Orders])
#solution(<co3-exer-relational-algebra>)[
  By definition, $c (S compose R)^"op" a <=> a (S compose R) c$, which means
  that there is some $b in B$ with $a R b$ and $b S c$. This is equivalent
  to the existence of $b$ with $c S^"op" b$ and $b R^"op" a$, which is
  exactly $c (R^"op" compose S^"op") a$. Since this equivalence holds for
  all $a,c$, the two relations are equal.

  For the left identity, $a (R compose Delta_A) b$ means that for some $a' in A$
  we have $a Delta_A a'$ and $a' R b$. The first condition forces $a=a'$,
  so this is equivalent to $a R b$. Conversely, if $a R b$, choose $a'=a$ to
  witness membership in the composition. Thus $R compose Delta_A=R$. Similarly,
  $a (Delta_B compose R) b$ means that for some $b' in B$, $a R b'$ and
  $b' Delta_B b$; the latter forces $b'=b$. Hence $Delta_B compose R=R$.
]

#solution(<co3-exer-modulo-n>)[
  Reflexivity follows from $n|0$. If $n|(a-b)$, then $n|-(a-b)=b-a$, so the
  relation is symmetric. If $n|(a-b)$ and $n|(b-c)$, then $n$ divides their
  sum $(a-b)+(b-c)=a-c$, proving transitivity.

  By the division algorithm, every integer has a unique remainder $r$ with
  $0<=r<n$, and two integers are related exactly when their remainders agree.
  Consequently the classes are $[0],[1],..., [n-1]$. They are pairwise
  distinct, because if $0<=r,s<n$ and $n|(r-s)$, then $|r-s|<n$ forces
  $r-s=0$, hence $r=s$. There are therefore exactly $n$ classes.
]

#solution(<co3-exer-quotient-map>)[
  The relation is an equivalence relation because equality is reflexive,
  symmetric, and transitive. The function $h$ respects it by definition, so the
  quotient universal property gives $overline(h):A / approx -> C$ with
  $overline(h)([a])=h(a)$. Its values lie in the range of $h$, so we may regard it as a
  map to that range. It is surjective: each element of the range is $h(a)$ for some
  $a$, and is therefore $overline(h)([a])$. It is injective: if
  $overline(h)([a])=overline(h)([b])$, then $h(a)=h(b)$, so $a approx b$ and
  $[a]=[b]$. Thus it is a bijection onto the range.
]

#solution(<co3-exer-bounds-divisors>)[
  The cover pairs in increasing order are $1-2$, $1-3$, $1-5$, $2-6$,
  $2-10$, $3-6$, $3-15$, $5-10$, $5-15$, $6-30$, $10-30$, and $15-30$.
  Indeed, $y$ covers $x$ exactly when $y/x$ is prime and both are in $D_30$.

  An element of $D_30$ is an upper bound of $S$ precisely when it is divisible
  by 2, 3, and 5. The only such element in $D_30$ is 30, so the set of upper bounds
  is ${30}$. A lower bound must divide all three pairwise coprime numbers
  2, 3, and 5; the only one is 1, so the set of lower bounds is ${1}$. Within
  $S$, no two distinct elements divide one another. Hence all three elements
  are minimal and maximal in $S$. No element of $S$ is below the other two,
  so $S$ has no least element; similarly, it has no greatest element.
]