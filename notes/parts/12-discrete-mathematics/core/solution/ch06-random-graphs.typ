#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 6 --- Random Graphs and Thresholds])

#solution(<dm-rg-exer-subgraphs>)[
  For a path $P_4$ on four vertices, the whole path has density $3/4$ and its
  densest proper subgraph is a two-edge path of density $2/3$. Thus
  $m(P_4)=3/4$ and its appearance threshold is $n^(-4/3)$. For a triangle,
  the whole graph has density $3/3=1$, while every proper subgraph with an
  edge has density at most $2/3$; hence $m(K_3)=1$ and the threshold is
  $n^(-1)$. For $K_4$, the whole graph has density $6/4=3/2$; subgraphs on
  at most three vertices have density at most $1$, and a subgraph on four
  vertices has at most six edges. Hence $m(K_4)=3/2$ and the threshold is
  $n^(-2/3)$. These exponents follow from the fixed-subgraph threshold
  theorem $n^(-1/m(H))$.
]

#solution(<dm-rg-exer-isolates>)[
  Let $I_v$ indicate that vertex $v$ is isolated. Its $n-1$ incident edges
  must all be absent, so $E I_v=(1-p)^(n-1)$. Summing the indicators gives
  $ E I=n(1-p)^(n-1). $

  For fixed $c$ and $p=(log n+c)/n$, we have $p->0$ and
  $n p^2->0$. Using $log(1-p)=-p+O(p^2)$,
  $ log E I=log n+(n-1)log(1-p)
    =log n-(n-1)p+O(n p^2)->-c. $
  Therefore $E I->e^(-c)$.

  If $E I->0$, Markov's inequality gives
  $ P(I >= 1) <= E I -> 0 , $
  so with high probability there is no isolated vertex.
  A divergent mean alone is not a lower-tail guarantee: let $Y_n=n$ with
  probability $1/sqrt(n)$ and $Y_n=0$ otherwise. Then
  $
    E Y_n = sqrt(n) -> infinity quad "but" quad P(Y_n > 0) = 1/sqrt(n) -> 0 .
  $
  A second-moment or other dependence estimate is needed to infer existence from a large mean.

  In $G(n, p)$ itself, this pair dependence comes directly from the single shared potential edge $u v$: for distinct vertices $u != v$, both are isolated precisely when all $(n - 1) + (n - 1) - 1 = 2 n - 3$ distinct pairs incident to ${u, v}$ are absent, so
  $ P(I_u = I_v = 1) = (1 - p)^(2 n - 3) quad "and" quad E[I(I - 1)] = n (n - 1) (1 - p)^(2 n - 3) . $
  When $p = (log n + c_n) slash n$ with $c_n -> -infinity$, this yields $E[I(I - 1)] slash (E I)^2 = (1 - 1 slash n) slash (1 - p) -> 1$ and $E I -> infinity$, so the second-moment inequality forces $I >= 1$ whp. At fixed $c$, $E[I(I - 1)] -> e^(-2 c)$, which also explains why the naive $2$-set cut sum $binom(n, 2) (1 - p)^(2 (n - 2)) -> e^(-2 c) slash 2$ in the connectivity proof cannot rule out $2$-vertex components: it counts pairs ${u, v}$ with no edges to $[n] without {u, v}$, splitting according to whether the internal edge $u v$ is present or absent into genuine $K_2$ components (multiplying by $p$, which gives $binom(n, 2) p (1 - p)^(2 n - 4) = O((log n) slash n) -> 0$) and unordered pairs of isolated vertices (multiplying by $1 - p$, which gives $binom(n, 2) (1 - p)^(2 n - 3) = E[I(I - 1)] slash 2 -> e^(-2 c) slash 2$).
]