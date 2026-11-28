#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Extremal Combinatorics])

#solution(<dm-e-exer-lym>)[
  If $|A|=j<=k<=floor(n/2)$, the binomial coefficients are nondecreasing
  through rank $k$: for $j<k$,
  $ binom(n,j+1)/binom(n,j)=(n-j)/(j+1)>=1. $
  Therefore $binom(n,|A|)<=binom(n,k)$ for every $A in cal(F)$. Each LYM
  summand is at least $1/binom(n,k)$, so the LYM inequality gives
  $
    |cal(F)|/binom(n,k)
    &<= sum_(A in cal(F)) 1/binom(n,|A|) \
    &<= 1,
  $
  hence $|cal(F)|<=binom(n,k)$. The family of all $k$-subsets is an
  antichain of that size, so equality is attained.
]

#solution(<dm-e-exer-mantel>)[
  Mantel's theorem gives
  $ "ex"(17,K_3)=floor(17^2/4)=floor(289/4)=72. $
  The complete bipartite graph $K_(8,9)$ is triangle-free and has
  $8 dot 9=72$ edges, so it attains the maximum. Each of its eight vertices
  in the first part has degree $9$, and each of its nine vertices in the
  second part has degree $8$.
]