// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 3 --- Noetherian Rings, Modules, and Nakayama])

#solution(<ag-c3-exer-acc>)[
  If every submodule of $M$ is finitely generated and
  $M_1 subset.eq M_2 subset.eq dots$ is an ascending chain, its union $U$ is
  a submodule. Choose finitely many generators of $U$; they all lie in one
  chain term $M_N$, so $U=M_N$ and the chain stabilizes.

  Conversely, suppose every ascending chain stabilizes. If some submodule $N$
  were not finitely generated, choose $x_1 in N$ and then recursively choose
  $x_(r+1) in N$ outside the span of $x_1,dots,x_r$. This gives a strictly
  ascending chain of finitely generated submodules, a contradiction. For a
  ring viewed as a module over itself, submodules are exactly ideals, so the
  same equivalence is the ideal version of the Noetherian condition.
]

#solution(<ag-c3-exer-hilbert-many>)[
  Starting with Noetherian $R$, apply the one-variable Hilbert basis theorem
  successively to obtain that each
  $R[x_1,dots,x_j]$ is Noetherian for finite $j$. The induction begins at
  $R$ and the $j$th step applies the theorem to the Noetherian coefficient ring
  $R[x_1,dots,x_(j-1)]$.

  In $k[x_1,x_2,dots]$, the ideals
  $ (x_1) subset.neq (x_1,x_2) subset.neq (x_1,x_2,x_3) subset.neq dots $
  form a strictly ascending chain: $x_(r+1)$ is not a polynomial combination
  of $x_1,dots,x_r$, since distinct monomials are linearly independent over
  $k$. The ascending-chain criterion therefore shows that this infinite-variable
  polynomial ring is not Noetherian.
]

#solution(<ag-c3-exer-nakayama-generators>)[
  Let $N=R x_1 + dots + R x_n$. The images of the $x_i$ span
  $M/m M$, because a basis spans; hence $M=N+m M$. The quotient $M/N$ is
  finitely generated and satisfies
  $M/N=m(M/N)$. Nakayama's lemma for the local ring $(R,m)$ gives
  $M/N=0$, so $M=N$.

  This uses only that $R$ is local, $M$ is finitely generated, and the classes
  of the $x_i$ span the residue vector space. No ascending-chain condition or
  Noetherian hypothesis is involved.
]