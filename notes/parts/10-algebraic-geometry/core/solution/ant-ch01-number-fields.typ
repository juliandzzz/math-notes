// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 9 --- Number Fields and Algebraic Integers])

#solution(<ant1-ex-quadratic-trace>)[
  In the ordered basis $(1, sqrt(d))$, multiplication by $alpha=a+b sqrt(d)$ has columns given by
  $alpha dot 1 = a+b sqrt(d)$ and $alpha dot sqrt(d) = b d+a sqrt(d)$, so its matrix is
  $ mat(a, b d; b, a). $
  Its trace is $2a$ and its determinant is $a^2-d b^2$. For a change of basis matrix $P$, the new matrix is
  $P^(-1) M P$, which is similar to $M$; trace and determinant are invariant under similarity. Thus these answers do not depend on the chosen $QQ$-basis.
]

#solution(<ant1-ex-transitivity>)[
  Let $c_0, dots, c_(r-1) in B$ give a monic equation
  $ x^r+c_(r-1)x^(r-1)+dots+c_1 x+c_0=0. $
  Then $B[x]$ is generated as a $B$-module by $1,x,dots,x^(r-1)$. If
  $b_1,dots,b_m$ generate $B$ as an $A$-module, the finitely many products
  $b_i x^j$ ($1<=i<=m$, $0<=j<r$) generate $B[x]$ as an $A$-module.
  Thus $B[x]$ is a finite $A$-module containing $1$ and stable under
  multiplication by $x$. The determinant trick applied to multiplication by
  $x$ on this finite module gives a monic polynomial in $A[X]$ that
  annihilates $1$, so $x$ is integral over $A$.

  This direct argument needs no Noetherian hypothesis: it applies the
  finite-module criterion to $B[x]$ itself. Noetherianity is needed only for
  the alternative route that observes $A[x]$ is an $A$-submodule of the finite
  $A$-module $B[x]$ and then infers that this submodule is finitely generated.
]