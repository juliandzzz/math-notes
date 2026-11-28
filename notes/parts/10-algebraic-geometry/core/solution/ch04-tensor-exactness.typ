// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 4 --- Tensor Products, Exactness, and Flatness])

#solution(<ag-c4-ex-foundational>)[
  The balanced bilinear map $M times R -> M$, $(m,r) mapsto r m$, induces by
  the tensor universal property a unique homomorphism
  $F:M times.o_R R -> M$ with $F(m times.o r)=r m$. Define
  $G:M->M times.o_R R$ by $G(m)=m times.o 1$. Then
  $F(G(m))=m$, and on pure tensors
  $G(F(m times.o r))=(r m) times.o 1=m times.o r$ by the balancing relation.
  Pure tensors generate, so $F$ and $G$ are inverse isomorphisms.
]

#solution(<ag-c4-ex-cyclic>)[
  Tensor the presentation whose first map is multiplication by $4$,
  $ZZ -> ZZ -> ZZ slash 4 ZZ -> 0$, with $ZZ slash 6 ZZ$. Right-exactness gives
  $
    ZZ slash 6 ZZ & -> ZZ slash 6 ZZ \
    & -> (ZZ slash 4 ZZ) times.o_(ZZ) (ZZ slash 6 ZZ) -> 0;
  $
  the first induced map is
  multiplication by $4$.
  Multiplication by $4$ on $ZZ/6ZZ$ has image
  ${0,2,4} tilde.equiv ZZ/3ZZ$ and kernel ${0,3} tilde.equiv ZZ/2ZZ$. Its cokernel
  is therefore $ZZ/2ZZ$, so the tensor product is $ZZ/2ZZ$. Only the cokernel
  determines the tensor product; the nonzero kernel records the failure of
  left-exactness.
]