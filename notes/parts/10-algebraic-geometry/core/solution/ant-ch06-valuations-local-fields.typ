// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 12 --- Valuations and Local Fields])

#solution(<ant6-exer-hensel>)[
  For $f(X)=X^2-1$, the residues $a_0=1$ and $a_0=-1$ are roots modulo every odd prime $p$. The derivative is $f'(X)=2X$, so $f'(1)=2$ and $f'(-1)=-2$ are both nonzero modulo odd $p$. Hensel's simple-root lemma gives a unique root in each of the two residue classes in $ZZ_p$; since $1$ and $-1$ themselves are exact roots, these are the lifts. The derivative condition is what makes the root simple and ensures the stated uniqueness. At $p=2$ it fails, and the two residue classes coincide, so this argument does not apply.
]