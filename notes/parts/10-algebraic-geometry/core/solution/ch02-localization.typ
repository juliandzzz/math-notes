// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 2 --- Localization and Local Rings])

#solution(<ag-c2-exer-frac-universal>)[
  Let $K=S^(-1)R$ with $S=R without {0}$. If $i:R->F$ is an injective unital
  map to a field, then $i(s) != 0$ for every $s in S$, hence $i(s)$ is a unit.
  The universal property gives the unique extension
  $overline(i):K->F$, $r slash s mapsto i(r)i(s)^(-1)$.

  Given two fraction fields $F,F'$ with their embeddings of $R$, the universal
  property gives extensions $F->F'$ and $F'->F$. Each composite extends the
  given embedding of $R$ into its target. By uniqueness it is the identity, so
  the extensions are inverse isomorphisms. The same uniqueness proves that the
  isomorphism fixing $R$ is unique.
]

#solution(<ag-c2-exer-prime-correspondence>)[
  The primes of $ZZ$ disjoint from $S={2^n:n>=0}$ are $(0)$ and $(p)$ for
  odd prime integers $p$. By prime correspondence, the primes of
  $ZZ[1/2]$ are $(0)$ and the extended ideals $(p)ZZ[1/2]$ for odd $p$.
  Each nonzero such prime is maximal because its quotient is $FF_p$; $(0)$ is
  not maximal because $ZZ[1/2]$ is not a field. The ideal $(2)$ disappears:
  it meets $S$ since $2 in (2) inter S$, and its generator becomes a unit.
]

#solution(<ag-c2-exer-nilpotent-local>)[
  Write a class as $a+b t+c t^2$ in $R=k[t]/(t^3)$. It is a unit exactly when
  $a != 0$. If $a=0$, the class is nilpotent and cannot be a unit. If
  $a != 0$, factor out $a$ and use
  $(1+u)^(-1)=1-u+u^2$ for the nilpotent
  $u=(b/a)t+(c/a)t^2$; terms of degree at least $3$ vanish. Thus the
  nonunits are exactly the ideal $(t)$, the unique maximal ideal. The residue
  field is $R/(t) tilde.equiv k$, and $t != 0$ while $t^3=0$. Hence $R$ is local but
  not a domain.
]