// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section(
  [Chapter 5 --- Integral Dependence, Dimension, and Primary Decomposition],
)

#solution(<ag-c5-ex-foundational>)[
  If $b_1$ satisfies a monic equation of degree $3$, every power $b_1^q$ with
  $q>=3$ reduces to an $A$-linear combination of lower powers. Similarly,
  powers of $b_2$ reduce to degree at most $1$. Hence the six monomials
  $ 1,b_1,b_1^2,b_2,b_1b_2,b_1^2b_2 $
  span $A[b_1,b_2]$ as an $A$-module.

  If a monic equation
  $ (1/2)^n+c_(n-1)(1/2)^(n-1)+dots+c_0=0 $
  with integer coefficients held, multiplying by $2^n$ would give
  $1+2c_(n-1)+4c_(n-2)+dots+2^n c_0=0$. Reducing modulo $2$ gives
  $1=0$ in $ZZ/2ZZ$, impossible. Thus $1/2$ is not integral over $ZZ$.
]

#solution(<ag-c5-ex-acc>)[
  In the proof that an irreducible ideal is primary, we work in $C = A slash Q$ with $a b = 0$ and $a != 0$,
  and Noetherianity is used to make the ascending chain
  $ "ann"_C (b) subset.eq "ann"_C (b^2) subset.eq dots $
  stabilize at some $n >= 1$. Equality $"ann"_C (b^n) = "ann"_C (b^(2n))$ makes
  $(b^n) inter "ann"_C (b^n) = (0)$; irreducibility of $(0)$ then implies $(b^n) = (0)$ or
  $"ann"_C (b^n) = (0)$. If $b$ were not nilpotent, $(b^n) != (0)$ would force $"ann"_C (b^n) = (0)$,
  contradicting $0 != a in "ann"_C (b) subset.eq "ann"_C (b^n)$. Hence $b^n = 0$. Without stabilization,
  that proof does not establish primaryness.

  In the finite-decomposition proof, the ascending-chain condition is used a
  second time to choose a maximal proper ideal among those not expressible as a
  finite intersection of irreducible ideals. If it is reducible, its two
  strictly larger factors are not counterexamples by maximality, giving a
  contradiction. Without this maximal-counterexample argument, the proof does
  not establish a finite decomposition. These are limitations of the proofs;
  the failure of an argument alone is not a counterexample to either conclusion.
]