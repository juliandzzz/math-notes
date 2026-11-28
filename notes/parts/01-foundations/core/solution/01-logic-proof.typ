#import "/notes/common/template.typ": appendix-section, solution
#import "/notes/common/tables.typ": data-table

#appendix-section([Chapter 1 --- Logic and Formal Language])

#solution(<co1-exer-truth-table>)[
  The rows $(A,B)=(0,0),(0,1),(1,0),(1,1)$ give the values of the three formulas:
  #data-table(
    (
      ([$0$], [$0$], [$1$], [$1$], [$0$]),
      ([$0$], [$1$], [$1$], [$0$], [$0$]),
      ([$1$], [$0$], [$1$], [$1$], [$0$]),
      ([$1$], [$1$], [$1$], [$1$], [$0$]),
    ),
    columns: 5,
    align: center,
    header: ([$A$], [$B$], [$A -> (B -> A)$], [$(A -> B) -> (B -> A)$], [$A and not A$]),
  )
  Thus $A -> (B -> A)$ is a tautology, $(A -> B) -> (B -> A)$ is contingent (satisfiable without being a tautology), and $A and not A$ is a contradiction. For the last question, evaluate both formulas for all four rows: their values are $1,1,1,0$. Therefore $not(A and B)$ and $not A or not B$ are logically equivalent.
]

#solution(<co1-exer-quantifier-negation>)[
  For every $a in D$, $P(a)$ is true or false. The statement $not(forall x P(x))$ denies that $P(a)$ is true for every $a$. This holds exactly when at least one $a$ makes $P(a)$ false, which is $exists x not P(x)$. Similarly, $not(exists x P(x))$ asserts that no $a$ makes $P(a)$ true. Equivalently, each $a$ makes $P(a)$ false, which is $forall x not P(x)$. The universal claim fails on one counterexample, whereas an existential claim fails only when every candidate fails; negation therefore exchanges the two quantifiers.
]

#solution(<co1-exer-quantifier-order>)[
  For each $x in {0,1}$, choose $y=x$. Then $R(x,y)$ holds, so $forall x exists y R(x,y)$ is true. The other formula asks for one fixed $y$ equal to every $x$. If $y=0$, the instance $x=1$ fails; if $y=1$, the instance $x=0$ fails. There is no such $y$, so $exists y forall x R(x,y)$ is false. The first quantifier pattern allows a different witness for each value of $x$; the second requires a single witness to work for all values.
]