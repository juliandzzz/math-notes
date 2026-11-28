#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Note 2 --- The Lean Implementation and Advanced Formalization])
#solution(<ch09-exer-rfl>)[
  The answers depend on the reduction behavior of the definitions involved.

  - $2 + 2 = 4$ is definitional. Both sides are closed numerals, so the kernel
    evaluates the addition and the two sides have the same normal form; `rfl`
    is accepted.
  - $n + 0 = n$ is definitional. Lean's addition matches on its *second*
    argument, so $n + 0$ reduces to $n$ even when $n$ is a variable; `rfl` is
    accepted.
  - $0 + n = n$ is merely propositional. The second argument is the variable
    $n$, so the reduction of addition is stuck and `rfl` is rejected. A proof
    is `Nat.zero_add n`, or by induction:
    ```lean
    example (n : Nat) : 0 + n = n := by
      induction n with
      | zero => rfl
      | succ k ih => simp [ih]
    ```
  - $n + m = m + n$ is merely propositional; it is `Nat.add_comm n m`, and the
    proof is by induction on one of the arguments.
  - `xs.map id = xs` is merely propositional; it requires induction on the list,
    because `List.map` is stuck on a variable list:
    ```lean
    example (xs : List Nat) : xs.map id = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.map, ih]
    ```
  - `(fun x : Nat => x) = (fun y : Nat => y)` is definitional: the two terms
    differ only by the name of the bound variable, which is the alpha rule of
    definitional equality; `rfl` is accepted.

  The pair $n + 0 = n$ and $0 + n = n$ is the useful warning. "Definitional
  equality" is not a property of a mathematical identity but of the specific
  definitions and their reduction behavior; moving the same term to the other
  side of an operator can turn a definitional identity into one that needs
  induction.
]


#solution(<ch09-exer-omega>)[
  `omega` searches for proofs using linear `Nat` and `Int` arithmetic, including
  multiplication by numerals and some division and remainder by constants. It
  is not complete even for conjunctions of linear integer inequalities, and
  it does not implement general Presburger quantifier elimination. Introduce
  the universally quantified variables before calling it. Proofs it returns
  are ordinary terms checked by the kernel.

  - $forall n : NN, 2 dot n = n + n$ is inside: both sides are linear, and
    $2 dot n$ is multiplication by a numeral. `omega` proves it.
  - $forall n : NN, n dot n = n^2$ is outside: it contains a product of two
    variables and an exponentiation. `omega` is not required to succeed; in this
    case `ring` proves it, because it is a polynomial identity.
  - $forall n m : NN, n dot m = m dot n$ is outside for the same reason, even
    though it is true; it is `Nat.mul_comm`, proved by induction, not by
    Presburger reasoning.
  - $forall n : NN, n < n + 1$ is inside: it is linear. `omega` proves it.

  Presburger syntax forbids products of two variables. That restriction
  describes a decidable mathematical theory, not the guarantee of one Lean
  tactic: `omega` can fail inside that syntax as well, for example on the
  inconsistent linear integer constraints in the discussion of @adv06. The
  full first-order theory of $NN$ with multiplication is undecidable (@ch06-inc).
]
