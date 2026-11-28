#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 6 --- Formalization in Lean])
#solution(<ch09-exer-term-proof>)[
  The two proofs are

  ```lean
  theorem comp_term (P Q R : Prop) : (P -> Q) -> (Q -> R) -> P -> R :=
    fun f g p => g (f p)

  theorem comp_tactic (P Q R : Prop) : (P -> Q) -> (Q -> R) -> P -> R := by
    intro f g p
    exact g (f p)
  ```

  The term proof is a lambda that takes $f : P -> Q$, $g : Q -> R$, and
  $p : P$ and returns $g (f p)$; the tactic script introduces the same three
  variables and closes the goal with the same application, so it elaborates to
  the same term. Both are correct proofs, and the kernel checks both.

  The check `example : comp_term = comp_tactic := rfl` is *accepted*, but its
  acceptance must be interpreted correctly. The proposition
  $(P -> Q) -> (Q -> R) -> P -> R$ is a proposition, hence a type in $"Prop"$, and
  Lean's kernel is proof-irrelevant: any two proofs of the same proposition are
  definitionally equal. The `rfl` therefore succeeds because both sides are
  proofs of the same proposition, not because the elaborator compared the two
  proof scripts. A proof of the same equality by `Subsingleton.elim` would be
  equally valid and equally uninformative about the terms.

  Showing that both scripts built the same elaborated term requires inspection:
  `#print comp_term` and `#print comp_tactic` both output
  `fun f g p => g (f p)` (with `set_option pp.all true` revealing all implicit
  arguments). Thus `rfl` witnesses only proof irrelevance for the proposition,
  whereas printing the elaborated bodies establishes syntactic identity of the
  two proof terms.
]