#import "/notes/common/template.typ": definition, lean-source, proof, theorem
#import "/notes/common/lean.typ": lean-snippet

// This file is a fragment: 08-proof-systems.typ includes it inside the
// section "Implication, transitivity and composition", so its headings are
// demoted by one level. Its two Lean regions (impl_trans, impl_trans_eq_comp)
// are displayed there.

=== Implication as a connective

The connectives of @co1-def-connective are read constructively here: a proof of
$P -> Q$ is a function that turns a proof of $P$ into a proof of $Q$. In Lean this
reading is literal: `P -> Q` is the function type `P -> Q`.


=== Transitivity of implication

#theorem("Transitivity")[
  Let $P$, $Q$, and $R$ be propositions. If $P -> Q$ and $Q -> R$, then
  $ P -> R. $
]

#proof[
  Assume $P$. From $P -> Q$ we obtain a proof of $Q$, and from $Q -> R$ we
  then obtain a proof of $R$.
]

In symbols:
$ (P -> Q) -> (Q -> R) -> (P -> R) $

The formal statement and its proof are checked by Lean:

#lean-source("/lean/Foundations/LogicAndProof.lean", "impl_trans")
#lean-snippet("/lean/Foundations/LogicAndProof.lean", "impl_trans")

=== Implication as function composition

Read $h_1 : P -> Q$ and $h_2 : Q -> R$ as functions on proofs. Their
composition $h_2 compose h_1$ has type $P -> R$ and acts by
$ (h_2 compose h_1)(p) = h_2 (h_1 (p)) $

Transitivity is therefore exactly function composition:

#lean-source("/lean/Foundations/LogicAndProof.lean", "impl_trans_eq_comp")
#lean-snippet("/lean/Foundations/LogicAndProof.lean", "impl_trans_eq_comp")

Identifying implication with the function type and transitivity with function
composition is the implicational case of the Curry--Howard correspondence:
propositions are types and proofs are terms.