module

public meta import WebMeta
public import LogicAndComputation.LambdaCalculus
public import LogicAndComputation.LeanProofAssistant
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Basic



@[expose]
public section

/-!
# Chapter 2: Lean advanced

This companion formalizes the concrete arithmetic, prime-statement, and
`Decidable` claims in the extended chapter.  The chapter's implementation-level
claims about Lean's elaborator, metavariable assignment, unification search,
class registration, kernel/build trust, and undecidability require a separate
metatheory of Lean and are not replaced here by proxy definitions.
-/

namespace LogicAndComputation.LeanImplementation

/-! ## Lean's implementation-level objects -/

/-- Lean's actual term elaborator, from surface syntax and an optional expected
type to a core expression in the term-elaboration monad. -/
@[book_ref "ch09-def-elaboration"]
abbrev LeanTermElaboration := Lean.Elab.Term.elabTerm

/-- Lean represents a metavariable by an `MVarId`; its declaration in the
metavariable context records its type and local context, while assignment is
managed by that context's checked assignment operations. -/
@[book_ref "ch09-def-metavariable"]
abbrev MetavariableIdentifier := Lean.MVarId

/-- Lean's actual meta-level definitional-equality/unification procedure. It is a
heuristic `MetaM` operation, not a complete decision procedure. -/
@[book_ref "ch09-def-unification"]
abbrev LeanDefinitionalUnifier := Lean.Meta.isDefEq

/-- A declaration is a type class precisely when Lean's environment marks it
with the class attribute. -/
@[book_ref "ch09-def-type-class"]
def IsRegisteredTypeClass (env : Lean.Environment) (name : Lean.Name) : Prop :=
  Lean.isClass env name = true

/-- Lean's actual synthesis operation resolves an instance target from the
current environment and local context. -/
@[book_ref "ch09-def-type-class"]
abbrev TypeClassInstanceSynthesis := Lean.Meta.synthInstance

/-! ## Coercions and the proof/statement boundary -/

/-- The mathematical data underlying a coercion from `α` to `β` is a function.
Lean's automatic insertion of registered coercions is an elaborator operation,
not part of this function type. -/
@[book_ref "ch09-def-coercion"]
abbrev Coercion (α : Type u) (β : Type v) : Type (max u v) := α → β

/-- A Lean coercion is an ordinary function application after elaboration. -/
def natToInt : Coercion Nat Int := Int.ofNat

/-- The elaborated natural-to-integer coercion computes to the same integer. -/
@[book_ref "ch09-def-coercion"]
theorem natToInt_two : natToInt 2 = (2 : Int) := rfl

/-- Two formal propositions faithfully represent one another when they are
equivalent in the intended interpretation.  In Lean's single ambient semantics
this is proposition equivalence. -/
@[book_ref "ch09-def-fidelity"]
def FaithfulFormalization (A C : Prop) : Prop := A ↔ C

/-- A faithful formalization transfers truth in either direction. -/
theorem FaithfulFormalization.sound {A C : Prop} (h : FaithfulFormalization A C) : A → C := h.1

/-! ## Soundness of `decide` -/

/-- Reflection for `decide`: a true Boolean result proves `P`, and a false
result proves `¬ P`.  The explicit equality records the kernel-reducible
Boolean result required by the textbook theorem. -/
@[book_ref "ch09-thm-decide"]
theorem decide_reflection (P : Prop) [Decidable P] :
    (decide P = true → P) ∧ (decide P = false → ¬ P) := by
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact of_decide_eq_false h

/-- A closed proposition whose decision flag reduces to `true` is discharged by
kernel evaluation. -/
@[book_ref "ch09-thm-decide"]
theorem decide_closed_true : 2 + 2 = 4 := by decide

/-- To prove a false closed equality by decision, decide its negation instead. -/
@[book_ref "ch09-thm-decide"]
theorem decide_closed_false_refuted : ¬ (0 = 1) := by decide

/-! ## Faithful and weakened prime statements -/

/-- The intended meaning of infinitely many primes: above every natural bound
there is a prime. -/
@[book_ref "ch09-ex-fidelity", book_ref "ch09-exer-fidelity"]
def InfinitelyManyPrimes : Prop := ∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p

/-- The weaker statement asks only for a prime, independently of the bound. -/
@[book_ref "ch09-ex-fidelity", book_ref "ch09-exer-fidelity"]
def SomePrimeForEveryBound : Prop := ∀ _n : Nat, ∃ p : Nat, Nat.Prime p

/-- The weaker statement is true by the fixed witness `2`, for every `n`. -/
@[book_ref "ch09-ex-fidelity", book_ref "ch09-exer-fidelity"]
theorem somePrimeForEveryBound : SomePrimeForEveryBound := by
  intro _n
  exact ⟨2, Nat.prime_two⟩

/-- Existence of a witness does not in general imply unboundedness: this
counterexample separates the two quantifier patterns used in the exercise. -/
@[book_ref "ch09-exer-fidelity"]
theorem nonemptyPredicate_not_unbounded :
    ¬ (∀ P : Nat → Prop, (∃ p, P p) → ∀ n, ∃ p, n < p ∧ P p) := by
  intro h
  let P : Nat → Prop := fun p => p = 0
  have hP : ∃ p, P p := ⟨0, rfl⟩
  obtain ⟨p, hp, hp0⟩ := h P hP 0
  omega

/-! ## The six equalities in the `rfl` exercise -/

/-- Definitional: closed natural-number addition reduces to `4`. -/
@[book_ref "ch09-exer-rfl"]
theorem rfl_two_add_two : 2 + 2 = 4 := rfl

/-- Definitional: Lean's `Nat.add` recurses on its second argument, so `n + 0`
reduces to `n`. -/
@[book_ref "ch09-exer-rfl"]
theorem rfl_add_zero (n : Nat) : n + 0 = n := rfl

/-- Merely propositional: `0 + n = n` is proved by `Nat.zero_add`, not by `rfl`. -/
@[book_ref "ch09-exer-rfl"]
theorem propositional_zero_add (n : Nat) : 0 + n = n := Nat.zero_add n

/-- Merely propositional: commutativity is a theorem, not a reduction rule. -/
@[book_ref "ch09-exer-rfl"]
theorem propositional_add_comm (n m : Nat) : n + m = m + n := Nat.add_comm n m

/-- Merely propositional: identity mapping over a variable list uses the
`List.map_id` theorem. -/
@[book_ref "ch09-exer-rfl"]
theorem propositional_map_id (xs : List Nat) : xs.map id = xs := List.map_id xs

/-- Definitional: the two identity functions are alpha-equivalent. -/
@[book_ref "ch09-exer-rfl"]
theorem rfl_identity_functions : (fun x : Nat => x) = (fun y : Nat => y) := rfl

/-! ## Concrete formulas from the `omega` exercise -/

/-- In the Presburger fragment: multiplication by the numeral `2` is linear. -/
@[book_ref "ch09-exer-omega"]
theorem omega_double (n : Nat) : 2 * n = n + n := by omega

/-- Outside the linear fragment because it multiplies variables; the equation
itself is nevertheless true by the definition of square. -/
@[book_ref "ch09-exer-omega"]
theorem nonlinear_square (n : Nat) : n * n = n ^ 2 := by
  simp [pow_two]

/-- Outside the linear fragment because it multiplies two variables; the
equality follows from multiplication commutativity. -/
@[book_ref "ch09-exer-omega"]
theorem nonlinear_product_comm (n m : Nat) : n * m = m * n := Nat.mul_comm n m

/-- In the Presburger fragment, successor is strictly greater than its input. -/
@[book_ref "ch09-exer-omega"]
theorem omega_lt_succ (n : Nat) : n < n + 1 := by omega

/-! ## The three rejected elaboration examples -/

set_option pp.mvars false in
-- @book_ref: ch09-ex-elab-failure
/-- error: Type mismatch
  h
has type
  P
but is expected to have type
  Q -/
#guard_msgs in
example (P Q : Prop) (h : P) : Q := h

set_option pp.mvars false in
-- @book_ref: ch09-ex-elab-failure
/-- error: Type mismatch
  rfl
has type
  ?_ = ?_
but is expected to have type
  0 + n = n -/
#guard_msgs in
example (n : Nat) : 0 + n = n := rfl

-- @book_ref: ch09-ex-elab-failure
/-- error: failed to synthesize instance of type class
  Decidable P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (P : Prop) : Decidable P := inferInstance

/-! ## Corrected terms associated with elaboration-error exercises -/

/-- The first rejected example has no proof for arbitrary unrelated `P` and
`Q`; adding the missing implication makes the intended application type-check. -/
theorem corrected_implication (P Q : Prop) (hPQ : P → Q) (hP : P) : Q := hPQ hP

/-- This is the corrected proof of the proposition in the second example; the
surface `rfl` attempt itself is a separate definitional-equality question. -/
theorem corrected_zero_add (n : Nat) : 0 + n = n := Nat.zero_add n

/-- With classical choice made explicit, an arbitrary proposition has a
noncomputable decision structure; this is not a computable instance-search
procedure. -/
noncomputable def classicalDecision (P : Prop) : Decidable P := Classical.propDecidable P

/-- The type mismatch example cannot establish an arbitrary conclusion from an
unrelated hypothesis. -/
theorem no_uniform_unrelated_implication : ¬ (∀ P Q : Prop, P → Q) := by
  intro h
  exact h True False True.intro

/-- The accepted `n + 0 = n` example is definitional in Lean. -/
@[book_ref "ch09-exer-elab-error"]
theorem accepted_add_zero_rfl (n : Nat) : n + 0 = n := rfl

/-- A corrected version of the first exercise example makes the missing
implication premise explicit. -/
@[book_ref "ch09-exer-elab-error"]
theorem exercise_corrected_implication (P Q : Prop) (hPQ : P → Q) (hP : P) : Q := hPQ hP

/-- The corrected third exercise declaration explicitly opts into classical
decision data. -/
@[book_ref "ch09-exer-elab-error"]
noncomputable def exercise_classicalDecision (P : Prop) : Decidable P := Classical.propDecidable P

end LogicAndComputation.LeanImplementation
