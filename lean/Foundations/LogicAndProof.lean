module

public import Mathlib.Logic.Function.Basic
public meta import WebMeta
public import Mathlib



@[expose]
public section

/-!
# Propositional logic: implication

This file is the authoritative source for the formal content of the
*Propositions and implication* chapter. The Typst textbook includes
selected regions of this file by marker name; it does not copy them.
-/

namespace Foundations.LogicAndProof

/-- Implication is transitive: a proof of `P → Q` composed with a proof of
`Q → R` yields a proof of `P → R`. -/
-- BEGIN: impl_trans
theorem impl_trans {P Q R : Prop}
    (h₁ : P → Q) (h₂ : Q → R) :
    P → R := by
  intro hP
  exact h₂ (h₁ hP)
-- END: impl_trans

/-- The transitive-implication proof is literally function composition. -/
-- BEGIN: impl_trans_eq_comp
theorem impl_trans_eq_comp {P Q R : Prop}
    (h₁ : P → Q) (h₂ : Q → R) :
    impl_trans h₁ h₂ = h₂ ∘ h₁ := rfl
-- END: impl_trans_eq_comp

/-- A proof of `P` transports along an implication `P → Q`. -/
theorem modus_ponens {P Q : Prop} (h : P → Q) (hP : P) : Q :=
  h hP

/-- Function composition is associative (a lemma from mathlib). -/
theorem comp_assoc_demo {P Q R S : Prop}
    (f : P → Q) (g : Q → R) (h : R → S) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) :=
  Function.comp_assoc h g f

end Foundations.LogicAndProof



@[expose]
public section

set_option autoImplicit false

namespace Foundations.LogicAndProof

/-- A textbook proposition is represented by a Lean proposition, with its truth value interpreted classically. -/
@[book_ref "co1-def-proposition"]
abbrev Proposition := Prop

/-- Propositional formulas are finite syntax trees over countably many letters, falsity, and the three primitive binary connectives. -/
@[book_ref "co1-def-formula"]
inductive Formula : Type
  | atom : Nat → Formula
  | falsum : Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

/-- Negation is the abbreviation `A → ⊥`. -/
def neg (A : Formula) : Formula := .impl A .falsum

/-- Truth is the abbreviation `⊥ → ⊥`. -/
def top : Formula := .impl .falsum .falsum

/-- The biconditional abbreviates the conjunction of the two implications. -/
def iff (A B : Formula) : Formula := .conj (.impl A B) (.impl B A)

/-- The letters occurring in a propositional formula. -/
def vars : Formula → Finset Nat
  | .atom n => {n}
  | .falsum => ∅
  | .conj A B | .disj A B | .impl A B => vars A ∪ vars B

end Formula

/-- A truth assignment chooses one of the two truth values for each propositional letter. -/
@[book_ref "co1-def-truth-assignment"]
abbrev TruthAssignment := Nat → Bool

/-- Recursively extend a truth assignment to all formulas using the truth tables. -/
def Formula.eval (v : TruthAssignment) : Formula → Bool
  | .atom n => v n
  | .falsum => false
  | .conj A B => Formula.eval v A && Formula.eval v B
  | .disj A B => Formula.eval v A || Formula.eval v B
  | .impl A B => !Formula.eval v A || Formula.eval v B

/-- Exact truth conditions for the five connectives, including the two abbreviations. -/
@[book_ref "co1-def-connective"]
theorem connective_truth_conditions (v : TruthAssignment) (A B : Formula) :
    Formula.eval v (Formula.neg A) = !Formula.eval v A ∧
    Formula.eval v (.conj A B) = (Formula.eval v A && Formula.eval v B) ∧
    Formula.eval v (.disj A B) = (Formula.eval v A || Formula.eval v B) ∧
    Formula.eval v (.impl A B) = (!Formula.eval v A || Formula.eval v B) ∧
    (Formula.eval v (Formula.iff A B) = true ↔ Formula.eval v A = Formula.eval v B) := by
  cases hA : Formula.eval v A <;> cases hB : Formula.eval v B <;> simp [Formula.eval, Formula.neg, Formula.iff, hA, hB]

/-- Evaluation depends only on the letters that occur in the formula. -/
theorem Formula.eval_ext_on_vars (A : Formula) :
    ∀ (v w : TruthAssignment), (∀ n, n ∈ A.vars → v n = w n) → Formula.eval v A = Formula.eval w A := by
  induction A with
  | atom n =>
      intro v w h
      exact h n (by simp [Formula.vars])
  | falsum =>
      intro v w h
      rfl
  | conj A B ihA ihB =>
      intro v w h
      simp only [Formula.eval]
      rw [ihA v w (by intro n hn; exact h n (Finset.mem_union.mpr (Or.inl hn))),
        ihB v w (by intro n hn; exact h n (Finset.mem_union.mpr (Or.inr hn)))]
  | disj A B ihA ihB =>
      intro v w h
      simp only [Formula.eval]
      rw [ihA v w (by intro n hn; exact h n (Finset.mem_union.mpr (Or.inl hn))),
        ihB v w (by intro n hn; exact h n (Finset.mem_union.mpr (Or.inr hn)))]
  | impl A B ihA ihB =>
      intro v w h
      simp only [Formula.eval]
      rw [ihA v w (by intro n hn; exact h n (Finset.mem_union.mpr (Or.inl hn))),
        ihB v w (by intro n hn; exact h n (Finset.mem_union.mpr (Or.inr hn)))]

/-- A formula is a tautology when every assignment evaluates it to true. -/
@[book_ref "co1-def-tautology"]
def IsTautology (A : Formula) : Prop := ∀ v : TruthAssignment, Formula.eval v A = true

/-- A formula is a contradiction when every assignment evaluates it to false. -/
@[book_ref "co1-def-tautology"]
def IsContradiction (A : Formula) : Prop := ∀ v : TruthAssignment, Formula.eval v A = false

/-- A formula is satisfiable when some assignment evaluates it to true. -/
@[book_ref "co1-def-tautology"]
def IsSatisfiable (A : Formula) : Prop := ∃ v : TruthAssignment, Formula.eval v A = true

/-- A formula is contingent when it is satisfiable but not a tautology. -/
def IsContingent (A : Formula) : Prop := IsSatisfiable A ∧ ¬ IsTautology A

/-- Two formulas are logically equivalent when every assignment gives them the same truth value. -/
@[book_ref "co1-def-equivalence"]
def LogicalEquiv (A B : Formula) : Prop := ∀ v : TruthAssignment, Formula.eval v A = Formula.eval v B

/-- A material implication evaluates to true exactly when truth of its antecedent implies truth of its consequent. -/
theorem eval_imp_true_iff (v : TruthAssignment) (A B : Formula) :
    Formula.eval v (.impl A B) = true ↔ (Formula.eval v A = true → Formula.eval v B = true) := by
  cases hA : Formula.eval v A <;> cases hB : Formula.eval v B <;> simp [Formula.eval, hA, hB]

/-- The defined biconditional is true exactly when its sides have equal truth values. -/
theorem eval_iff_true_iff (v : TruthAssignment) (A B : Formula) :
    Formula.eval v (Formula.iff A B) = true ↔ Formula.eval v A = Formula.eval v B := by
  cases hA : Formula.eval v A <;> cases hB : Formula.eval v B <;> simp [Formula.eval, Formula.iff, hA, hB]

/-- Logical equivalence is equivalent to tautologicity of the biconditional. -/
@[book_ref "co1-thm-biconditional-equivalence"]
theorem biconditional_iff_logical_equivalence (A B : Formula) :
    LogicalEquiv A B ↔ IsTautology (Formula.iff A B) := by
  constructor
  · intro h v
    exact (eval_iff_true_iff v A B).2 (h v)
  · intro h v
    exact (eval_iff_true_iff v A B).1 (h v)

/-- An implication and its contrapositive agree under every truth assignment. -/
@[book_ref "co1-prop-contrapositive"]
theorem contrapositive_equivalence (A B : Formula) :
    LogicalEquiv (.impl A B) (.impl (Formula.neg B) (Formula.neg A)) := by
  intro v
  cases hA : Formula.eval v A <;> cases hB : Formula.eval v B <;>
    simp [Formula.eval, Formula.neg, hA, hB]

namespace Formula

/-- The conjunction of a finite list of formulas; the empty conjunction is truth. -/
def conjunction (xs : List Formula) : Formula := xs.foldr Formula.conj top

theorem eval_conjunction_true_iff (v : TruthAssignment) : ∀ xs : List Formula,
    eval v (conjunction xs) = true ↔ ∀ A, A ∈ xs → eval v A = true := by
  intro xs
  induction xs with
  | nil => simp [conjunction, top, eval]
  | cons A xs ih =>
      change (eval v A && eval v (conjunction xs)) = true ↔ _
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hA, hxs⟩ a hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hA
        · exact hxs a hmem
      · intro hall
        refine ⟨hall A (by simp), ?_⟩
        intro a hmem
        exact hall a (by simp [hmem])

end Formula

/-- The conjunction of a finite set of premises, with truth for the empty set. -/
noncomputable def premiseConjunction (Gamma : Finset Formula) : Formula := Formula.conjunction Gamma.toList

theorem eval_premiseConjunction_true_iff (v : TruthAssignment) (Gamma : Finset Formula) :
    Formula.eval v (premiseConjunction Gamma) = true ↔
      ∀ A, A ∈ Gamma → Formula.eval v A = true := by
  rw [premiseConjunction, Formula.eval_conjunction_true_iff]
  simp

/-- An argument with finite premises is valid when every assignment satisfying all premises satisfies the conclusion. -/
@[book_ref "co1-def-argument-validity"]
def ArgumentValid (Gamma : Finset Formula) (C : Formula) : Prop :=
  ∀ v : TruthAssignment, (∀ A, A ∈ Gamma → Formula.eval v A = true) → Formula.eval v C = true

/-- A finite argument is valid exactly when the conjunction of its premises materially implies its conclusion tautologically. -/
@[book_ref "co1-prop-validity-tautology"]
theorem validity_iff_tautological_implication (Gamma : Finset Formula) (C : Formula) :
    ArgumentValid Gamma C ↔ IsTautology (.impl (premiseConjunction Gamma) C) := by
  constructor
  · intro h v
    apply eval_imp_true_iff v (premiseConjunction Gamma) C |>.2
    intro hGamma
    exact h v ((eval_premiseConjunction_true_iff v Gamma).1 hGamma)
  · intro h v hGamma
    apply (eval_imp_true_iff v (premiseConjunction Gamma) C).1 (h v)
    exact (eval_premiseConjunction_true_iff v Gamma).2 hGamma

/-- A valuation parameterized by two Boolean values for the first two propositional letters. -/
def valuationPQ (p q : Bool) : TruthAssignment := fun n => if n = 0 then p else if n = 1 then q else false

def pFormula : Formula := .atom 0
def qFormula : Formula := .atom 1
def rFormula : Formula := .atom 2

/-- The first exercise formulas, with implication associated to the right as stated in the chapter. -/
def exerciseKFormula : Formula := .impl pFormula (.impl qFormula pFormula)
def exerciseConverseFormula : Formula := .impl (.impl pFormula qFormula) (.impl qFormula pFormula)
def exerciseContradictionFormula : Formula := .conj pFormula (Formula.neg pFormula)

/-- The assignment with false antecedent and true consequent refutes both fallacious arguments. -/
def fallacyCounterexample : TruthAssignment := valuationPQ false true

/-- At `n = 4, 2, 3`, the divisibility and parity claims have the truth values described in the material-implication example. -/
def integerImplicationFormula : Formula := .impl (.atom 0) (.atom 1)
def integerDivisibilityAssignment (n : Int) : TruthAssignment :=
  fun i => if i = 0 then decide ((4 : Int) ∣ n) else if i = 1 then decide ((2 : Int) ∣ n) else false

/-- Four-divisibility implies evenness, so the implication is true for every integer; its converse fails at `2`. -/
@[book_ref "co1-ex-implication"]
theorem material_implication_and_vacuous_truth :
    (∀ n : Int, Formula.eval (integerDivisibilityAssignment n) integerImplicationFormula = true) ∧
    Formula.eval (integerDivisibilityAssignment 4) integerImplicationFormula = true ∧
    Formula.eval (integerDivisibilityAssignment 2) integerImplicationFormula = true ∧
    Formula.eval (integerDivisibilityAssignment 3) integerImplicationFormula = true ∧
    Formula.eval (integerDivisibilityAssignment 2) (.impl (.atom 1) (.atom 0)) = false := by
  constructor
  · intro n
    by_cases h4 : (4 : Int) ∣ n
    · have h2 : (2 : Int) ∣ n := dvd_trans (show (2 : Int) ∣ 4 from ⟨2, by norm_num⟩) h4
      simp [integerDivisibilityAssignment, integerImplicationFormula, Formula.eval, h4, h2]
    · simp [integerDivisibilityAssignment, integerImplicationFormula, Formula.eval, h4]
  · constructor <;> norm_num [integerDivisibilityAssignment, integerImplicationFormula, Formula.eval]

/-- The worked formula is `((P → Q) ∧ ¬(Q ∧ R))`. -/
def compoundFormula : Formula := .conj (.impl pFormula qFormula) (Formula.neg (.conj qFormula rFormula))
def compoundExampleAssignment (r : Bool) : TruthAssignment :=
  fun n => if n = 0 then false else if n = 1 then true else if n = 2 then r else false

/-- The worked assignment evaluates the formula to true, and changing only `R` to true makes it false. -/
@[book_ref "co1-ex-eval-compound"]
theorem evaluate_compound_formula :
    Formula.eval (compoundExampleAssignment false) compoundFormula = true ∧
    Formula.eval (compoundExampleAssignment true) compoundFormula = false := by
  constructor <;> norm_num [Formula.eval, Formula.neg, compoundFormula, compoundExampleAssignment, pFormula, qFormula, rFormula]

/-- The truth-table classifications and De Morgan equivalence requested in Exercise 1. -/
@[book_ref "co1-exer-truth-table"]
theorem truth_table_exercise :
    IsTautology exerciseKFormula ∧ IsContingent exerciseConverseFormula ∧
    IsContradiction exerciseContradictionFormula ∧
    LogicalEquiv (Formula.neg (.conj pFormula qFormula))
      (.disj (Formula.neg pFormula) (Formula.neg qFormula)) := by
  constructor
  · intro v
    cases hp : v 0 <;> cases hq : v 1 <;>
      simp [exerciseKFormula, pFormula, qFormula, Formula.eval, hp, hq]
  constructor
  · constructor
    · exact ⟨valuationPQ false false, by simp [exerciseConverseFormula, valuationPQ, pFormula, qFormula, Formula.eval]⟩
    · intro hTaut
      have hv := hTaut (valuationPQ false true)
      norm_num [IsTautology, exerciseConverseFormula, valuationPQ, pFormula, qFormula, Formula.eval] at hv
  constructor
  · intro v
    cases hp : v 0 <;> simp [exerciseContradictionFormula, pFormula, Formula.neg, Formula.eval, hp]
  · intro v
    cases hp : v 0 <;> cases hq : v 1 <;>
      simp [pFormula, qFormula, Formula.neg, Formula.eval, hp, hq]

/-- One assignment falsifies both affirming the consequent and denying the antecedent. -/
@[book_ref "co1-exer-fallacies"]
theorem fallacy_exercise :
    ¬ ArgumentValid {Formula.impl pFormula qFormula, qFormula} pFormula ∧
    ¬ ArgumentValid {Formula.impl pFormula qFormula, Formula.neg pFormula} (Formula.neg qFormula) := by
  constructor
  · intro hvalid
    have hprem : ∀ A, A ∈ ({Formula.impl pFormula qFormula, qFormula} : Finset Formula) → Formula.eval fallacyCounterexample A = true := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with hA | hA
      · subst A
        norm_num [Formula.eval, pFormula, qFormula, valuationPQ, fallacyCounterexample]
      · subst A
        norm_num [Formula.eval, pFormula, qFormula, valuationPQ, fallacyCounterexample]
    have hconclusion := hvalid fallacyCounterexample hprem
    norm_num [Formula.eval, pFormula, qFormula, valuationPQ, fallacyCounterexample] at hconclusion
  · intro hvalid
    have hprem : ∀ A, A ∈ ({Formula.impl pFormula qFormula, Formula.neg pFormula} : Finset Formula) → Formula.eval fallacyCounterexample A = true := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with hA | hA
      · subst A
        norm_num [Formula.eval, pFormula, qFormula, valuationPQ, fallacyCounterexample]
      · subst A
        norm_num [Formula.eval, Formula.neg, pFormula, qFormula, valuationPQ, fallacyCounterexample]
    have hconclusion := hvalid fallacyCounterexample hprem
    norm_num [Formula.eval, Formula.neg, pFormula, qFormula, valuationPQ, fallacyCounterexample] at hconclusion
/-- The two converses remain valid without excluded middle. -/
@[book_ref "co1-rem-classical-logic"]
theorem intuitionistically_valid_converses (P Q : Prop) :
    ((¬ P ∨ Q) → (P → Q)) ∧ ((¬ P ∨ ¬ Q) → ¬ (P ∧ Q)) := by
  constructor
  · rintro (hnp | hq) hp
    · exact (hnp hp).elim
    · exact hq
  · rintro (hnp | hnq) ⟨hp, hq⟩
    · exact hnp hp
    · exact hnq hq

/-- The classical implications listed in the remark. -/
@[book_ref "co1-rem-classical-logic"]
theorem classical_and_intuitionistic_laws (P Q : Prop) :
    (¬ ¬ P → P) ∧ (P ∨ ¬ P) ∧
    ((P → Q) → (¬ P ∨ Q)) ∧ (¬ (P ∧ Q) → (¬ P ∨ ¬ Q)) := by
  classical
  constructor
  · intro h; exact of_not_not h
  constructor
  · exact em P
  constructor
  · intro h
    by_cases hp : P
    · exact Or.inr (h hp)
    · exact Or.inl hp
  · intro h
    by_cases hp : P
    · exact Or.inr (fun hq => h ⟨hp, hq⟩)
    · exact Or.inl hp

/-- An `n`-ary predicate assigns a Boolean truth value to every ordered `n`-tuple in the domain. -/
@[book_ref "co1-def-predicate"]
abbrev PredicateN (D : Type) (n : Nat) := (Fin n → D) → Bool

/-- Unary predicates are the one-variable case of `PredicateN`. -/
@[book_ref "co1-def-predicate"]
abbrev Predicate (D : Type) := D → Bool

/-- The universal quantifier asserts that every domain element satisfies the predicate. -/
@[book_ref "co1-def-quantifier"]
def ForallD {D : Type} (P : D → Bool) : Prop := ∀ x, P x = true

/-- The existential quantifier asserts that some domain element satisfies the predicate. -/
@[book_ref "co1-def-quantifier"]
def ExistsD {D : Type} (P : D → Bool) : Prop := ∃ x, P x = true

/-- Unique existence means there is a witness and every satisfying object equals it. -/
@[book_ref "co1-def-quantifier"]
def ExistsUniqueD {D : Type} (P : D → Bool) : Prop := ∃ x, P x = true ∧ ∀ y, P y = true → y = x

/-- Negating a universal or existential quantifier exchanges it with the opposite quantifier and negated predicate. -/
@[book_ref "co1-prop-negation-quantifiers", book_ref "co1-exer-quantifier-negation"]
theorem negation_quantifier_laws {D : Type} (P : D → Bool) :
    (¬ (∀ x, P x = true) ↔ ∃ x, P x = false) ∧
    (¬ (∃ x, P x = true) ↔ ∀ x, P x = false) := by
  classical
  constructor
  · constructor
    · intro h
      by_contra hNo
      apply h
      intro x
      cases hp : P x with
      | false => exact False.elim (hNo ⟨x, hp⟩)
      | true => rfl
    · rintro ⟨x, hp⟩ hall
      have := hall x
      rw [hp] at this
      contradiction
  · constructor
    · intro h x
      cases hp : P x with
      | false => rfl
      | true => exact False.elim (h ⟨x, hp⟩)
    · intro h hx
      rcases hx with ⟨x, hp⟩
      rw [h x] at hp
      contradiction

/-- The five standard quantifier laws: distribution, commutation, and one-way quantifier-order implication. -/
@[book_ref "co1-prop-quantifier-laws"]
theorem standard_quantifier_laws {D : Type} (P Q : D → Bool) (R : D → D → Bool) :
    ((∀ x, P x = true ∧ Q x = true) ↔ (∀ x, P x = true) ∧ (∀ x, Q x = true)) ∧
    ((∃ x, P x = true ∨ Q x = true) ↔ (∃ x, P x = true) ∨ (∃ x, Q x = true)) ∧
    ((∀ x, ∀ y, R x y = true) ↔ (∀ y, ∀ x, R x y = true)) ∧
    ((∃ x, ∃ y, R x y = true) ↔ (∃ y, ∃ x, R x y = true)) ∧
    ((∃ y, ∀ x, R x y = true) → ∀ x, ∃ y, R x y = true) := by
  constructor
  · constructor
    · intro h; exact ⟨fun x => (h x).1, fun x => (h x).2⟩
    · rintro ⟨hp, hq⟩ x; exact ⟨hp x, hq x⟩
  constructor
  · constructor
    · rintro ⟨x, hp | hq⟩
      · exact Or.inl ⟨x, hp⟩
      · exact Or.inr ⟨x, hq⟩
    · rintro (⟨x, hp⟩ | ⟨x, hq⟩)
      · exact ⟨x, Or.inl hp⟩
      · exact ⟨x, Or.inr hq⟩
  constructor
  · constructor
    · intro h y x; exact h x y
    · intro h x y; exact h y x
  constructor
  · constructor
    · rintro ⟨x, y, h⟩; exact ⟨y, x, h⟩
    · rintro ⟨y, x, h⟩; exact ⟨x, y, h⟩
  · rintro ⟨y, hy⟩ x; exact ⟨y, hy x⟩

/-- The independent-clause laws hold when the quantified domain is nonempty; the mixed laws hold only in the displayed direction. -/
@[book_ref "co1-rem-pull-out-laws"]
theorem pull_out_independent_clauses_and_mixed_laws {D : Type} [Nonempty D]
    (P : Prop) (Q : D → Prop) (R : D → Prop) :
    ((∀ x, P ∧ Q x) ↔ P ∧ ∀ x, Q x) ∧
    ((∀ x, P → Q x) ↔ (P → ∀ x, Q x)) ∧
    ((∃ x, P ∨ Q x) ↔ P ∨ ∃ x, Q x) ∧
    ((∃ x, Q x → P) ↔ ((∀ x, Q x) → P)) ∧
    (((∀ x, Q x) ∨ (∀ x, R x)) → ∀ x, Q x ∨ R x) ∧
    ((∃ x, Q x ∧ R x) → (∃ x, Q x) ∧ (∃ x, R x)) := by
  classical
  obtain ⟨d⟩ := ‹Nonempty D›
  constructor
  · constructor
    · intro h; exact ⟨(h d).1, fun x => (h x).2⟩
    · rintro ⟨hp, hq⟩ x; exact ⟨hp, hq x⟩
  constructor
  · constructor
    · intro h hp x; exact h x hp
    · intro h x hp; exact h hp x
  constructor
  · constructor
    · rintro ⟨x, hp | hq⟩
      · exact Or.inl hp
      · exact Or.inr ⟨x, hq⟩
    · rintro (hp | ⟨x, hq⟩)
      · exact ⟨d, Or.inl hp⟩
      · exact ⟨x, Or.inr hq⟩
  constructor
  · constructor
    · rintro ⟨x, hxp⟩ hall; exact hxp (hall x)
    · intro h
      by_cases hp : P
      · exact ⟨d, fun _ => hp⟩
      · have hnot : ¬ ∀ x, Q x := by intro hq; exact hp (h hq)
        have hx : ∃ x, ¬ Q x := by
          by_contra hn
          apply hnot
          intro x
          by_contra hqx
          exact hn ⟨x, hqx⟩
        rcases hx with ⟨x, hqx⟩
        exact ⟨x, fun hq => (hqx hq).elim⟩
  constructor
  · rintro (hq | hr) x
    · exact Or.inl (hq x)
    · exact Or.inr (hr x)
  · rintro ⟨x, hq, hr⟩; exact ⟨⟨x, hq⟩, ⟨x, hr⟩⟩

/-- On a two-element domain the predicates `x = 0` and `x = 1` refute both converses of the mixed laws. -/
@[book_ref "co1-rem-pull-out-laws"]
theorem mixed_quantifier_law_converses_fail :
    (∀ x : Fin 2, x = 0 ∨ x = 1) ∧ ¬ (∀ x : Fin 2, x = 0) ∧ ¬ (∀ x : Fin 2, x = 1) ∧
    (∃ x : Fin 2, x = 0) ∧ (∃ x : Fin 2, x = 1) ∧ ¬ ∃ x : Fin 2, x = 0 ∧ x = 1 := by
  constructor
  · intro x; fin_cases x <;> simp
  constructor
  · intro h; have h1 := h (1 : Fin 2); norm_num at h1
  constructor
  · intro h; have h0 := h (0 : Fin 2); norm_num at h0
  constructor
  · exact ⟨0, rfl⟩
  constructor
  · exact ⟨1, rfl⟩
  · rintro ⟨x, hx0, hx1⟩
    have h01 : (0 : Fin 2) = 1 := hx0.symm.trans hx1
    norm_num at h01

/-- Function symbols and relation symbols are represented by separate types, and each sort has its own natural-number arity map. -/
@[book_ref "ch01-def-language"]
structure Language where
  Func : Type
  Rel : Type
  funcArity : Func → Nat
  relArity : Rel → Nat

/-- First-order terms are variables or function applications with exactly the arity fixed by the signature. -/
@[book_ref "ch01-def-terms"]
inductive Term (L : Language) : Type
  | var : Nat → Term L
  | app : (f : L.Func) → (Fin (L.funcArity f) → Term L) → Term L

namespace Term

/-- The finite set of variables occurring in a term. -/
def vars {L : Language} : Term L → Finset Nat
  | .var n => {n}
  | .app _ ts => Finset.univ.biUnion fun i => vars (ts i)

end Term

/-- A first-order formula has falsity, identity equations, signature predicates, Boolean connectives, and first-order quantifiers. -/
@[book_ref "ch01-def-formulas"]
inductive FOFormula (L : Language) : Type
  | falsum : FOFormula L
  | equal : Term L → Term L → FOFormula L
  | relation : (r : L.Rel) → (Fin (L.relArity r) → Term L) → FOFormula L
  | conj : FOFormula L → FOFormula L → FOFormula L
  | disj : FOFormula L → FOFormula L → FOFormula L
  | impl : FOFormula L → FOFormula L → FOFormula L
  | forallE : Nat → FOFormula L → FOFormula L
  | existsE : Nat → FOFormula L → FOFormula L

namespace FOFormula

/-- Negation abbreviates implication to falsity. -/
def neg {L : Language} (A : FOFormula L) : FOFormula L := .impl A .falsum

/-- Equality and relation applications, but not logical connectives or quantifiers, are atomic formulas. -/
@[book_ref "ch01-def-formulas"]
def IsAtomic {L : Language} (A : FOFormula L) : Prop :=
  match A with
  | .equal _ _ => True
  | .relation _ _ => True
  | _ => False

/-- A first-order structure has a nonempty domain, interprets each function symbol, and interprets each relation symbol. -/
structure Structure (L : Language) where
  Domain : Type
  nonempty : Nonempty Domain
  functionInterpretation : ∀ f, (Fin (L.funcArity f) → Domain) → Domain
  relationInterpretation : ∀ r, (Fin (L.relArity r) → Domain) → Prop

/-- Evaluate a term at a variable assignment in a structure. -/
def Term.eval {L : Language} (M : Structure L) (env : Nat → M.Domain) : Term L → M.Domain
  | .var x => env x
  | .app f ts => M.functionInterpretation f (fun i => Term.eval M env (ts i))

/-- Satisfaction in a structure, with quantifiers ranging over its domain. -/
def satisfies {L : Language} (M : Structure L) (env : Nat → M.Domain) : FOFormula L → Prop
  | .falsum => False
  | .equal s t => Term.eval M env s = Term.eval M env t
  | .relation r ts => M.relationInterpretation r (fun i => Term.eval M env (ts i))
  | .conj A B => satisfies M env A ∧ satisfies M env B
  | .disj A B => satisfies M env A ∨ satisfies M env B
  | .impl A B => satisfies M env A → satisfies M env B
  | .forallE x A => ∀ d, satisfies M (Function.update env x d) A
  | .existsE x A => ∃ d, satisfies M (Function.update env x d) A

/-- Equality is a logical formula in every signature and its interpretation is identity. -/
@[book_ref "ch01-def-equality"]
theorem equality_formula_is_identity {L : Language} (M : Structure L) (env : Nat → M.Domain)
    (s t : Term L) : satisfies M env (.equal s t) ↔ Term.eval M env s = Term.eval M env t := Iff.rfl

/-- Free variables of a formula are computed recursively, removing a quantified variable from its scope. -/
@[book_ref "ch01-def-free-vars"]
def freeVars {L : Language} : FOFormula L → Finset Nat
  | .falsum => ∅
  | .equal s t => Term.vars s ∪ Term.vars t
  | .relation _ ts => Finset.univ.biUnion fun i => Term.vars (ts i)
  | .conj A B | .disj A B | .impl A B => freeVars A ∪ freeVars B
  | .forallE x A | .existsE x A => (freeVars A).erase x

/-- Variable names with bound occurrences; a quantifier binds occurrences of its variable that are free in its body. -/
def boundVars {L : Language} : FOFormula L → Finset Nat
  | .falsum => ∅
  | .equal _ _ => ∅
  | .relation _ _ => ∅
  | .conj A B | .disj A B | .impl A B => boundVars A ∪ boundVars B
  | .forallE x A | .existsE x A => boundVars A ∪ if x ∈ freeVars A then {x} else ∅

/-- A formula is a sentence when it has no free variables. -/
def IsSentence {L : Language} (A : FOFormula L) : Prop := freeVars A = ∅

end FOFormula

inductive GroupFunctionSymbol : Type
  | identity
  | product
  | inverse

def groupLanguage : Language where
  Func := GroupFunctionSymbol
  Rel := Empty
  funcArity := fun
    | .identity => 0
    | .product => 2
    | .inverse => 1
  relArity := fun r => Empty.elim r

inductive GraphRelationSymbol : Type
  | edge

def graphLanguage : Language where
  Func := Empty
  Rel := GraphRelationSymbol
  funcArity := fun f => Empty.elim f
  relArity := fun _ => 2

inductive ArithmeticFunctionSymbol : Type
  | zero
  | successor
  | addition
  | multiplication

inductive ArithmeticRelationSymbol : Type
  | lessThan
  | lessOrEqual

def arithmeticLanguage : Language where
  Func := ArithmeticFunctionSymbol
  Rel := ArithmeticRelationSymbol
  funcArity := fun
    | .zero => 0
    | .successor => 1
    | .addition => 2
    | .multiplication => 2
  relArity := fun
    | .lessThan => 2
    | .lessOrEqual => 2

/-- These three typed signatures have precisely the arities and empty symbol classes listed in the example. -/
@[book_ref "ch01-ex-languages"]
theorem three_familiar_signatures :
    (groupLanguage.funcArity .identity = 0 ∧ groupLanguage.funcArity .product = 2 ∧
      groupLanguage.funcArity .inverse = 1 ∧ groupLanguage.Rel = Empty) ∧
    (graphLanguage.Func = Empty ∧ graphLanguage.relArity .edge = 2) ∧
    (arithmeticLanguage.funcArity .zero = 0 ∧ arithmeticLanguage.funcArity .successor = 1 ∧
      arithmeticLanguage.funcArity .addition = 2 ∧ arithmeticLanguage.funcArity .multiplication = 2 ∧
      arithmeticLanguage.relArity .lessThan = 2 ∧ arithmeticLanguage.relArity .lessOrEqual = 2) := by
  simp [groupLanguage, graphLanguage, arithmeticLanguage]

def emptyArguments {α : Type} : Fin 0 → α := Fin.elim0
def oneArgument {α : Type} (a : α) : Fin 1 → α := fun _ => a
def twoArguments {α : Type} (a b : α) : Fin 2 → α := Fin.cases a (fun _ => b)

/-- The constant `e` in the group signature. -/
@[book_ref "ch01-ex-terms"]
def groupIdentityTerm : Term groupLanguage := .app .identity emptyArguments

/-- The term `x₀ mul x₁` in the group signature. -/
@[book_ref "ch01-ex-terms"]
def groupProductTerm : Term groupLanguage := .app .product (twoArguments (.var 0) (.var 1))

/-- The nested group term `(x₀ mul x₁) mul inv(x₀)`. -/
@[book_ref "ch01-ex-terms"]
def groupNestedTerm : Term groupLanguage :=
  .app .product (twoArguments groupProductTerm (.app .inverse (oneArgument (.var 0))))

/-- With no function symbols a graph signature generates only variable terms. -/
@[book_ref "ch01-ex-terms"]
theorem graph_terms_are_variables (t : Term graphLanguage) : ∃ x, t = .var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | app f _ => cases f

/-- The arithmetic term `s(s(0))`, the numeral for two. -/
@[book_ref "ch01-ex-terms"]
def arithmeticNumeralTwo : Term arithmeticLanguage :=
  .app .successor (oneArgument (.app .successor (oneArgument (.app .zero emptyArguments))))

/-- The arithmetic term `x₁ dot s(x₀)`. -/
@[book_ref "ch01-ex-terms"]
def arithmeticProductTerm : Term arithmeticLanguage :=
  .app .multiplication (twoArguments (.var 1) (.app .successor (oneArgument (.var 0))))

inductive ScopeRelationSymbol : Type
  | R
  | S

def scopeLanguage : Language where
  Func := Empty
  Rel := ScopeRelationSymbol
  funcArity := fun f => Empty.elim f
  relArity := fun
    | .R => 2
    | .S => 1

def scopeRArguments (x y : Nat) : Fin 2 → Term scopeLanguage :=
  twoArguments (.var x) (.var y)
def scopeSArguments (x : Nat) : Fin 1 → Term scopeLanguage := oneArgument (.var x)
def scopeR (x y : Nat) : FOFormula scopeLanguage := .relation .R (scopeRArguments x y)
def scopeS (x : Nat) : FOFormula scopeLanguage := .relation .S (scopeSArguments x)

/-- In the implication, the first quantifier binds only its occurrence in the antecedent; the outer quantifier binds both body occurrences. -/
def scopeExample : FOFormula scopeLanguage := .impl (.forallE 0 (scopeR 0 1)) (scopeS 0)
def scopeExampleWithWideScope : FOFormula scopeLanguage := .forallE 0 (.impl (scopeR 0 1) (scopeS 0))

/-- The free-variable sets distinguish the two quantifier scopes in the textbook example. -/
@[book_ref "co1-ex-scope"]
theorem quantifier_scope_example :
    FOFormula.freeVars scopeExample = {0, 1} ∧
    FOFormula.freeVars scopeExampleWithWideScope = {1} := by
  constructor <;> decide

inductive FreeBoundRelationSymbol : Type
  | R
  | S

def freeBoundLanguage : Language where
  Func := Empty
  Rel := FreeBoundRelationSymbol
  funcArity := fun f => Empty.elim f
  relArity := fun _ => 2
def freeBoundArguments (x y : Nat) : Fin 2 → Term freeBoundLanguage :=
  twoArguments (.var x) (.var y)
def freeBoundR (x y : Nat) : FOFormula freeBoundLanguage := .relation .R (freeBoundArguments x y)
def freeBoundS (x y : Nat) : FOFormula freeBoundLanguage := .relation .S (freeBoundArguments x y)

/-- The formula `∀x₀ (R(x₀,x₁) → ∃x₁ S(x₀,x₁))` has free-variable set `{x₁}` and has bound occurrences of both variables. -/
def freeBoundExample : FOFormula freeBoundLanguage :=
  .forallE 0 (.impl (freeBoundR 0 1) (.existsE 1 (freeBoundS 0 1)))

/-- The occurrence-level example yields a free `y` and bound `x` and `y` occurrences. -/
@[book_ref "ch01-ex-free-bound"]
theorem free_and_bound_occurrence_example :
    FOFormula.freeVars freeBoundExample = {1} ∧
    FOFormula.boundVars freeBoundExample = {0, 1} ∧
    FOFormula.freeVars freeBoundExample ≠ ∅ := by
  constructor
  · decide
  constructor <;> decide

/-- Integer evenness and oddness are given by their usual witness equations. -/
abbrev IntegerEven (n : Int) : Prop := Even n
abbrev IntegerOdd (n : Int) : Prop := Odd n

theorem integer_parity_dichotomy (n : Int) : IntegerEven n ∨ IntegerOdd n := by
  exact Int.even_or_odd n

theorem odd_integer_square_is_odd {n : Int} (h : IntegerOdd n) : IntegerOdd (n * n) := by
  rcases h with ⟨m, rfl⟩
  refine ⟨2 * m * m + 2 * m, ?_⟩
  ring

theorem even_and_odd_integer_are_disjoint (n : Int) : ¬ (IntegerEven n ∧ IntegerOdd n) := by
  rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
  omega

theorem even_square_implies_even {n : Int} (h : IntegerEven (n * n)) : IntegerEven n := by
  rcases integer_parity_dichotomy n with heven | hodd
  · exact heven
  · exact False.elim (even_and_odd_integer_are_disjoint (n * n) ⟨h, odd_integer_square_is_odd hodd⟩)

/-- The parity dichotomy, odd-square calculation, and implication formalize the contrapositive, contradiction, and case-analysis strategies. -/
@[book_ref "co1-ex-strategies"]
theorem three_strategies_on_integer_parity (n : Int) :
    (IntegerEven (n * n) → IntegerEven n) ∧
    (IntegerOdd n → IntegerOdd (n * n)) ∧
    (IntegerEven n ∨ IntegerOdd n) := by
  exact ⟨even_square_implies_even, odd_integer_square_is_odd, integer_parity_dichotomy n⟩

/-- On `{0,1}`, the diagonal relation satisfies `∀x ∃y R(x,y)` but not `∃y ∀x R(x,y)`. -/
@[book_ref "co1-prop-quantifier-laws", book_ref "co1-exer-quantifier-order"]
theorem quantifier_order_exercise :
    (∀ x : Fin 2, ∃ y : Fin 2, x = y) ∧ ¬ (∃ y : Fin 2, ∀ x : Fin 2, x = y) := by
  constructor
  · intro x; exact ⟨x, rfl⟩
  · rintro ⟨y, h⟩
    have h01 : (0 : Fin 2) = 1 := (h 0).trans (h 1).symm
    have hne : (0 : Fin 2) ≠ 1 := by decide
    exact hne h01

/-- Exactly the element two of `{0,1,2}` satisfies the indicated predicate. -/
@[book_ref "co1-exer-unique-existence"]
theorem unique_existence_exercise : ∃! x : Fin 3, x = (2 : Fin 3) := by
  refine ⟨2, rfl, ?_⟩
  intro y hy
  exact hy

/-- Exportation holds as a logical equivalence for every triple of propositional formulas. -/
@[book_ref "co1-exer-equivalence-laws"]
theorem exportation_equivalence (P Q R : Formula) :
    LogicalEquiv (.impl (.conj P Q) R) (.impl P (.impl Q R)) := by
  intro v
  cases hP : Formula.eval v P <;> cases hQ : Formula.eval v Q <;> cases hR : Formula.eval v R <;>
    simp [Formula.eval, hP, hQ, hR]

/-- On `{0,1}`, `P(x) := x = 0` varies with `x`, while `Q` is true everywhere. -/
def quantifierExerciseP (x : Fin 2) : Prop := x = 0
def quantifierExerciseQ (_x : Fin 2) : Prop := True

/-- This assignment witnesses the failure of the independent-clause pull-out law when the predicate depends on the quantified variable. -/
@[book_ref "co1-exer-quantifier-laws"]
theorem quantifier_laws_exercise_counterexample :
    ¬ (∀ x : Fin 2, quantifierExerciseP x ∧ quantifierExerciseQ x) ∧
    quantifierExerciseP 0 ∧ (∀ x : Fin 2, quantifierExerciseQ x) ∧
    quantifierExerciseP 0 ∧ ¬ quantifierExerciseP 1 := by
  constructor
  · intro h
    have h1 := h 1
    norm_num [quantifierExerciseP, quantifierExerciseQ] at h1
  constructor
  · rfl
  constructor
  · intro x; trivial
  constructor
  · rfl
  · norm_num [quantifierExerciseP]

end Foundations.LogicAndProof
