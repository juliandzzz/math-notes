module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Zorn
public import Mathlib.ModelTheory.Satisfiability
public meta import WebMeta



@[expose]
public section

/-!
# Proof systems: derivations as inductive objects

This file is the authoritative source for the formal content of the chapter
*Proof systems*. It encodes the implicational fragment of natural deduction as
an inductive family of derivations, proves the structural rule of weakening by
induction on derivations, and checks the soundness of the fragment with respect
to a propositional semantics.

The Typst textbook includes selected regions of this file by marker name; it
does not copy them. Nothing here formalizes the general metatheorems about
Hilbert systems, sequent calculi, or cut elimination: those are stated and
discussed in the chapter, and the module only encodes a genuine special case.
-/

namespace Foundations.ProofSystems

/-- Formulas of the implication-only fragment: atoms and implications. -/
inductive Form : Type
  | atom : Nat → Form
  | impl : Form → Form → Form
  deriving DecidableEq, Repr

/-- Implication, written infix. -/
infixr:60 " ⟶ " => Form.impl

/-- Derivability in the implicational fragment of natural deduction, with the
context represented as a list of formulas.

There are three rules: a hypothesis may be used if it occurs in the context,
`B` may be derived from `Γ` when `A → B` and `A` may be derived from `Γ`
(modus ponens, the elimination rule for implication), and `A → B` may be derived
from `Γ` when `B` may be derived from the context `A :: Γ` (the introduction
rule, which discharges the assumption `A`). -/
inductive Derives : List Form → Form → Prop
  | hyp {Γ A} : A ∈ Γ → Derives Γ A
  | impI {Γ A B} : Derives (A :: Γ) B → Derives Γ (A ⟶ B)
  | impE {Γ A B} : Derives Γ (A ⟶ B) → Derives Γ A → Derives Γ B

/-- The identity derivation: `A` follows from the assumption `A`. -/
theorem derives_self (A : Form) : Derives [A] A :=
  Derives.hyp (List.Mem.head _)

/-- Weakening: a derivation is monotone in its context. This is a structural
rule, and it is proved by induction on the given derivation. -/
theorem Derives.weakening {Γ Δ : List Form} {A : Form}
    (h : ∀ B, B ∈ Γ → B ∈ Δ) (d : Derives Γ A) : Derives Δ A := by
  induction d generalizing Δ with
  | hyp hA => exact Derives.hyp (h _ hA)
  | impI _ ih =>
      apply Derives.impI
      apply ih
      intro B hB
      cases hB with
      | head => exact List.Mem.head _
      | tail _ hB' => exact List.Mem.tail _ (h B hB')
  | impE _ _ ih₁ ih₂ => exact Derives.impE (ih₁ h) (ih₂ h)

/-- A worked derivation: implication is transitive. The context contains the two
implications; the introduction rule discharges the assumption of the antecedent,
and the elimination rule is applied twice inside the scope of that assumption. -/
-- BEGIN: ch03-deriv
theorem derives_trans {A B C : Form} :
    Derives [A ⟶ B, B ⟶ C] (A ⟶ C) := by
  apply Derives.impI
  -- Working in the context `A :: [A ⟶ B, B ⟶ C]`:
  have hAB : Derives [A, A ⟶ B, B ⟶ C] (A ⟶ B) :=
    Derives.hyp (List.Mem.tail A (List.Mem.head _))
  have hA : Derives [A, A ⟶ B, B ⟶ C] A :=
    Derives.hyp (List.Mem.head _)
  have hB : Derives [A, A ⟶ B, B ⟶ C] B :=
    Derives.impE hAB hA
  have hBC : Derives [A, A ⟶ B, B ⟶ C] (B ⟶ C) :=
    Derives.hyp (List.Mem.tail A (List.Mem.tail (A ⟶ B) (List.Mem.head _)))
  exact Derives.impE hBC hB
-- END: ch03-deriv

/-- The `K` axiom of a Hilbert-style presentation is derivable in natural
deduction: from nothing, `A → (B → A)`. The inner introduction rule discharges
`B`, which the hypothesis rule was not allowed to use. -/
theorem derives_K {A B : Form} : Derives ([] : List Form) (A ⟶ B ⟶ A) := by
  apply Derives.impI
  apply Derives.impI
  exact Derives.hyp (List.Mem.tail B (List.Mem.head _))

/-- The `S` axiom is derivable in natural deduction as well. -/
theorem derives_S {A B C : Form} :
    Derives ([] : List Form) ((A ⟶ B ⟶ C) ⟶ (A ⟶ B) ⟶ A ⟶ C) := by
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  -- context: `A :: (A ⟶ B) :: (A ⟶ B ⟶ C) :: []`
  have hABC : Derives [A, A ⟶ B, A ⟶ B ⟶ C] (A ⟶ B ⟶ C) :=
    Derives.hyp (List.Mem.tail A (List.Mem.tail (A ⟶ B) (List.Mem.head _)))
  have hAB : Derives [A, A ⟶ B, A ⟶ B ⟶ C] (A ⟶ B) :=
    Derives.hyp (List.Mem.tail A (List.Mem.head _))
  have hA : Derives [A, A ⟶ B, A ⟶ B ⟶ C] A := Derives.hyp (List.Mem.head _)
  exact Derives.impE (Derives.impE hABC hA) (Derives.impE hAB hA)

/-- Semantic evaluation of an implicational formula: atoms are interpreted by
propositions and implication by the function space, so this is the
propositions-as-types reading of the fragment. -/
def Form.eval (v : Nat → Prop) : Form → Prop
  | Form.atom n => v n
  | Form.impl A B => Form.eval v A → Form.eval v B

/-- Soundness of the toy system: every derivable sequent is semantically valid.
The proof is an induction on the derivation, and the introduction rule is
handled by the function-space interpretation of implication. -/
-- BEGIN: ch03-soundness
theorem soundness {Γ : List Form} {A : Form} (d : Derives Γ A) (v : Nat → Prop)
    (h : ∀ B, B ∈ Γ → Form.eval v B) : Form.eval v A := by
  induction d generalizing v with
  | hyp hA => exact h _ hA
  | impI _ ih =>
      intro hA
      exact ih v (fun B hB => by
        cases hB with
        | head => exact hA
        | tail _ hB' => exact h _ hB')
  | impE _ _ ih₁ ih₂ => exact ih₁ v h (ih₂ v h)
-- END: ch03-soundness

-- BEGIN: ch03-nonvacuity
/-- Soundness has teeth: it refutes sequents that are not semantically valid.
Here `(p → q) → p` is refuted by the valuation making `p` false and `q` true,
so it is not derivable from no hypotheses. -/
theorem not_derives_peirce_antecedent :
    ¬ Derives ([] : List Form) ((Form.atom 0 ⟶ Form.atom 1) ⟶ Form.atom 0) := by
  intro d
  have h : Form.eval (fun n => n = 1) ((Form.atom 0 ⟶ Form.atom 1) ⟶ Form.atom 0) :=
    soundness d (fun n => n = 1) (by intro B hB; cases hB)
  simp only [Form.eval] at h
  exact absurd (h (fun _ => trivial)) (by decide)
-- END: ch03-nonvacuity

end Foundations.ProofSystems



@[expose]
public section

/-!
# Soundness and completeness: the finite case

This file formalizes classical propositional natural deduction, including
Lindenbaum extension, maximally consistent set properties, the truth lemma,
completeness, and compactness. First-order deduction rules are represented
parametrically, and Mathlib's model theory supplies first-order compactness and
the infinite-model consequence. The file does not prove soundness or completeness
for a concrete first-order calculus; those arguments remain in the textbook.

The finite-atom fragment below checks the degenerate case, where compactness
is elementary: over a fixed finite set of atoms the space of valuations is
finite, so every unsatisfiable set of formulas has an unsatisfiable finite
subset. The proof enumerates valuations and collects one falsified formula
for each, matching the chapter's effective enumeration argument.
-/

namespace Foundations.ProofSystems

/-- Formulas of the implication-only fragment over the finite atom set
`Fin n`. -/
inductive IForm (n : Nat) : Type
  | atom : Fin n → IForm n
  | impl : IForm n → IForm n → IForm n
  deriving DecidableEq, Repr

/-- Implication, written infix. -/
infixr:60 " ⟶ᵢ " => IForm.impl

namespace IForm

variable {n : Nat}

/-- Truth-table evaluation of an implicational formula. -/
def evalB (v : Fin n → Bool) : IForm n → Bool
  | atom a => v a
  | impl A B => !evalB v A || evalB v B

/-- Semantic validity: the formula is true under every valuation. Since there
are finitely many valuations, this is a decidable condition; `Taut` is the
proposition, and the finite search is what a decision procedure would perform. -/
def Taut (φ : IForm n) : Prop := ∀ v : Fin n → Bool, evalB v φ = true

/-- A set of formulas is satisfiable when a single valuation makes all of its
members true. -/
def Sat (Γ : Set (IForm n)) : Prop := ∃ v : Fin n → Bool, ∀ φ ∈ Γ, evalB v φ = true

/-- Truth tables respect modus ponens: the tautologies of the fragment are
closed under the elimination rule. -/
theorem taut_mp {A B : IForm n} (h₁ : Taut (A ⟶ᵢ B)) (h₂ : Taut A) : Taut B := by
  intro v
  have h := h₁ v
  simp only [evalB] at h
  rw [h₂ v] at h
  simpa using h

/-- Everything is a tautology when the antecedent is false; in particular the
`K` schema is validated by the truth tables. -/
theorem taut_K (A B : IForm n) : Taut (A ⟶ᵢ B ⟶ᵢ A) := by
  intro v
  simp only [evalB]
  cases hA : evalB v A <;> simp

/-- The `S` schema is a tautology as well, so the two Hilbert axioms of the
implicational fragment are semantically valid. -/
theorem taut_S (A B C : IForm n) : Taut ((A ⟶ᵢ B ⟶ᵢ C) ⟶ᵢ (A ⟶ᵢ B) ⟶ᵢ A ⟶ᵢ C) := by
  intro v
  simp only [evalB]
  cases hA : evalB v A <;> cases hB : evalB v B <;> cases hC : evalB v C <;> simp

/-- Over a finite atom set, every unsatisfiable set of formulas contains a
finite unsatisfiable subset. The proof enumerates the finitely many valuations
and, for each of them, picks one formula of `Γ` that the valuation falsifies. -/
-- BEGIN: ch04-enumeration
theorem exists_finite_unsat_subset (Γ : Set (IForm n)) (h : ¬ Sat Γ) :
    ∃ Γ' : Finset (IForm n), (∀ φ ∈ Γ', φ ∈ Γ) ∧ ¬ Sat {φ | φ ∈ Γ'} := by
  classical
  -- For each valuation there is a formula of `Γ` that it falsifies.
  have hex : ∀ v : Fin n → Bool, ∃ φ ∈ Γ, evalB v φ = false := by
    intro v
    by_contra hv
    apply h
    refine ⟨v, fun φ hφ => ?_⟩
    by_contra hf
    exact hv ⟨φ, hφ, by cases hφ' : evalB v φ <;> simp_all⟩
  choose f hfΓ hfval using hex
  -- Collect those formulas. There is one per valuation, hence finitely many.
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hφ
    exact hfΓ v
  · rintro ⟨v, hv⟩
    have hmem : f v ∈ Finset.univ.image f :=
      Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    have h1 : evalB v (f v) = true := hv (f v) hmem
    rw [hfval v] at h1
    exact absurd h1 (by simp)
-- END: ch04-enumeration

/-- Compactness in the degenerate finite case: over finitely many atoms, a set
of formulas is satisfiable if and only if each of its finite subsets is. The
substantive direction is the contrapositive of the enumeration above. -/
theorem compactness_finite (Γ : Set (IForm n)) :
    Sat Γ ↔ ∀ Γ' : Finset (IForm n), (∀ φ ∈ Γ', φ ∈ Γ) → Sat {φ | φ ∈ Γ'} := by
  constructor
  · rintro ⟨v, hv⟩ Γ' hsub
    exact ⟨v, fun φ hφ => hv φ (hsub φ hφ)⟩
  · intro h
    by_contra hns
    obtain ⟨Γ', hsub, hunsat⟩ := exists_finite_unsat_subset Γ hns
    exact hunsat (h Γ' hsub)

end IForm

end Foundations.ProofSystems



@[expose]
public section

namespace Foundations.ProofSystems

open Foundations.ProofSystems

/-- The formulas of the propositional fragment used in the chapter, including all five propositional constructors. -/
inductive PropFormula : Type
  | atom : Nat → PropFormula
  | bot : PropFormula
  | and : PropFormula → PropFormula → PropFormula
  | or : PropFormula → PropFormula → PropFormula
  | imp : PropFormula → PropFormula → PropFormula
  deriving DecidableEq, Repr

/-- Formulas of the `{→, ⊥}` fragment in which the Hilbert system H is presented. -/
inductive HFormula : Type
  | atom : Nat → HFormula
  | bot : HFormula
  | imp : HFormula → HFormula → HFormula
  deriving DecidableEq, Repr

/-- Axioms of the Hilbert system H: K, S, ex falso, and double-negation elimination. -/
@[book_ref "ch03-def-hilbert"]
inductive HAx : HFormula → Prop
  | k (A B : HFormula) : HAx (.imp A (.imp B A))
  | s (A B C : HFormula) : HAx (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | exFalso (A : HFormula) : HAx (.imp .bot A)
  | dne (A : HFormula) : HAx (.imp (.imp (.imp A .bot) .bot) A)

/-- Finite derivability in H. This inductive tree representation is equivalent to a finite list of axiom, hypothesis, and modus-ponens lines. -/
@[book_ref "ch03-def-hilbert-derivation"]
inductive HDerives (Γ : Finset HFormula) : HFormula → Prop
  | hyp {A} : A ∈ Γ → HDerives Γ A
  | schema {A} : HAx A → HDerives Γ A
  | mp {A B} : HDerives Γ (.imp A B) → HDerives Γ A → HDerives Γ B

/-- The five Hilbert lines for the identity theorem are represented by the corresponding K, S, and MP derivation. -/
@[book_ref "ch03-ex-hilbert-id"]
theorem hilbert_identity (A : HFormula) : HDerives ∅ (.imp A A) := by
  have h₁ : HDerives ∅ (.imp A (.imp (.imp A A) A)) := HDerives.schema (HAx.k A (.imp A A))
  have h₂ : HDerives ∅ (.imp (.imp A (.imp (.imp A A) A)) (.imp (.imp A (.imp A A)) (.imp A A))) := HDerives.schema (HAx.s A (.imp A A) A)
  have h₃ : HDerives ∅ (.imp (.imp A (.imp A A)) (.imp A A)) := HDerives.mp h₂ h₁
  have h₄ : HDerives ∅ (.imp A (.imp A A)) := HDerives.schema (HAx.k A A)
  exact HDerives.mp h₃ h₄

theorem hilbert_weakening {Γ Δ : Finset HFormula} {A : HFormula}
    (h : Γ ⊆ Δ) (d : HDerives Γ A) : HDerives Δ A := by
  induction d with
  | hyp hA => exact HDerives.hyp (h hA)
  | schema hax => exact HDerives.schema hax
  | mp _ _ ih₁ ih₂ => exact HDerives.mp ih₁ ih₂

/-- Hilbert's deduction theorem, for finite contexts: discharging one additional hypothesis preserves derivability. -/
@[book_ref "ch03-thm-deduction"]
theorem hilbert_deduction {Γ : Finset HFormula} {A B : HFormula}
    (d : HDerives (insert A Γ) B) : HDerives Γ (.imp A B) := by
  induction d with
  | hyp hmem =>
      rcases Finset.mem_insert.mp hmem with hBA | hBΓ
      · cases hBA
        exact hilbert_weakening (Finset.empty_subset Γ) (hilbert_identity A)
      · exact HDerives.mp (HDerives.schema (HAx.k _ A)) (HDerives.hyp hBΓ)
  | schema hax =>
      exact HDerives.mp (HDerives.schema (HAx.k _ A)) (HDerives.schema hax)
  | mp hImp hArg ihImp ihArg =>
      rename_i C D
      exact HDerives.mp (HDerives.mp (HDerives.schema (HAx.s A C D)) ihImp) ihArg

/-- Translation of the Hilbert fragment into the corresponding propositional formulas. -/
def HFormula.embed : HFormula → PropFormula
  | .atom n => .atom n
  | .bot => .bot
  | .imp A B => .imp A.embed B.embed

/-- Natural-deduction derivations for the propositional rules in the chapter, with finite open-assumption sets. -/
@[book_ref "ch03-def-nd"]
inductive ND : Finset PropFormula → PropFormula → Prop
  | hyp {Γ A} : A ∈ Γ → ND Γ A
  | impI {Γ A B} : ND (insert A Γ) B → ND Γ (.imp A B)
  | impE {Γ A B} : ND Γ (.imp A B) → ND Γ A → ND Γ B
  | andI {Γ A B} : ND Γ A → ND Γ B → ND Γ (.and A B)
  | andELeft {Γ A B} : ND Γ (.and A B) → ND Γ A
  | andERight {Γ A B} : ND Γ (.and A B) → ND Γ B
  | orILeft {Γ A B} : ND Γ A → ND Γ (.or A B)
  | orIRight {Γ A B} : ND Γ B → ND Γ (.or A B)
  | orE {Γ A B C} : ND Γ (.or A B) → ND (insert A Γ) C → ND (insert B Γ) C → ND Γ C
  | botE {Γ A} : ND Γ .bot → ND Γ A
  | dne {Γ A} : ND Γ (.imp (.imp A .bot) .bot) → ND Γ A

/-- Discharge and scope are represented by implication introduction and the two discharged branches of disjunction elimination. -/
@[book_ref "ch03-def-discharge"]
def DischargeRules : Prop :=
  (∀ Γ A B, ND (insert A Γ) B → ND Γ (.imp A B)) ∧
  (∀ Γ A B C, ND Γ (.or A B) → ND (insert A Γ) C → ND (insert B Γ) C → ND Γ C)

/-- The implication-transitivity derivation with its three nested assumption discharges. -/
@[book_ref "co8-ex-nd-prop"]
theorem nd_implication_transitivity {A B C : Foundations.ProofSystems.Form} :
    Foundations.ProofSystems.Derives []
      ((A ⟶ B) ⟶ ((B ⟶ C) ⟶ (A ⟶ C))) := by
  apply Foundations.ProofSystems.Derives.impI
  apply Foundations.ProofSystems.Derives.impI
  apply Foundations.ProofSystems.Derives.impI
  have hAB : Foundations.ProofSystems.Derives [A, B ⟶ C, A ⟶ B] (A ⟶ B) :=
    Foundations.ProofSystems.Derives.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hA : Foundations.ProofSystems.Derives [A, B ⟶ C, A ⟶ B] A :=
    Foundations.ProofSystems.Derives.hyp (List.Mem.head _)
  have hB : Foundations.ProofSystems.Derives [A, B ⟶ C, A ⟶ B] B :=
    Foundations.ProofSystems.Derives.impE hAB hA
  have hBC : Foundations.ProofSystems.Derives [A, B ⟶ C, A ⟶ B] (B ⟶ C) :=
    Foundations.ProofSystems.Derives.hyp (List.Mem.tail _ (List.Mem.head _))
  exact Foundations.ProofSystems.Derives.impE hBC hB

/-- Weakening holds for the full propositional natural-deduction calculus. -/
@[book_ref "ch03-prop-weakening-nd"]
theorem nd_weakening {Γ Δ : Finset PropFormula} {A : PropFormula}
    (h : Γ ⊆ Δ) (d : ND Γ A) : ND Δ A := by
  induction d generalizing Δ with
  | hyp hA => exact ND.hyp (h hA)
  | impI d ih => exact ND.impI (ih (Finset.insert_subset_insert _ h))
  | impE _ _ ih₁ ih₂ => exact ND.impE (ih₁ h) (ih₂ h)
  | andI _ _ ih₁ ih₂ => exact ND.andI (ih₁ h) (ih₂ h)
  | andELeft _ ih => exact ND.andELeft (ih h)
  | andERight _ ih => exact ND.andERight (ih h)
  | orILeft _ ih => exact ND.orILeft (ih h)
  | orIRight _ ih => exact ND.orIRight (ih h)
  | orE _ _ _ ih₁ ih₂ ih₃ =>
      exact ND.orE (ih₁ h) (ih₂ (Finset.insert_subset_insert _ h)) (ih₃ (Finset.insert_subset_insert _ h))
  | botE _ ih => exact ND.botE (ih h)
  | dne _ ih => exact ND.dne (ih h)

/-- The finite propositional truth-table semantics used for the soundness proof. -/
def eval (v : Nat → Bool) : PropFormula → Bool
  | .atom n => v n
  | .bot => false
  | .and A B => eval v A && eval v B
  | .or A B => eval v A || eval v B
  | .imp A B => !eval v A || eval v B

/-- Every natural-deduction rule preserves propositional truth under a valuation. -/
@[book_ref "ch04-thm-soundness-prop"]
theorem nd_soundness {Γ : Finset PropFormula} {A : PropFormula} (d : ND Γ A)
    (v : Nat → Bool) (hΓ : ∀ B ∈ Γ, eval v B = true) : eval v A = true := by
  induction d generalizing v with
  | hyp hA => exact hΓ _ hA
  | impI d ih =>
      rename_i Γ' X Y
      cases hX : eval v X with
      | false => simp [eval, hX]
      | true =>
          have h' : ∀ C ∈ insert X Γ', eval v C = true := by
            intro C hC
            rcases Finset.mem_insert.mp hC with hCX | hCΓ
            · simpa [hCX] using hX
            · exact hΓ C hCΓ
          have hB := ih v h'
          simp [eval, hX, hB]
  | impE hImpProof hArgProof ih₁ ih₂ =>
      rename_i Γ' X Y
      have hImp := ih₁ v hΓ
      have hX := ih₂ v hΓ
      cases hXval : eval v X with
      | false => simp [hXval] at hX
      | true =>
          cases hYval : eval v Y with
          | false => simp [eval, hXval, hYval] at hImp
          | true => simp
  | andI _ _ ih₁ ih₂ => simp [eval, ih₁ v hΓ, ih₂ v hΓ]
  | andELeft hAndProof ih =>
      rename_i Γ' X Y
      have hAnd : eval v X = true ∧ eval v Y = true := by simpa [eval] using ih v hΓ
      exact hAnd.1
  | andERight hAndProof ih =>
      rename_i Γ' X Y
      have hAnd : eval v X = true ∧ eval v Y = true := by simpa [eval] using ih v hΓ
      exact hAnd.2
  | orILeft _ ih => simp [eval, ih v hΓ]
  | orIRight _ ih => simp [eval, ih v hΓ]
  | orE hOrProof hXProof hYProof ih₁ ih₂ ih₃ =>
      rename_i Γ' X Y Z
      have hOr : eval v X = true ∨ eval v Y = true := by simpa [eval] using ih₁ v hΓ
      rcases hOr with hX | hY
      · have h' : ∀ D ∈ insert X Γ', eval v D = true := by
          intro D hD
          rcases Finset.mem_insert.mp hD with hDA | hDΓ
          · simpa [hDA] using hX
          · exact hΓ D hDΓ
        exact ih₂ v h'
      · have h' : ∀ D ∈ insert Y Γ', eval v D = true := by
          intro D hD
          rcases Finset.mem_insert.mp hD with hDB | hDΓ
          · simpa [hDB] using hY
          · exact hΓ D hDΓ
        exact ih₃ v h'
  | botE _ ih => have h := ih v hΓ; simp [eval] at h
  | dne hDneProof ih =>
      rename_i Γ' X
      have hDne := ih v hΓ
      cases hX : eval v X <;> simp [eval, hX] at hDne ⊢

/-- Provability from an arbitrary theory is witnessed by a derivation from a finite subset. -/
@[book_ref "ch04-def-provability"]
def ProvableFrom {F : Type} (Derives : Finset F → F → Prop)
    (T : Set F) (φ : F) : Prop :=
  ∃ T₀ : Finset F, (∀ ψ ∈ T₀, ψ ∈ T) ∧ Derives T₀ φ

/-- Provability from a theory is monotone under enlargement of its assumptions. -/
theorem ProvableFrom.mono {F : Type} {Derives : Finset F → F → Prop}
    {T U : Set F} {φ : F} (hTU : T ⊆ U)
    (h : ProvableFrom Derives T φ) : ProvableFrom Derives U φ := by
  rcases h with ⟨T₀, hT₀, d⟩
  exact ⟨T₀, fun ψ hψ => hTU (hT₀ ψ hψ), d⟩

/-- Any member of a theory is derivable when it has a singleton identity derivation. -/
theorem ProvableFrom.of_mem {F : Type} {Derives : Finset F → F → Prop}
    {T : Set F} {φ : F} (hφ : φ ∈ T) (hId : Derives {φ} φ) :
    ProvableFrom Derives T φ := by
  refine ⟨{φ}, ?_, hId⟩
  intro ψ hψ
  have hEq : ψ = φ := Finset.mem_singleton.mp hψ
  subst ψ
  exact hφ

/-- Consistency of a theory relative to its calculus and contradiction formula. -/
@[book_ref "ch04-def-theory"]
def IsConsistent {F : Type} (Derives : Finset F → F → Prop) (bot : F)
    (T : Set F) : Prop := ¬ ProvableFrom Derives T bot

/-- Deductive closure of a theory relative to its calculus. -/
@[book_ref "ch04-def-theory"]
def IsDeductivelyClosed {F : Type} (Derives : Finset F → F → Prop)
    (T : Set F) : Prop := ∀ φ, ProvableFrom Derives T φ → φ ∈ T

/-- Syntactic completeness of a theory relative to a negation operation. -/
@[book_ref "ch04-def-theory"]
def IsSyntacticallyComplete {F : Type} (Derives : Finset F → F → Prop)
    (neg : F → F) (T : Set F) : Prop :=
  ∀ φ, ProvableFrom Derives T φ ∨ ProvableFrom Derives T (neg φ)

/-- A maximally consistent theory is consistent and every formula outside it makes its extension inconsistent. -/
@[book_ref "ch04-def-maximally-consistent"]
def MaximallyConsistent {F : Type} (Derives : Finset F → F → Prop)
    (bot : F) (T : Set F) : Prop :=
  IsConsistent Derives bot T ∧
    ∀ φ, φ ∉ T → ProvableFrom Derives (T ∪ {φ}) bot

/-- Hilbert axioms and derivations translate into the matching natural-deduction rules. -/
@[book_ref "ch03-thm-hilbert-to-nd"]
theorem hilbert_to_nd {Γ : Finset HFormula} {A : HFormula} (d : HDerives Γ A) :
    ND (Γ.image HFormula.embed) A.embed := by
  induction d with
  | hyp hA => exact ND.hyp (Finset.mem_image_of_mem HFormula.embed hA)
  | schema hax =>
      cases hax with
      | k A B =>
          apply ND.impI
          apply ND.impI
          exact ND.hyp (by simp)
      | s A B C =>
          apply ND.impI
          apply ND.impI
          apply ND.impI
          have hABC : ND (insert A.embed (insert (PropFormula.imp A.embed B.embed) (insert (PropFormula.imp A.embed (PropFormula.imp B.embed C.embed)) (Γ.image HFormula.embed)))) (PropFormula.imp A.embed (PropFormula.imp B.embed C.embed)) := ND.hyp (by simp)
          have hAB : ND (insert A.embed (insert (PropFormula.imp A.embed B.embed) (insert (PropFormula.imp A.embed (PropFormula.imp B.embed C.embed)) (Γ.image HFormula.embed)))) (PropFormula.imp A.embed B.embed) := ND.hyp (by simp)
          have hA : ND (insert A.embed (insert (PropFormula.imp A.embed B.embed) (insert (PropFormula.imp A.embed (PropFormula.imp B.embed C.embed)) (Γ.image HFormula.embed)))) A.embed := ND.hyp (by simp)
          exact ND.impE (ND.impE hABC hA) (ND.impE hAB hA)
      | exFalso A =>
          apply ND.impI
          exact ND.botE (ND.hyp (by simp [HFormula.embed]))
      | dne A =>
          apply ND.impI
          exact ND.dne (ND.hyp (by simp [HFormula.embed]))
  | mp _ _ ih₁ ih₂ => exact ND.impE ih₁ ih₂

/-- The composition formula is a theorem using only the K/S implicational basis and modus ponens. -/
@[book_ref "ch03-exer-hilbert-derivation"]
theorem hilbert_implication_transitivity {A B C : HFormula} :
    HDerives ∅ (.imp (.imp A B) (.imp (.imp B C) (.imp A C))) := by
  have d₀ : HDerives
      (insert A (insert (.imp B C) (insert (.imp A B) ∅))) C := by
    have hAB : HDerives (insert A (insert (.imp B C) (insert (.imp A B) ∅))) (.imp A B) :=
      HDerives.hyp (by simp)
    have hA : HDerives (insert A (insert (.imp B C) (insert (.imp A B) ∅))) A :=
      HDerives.hyp (by simp)
    have hB := HDerives.mp hAB hA
    have hBC : HDerives (insert A (insert (.imp B C) (insert (.imp A B) ∅))) (.imp B C) :=
      HDerives.hyp (by simp)
    exact HDerives.mp hBC hB
  have d₁ : HDerives (insert (.imp B C) (insert (.imp A B) ∅)) (.imp A C) :=
    hilbert_deduction d₀
  have d₂ : HDerives (insert (.imp A B) ∅) (.imp (.imp B C) (.imp A C)) :=
    hilbert_deduction d₁
  exact hilbert_deduction d₂

/-- Countermodels showing both eigenvariable side conditions are necessary. -/
@[book_ref "co8-ex-eigenvariable-failure"]
theorem eigenvariable_counterexamples :
    (∃ P : Nat → Prop, P 0 ∧ ¬ ∀ n, P n) ∧
    (∃ R : Bool → Bool → Prop, (∀ x, ∃ y, R x y) ∧ ¬ ∃ x, R x x) := by
  refine ⟨⟨fun n => n = 0, rfl, ?_⟩, ⟨fun x y => x ≠ y, ?_, ?_⟩⟩
  · intro hall
    have h := hall 1
    simp at h
  · intro x
    exact ⟨!x, by cases x <;> simp⟩
  · rintro ⟨x, hxx⟩
    exact hxx rfl

/-- The syntactic interface needed to state first-order natural-deduction rules. `subst A x t` is
capture-avoiding substitution of `t` for free occurrences of `x` in `A`; `freeVars A` is its
set of free variables. These fields are the signature operations presupposed by the textbook rule
schemas. -/
structure FirstOrderSyntax where
  Var : Type
  Term : Type
  Formula : Type
  [formulaDecidableEq : DecidableEq Formula]
  falsum : Formula
  and : Formula → Formula → Formula
  or : Formula → Formula → Formula
  imp : Formula → Formula → Formula
  all : Var → Formula → Formula
  ex : Var → Formula → Formula
  varTerm : Var → Term
  equal : Term → Term → Formula
  subst : Formula → Var → Term → Formula
  freeVars : Formula → Set Var

attribute [instance] FirstOrderSyntax.formulaDecidableEq

/-- First-order natural deduction over a syntax interface, extending classical
propositional natural deduction by the quantifier and equality rules. -/
@[book_ref "co8-def-nd-fo"]
inductive FirstOrderND (S : FirstOrderSyntax) : Finset S.Formula → S.Formula → Prop
  | hyp {Γ A} : A ∈ Γ → FirstOrderND S Γ A
  | impI {Γ A B} : FirstOrderND S (insert A Γ) B → FirstOrderND S Γ (S.imp A B)
  | impE {Γ A B} : FirstOrderND S Γ (S.imp A B) → FirstOrderND S Γ A → FirstOrderND S Γ B
  | andI {Γ A B} : FirstOrderND S Γ A → FirstOrderND S Γ B → FirstOrderND S Γ (S.and A B)
  | andELeft {Γ A B} : FirstOrderND S Γ (S.and A B) → FirstOrderND S Γ A
  | andERight {Γ A B} : FirstOrderND S Γ (S.and A B) → FirstOrderND S Γ B
  | orILeft {Γ A B} : FirstOrderND S Γ A → FirstOrderND S Γ (S.or A B)
  | orIRight {Γ A B} : FirstOrderND S Γ B → FirstOrderND S Γ (S.or A B)
  | orE {Γ A B C} : FirstOrderND S Γ (S.or A B) →
      FirstOrderND S (insert A Γ) C → FirstOrderND S (insert B Γ) C → FirstOrderND S Γ C
  | botE {Γ A} : FirstOrderND S Γ S.falsum → FirstOrderND S Γ A
  | dne {Γ A} : FirstOrderND S Γ (S.imp (S.imp A S.falsum) S.falsum) → FirstOrderND S Γ A
  | forallI {Γ A x y}
      (d : FirstOrderND S Γ (S.subst A x (S.varTerm y)))
      (hyΓ : ∀ B ∈ Γ, y ∉ S.freeVars B)
      (hyA : y ∉ S.freeVars (S.all x A) ∨ y = x) :
      FirstOrderND S Γ (S.all x A)
  | forallE {Γ A x t} :
      FirstOrderND S Γ (S.all x A) → FirstOrderND S Γ (S.subst A x t)
  | existsI {Γ A x t} :
      FirstOrderND S Γ (S.subst A x t) → FirstOrderND S Γ (S.ex x A)
  | existsE {Γ A x y C}
      (hExists : FirstOrderND S Γ (S.ex x A))
      (hBody : FirstOrderND S (insert (S.subst A x (S.varTerm y)) Γ) C)
      (hyC : y ∉ S.freeVars C)
      (hyExists : y ∉ S.freeVars (S.ex x A))
      (hyΓ : ∀ B ∈ Γ, y ∉ S.freeVars B) :
      FirstOrderND S Γ C
  | eqI {Γ t} : FirstOrderND S Γ (S.equal t t)
  | eqE {Γ A x s t} :
      FirstOrderND S Γ (S.equal s t) →
      FirstOrderND S Γ (S.subst A x s) →
      FirstOrderND S Γ (S.subst A x t)

namespace FirstOrderMathlib

/-- The free-variable support of terms is transported through Mathlib's locally nameless relabeling. -/
theorem mem_varFinsetLeft_relabelAux {L : FirstOrder.Language} {α β : Type*} {n m : Nat}
    [DecidableEq α] [DecidableEq β]
    (g : α → β ⊕ Fin m) (t : L.Term (α ⊕ Fin n)) (b : β) :
    b ∈ (t.relabel (FirstOrder.Language.BoundedFormula.relabelAux g n)).varFinsetLeft ↔
      ∃ a, a ∈ t.varFinsetLeft ∧ g a = Sum.inl b := by
  classical
  induction t with
  | var u =>
      cases u with
      | inl a =>
          cases h : g a with
          | inl z =>
              simp [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.varFinsetLeft,
                FirstOrder.Language.BoundedFormula.relabelAux, h, eq_comm]
          | inr i =>
              simp [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.varFinsetLeft,
                FirstOrder.Language.BoundedFormula.relabelAux, h]
      | inr i =>
          simp [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.varFinsetLeft,
            FirstOrder.Language.BoundedFormula.relabelAux]
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.varFinsetLeft,
        Finset.mem_biUnion, Finset.mem_univ, true_and, ih]
      constructor
      · rintro ⟨i, a, ha, hga⟩
        exact ⟨a, ⟨i, ha⟩, hga⟩
      · rintro ⟨a, ⟨i, ha⟩, hga⟩
        exact ⟨i, a, ha, hga⟩

/-- The free variables of a formula after relabeling are exactly the old free variables
whose labels map to free-variable labels (rather than bound-variable slots). -/
theorem mem_freeVarFinset_relabel {L : FirstOrder.Language} {α β : Type*} {n m : Nat}
    [DecidableEq α] [DecidableEq β]
    (g : α → β ⊕ Fin m) (A : L.BoundedFormula α n) (b : β) :
    b ∈ (A.relabel g).freeVarFinset ↔
      ∃ a, a ∈ A.freeVarFinset ∧ g a = Sum.inl b := by
  classical
  induction A with
  | falsum => simp
  | equal t₁ t₂ =>
      simp only [FirstOrder.Language.BoundedFormula.relabel, FirstOrder.Language.BoundedFormula.mapTermRel,
        FirstOrder.Language.BoundedFormula.freeVarFinset, Finset.mem_union, mem_varFinsetLeft_relabelAux]
      constructor
      · rintro (⟨a, ha, hga⟩ | ⟨a, ha, hga⟩)
        · exact ⟨a, Or.inl ha, hga⟩
        · exact ⟨a, Or.inr ha, hga⟩
      · rintro ⟨a, ha | ha, hga⟩
        · exact Or.inl ⟨a, ha, hga⟩
        · exact Or.inr ⟨a, ha, hga⟩
  | rel R ts =>
      simp only [FirstOrder.Language.BoundedFormula.relabel, FirstOrder.Language.BoundedFormula.mapTermRel,
        FirstOrder.Language.BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and, mem_varFinsetLeft_relabelAux]
      constructor
      · rintro ⟨i, a, ha, hga⟩
        exact ⟨a, ⟨i, ha⟩, hga⟩
      · rintro ⟨a, ⟨i, ha⟩, hga⟩
        exact ⟨i, a, ha, hga⟩
  | imp A B ihA ihB =>
      rw [FirstOrder.Language.BoundedFormula.relabel_imp]
      simp only [FirstOrder.Language.BoundedFormula.freeVarFinset, Finset.mem_union, ihA, ihB]
      constructor
      · rintro (⟨a, ha, hga⟩ | ⟨a, ha, hga⟩)
        · exact ⟨a, Or.inl ha, hga⟩
        · exact ⟨a, Or.inr ha, hga⟩
      · rintro ⟨a, ha | ha, hga⟩
        · exact Or.inl ⟨a, ha, hga⟩
        · exact Or.inr ⟨a, ha, hga⟩
  | all A ih =>
      rw [FirstOrder.Language.BoundedFormula.relabel_all]
      simpa [FirstOrder.Language.BoundedFormula.freeVarFinset] using ih

end FirstOrderMathlib

/-- Map the named variable bound by a quantifier to Mathlib's one-element bound-variable slot. -/
def FirstOrderSyntax.mathlibBinder (x : Nat) : Nat → Nat ⊕ Fin 1 :=
  fun y => if y = x then Sum.inr (Fin.last 0) else Sum.inl y

/-- Abstract `x` in a named-variable formula to obtain a one-bound-variable formula. -/
def FirstOrderSyntax.mathlibBoundBody {L : FirstOrder.Language} (x : Nat)
    (A : L.Formula Nat) : L.BoundedFormula Nat 1 :=
  FirstOrder.Language.BoundedFormula.relabel (FirstOrderSyntax.mathlibBinder x) A

/-- Bind a named free variable in a Mathlib formula. -/
def FirstOrderSyntax.mathlibForall {L : FirstOrder.Language} (x : Nat)
    (A : L.Formula Nat) : L.Formula Nat :=
  (FirstOrderSyntax.mathlibBoundBody x A).all

/-- Existential quantification of a named free variable in a Mathlib formula. -/
def FirstOrderSyntax.mathlibExists {L : FirstOrder.Language} (x : Nat)
    (A : L.Formula Nat) : L.Formula Nat :=
  (FirstOrderSyntax.mathlibBoundBody x A).ex

/-- Capture-avoiding substitution in the concrete Mathlib syntax. -/
def FirstOrderSyntax.mathlibSubst {L : FirstOrder.Language} (A : L.Formula Nat) (x : Nat)
    (t : L.Term Nat) : L.Formula Nat :=
  A.subst (fun y => if y = x then t else (FirstOrder.Language.Term.var y : L.Term Nat))

/-- The concrete first-order syntax associated to a Mathlib first-order language. Formulas use
named free variables over `Nat`; quantifiers bind a variable by moving it into Mathlib's locally
nameless bound-variable representation, and `subst` is Mathlib's capture-avoiding substitution. -/
noncomputable def FirstOrderSyntax.ofMathlibLanguage (L : FirstOrder.Language) : FirstOrderSyntax := by
  classical
  exact {
    Var := Nat
    Term := L.Term Nat
    Formula := L.Formula Nat
    formulaDecidableEq := inferInstance
    falsum := (⊥ : L.Formula Nat)
    and := fun A B => A ⊓ B
    or := fun A B => A ⊔ B
    imp := fun A B => A.imp B
    all := FirstOrderSyntax.mathlibForall
    ex := FirstOrderSyntax.mathlibExists
    varTerm := FirstOrder.Language.Term.var
    equal := FirstOrder.Language.Term.equal
    subst := FirstOrderSyntax.mathlibSubst
    freeVars := fun A => {y | y ∈ A.freeVarFinset}
  }

namespace FirstOrderMathlib

/-- Relabeling variables commutes with term substitution. -/
theorem term_subst_after_relabel {L : FirstOrder.Language} {α β γ : Type*}
    (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with
  | var => rfl
  | func f ts ih => simp [FirstOrder.Language.Term.relabel, ih]

/-- Term substitution commutes with relabeling of the resulting variables. -/
theorem term_relabel_after_subst {L : FirstOrder.Language} {α β γ : Type*}
    (t : L.Term α) (f : α → L.Term β) (g : β → γ) :
    (t.subst f).relabel g = t.subst (FirstOrder.Language.Term.relabel g ∘ f) := by
  induction t with
  | var => rfl
  | func f ts ih => simp [FirstOrder.Language.Term.relabel, ih]

/-- Apply a renaming to free variables while preserving all bound-variable slots. -/
def relabelFree {L : FirstOrder.Language} {α β : Type*} (e : α → β) {n : Nat}
    (A : L.BoundedFormula α n) : L.BoundedFormula β n :=
  A.mapTermRel (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id)

/-- With no newly introduced bound slots, Mathlib's bounded relabeling agrees with relabelFree
up to the canonical cast of the bound-variable index. -/
theorem relabelAux_inl {α β : Type*} (e : α → β) (n : Nat) :
    FirstOrder.Language.BoundedFormula.relabelAux (Sum.inl ∘ e) n = Sum.map e (Fin.natAdd 0) := by
  funext v
  cases v with
  | inl a => simp [FirstOrder.Language.BoundedFormula.relabelAux]
  | inr i => simp [FirstOrder.Language.BoundedFormula.relabelAux]

theorem relabel_to_relabelFree {L : FirstOrder.Language} {α β : Type*} {n : Nat}
    (A : L.BoundedFormula α n) (e : α → β) :
    A.relabel (Sum.inl ∘ e) =
      (relabelFree e A).castLE (ge_of_eq (zero_add n)) := by
  simp only [FirstOrder.Language.BoundedFormula.relabel, relabelAux_inl]
  induction A with
  | falsum => rfl
  | equal =>
      simp [relabelFree, Fin.natAdd_zero, Fin.castLE_of_eq,
        FirstOrder.Language.BoundedFormula.castLE, FirstOrder.Language.BoundedFormula.mapTermRel]
  | rel =>
      simp only [relabelFree, Fin.natAdd_zero, FirstOrder.Language.BoundedFormula.castLE,
        FirstOrder.Language.BoundedFormula.mapTermRel]
      congr 1
      funext i
      simp [FirstOrder.Language.Term.relabel_relabel, Function.comp_def, Fin.castLE_of_eq]
  | imp A B ihA ihB =>
      simp_all [relabelFree, FirstOrder.Language.BoundedFormula.mapTermRel,
        FirstOrder.Language.BoundedFormula.castLE]
  | all A ih =>
      simp_all [relabelFree, FirstOrder.Language.BoundedFormula.mapTermRel,
        FirstOrder.Language.BoundedFormula.castLE]

/-- Free-variable relabelings compose while leaving bound slots unchanged. -/
theorem relabelFree_comp {L : FirstOrder.Language} {α β γ : Type*} {n : Nat}
    (A : L.BoundedFormula α n) (e : α → β) (f : β → γ) :
    relabelFree f (relabelFree e A) = relabelFree (f ∘ e) A := by
  unfold relabelFree
  rw [FirstOrder.Language.BoundedFormula.mapTermRel_mapTermRel]
  congr 1
  funext n t
  simp only [Function.comp_apply]
  rw [FirstOrder.Language.Term.relabel_relabel]
  congr 1
  funext x
  cases x <;> rfl

/-- Formula-level relabeling composes in the covariant direction. -/
theorem formula_relabel_comp {L : FirstOrder.Language} {α β γ : Type*}
    (A : L.Formula α) (e : α → β) (f : β → γ) :
    FirstOrder.Language.Formula.relabel f (FirstOrder.Language.Formula.relabel e A) =
      FirstOrder.Language.Formula.relabel (f ∘ e) A := by
  change FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ f)
      (FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ e) A) =
    FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ (f ∘ e)) A
  rw [relabel_to_relabelFree (A := A) (e := f ∘ e)]
  rw [relabel_to_relabelFree
    (A := FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ e) A) (e := f)]
  rw [relabel_to_relabelFree (A := A) (e := e)]
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl]
  exact relabelFree_comp A e f

/-- Formula relabeling is the variable-only map when the formula has no in-scope binders. -/
theorem formula_relabel_eq_relabelFree {L : FirstOrder.Language} {α β : Type*}
    (A : L.Formula α) (e : α → β) :
    FirstOrder.Language.Formula.relabel e A = relabelFree e A := by
  change FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ e) A = relabelFree e A
  rw [relabel_to_relabelFree]
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl]

/-- Abstract one named variable while retaining all other free variables. -/
def namedBinder {α : Type*} [DecidableEq α] (x : α) : α → α ⊕ Fin 1 :=
  fun y => if y = x then Sum.inr (Fin.last 0) else Sum.inl y

/-- The new bound slot commutes with a free-variable renaming. -/
theorem namedBinder_relabelAux_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : α) (e : α → β) (he : Function.Injective e) (n : Nat) :
    Sum.map e id ∘ FirstOrder.Language.BoundedFormula.relabelAux (namedBinder x) n =
      FirstOrder.Language.BoundedFormula.relabelAux (namedBinder (e x)) n ∘ Sum.map e id := by
  funext z
  cases z with
  | inl y =>
      by_cases hy : y = x
      · subst y
        simp [namedBinder, FirstOrder.Language.BoundedFormula.relabelAux]
      · have hne : e y ≠ e x := fun hxy => hy (he hxy)
        simp [namedBinder, FirstOrder.Language.BoundedFormula.relabelAux, hy, hne]
  | inr i => simp [FirstOrder.Language.BoundedFormula.relabelAux]

/-- Relabeling free variables commutes with binding a named variable. -/
theorem relabelFree_namedBinder {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {n : Nat} (A : L.BoundedFormula α n)
    (x : α) (e : α → β) (he : Function.Injective e) :
    relabelFree e (FirstOrder.Language.BoundedFormula.relabel (namedBinder x) A) =
      FirstOrder.Language.BoundedFormula.relabel (namedBinder (e x)) (relabelFree e A) := by
  induction A with
  | falsum => rfl
  | equal =>
      simp only [relabelFree, FirstOrder.Language.BoundedFormula.relabel,
        FirstOrder.Language.BoundedFormula.mapTermRel, FirstOrder.Language.Term.relabel_relabel]
      rw [namedBinder_relabelAux_comm x e he]
  | rel =>
      simp only [relabelFree, FirstOrder.Language.BoundedFormula.relabel,
        FirstOrder.Language.BoundedFormula.mapTermRel]
      congr 1
      funext i
      simp only [FirstOrder.Language.Term.relabel_relabel]
      rw [namedBinder_relabelAux_comm x e he]
  | imp A B ihA ihB =>
      simp_all [relabelFree, FirstOrder.Language.BoundedFormula.relabel,
        FirstOrder.Language.BoundedFormula.mapTermRel]
  | all A ih =>
      simp_all [relabelFree, FirstOrder.Language.BoundedFormula.relabel,
        FirstOrder.Language.BoundedFormula.mapTermRel]

/-- The named-variable binder transports along an injective renaming of free variables. -/
theorem mathlibBoundBody_relabel {L : FirstOrder.Language} (A : L.Formula Nat) (x : Nat)
    (e : Nat → Nat) (he : Function.Injective e) :
    relabelFree e (FirstOrderSyntax.mathlibBoundBody x A) =
      FirstOrderSyntax.mathlibBoundBody (e x) (FirstOrder.Language.Formula.relabel e A) := by
  change relabelFree e (FirstOrder.Language.BoundedFormula.relabel
      (FirstOrderSyntax.mathlibBinder x) A) =
    FirstOrder.Language.BoundedFormula.relabel (FirstOrderSyntax.mathlibBinder (e x))
      (FirstOrder.Language.Formula.relabel e A)
  rw [formula_relabel_eq_relabelFree]
  change relabelFree e
      (FirstOrder.Language.BoundedFormula.relabel (namedBinder x) A) =
    FirstOrder.Language.BoundedFormula.relabel (namedBinder (e x)) (relabelFree e A)
  exact relabelFree_namedBinder (A := A) x e he

/-- Universal quantification commutes with an injective free-variable renaming. -/
theorem FirstOrderSyntax.mathlibForall_relabel {L : FirstOrder.Language} (A : L.Formula Nat)
    (x : Nat) (e : Nat → Nat) (he : Function.Injective e) :
    FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibForall x A) =
      FirstOrderSyntax.mathlibForall (e x) (FirstOrder.Language.Formula.relabel e A) := by
  change (FirstOrderSyntax.mathlibBoundBody x A).all.relabel (Sum.inl ∘ e) =
    (FirstOrderSyntax.mathlibBoundBody (e x) (FirstOrder.Language.Formula.relabel e A)).all
  rw [FirstOrder.Language.BoundedFormula.relabel_all]
  rw [relabel_to_relabelFree
    (A := FirstOrderSyntax.mathlibBoundBody x A) (e := e)]
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl]
  exact congrArg FirstOrder.Language.BoundedFormula.all
    (mathlibBoundBody_relabel A x e he)

/-- Existential quantification commutes with an injective free-variable renaming. -/
theorem FirstOrderSyntax.mathlibExists_relabel {L : FirstOrder.Language} (A : L.Formula Nat)
    (x : Nat) (e : Nat → Nat) (he : Function.Injective e) :
    FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibExists x A) =
      FirstOrderSyntax.mathlibExists (e x) (FirstOrder.Language.Formula.relabel e A) := by
  change (FirstOrderSyntax.mathlibBoundBody x A).ex.relabel (Sum.inl ∘ e) =
    (FirstOrderSyntax.mathlibBoundBody (e x) (FirstOrder.Language.Formula.relabel e A)).ex
  rw [FirstOrder.Language.BoundedFormula.relabel_ex]
  rw [relabel_to_relabelFree
    (A := FirstOrderSyntax.mathlibBoundBody x A) (e := e)]
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl]
  exact congrArg FirstOrder.Language.BoundedFormula.ex
    (mathlibBoundBody_relabel A x e he)

/-- Formula substitution commutes with relabeling of its result. -/
theorem formula_subst_relabel {L : FirstOrder.Language} {α β γ : Type*}
    (A : L.Formula α) (f : α → L.Term β) (e : β → γ) :
    FirstOrder.Language.Formula.relabel e (A.subst f) =
      A.subst (fun x => (f x).relabel e) := by
  change (A.subst f).relabel (Sum.inl ∘ e) = A.subst (fun x => (f x).relabel e)
  rw [relabel_to_relabelFree]
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl, relabelFree,
    FirstOrder.Language.BoundedFormula.subst]
  rw [FirstOrder.Language.BoundedFormula.mapTermRel_mapTermRel]
  congr 1
  funext n t
  simp only [Function.comp_apply]
  rw [term_relabel_after_subst]
  congr 1
  funext x
  cases x with
  | inl a => simp [FirstOrder.Language.Term.relabel_relabel, Function.comp_def]
  | inr i => simp

/-- Substituting after relabeling a formula is the same as composing the variable maps. -/
theorem formula_relabel_subst {L : FirstOrder.Language} {α β γ : Type*}
    (A : L.Formula α) (e : α → β) (g : β → L.Term γ) :
    (FirstOrder.Language.Formula.relabel e A).subst g = A.subst (g ∘ e) := by
  change (FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ e) A).subst g = A.subst (g ∘ e)
  rw [relabel_to_relabelFree]
  simp only [FirstOrder.Language.BoundedFormula.castLE_rfl, relabelFree,
    FirstOrder.Language.BoundedFormula.subst]
  rw [FirstOrder.Language.BoundedFormula.mapTermRel_mapTermRel]
  congr 1
  funext n t
  simp only [Function.comp_apply]
  rw [term_subst_after_relabel]
  congr 1
  funext x
  cases x with
  | inl a => simp [Function.comp_def]
  | inr i => simp

/-- Substituting into a term depends only on the free variables that occur in it. -/
theorem term_subst_congr_left {L : FirstOrder.Language} {α β γ : Type*}
    [DecidableEq α] (t : L.Term (α ⊕ β)) (f g : α → L.Term γ)
    (h : ∀ a ∈ t.varFinsetLeft, f a = g a) :
    t.subst (Sum.elim (FirstOrder.Language.Term.relabel Sum.inl ∘ f)
      (FirstOrder.Language.Term.var ∘ Sum.inr)) =
    t.subst (Sum.elim (FirstOrder.Language.Term.relabel Sum.inl ∘ g)
      (FirstOrder.Language.Term.var ∘ Sum.inr)) := by
  induction t with
  | var v =>
      cases v with
      | inl a =>
          have ha : f a = g a := h a (by simp [FirstOrder.Language.Term.varFinsetLeft])
          simpa using congrArg (FirstOrder.Language.Term.relabel Sum.inl) ha
      | inr b => rfl
  | func f ts ih =>
      simp only [FirstOrder.Language.Term.subst]
      congr 1
      funext i
      apply ih i
      intro a ha
      apply h a
      simp only [FirstOrder.Language.Term.varFinsetLeft, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨i, ha⟩

/-- Formula substitution depends only on the formula's free-variable support. -/
theorem formula_subst_congr_freeVar {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] {n : Nat} (A : L.BoundedFormula α n) (f g : α → L.Term β)
    (h : ∀ a ∈ A.freeVarFinset, f a = g a) : A.subst f = A.subst g := by
  classical
  induction A with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [FirstOrder.Language.BoundedFormula.subst,
        FirstOrder.Language.BoundedFormula.mapTermRel]
      congr 1
      · apply term_subst_congr_left
        intro a ha
        apply h a
        simp [FirstOrder.Language.BoundedFormula.freeVarFinset, ha]
      · apply term_subst_congr_left
        intro a ha
        apply h a
        simp [FirstOrder.Language.BoundedFormula.freeVarFinset, ha]
  | rel R ts =>
      simp only [FirstOrder.Language.BoundedFormula.subst,
        FirstOrder.Language.BoundedFormula.mapTermRel]
      congr 1
      funext i
      apply term_subst_congr_left
      intro a ha
      have hA : a ∈ (FirstOrder.Language.BoundedFormula.rel R ts).freeVarFinset := by
        simp only [FirstOrder.Language.BoundedFormula.freeVarFinset, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact ⟨i, ha⟩
      exact h a hA
  | imp A B ihA ihB =>
      simp only [FirstOrder.Language.BoundedFormula.subst,
        FirstOrder.Language.BoundedFormula.mapTermRel]
      congr 1
      · apply ihA
        intro a ha
        apply h a
        exact Finset.mem_union_left _ ha
      · apply ihB
        intro a ha
        apply h a
        exact Finset.mem_union_right _ ha
  | all A ih =>
      simp only [FirstOrder.Language.BoundedFormula.subst,
        FirstOrder.Language.BoundedFormula.mapTermRel]
      congr 1
      exact ih h

/-- Substitution by each variable leaves a bounded formula unchanged. -/
theorem formula_subst_var {L : FirstOrder.Language} {α : Type*} (A : L.Formula α) :
    A.subst (FirstOrder.Language.Term.var : α → L.Term α) = A := by
  rw [FirstOrder.Language.BoundedFormula.subst]
  have hterm {n : Nat} (t : L.Term (α ⊕ Fin n)) :
      t.subst (Sum.elim
        (FirstOrder.Language.Term.relabel Sum.inl ∘
          (FirstOrder.Language.Term.var : α → L.Term α))
        (FirstOrder.Language.Term.var ∘ Sum.inr)) = t := by
    induction t with
    | var v => cases v <;> simp [FirstOrder.Language.Term.relabel]
    | func f ts ih => simp [ih]
  have htermMap :
      (fun (n : Nat) (t : L.Term (α ⊕ Fin n)) =>
        t.subst (Sum.elim
          (FirstOrder.Language.Term.relabel Sum.inl ∘
            (FirstOrder.Language.Term.var : α → L.Term α))
          (FirstOrder.Language.Term.var ∘ Sum.inr))) =
        (fun _ => id) := by
    funext n t
    exact hterm t
  rw [htermMap]
  exact FirstOrder.Language.BoundedFormula.mapTermRel_id_id_id A

/-- Relabeling does not change a formula with no free variables. -/
theorem formula_relabel_eq_of_closed {L : FirstOrder.Language} {α : Type*}
    [DecidableEq α] (A : L.Formula α) (e : α → α) (hA : A.freeVarFinset = ∅) :
    FirstOrder.Language.Formula.relabel e A = A := by
  calc
    FirstOrder.Language.Formula.relabel e A =
        (FirstOrder.Language.Formula.relabel e A).subst
          (FirstOrder.Language.Term.var : α → L.Term α) :=
      (formula_subst_var _).symm
    _ = A.subst (fun x => FirstOrder.Language.Term.var (e x)) :=
      formula_relabel_subst A e FirstOrder.Language.Term.var
    _ = A.subst (FirstOrder.Language.Term.var : α → L.Term α) :=
      formula_subst_congr_freeVar A _ _ (by
        intro x hx
        rw [hA] at hx
        simp at hx)
    _ = A := formula_subst_var A

/-- A fresh variable can be substituted for a free variable by swapping their labels. -/
theorem mathlibSubst_alphaRename {L : FirstOrder.Language} (A : L.Formula Nat)
    (x z : Nat) (_hxz : x ≠ z) (hz : z ∉ A.freeVarFinset) :
    FirstOrder.Language.Formula.relabel (Equiv.swap x z) A =
      FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var z) := by
  have hsubstVar (B : L.Formula Nat) :
      B.subst (FirstOrder.Language.Term.var : Nat → L.Term Nat) = B := by
    exact formula_subst_var B
  calc
    FirstOrder.Language.Formula.relabel (Equiv.swap x z) A =
        (FirstOrder.Language.Formula.relabel (Equiv.swap x z) A).subst
          (FirstOrder.Language.Term.var : Nat → L.Term Nat) := by
      symm
      exact hsubstVar _
    _ = A.subst (fun y => FirstOrder.Language.Term.var ((Equiv.swap x z) y)) :=
      formula_relabel_subst A (Equiv.swap x z) FirstOrder.Language.Term.var
    _ = FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var z) := by
      unfold FirstOrderSyntax.mathlibSubst
      apply formula_subst_congr_freeVar A
      intro y hy
      by_cases hyx : y = x
      · subst y
        simp
      · by_cases hyz : y = z
        · subst y
          exact False.elim (hz hy)
        · have hswap : Equiv.swap x z y = y :=
          Equiv.swap_apply_of_ne_of_ne hyx hyz
          simp [hyx, hswap]

/-- Capture-avoiding named substitution is equivariant under injective variable renaming. -/
theorem mathlibSubst_relabel {L : FirstOrder.Language} (A : L.Formula Nat) (x : Nat)
    (t : L.Term Nat) (e : Nat → Nat) (he : Function.Injective e) :
    FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibSubst A x t) =
      FirstOrderSyntax.mathlibSubst (FirstOrder.Language.Formula.relabel e A) (e x)
        (t.relabel e) := by
  unfold FirstOrderSyntax.mathlibSubst
  rw [formula_subst_relabel, formula_relabel_subst]
  congr 1
  funext y
  by_cases h : y = x
  · subst y
    simp
  · have hexy : e y ≠ e x := fun hxy => h (he hxy)
    simp [h, hexy]

/-- Free-variable membership is transported exactly by formula relabeling. -/
theorem formula_mem_freeVar_relabel {L : FirstOrder.Language} (A : L.Formula Nat)
    (e : Nat → Nat) (x : Nat) :
    x ∈ (FirstOrder.Language.Formula.relabel e A).freeVarFinset ↔
      ∃ y, y ∈ A.freeVarFinset ∧ e y = x := by
  change x ∈ (FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ e) A).freeVarFinset ↔
    ∃ y, y ∈ A.freeVarFinset ∧ e y = x
  simpa [Function.comp_apply] using
    (mem_freeVarFinset_relabel (g := Sum.inl ∘ e) A x)

/-- Injective relabeling preserves freshness of a free variable. -/
theorem not_freeVar_relabel {L : FirstOrder.Language} (A : L.Formula Nat)
    (e : Nat → Nat) (he : Function.Injective e) (y : Nat)
    (hy : y ∉ A.freeVarFinset) :
    e y ∉ (FirstOrder.Language.Formula.relabel e A).freeVarFinset := by
  intro h
  rcases (formula_mem_freeVar_relabel A e (e y)).mp h with ⟨x, hx, hxy⟩
  have hxy' : x = y := he hxy
  subst x
  exact hy hx

@[simp] theorem formula_relabel_imp {L : FirstOrder.Language} {α β : Type*}
    (A B : L.Formula α) (e : α → β) :
    FirstOrder.Language.Formula.relabel e (A.imp B) =
      (FirstOrder.Language.Formula.relabel e A).imp
        (FirstOrder.Language.Formula.relabel e B) := by
  rw [formula_relabel_eq_relabelFree, formula_relabel_eq_relabelFree A e,
    formula_relabel_eq_relabelFree B e]
  simp [relabelFree, FirstOrder.Language.BoundedFormula.mapTermRel]

@[simp] theorem formula_relabel_inf {L : FirstOrder.Language} {α β : Type*}
    (A B : L.Formula α) (e : α → β) :
    FirstOrder.Language.Formula.relabel e (A ⊓ B) =
      (FirstOrder.Language.Formula.relabel e A) ⊓
        (FirstOrder.Language.Formula.relabel e B) := by
  rw [formula_relabel_eq_relabelFree, formula_relabel_eq_relabelFree A e,
    formula_relabel_eq_relabelFree B e]
  change ((A.imp B.not).not).mapTermRel
      (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id) =
    (((A.mapTermRel (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id)).imp
        (B.mapTermRel (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id)).not).not)
  rfl

@[simp] theorem formula_relabel_sup {L : FirstOrder.Language} {α β : Type*}
    (A B : L.Formula α) (e : α → β) :
    FirstOrder.Language.Formula.relabel e (A ⊔ B) =
      (FirstOrder.Language.Formula.relabel e A) ⊔
        (FirstOrder.Language.Formula.relabel e B) := by
  rw [formula_relabel_eq_relabelFree, formula_relabel_eq_relabelFree A e,
    formula_relabel_eq_relabelFree B e]
  change (A.not.imp B).mapTermRel
      (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id) =
    (A.mapTermRel (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id)).not.imp
      (B.mapTermRel (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id))
  rfl

@[simp] theorem formula_relabel_bot {L : FirstOrder.Language} {α β : Type*}
    (e : α → β) :
    FirstOrder.Language.Formula.relabel e (⊥ : L.Formula α) = ⊥ := by
  rw [formula_relabel_eq_relabelFree]
  rfl

@[simp] theorem formula_relabel_equal {L : FirstOrder.Language} {α β : Type*}
    (s t : L.Term α) (e : α → β) :
    FirstOrder.Language.Formula.relabel e (s.equal t) = (s.relabel e).equal (t.relabel e) := by
  rw [formula_relabel_eq_relabelFree]
  change ((s.relabel Sum.inl).bdEqual (t.relabel Sum.inl)).mapTermRel
      (fun _ t => t.relabel (Sum.map e id)) (fun _ => id) (fun _ => id) =
    ((s.relabel e).relabel Sum.inl).bdEqual ((t.relabel e).relabel Sum.inl)
  change FirstOrder.Language.BoundedFormula.equal
      ((s.relabel Sum.inl).relabel (Sum.map e id))
      ((t.relabel Sum.inl).relabel (Sum.map e id)) =
    FirstOrder.Language.BoundedFormula.equal
      ((s.relabel e).relabel Sum.inl) ((t.relabel e).relabel Sum.inl)
  simp [FirstOrder.Language.Term.relabel_relabel, Function.comp_def]

end FirstOrderMathlib

/-- Injective renaming of free variable names transports a first-order derivation. -/
theorem FirstOrderND.relabelVariables {L : FirstOrder.Language}
    {Γ : Finset (L.Formula Nat)} {φ : L.Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ φ)
    (e : Nat → Nat) (he : Function.Injective e) :
    FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e φ) := by
  classical
  refine FirstOrderND.rec (S := FirstOrderSyntax.ofMathlibLanguage L)
    (motive := fun Γ φ _ => ∀ e : Nat → Nat, Function.Injective e →
      FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
        (Γ.image (FirstOrder.Language.Formula.relabel e))
        (FirstOrder.Language.Formula.relabel e φ))
    (hyp := ?hyp) (impI := ?impI) (impE := ?impE) (andI := ?andI)
    (andELeft := ?andELeft) (andERight := ?andERight) (orILeft := ?orILeft)
    (orIRight := ?orIRight) (orE := ?orE) (botE := ?botE) (dne := ?dne)
    (forallI := ?forallI) (forallE := ?forallE) (existsI := ?existsI)
    (existsE := ?existsE) (eqI := ?eqI) (eqE := ?eqE) d e he
  all_goals dsimp [FirstOrderSyntax.ofMathlibLanguage] at *
  case hyp =>
    intro Γ A hA e he
    exact FirstOrderND.hyp (Finset.mem_image_of_mem _ hA)
  case impI =>
    intro Γ A B d ih e he
    have hCtx : (insert A Γ).image (FirstOrder.Language.Formula.relabel e) =
        insert (FirstOrder.Language.Formula.relabel e A)
          (Γ.image (FirstOrder.Language.Formula.relabel e)) := by simp
    have hImp := FirstOrderMathlib.formula_relabel_imp A B e
    rw [hImp]
    exact FirstOrderND.impI (hCtx.symm ▸ ih e he)
  case impE =>
    intro Γ A B dImp dArg ihImp ihArg e he
    have hImp := FirstOrderMathlib.formula_relabel_imp A B e
    have hImpD := ihImp e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (A.imp B)) at hImpD
    rw [hImp] at hImpD
    exact FirstOrderND.impE hImpD (ihArg e he)
  case andI =>
    intro Γ A B dA dB ihA ihB e he
    have hAnd := FirstOrderMathlib.formula_relabel_inf A B e
    rw [hAnd]
    exact FirstOrderND.andI (ihA e he) (ihB e he)
  case andELeft =>
    intro Γ A B dAnd ih e he
    have hAnd := FirstOrderMathlib.formula_relabel_inf A B e
    have hAndD := ih e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (A ⊓ B)) at hAndD
    rw [hAnd] at hAndD
    exact FirstOrderND.andELeft hAndD
  case andERight =>
    intro Γ A B dAnd ih e he
    have hAnd := FirstOrderMathlib.formula_relabel_inf A B e
    have hAndD := ih e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (A ⊓ B)) at hAndD
    rw [hAnd] at hAndD
    exact FirstOrderND.andERight hAndD
  case orILeft =>
    intro Γ A B dA ih e he
    have hOr := FirstOrderMathlib.formula_relabel_sup A B e
    rw [hOr]
    exact FirstOrderND.orILeft (ih e he)
  case orIRight =>
    intro Γ A B dB ih e he
    have hOr := FirstOrderMathlib.formula_relabel_sup A B e
    rw [hOr]
    exact FirstOrderND.orIRight (ih e he)
  case orE =>
    intro Γ A B C dOr dLeft dRight ihOr ihLeft ihRight e he
    have hCtxA : (insert A Γ).image (FirstOrder.Language.Formula.relabel e) =
        insert (FirstOrder.Language.Formula.relabel e A)
          (Γ.image (FirstOrder.Language.Formula.relabel e)) := by simp
    have hCtxB : (insert B Γ).image (FirstOrder.Language.Formula.relabel e) =
        insert (FirstOrder.Language.Formula.relabel e B)
          (Γ.image (FirstOrder.Language.Formula.relabel e)) := by simp
    have hOr := FirstOrderMathlib.formula_relabel_sup A B e
    have hOrD := ihOr e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (A ⊔ B)) at hOrD
    rw [hOr] at hOrD
    exact FirstOrderND.orE hOrD (hCtxA.symm ▸ ihLeft e he)
      (hCtxB.symm ▸ ihRight e he)
  case botE =>
    intro Γ A dBot ih e he
    have hBot := FirstOrderMathlib.formula_relabel_bot (L := L) (α := Nat) (β := Nat) e
    have hBotD := ih e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (⊥ : L.Formula Nat)) at hBotD
    rw [hBot] at hBotD
    exact FirstOrderND.botE hBotD
  case dne =>
    intro Γ A dDne ih e he
    have hDne :
        FirstOrder.Language.Formula.relabel e
          ((A.imp (⊥ : L.Formula Nat)).imp (⊥ : L.Formula Nat)) =
          ((FirstOrder.Language.Formula.relabel e A).imp (⊥ : L.Formula Nat)).imp
            (⊥ : L.Formula Nat) := by simp
    have hDneD := ih e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e
        ((A.imp (⊥ : L.Formula Nat)).imp (⊥ : L.Formula Nat))) at hDneD
    rw [hDne] at hDneD
    exact FirstOrderND.dne hDneD
  case forallI =>
    intro Γ A x y dBody hyΓ hyA ih e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x
      (FirstOrder.Language.Term.var y) e he
    have hPrem :
        FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
          (Γ.image (FirstOrder.Language.Formula.relabel e))
          (FirstOrderSyntax.mathlibSubst
            (FirstOrder.Language.Formula.relabel e A) (e x)
            (FirstOrder.Language.Term.var (e y))) := hSub ▸ ih e he
    have hAll := FirstOrderMathlib.FirstOrderSyntax.mathlibForall_relabel A x e he
    have hSideΓ : ∀ B ∈ Γ.image (FirstOrder.Language.Formula.relabel e),
        e y ∉ B.freeVarFinset := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
      apply FirstOrderMathlib.not_freeVar_relabel B₀ e he y
      change y ∉ B₀.freeVarFinset
      exact hyΓ B₀ hB₀
    have hSideA :
        e y ∉ (FirstOrderSyntax.mathlibForall (e x)
          (FirstOrder.Language.Formula.relabel e A)).freeVarFinset ∨ e y = e x := by
      rcases hyA with hyA | hyx
      · left
        rw [← hAll]
        apply FirstOrderMathlib.not_freeVar_relabel (FirstOrderSyntax.mathlibForall x A) e he y
        change y ∉ (FirstOrderSyntax.mathlibForall x A).freeVarFinset
        exact hyA
      · right
        subst y
        rfl
    rw [hAll]
    exact FirstOrderND.forallI hPrem hSideΓ hSideA
  case forallE =>
    intro Γ A x t dAll ih e he
    have hAll := FirstOrderMathlib.FirstOrderSyntax.mathlibForall_relabel A x e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x t e he
    have hAllD := ih e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibForall x A)) at hAllD
    rw [hAll] at hAllD
    have hTarget := FirstOrderND.forallE (S := FirstOrderSyntax.ofMathlibLanguage L)
      (A := FirstOrder.Language.Formula.relabel e A) (x := e x)
      (t := t.relabel e) hAllD
    rw [hSub]
    exact hTarget
  case existsI =>
    intro Γ A x t dBody ih e he
    have hEx := FirstOrderMathlib.FirstOrderSyntax.mathlibExists_relabel A x e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x t e he
    have hBodyD := ih e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibSubst A x t)) at hBodyD
    rw [hSub] at hBodyD
    have hTarget := FirstOrderND.existsI (S := FirstOrderSyntax.ofMathlibLanguage L)
      (A := FirstOrder.Language.Formula.relabel e A) (x := e x)
      (t := t.relabel e) hBodyD
    rw [hEx]
    exact hTarget
  case existsE =>
    intro Γ A x y C dEx dBody hyC hyEx hyΓ ihEx ihBody e he
    have hEx := FirstOrderMathlib.FirstOrderSyntax.mathlibExists_relabel A x e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x
      (FirstOrder.Language.Term.var y) e he
    have hCtx :
        (insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Γ).image
          (FirstOrder.Language.Formula.relabel e) =
        insert (FirstOrderSyntax.mathlibSubst (FirstOrder.Language.Formula.relabel e A)
          (e x) (FirstOrder.Language.Term.var (e y)))
          (Γ.image (FirstOrder.Language.Formula.relabel e)) := by
      simp [hSub]
    have hSideC : e y ∉ (FirstOrder.Language.Formula.relabel e C).freeVarFinset := by
      apply FirstOrderMathlib.not_freeVar_relabel C e he y
      change y ∉ C.freeVarFinset
      exact hyC
    have hSideEx :
        e y ∉ (FirstOrderSyntax.mathlibExists (e x)
          (FirstOrder.Language.Formula.relabel e A)).freeVarFinset := by
      rw [← hEx]
      apply FirstOrderMathlib.not_freeVar_relabel (FirstOrderSyntax.mathlibExists x A) e he y
      change y ∉ (FirstOrderSyntax.mathlibExists x A).freeVarFinset
      exact hyEx
    have hSideΓ : ∀ B ∈ Γ.image (FirstOrder.Language.Formula.relabel e),
        e y ∉ B.freeVarFinset := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
      apply FirstOrderMathlib.not_freeVar_relabel B₀ e he y
      change y ∉ B₀.freeVarFinset
      exact hyΓ B₀ hB₀
    have hExD := ihEx e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibExists x A)) at hExD
    rw [hEx] at hExD
    exact FirstOrderND.existsE hExD (hCtx.symm ▸ ihBody e he)
      hSideC hSideEx hSideΓ
  case eqI =>
    intro Γ t e he
    have hEq := FirstOrderMathlib.formula_relabel_equal t t e
    rw [hEq]
    exact FirstOrderND.eqI (S := FirstOrderSyntax.ofMathlibLanguage L)
        (Γ := Γ.image (FirstOrder.Language.Formula.relabel e))
        (t := t.relabel e)
  case eqE =>
    intro Γ A x s t dEq dInst ihEq ihInst e he
    have hSubS := FirstOrderMathlib.mathlibSubst_relabel A x s e he
    have hSubT := FirstOrderMathlib.mathlibSubst_relabel A x t e he
    have hEq := FirstOrderMathlib.formula_relabel_equal s t e
    have hEqD := ihEq e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (s.equal t)) at hEqD
    rw [hEq] at hEqD
    have hInstD := ihInst e he
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e))
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibSubst A x s)) at hInstD
    rw [hSubS] at hInstD
    have hTarget := FirstOrderND.eqE hEqD hInstD
    rw [hSubT]
    exact hTarget

/-- Injective relabeling followed by weakening is valid when added formulas avoid all
renamed eigenvariables. -/
theorem FirstOrderND.relabelVariablesAndWeaken {L : FirstOrder.Language}
    {Γ : Finset (L.Formula Nat)} {φ : L.Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ φ)
    (e : Nat → Nat) (he : Function.Injective e) (Δ : Finset (L.Formula Nat))
    (hFresh : ∀ y B, B ∈ Δ → e y ∉ B.freeVarFinset) :
    FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e φ) := by
  classical
  refine FirstOrderND.rec (S := FirstOrderSyntax.ofMathlibLanguage L)
    (motive := fun Γ φ _ => ∀ e : Nat → Nat, Function.Injective e →
      ∀ Δ : Finset (L.Formula Nat),
        (∀ y B, B ∈ Δ → e y ∉ B.freeVarFinset) →
          FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
            (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
            (FirstOrder.Language.Formula.relabel e φ))
    (hyp := ?hyp) (impI := ?impI) (impE := ?impE) (andI := ?andI)
    (andELeft := ?andELeft) (andERight := ?andERight) (orILeft := ?orILeft)
    (orIRight := ?orIRight) (orE := ?orE) (botE := ?botE) (dne := ?dne)
    (forallI := ?forallI) (forallE := ?forallE) (existsI := ?existsI)
    (existsE := ?existsE) (eqI := ?eqI) (eqE := ?eqE) d e he Δ hFresh
  all_goals dsimp [FirstOrderSyntax.ofMathlibLanguage] at *
  case hyp =>
    intro Γ A hA e he Δ hFresh
    exact FirstOrderND.hyp (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA))
  case impI =>
    intro Γ A B d ih e he Δ hFresh
    have hCtx : (insert A Γ).image (FirstOrder.Language.Formula.relabel e) ∪ Δ =
        insert (FirstOrder.Language.Formula.relabel e A)
          (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ) := by
      ext C
      simp [or_assoc, or_left_comm, or_comm]
    have hImp := FirstOrderMathlib.formula_relabel_imp A B e
    rw [hImp]
    exact FirstOrderND.impI (hCtx.symm ▸ ih e he Δ hFresh)
  case impE =>
    intro Γ A B dImp dArg ihImp ihArg e he Δ hFresh
    have hImp := FirstOrderMathlib.formula_relabel_imp A B e
    have hImpD := ihImp e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (A.imp B)) at hImpD
    rw [hImp] at hImpD
    exact FirstOrderND.impE hImpD (ihArg e he Δ hFresh)
  case andI =>
    intro Γ A B dA dB ihA ihB e he Δ hFresh
    have hAnd := FirstOrderMathlib.formula_relabel_inf A B e
    rw [hAnd]
    exact FirstOrderND.andI (ihA e he Δ hFresh) (ihB e he Δ hFresh)
  case andELeft =>
    intro Γ A B dAnd ih e he Δ hFresh
    have hAnd := FirstOrderMathlib.formula_relabel_inf A B e
    have hAndD := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (A ⊓ B)) at hAndD
    rw [hAnd] at hAndD
    exact FirstOrderND.andELeft hAndD
  case andERight =>
    intro Γ A B dAnd ih e he Δ hFresh
    have hAnd := FirstOrderMathlib.formula_relabel_inf A B e
    have hAndD := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (A ⊓ B)) at hAndD
    rw [hAnd] at hAndD
    exact FirstOrderND.andERight hAndD
  case orILeft =>
    intro Γ A B dA ih e he Δ hFresh
    have hOr := FirstOrderMathlib.formula_relabel_sup A B e
    rw [hOr]
    exact FirstOrderND.orILeft (ih e he Δ hFresh)
  case orIRight =>
    intro Γ A B dB ih e he Δ hFresh
    have hOr := FirstOrderMathlib.formula_relabel_sup A B e
    rw [hOr]
    exact FirstOrderND.orIRight (ih e he Δ hFresh)
  case orE =>
    intro Γ A B C dOr dLeft dRight ihOr ihLeft ihRight e he Δ hFresh
    have hCtxA : (insert A Γ).image (FirstOrder.Language.Formula.relabel e) ∪ Δ =
        insert (FirstOrder.Language.Formula.relabel e A)
          (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ) := by
      ext D
      simp [or_assoc, or_left_comm, or_comm]
    have hCtxB : (insert B Γ).image (FirstOrder.Language.Formula.relabel e) ∪ Δ =
        insert (FirstOrder.Language.Formula.relabel e B)
          (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ) := by
      ext D
      simp [or_assoc, or_left_comm, or_comm]
    have hOr := FirstOrderMathlib.formula_relabel_sup A B e
    have hOrD := ihOr e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (A ⊔ B)) at hOrD
    rw [hOr] at hOrD
    exact FirstOrderND.orE hOrD (hCtxA.symm ▸ ihLeft e he Δ hFresh)
      (hCtxB.symm ▸ ihRight e he Δ hFresh)
  case botE =>
    intro Γ A dBot ih e he Δ hFresh
    have hBot := FirstOrderMathlib.formula_relabel_bot (L := L) (α := Nat) (β := Nat) e
    have hBotD := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (⊥ : L.Formula Nat)) at hBotD
    rw [hBot] at hBotD
    exact FirstOrderND.botE hBotD
  case dne =>
    intro Γ A dDne ih e he Δ hFresh
    have hDne :
        FirstOrder.Language.Formula.relabel e
          ((A.imp (⊥ : L.Formula Nat)).imp (⊥ : L.Formula Nat)) =
          ((FirstOrder.Language.Formula.relabel e A).imp (⊥ : L.Formula Nat)).imp
            (⊥ : L.Formula Nat) := by simp
    have hDneD := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e
        ((A.imp (⊥ : L.Formula Nat)).imp (⊥ : L.Formula Nat))) at hDneD
    rw [hDne] at hDneD
    exact FirstOrderND.dne hDneD
  case forallI =>
    intro Γ A x y dBody hyΓ hyA ih e he Δ hFresh
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x
      (FirstOrder.Language.Term.var y) e he
    have hPrem := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e
        (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y))) at hPrem
    rw [hSub] at hPrem
    have hAll := FirstOrderMathlib.FirstOrderSyntax.mathlibForall_relabel A x e he
    have hSideΓ : ∀ B ∈ Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ,
        e y ∉ B.freeVarFinset := by
      intro B hB
      rcases Finset.mem_union.mp hB with hBΓ | hBΔ
      · rcases Finset.mem_image.mp hBΓ with ⟨B₀, hB₀, rfl⟩
        apply FirstOrderMathlib.not_freeVar_relabel B₀ e he y
        change y ∉ B₀.freeVarFinset
        exact hyΓ B₀ hB₀
      · exact hFresh y B hBΔ
    have hSideA :
        e y ∉ (FirstOrderSyntax.mathlibForall (e x)
          (FirstOrder.Language.Formula.relabel e A)).freeVarFinset ∨ e y = e x := by
      rcases hyA with hyA | hyx
      · left
        rw [← hAll]
        apply FirstOrderMathlib.not_freeVar_relabel (FirstOrderSyntax.mathlibForall x A) e he y
        change y ∉ (FirstOrderSyntax.mathlibForall x A).freeVarFinset
        exact hyA
      · right
        subst y
        rfl
    rw [hAll]
    exact FirstOrderND.forallI hPrem hSideΓ hSideA
  case forallE =>
    intro Γ A x t dAll ih e he Δ hFresh
    have hAll := FirstOrderMathlib.FirstOrderSyntax.mathlibForall_relabel A x e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x t e he
    have hAllD := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibForall x A)) at hAllD
    rw [hAll] at hAllD
    have hTarget := FirstOrderND.forallE (S := FirstOrderSyntax.ofMathlibLanguage L)
      (A := FirstOrder.Language.Formula.relabel e A) (x := e x)
      (t := t.relabel e) hAllD
    rw [hSub]
    exact hTarget
  case existsI =>
    intro Γ A x t dBody ih e he Δ hFresh
    have hEx := FirstOrderMathlib.FirstOrderSyntax.mathlibExists_relabel A x e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x t e he
    have hBodyD := ih e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibSubst A x t)) at hBodyD
    rw [hSub] at hBodyD
    have hTarget := FirstOrderND.existsI (S := FirstOrderSyntax.ofMathlibLanguage L)
      (A := FirstOrder.Language.Formula.relabel e A) (x := e x)
      (t := t.relabel e) hBodyD
    rw [hEx]
    exact hTarget
  case existsE =>
    intro Γ A x y C dEx dBody hyC hyEx hyΓ ihEx ihBody e he Δ hFresh
    have hEx := FirstOrderMathlib.FirstOrderSyntax.mathlibExists_relabel A x e he
    have hSub := FirstOrderMathlib.mathlibSubst_relabel A x
      (FirstOrder.Language.Term.var y) e he
    have hCtx :
        (insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Γ).image
            (FirstOrder.Language.Formula.relabel e) ∪ Δ =
        insert (FirstOrderSyntax.mathlibSubst (FirstOrder.Language.Formula.relabel e A)
          (e x) (FirstOrder.Language.Term.var (e y)))
          (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ) := by
      ext D
      simp [hSub, or_assoc, or_left_comm, or_comm]
    have hExD := ihEx e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibExists x A)) at hExD
    rw [hEx] at hExD
    have hBodyD := ihBody e he Δ hFresh
    have hSideC : e y ∉ (FirstOrder.Language.Formula.relabel e C).freeVarFinset := by
      apply FirstOrderMathlib.not_freeVar_relabel C e he y
      change y ∉ C.freeVarFinset
      exact hyC
    have hSideEx :
        e y ∉ (FirstOrderSyntax.mathlibExists (e x)
          (FirstOrder.Language.Formula.relabel e A)).freeVarFinset := by
      rw [← hEx]
      apply FirstOrderMathlib.not_freeVar_relabel (FirstOrderSyntax.mathlibExists x A) e he y
      change y ∉ (FirstOrderSyntax.mathlibExists x A).freeVarFinset
      exact hyEx
    have hSideΓ : ∀ B ∈ Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ,
        e y ∉ B.freeVarFinset := by
      intro B hB
      rcases Finset.mem_union.mp hB with hBΓ | hBΔ
      · rcases Finset.mem_image.mp hBΓ with ⟨B₀, hB₀, rfl⟩
        apply FirstOrderMathlib.not_freeVar_relabel B₀ e he y
        change y ∉ B₀.freeVarFinset
        exact hyΓ B₀ hB₀
      · exact hFresh y B hBΔ
    exact FirstOrderND.existsE hExD (hCtx.symm ▸ hBodyD) hSideC hSideEx hSideΓ
  case eqI =>
    intro Γ t e he Δ hFresh
    have hEq := FirstOrderMathlib.formula_relabel_equal t t e
    rw [hEq]
    exact FirstOrderND.eqI (S := FirstOrderSyntax.ofMathlibLanguage L)
      (Γ := Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ) (t := t.relabel e)
  case eqE =>
    intro Γ A x s t dEq dInst ihEq ihInst e he Δ hFresh
    have hSubS := FirstOrderMathlib.mathlibSubst_relabel A x s e he
    have hSubT := FirstOrderMathlib.mathlibSubst_relabel A x t e he
    have hEq := FirstOrderMathlib.formula_relabel_equal s t e
    have hEqD := ihEq e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (s.equal t)) at hEqD
    rw [hEq] at hEqD
    have hInstD := ihInst e he Δ hFresh
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ)
      (FirstOrder.Language.Formula.relabel e (FirstOrderSyntax.mathlibSubst A x s)) at hInstD
    rw [hSubS] at hInstD
    have hTarget := FirstOrderND.eqE hEqD hInstD
    rw [hSubT]
    exact hTarget

/-- Free variables occurring in a derivation's root context and conclusion. -/
def FirstOrderND.mathlibNodeSupport {L : FirstOrder.Language}
    (Γ : Finset (L.Formula Nat)) (φ : L.Formula Nat) : Finset Nat :=
  (Γ.biUnion fun A => A.freeVarFinset) ∪ φ.freeVarFinset

/-- Every finite set of natural-number variables has a strict upper bound. -/
theorem exists_nat_bound (s : Finset Nat) : ∃ N, ∀ x ∈ s, x < N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      rcases ih with ⟨N, hN⟩
      refine ⟨max (a + 1) N, ?_⟩
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hN x hx) (Nat.le_max_right _ _)

/-- A closed derivation can be weakened by an arbitrary finite context after
renaming its internal eigenvariables outside that context. -/
theorem FirstOrderND.weakenClosedByOpen {L : FirstOrder.Language}
    {Γ : Finset (L.Formula Nat)} {φ : L.Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ φ)
    (hΓ : ∀ A ∈ Γ, A.freeVarFinset = ∅)
    (hφ : φ.freeVarFinset = ∅) (Δ : Finset (L.Formula Nat)) :
    FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (Γ ∪ Δ) φ := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_bound (Δ.biUnion fun A => A.freeVarFinset)
  let e : Nat → Nat := fun x => N + x
  have he : Function.Injective e := by
    intro x y hxy
    exact Nat.add_left_cancel hxy
  have hFresh : ∀ y A, A ∈ Δ → e y ∉ A.freeVarFinset := by
    intro y A hA hy
    have hyBound : e y < N := hN (e y) (Finset.mem_biUnion.mpr ⟨A, hA, hy⟩)
    exact Nat.not_lt_of_ge (Nat.le_add_right N y) hyBound
  have hRelabeled := FirstOrderND.relabelVariablesAndWeaken d e he Δ hFresh
  have hΓImage : Γ.image (FirstOrder.Language.Formula.relabel e) = Γ := by
    ext A
    constructor
    · intro hA
      rcases Finset.mem_image.mp hA with ⟨B, hB, hEq⟩
      have hRelabel := FirstOrderMathlib.formula_relabel_eq_of_closed B e (hΓ B hB)
      rw [hRelabel] at hEq
      exact hEq ▸ hB
    · intro hA
      exact Finset.mem_image.mpr ⟨A, hA,
        FirstOrderMathlib.formula_relabel_eq_of_closed A e (hΓ A hA)⟩
  have hφRelabel := FirstOrderMathlib.formula_relabel_eq_of_closed φ e hφ
  have hContextEq : Γ.image (FirstOrder.Language.Formula.relabel e) ∪ Δ = Γ ∪ Δ :=
    congrArg (fun C : Finset (L.Formula Nat) => C ∪ Δ) hΓImage
  exact hφRelabel ▸ (hContextEq ▸ hRelabeled)

/-- Substitute derivations of closed assumptions without weakening them across
open eigenvariable contexts. -/
theorem FirstOrderND.graftClosedAssumptions {L : FirstOrder.Language}
    {Γ Δ : Finset (L.Formula Nat)} {φ : L.Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ φ)
    (hΓClosed : ∀ A ∈ Γ, A.freeVarFinset = ∅)
    (hΔClosed : ∀ A ∈ Δ, A.freeVarFinset = ∅)
    (hReplace : ∀ A ∈ Γ, FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Δ A) :
    FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Δ φ := by
  classical
  refine (Finset.union_empty Δ).symm ▸ ?_
  refine FirstOrderND.rec (S := FirstOrderSyntax.ofMathlibLanguage L)
    (motive := fun Γ' A _ => ∀ Λ : Finset (L.Formula Nat),
      Γ' = Γ ∪ Λ →
        FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (Δ ∪ Λ) A)
    (hyp := ?hyp) (impI := ?impI) (impE := ?impE) (andI := ?andI)
    (andELeft := ?andELeft) (andERight := ?andERight) (orILeft := ?orILeft)
    (orIRight := ?orIRight) (orE := ?orE) (botE := ?botE) (dne := ?dne)
    (forallI := ?forallI) (forallE := ?forallE) (existsI := ?existsI)
    (existsE := ?existsE) (eqI := ?eqI) (eqE := ?eqE) d ∅ ?_
  all_goals dsimp [FirstOrderSyntax.ofMathlibLanguage] at *
  case hyp =>
    intro Γ' A hA Λ hCtx
    have hA' : A ∈ Γ ∪ Λ := hCtx ▸ hA
    rcases Finset.mem_union.mp hA' with hAΓ | hAΛ
    · have hAClosed := hΓClosed A hAΓ
      exact FirstOrderND.weakenClosedByOpen (hReplace A hAΓ) hΔClosed hAClosed Λ
    · exact FirstOrderND.hyp (Finset.mem_union_right _ hAΛ)
  case impI =>
    intro Γ' A B hD ih Λ hCtx
    have hSrcCtx : insert A Γ' = Γ ∪ insert A Λ := by
      rw [hCtx]
      ext C
      simp [or_left_comm, or_comm]
    have hOutCtx : Δ ∪ insert A Λ = insert A (Δ ∪ Λ) := by
      ext C
      simp [or_left_comm, or_comm]
    exact FirstOrderND.impI (hOutCtx ▸ ih (insert A Λ) hSrcCtx)
  case impE =>
    intro Γ' A B hImp hArg ihImp ihArg Λ hCtx
    exact FirstOrderND.impE (ihImp Λ hCtx) (ihArg Λ hCtx)
  case andI =>
    intro Γ' A B hA hB ihA ihB Λ hCtx
    exact FirstOrderND.andI (ihA Λ hCtx) (ihB Λ hCtx)
  case andELeft =>
    intro Γ' A B hAnd ih Λ hCtx
    exact FirstOrderND.andELeft (ih Λ hCtx)
  case andERight =>
    intro Γ' A B hAnd ih Λ hCtx
    exact FirstOrderND.andERight (ih Λ hCtx)
  case orILeft =>
    intro Γ' A B hA ih Λ hCtx
    exact FirstOrderND.orILeft (ih Λ hCtx)
  case orIRight =>
    intro Γ' A B hB ih Λ hCtx
    exact FirstOrderND.orIRight (ih Λ hCtx)
  case orE =>
    intro Γ' A B C hOr hLeft hRight ihOr ihLeft ihRight Λ hCtx
    apply FirstOrderND.orE (ihOr Λ hCtx)
    · have hSrcCtx : insert A Γ' = Γ ∪ insert A Λ := by
        rw [hCtx]
        ext D
        simp [or_left_comm, or_comm]
      have hOutCtx : Δ ∪ insert A Λ = insert A (Δ ∪ Λ) := by
        ext D
        simp [or_left_comm, or_comm]
      exact hOutCtx ▸ ihLeft (insert A Λ) hSrcCtx
    · have hSrcCtx : insert B Γ' = Γ ∪ insert B Λ := by
        rw [hCtx]
        ext D
        simp [or_left_comm, or_comm]
      have hOutCtx : Δ ∪ insert B Λ = insert B (Δ ∪ Λ) := by
        ext D
        simp [or_left_comm, or_comm]
      exact hOutCtx ▸ ihRight (insert B Λ) hSrcCtx
  case botE =>
    intro Γ' A hBot ih Λ hCtx
    exact FirstOrderND.botE (ih Λ hCtx)
  case dne =>
    intro Γ' A hDne ih Λ hCtx
    exact FirstOrderND.dne (ih Λ hCtx)
  case forallI =>
    intro Γ' A x y hBody hyΓ hyA ih Λ hCtx
    apply FirstOrderND.forallI (ih Λ hCtx)
    · intro B hB
      rcases Finset.mem_union.mp hB with hBΔ | hBΛ
      · simp [hΔClosed B hBΔ]
      · apply hyΓ B
        rw [hCtx]
        exact Finset.mem_union_right _ hBΛ
    · exact hyA
  case forallE =>
    intro Γ' A x t hAll ih Λ hCtx
    exact FirstOrderND.forallE (ih Λ hCtx)
  case existsI =>
    intro Γ' A x t hBody ih Λ hCtx
    exact FirstOrderND.existsI (ih Λ hCtx)
  case existsE =>
    intro Γ' A x y C hExists hBody hyC hyExists hyΓ ihExists ihBody Λ hCtx
    have hSrcCtx :
        insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Γ' =
          Γ ∪ insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Λ := by
      rw [hCtx]
      ext D
      simp [or_left_comm, or_comm]
    have hOutCtx :
        Δ ∪ insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Λ =
          insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) (Δ ∪ Λ) := by
      ext D
      simp [or_left_comm, or_comm]
    apply FirstOrderND.existsE (ihExists Λ hCtx)
    · exact hOutCtx ▸ ihBody
        (insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Λ) hSrcCtx
    · exact hyC
    · exact hyExists
    · intro D hD
      rcases Finset.mem_union.mp hD with hDΔ | hDΛ
      · simp [hΔClosed D hDΔ]
      · apply hyΓ D
        rw [hCtx]
        exact Finset.mem_union_right _ hDΛ
  case eqI =>
    intro Γ' t Λ hCtx
    exact FirstOrderND.eqI
  case eqE =>
    intro Γ' A x s t hEq hInst ihEq ihInst Λ hCtx
    exact FirstOrderND.eqE (ihEq Λ hCtx) (ihInst Λ hCtx)
  all_goals simp

/-- Tarski satisfaction for an open Mathlib formula under an assignment of its free variables. -/
def FirstOrderSatisfies {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    (σ : Nat → M) (A : L.Formula Nat) : Prop :=
  FirstOrder.Language.Formula.Realize A σ

/-- Update one named free variable in an assignment. -/
def FirstOrderAssignment.update {M : Type*} (σ : Nat → M) (x : Nat) (a : M) : Nat → M :=
  fun y => if y = x then a else σ y

/-- Formula truth is invariant under assignments that agree on every free variable. -/
theorem FirstOrderSatisfies.congr_freeVars {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] (A : L.Formula Nat) {σ τ : Nat → M}
    (h : ∀ x ∈ A.freeVarFinset, σ x = τ x) :
    FirstOrderSatisfies σ A ↔ FirstOrderSatisfies τ A := by
  classical
  let vσ : A.freeVarFinset → M := fun x => σ x
  let vτ : A.freeVarFinset → M := fun x => τ x
  have hσ : FirstOrder.Language.BoundedFormula.Realize (A.restrictFreeVar (fun x => x)) vσ default ↔
      FirstOrder.Language.BoundedFormula.Realize A σ default := by
    exact FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
      (φ := A) (f := fun x => x) (v := vσ) (xs := default) σ (by intro x; rfl)
  have hτ : FirstOrder.Language.BoundedFormula.Realize (A.restrictFreeVar (fun x => x)) vτ default ↔
      FirstOrder.Language.BoundedFormula.Realize A τ default := by
    exact FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
      (φ := A) (f := fun x => x) (v := vτ) (xs := default) τ (by intro x; rfl)
  have hv : vσ = vτ := by
    funext x
    exact h x x.property
  change FirstOrder.Language.BoundedFormula.Realize A σ default ↔
    FirstOrder.Language.BoundedFormula.Realize A τ default
  rw [← hσ, ← hτ, hv]

/-- The Mathlib substitution theorem specialized to substituting one named free variable. -/
theorem FirstOrderSatisfies.substitution {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] (A : L.Formula Nat) (x : Nat) (t : L.Term Nat) (σ : Nat → M) :
    FirstOrderSatisfies σ
      (A.subst (fun y => if y = x then t else (FirstOrder.Language.Term.var y : L.Term Nat))) ↔
    FirstOrderSatisfies (FirstOrderAssignment.update σ x (t.realize σ)) A := by
  classical
  change FirstOrder.Language.BoundedFormula.Realize
    (A.subst (fun y => if y = x then t else (FirstOrder.Language.Term.var y : L.Term Nat))) σ default ↔
    FirstOrder.Language.BoundedFormula.Realize A
      (FirstOrderAssignment.update σ x (t.realize σ)) default
  have hassign :
      (fun y => (if y = x then t else (FirstOrder.Language.Term.var y : L.Term Nat)).realize σ) =
        FirstOrderAssignment.update σ x (t.realize σ) := by
    funext y
    by_cases hy : y = x <;>
      simp [FirstOrderAssignment.update, hy, FirstOrder.Language.Term.realize_var]
  rw [FirstOrder.Language.BoundedFormula.realize_subst, hassign]
/-- Free variables after binding `x` are precisely the free variables of the body other than `x`. -/
theorem FirstOrderSyntax.mathlibForall_freeVarFinset {L : FirstOrder.Language}
    (A : L.Formula Nat) (x y : Nat) :
    y ∈ (FirstOrderSyntax.mathlibForall x A).freeVarFinset ↔
      y ≠ x ∧ y ∈ A.freeVarFinset := by
  classical
  rw [FirstOrderSyntax.mathlibForall, FirstOrderSyntax.mathlibBoundBody,
    FirstOrder.Language.BoundedFormula.freeVarFinset, FirstOrderMathlib.mem_freeVarFinset_relabel]
  simp only [FirstOrderSyntax.mathlibBinder]
  constructor
  · rintro ⟨a, ha, hmap⟩
    by_cases hax : a = x
    · simp [hax] at hmap
    · have hay : a = y := by simpa [hax] using hmap
      refine ⟨?_, ?_⟩
      · intro hyx
        exact hax (hay.trans hyx)
      · simpa [hay] using ha
  · rintro ⟨hyx, hyA⟩
    exact ⟨y, hyA, by simp [hyx]⟩

/-- Existential binding has the same free-variable support as universal binding. -/
theorem FirstOrderSyntax.mathlibExists_freeVarFinset {L : FirstOrder.Language}
    (A : L.Formula Nat) (x y : Nat) :
    y ∈ (FirstOrderSyntax.mathlibExists x A).freeVarFinset ↔
      y ≠ x ∧ y ∈ A.freeVarFinset := by
  classical
  have hEq : (FirstOrderSyntax.mathlibExists x A).freeVarFinset =
      (FirstOrderSyntax.mathlibForall x A).freeVarFinset := by
    simp [FirstOrderSyntax.mathlibExists, FirstOrderSyntax.mathlibForall,
      FirstOrderSyntax.mathlibBoundBody, FirstOrder.Language.BoundedFormula.ex,
      FirstOrder.Language.BoundedFormula.not, FirstOrder.Language.BoundedFormula.freeVarFinset]
  simpa [hEq] using (FirstOrderSyntax.mathlibForall_freeVarFinset A x y)

/-- Extending an assignment through the one-variable binder relabels to a named update. -/
theorem FirstOrderSyntax.mathlibBinder_assignment {M : Type*} (σ : Nat → M) (x : Nat) (a : M) :
    Sum.elim σ (Fin.snoc (default : Fin 0 → M) a ∘ Fin.castAdd 0) ∘
      FirstOrderSyntax.mathlibBinder x = FirstOrderAssignment.update σ x a := by
  funext y
  by_cases hy : y = x
  · subst y
    simp only [FirstOrderSyntax.mathlibBinder, if_pos, Function.comp_apply,
      Sum.elim_inr, FirstOrderAssignment.update, if_pos]
    rw [Fin.castAdd_zero]
    have hidx : Fin.cast (by simp : 1 + 0 = 1) (Fin.last 0) = Fin.last 0 := by
      apply Fin.ext
      rfl
    rw [hidx, Fin.snoc_last]
  · simp [FirstOrderSyntax.mathlibBinder, FirstOrderAssignment.update, hy]

/-- Satisfaction of the named-variable universal quantifier is assignment update semantics. -/
theorem FirstOrderSatisfies.namedForall {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] (A : L.Formula Nat) (x : Nat) (σ : Nat → M) :
    FirstOrderSatisfies σ (FirstOrderSyntax.mathlibForall x A) ↔
      ∀ a, FirstOrderSatisfies (FirstOrderAssignment.update σ x a) A := by
  classical
  simp only [FirstOrderSatisfies, FirstOrderSyntax.mathlibForall, FirstOrderSyntax.mathlibBoundBody,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_relabel]
  refine forall_congr' fun a => ?_
  have hbound :
      Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1 = (default : Fin 0 → M) :=
    Subsingleton.elim _ _
  rw [FirstOrderSyntax.mathlibBinder_assignment, hbound]

/-- Satisfaction of the named-variable existential quantifier is assignment update semantics. -/
theorem FirstOrderSatisfies.namedExists {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] (A : L.Formula Nat) (x : Nat) (σ : Nat → M) :
    FirstOrderSatisfies σ (FirstOrderSyntax.mathlibExists x A) ↔
      ∃ a, FirstOrderSatisfies (FirstOrderAssignment.update σ x a) A := by
  classical
  simp only [FirstOrderSatisfies, FirstOrderSyntax.mathlibExists, FirstOrderSyntax.mathlibBoundBody,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_relabel]
  have hbound (a : M) :
      Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1 = (default : Fin 0 → M) :=
    Subsingleton.elim _ _
  simp only [FirstOrderSyntax.mathlibBinder_assignment, hbound]

/-- Soundness of concrete first-order natural deduction for arbitrary open formulas and assignments. -/
theorem FirstOrderND.soundness_open {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {Γ : Finset (L.Formula Nat)} {φ : L.Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ φ) :
    ∀ σ : Nat → M, (∀ A ∈ Γ, FirstOrderSatisfies σ A) → FirstOrderSatisfies σ φ := by
  classical
  refine FirstOrderND.rec (S := FirstOrderSyntax.ofMathlibLanguage L)
      (motive := fun Γ φ _ =>
        ∀ σ : Nat → M, (∀ A ∈ Γ, FirstOrderSatisfies σ A) → FirstOrderSatisfies σ φ)
      (hyp := ?hyp) (impI := ?impI) (impE := ?impE) (andI := ?andI)
      (andELeft := ?andELeft) (andERight := ?andERight) (orILeft := ?orILeft)
      (orIRight := ?orIRight) (orE := ?orE) (botE := ?botE) (dne := ?dne)
      (forallI := ?forallI) (forallE := ?forallE) (existsI := ?existsI)
      (existsE := ?existsE) (eqI := ?eqI) (eqE := ?eqE) d
  all_goals dsimp [FirstOrderSyntax.ofMathlibLanguage] at *
  case hyp =>
      intro Γ A hA σ hΓ
      exact hΓ _ hA
  case impI =>
      intro Γ' A B d ih σ hΓ
      change FirstOrder.Language.Formula.Realize (A.imp B) σ
      rw [FirstOrder.Language.Formula.realize_imp]
      intro hA
      apply ih σ
      intro C hC
      rcases Finset.mem_insert.mp hC with hCA | hCΓ
      · subst C
        exact hA
      · exact hΓ C hCΓ
  case impE =>
      intro Γ' A B hImp hArg ihImp ihArg σ hΓ
      have hImp' : FirstOrderSatisfies σ A → FirstOrderSatisfies σ B := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ihImp σ hΓ
      exact hImp' (ihArg σ hΓ)
  case andI =>
      intro Γ A B hA hB ihA ihB σ hΓ
      simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using
        And.intro (ihA σ hΓ) (ihB σ hΓ)
  case andELeft =>
      intro Γ' A B hAnd ih σ hΓ
      have hAnd : FirstOrderSatisfies σ A ∧ FirstOrderSatisfies σ B := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ih σ hΓ
      exact hAnd.1
  case andERight =>
      intro Γ' A B hAnd ih σ hΓ
      have hAnd : FirstOrderSatisfies σ A ∧ FirstOrderSatisfies σ B := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ih σ hΓ
      exact hAnd.2
  case orILeft =>
      intro Γ A B d ih σ hΓ
      simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using
        Or.inl (ih σ hΓ)
  case orIRight =>
      intro Γ A B d ih σ hΓ
      simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using
        Or.inr (ih σ hΓ)
  case orE =>
      intro Γ' A B C hOr hLeft hRight ihOr ihLeft ihRight σ hΓ
      have hDisj : FirstOrderSatisfies σ A ∨ FirstOrderSatisfies σ B := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ihOr σ hΓ
      rcases hDisj with hA | hB
      · apply ihLeft σ
        intro D hD
        rcases Finset.mem_insert.mp hD with hDA | hDΓ
        · subst D
          exact hA
        · exact hΓ D hDΓ
      · apply ihRight σ
        intro D hD
        rcases Finset.mem_insert.mp hD with hDB | hDΓ
        · subst D
          exact hB
        · exact hΓ D hDΓ
  case botE =>
      intro Γ A hBot ih σ hΓ
      have hFalse : False := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ih σ hΓ
      exact False.elim hFalse
  case dne =>
      intro Γ A hDne ih σ hΓ
      have hNN : ¬¬FirstOrderSatisfies σ A := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ih σ hΓ
      exact Classical.not_not.mp hNN
  case forallI =>
      intro Γ' A x y d hyΓ hyA ih σ hΓ
      change FirstOrderSatisfies σ (FirstOrderSyntax.mathlibForall x A)
      rw [FirstOrderSatisfies.namedForall]
      intro a
      let σ' := FirstOrderAssignment.update σ y a
      have hΓ' : ∀ B ∈ Γ', FirstOrderSatisfies σ' B := by
        intro B hB
        have hNoY : y ∉ B.freeVarFinset := by
          intro hyB
          exact hyΓ B hB hyB
        have hAgree : ∀ z ∈ B.freeVarFinset, σ' z = σ z := by
          intro z hz
          have hzy : z ≠ y := by
            intro hzy
            subst z
            exact hNoY hz
          simp [σ', FirstOrderAssignment.update, hzy]
        exact (FirstOrderSatisfies.congr_freeVars B hAgree).mpr (hΓ B hB)
      have hBody := ih σ' hΓ'
      have hBody' : FirstOrderSatisfies σ' (FirstOrderSyntax.mathlibSubst A x
          (FirstOrder.Language.Term.var y)) := by
        simpa [FirstOrderSyntax.ofMathlibLanguage] using hBody
      have hInst : FirstOrderSatisfies (FirstOrderAssignment.update σ' x a) A := by
        simpa [σ', FirstOrderAssignment.update, FirstOrder.Language.Term.realize_var] using
          (FirstOrderSatisfies.substitution A x (FirstOrder.Language.Term.var y) σ').mp hBody'
      have hAgree : ∀ z ∈ A.freeVarFinset,
          FirstOrderAssignment.update σ' x a z = FirstOrderAssignment.update σ x a z := by
        intro z hz
        by_cases hyx : y = x
        · subst x
          by_cases hzy : z = y <;> simp [σ', FirstOrderAssignment.update, hzy]
        · have hNoY : y ∉ A.freeVarFinset := by
            intro hyAfree
            rcases hyA with hnotAll | hSame
            · apply hnotAll
              exact (FirstOrderSyntax.mathlibForall_freeVarFinset A x y).2 ⟨hyx, hyAfree⟩
            · exact hyx hSame
          by_cases hzx : z = x
          · simp [σ', FirstOrderAssignment.update, hzx]
          · have hzy : z ≠ y := by
              intro hzy
              subst z
              exact hNoY hz
            simp [σ', FirstOrderAssignment.update, hzx, hzy]
      exact (FirstOrderSatisfies.congr_freeVars A hAgree).mp hInst
  case forallE =>
      intro Γ' A x t hAll ih σ hΓ
      have hAll : ∀ a, FirstOrderSatisfies (FirstOrderAssignment.update σ x a) A := by
        simpa [FirstOrderSyntax.ofMathlibLanguage] using
          (FirstOrderSatisfies.namedForall A x σ).mp (ih σ hΓ)
      have hInst := (FirstOrderSatisfies.substitution A x t σ).mpr (hAll (t.realize σ))
      simpa [FirstOrderSyntax.ofMathlibLanguage, FirstOrderSyntax.mathlibSubst] using hInst
  case existsI =>
      intro Γ' A x t hBody ih σ hΓ
      have hBody := ih σ hΓ
      have hA := (FirstOrderSatisfies.substitution A x t σ).mp hBody
      have hEx := (FirstOrderSatisfies.namedExists A x σ).2 ⟨t.realize σ, hA⟩
      simpa [FirstOrderSyntax.ofMathlibLanguage, FirstOrderSyntax.mathlibSubst] using hEx
  case existsE =>
      intro Γ' A x y C hExists hBody hyC hyExists hyΓ ihExists ihBody σ hΓ
      have hEx : ∃ a, FirstOrderSatisfies (FirstOrderAssignment.update σ x a) A := by
        simpa [FirstOrderSyntax.ofMathlibLanguage] using
          (FirstOrderSatisfies.namedExists A x σ).mp (ihExists σ hΓ)
      obtain ⟨a, hA⟩ := hEx
      have hAInserted : FirstOrderSatisfies
          (FirstOrderAssignment.update (FirstOrderAssignment.update σ y a) x a) A := by
        by_cases hyx : y = x
        · subst x
          have hUpdate : FirstOrderAssignment.update (FirstOrderAssignment.update σ y a) y a =
              FirstOrderAssignment.update σ y a := by
            funext z
            by_cases hzy : z = y
            · subst z
              simp [FirstOrderAssignment.update]
            · have hyz : y ≠ z := fun h => hzy h.symm
              simp [FirstOrderAssignment.update, hzy, hyz]
          rw [hUpdate]
          exact hA
        · have hNoYExists : y ∉ (FirstOrderSyntax.mathlibExists x A).freeVarFinset := by
            intro hy
            exact hyExists (Finset.mem_coe.mpr hy)
          have hNoY : y ∉ A.freeVarFinset := by
            intro hyAfree
            apply hNoYExists
            exact (FirstOrderSyntax.mathlibExists_freeVarFinset A x y).2 ⟨hyx, hyAfree⟩
          have hAgree : ∀ z ∈ A.freeVarFinset,
              FirstOrderAssignment.update (FirstOrderAssignment.update σ y a) x a z =
                FirstOrderAssignment.update σ x a z := by
            intro z hz
            by_cases hzx : z = x
            · simp [FirstOrderAssignment.update, hzx]
            · have hzy : z ≠ y := by
                intro hzy
                subst z
                exact hNoY hz
              simp [FirstOrderAssignment.update, hzx, hzy]
          exact (FirstOrderSatisfies.congr_freeVars A hAgree).mpr hA
      have hInserted : FirstOrderSatisfies (FirstOrderAssignment.update σ y a)
          (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) := by
        have hAInserted' : FirstOrderSatisfies
            (FirstOrderAssignment.update (FirstOrderAssignment.update σ y a) x
              ((FirstOrder.Language.Term.var y : L.Term Nat).realize
                (FirstOrderAssignment.update σ y a))) A := by
          simpa [FirstOrderAssignment.update, FirstOrder.Language.Term.realize_var] using hAInserted
        have hSub := (FirstOrderSatisfies.substitution A x (FirstOrder.Language.Term.var y)
          (FirstOrderAssignment.update σ y a)).mpr hAInserted'
        simpa [FirstOrderAssignment.update, FirstOrder.Language.Term.realize_var,
          FirstOrderSyntax.mathlibSubst] using hSub
      have hBodyCtx : ∀ B ∈ insert (FirstOrderSyntax.mathlibSubst A x
          (FirstOrder.Language.Term.var y)) Γ',
          FirstOrderSatisfies (FirstOrderAssignment.update σ y a) B := by
        intro B hB
        rcases Finset.mem_insert.mp hB with hBInst | hBΓ
        · subst B
          exact hInserted
        · have hNoY : y ∉ B.freeVarFinset := by
            intro hyB
            exact hyΓ B hBΓ hyB
          have hAgree : ∀ z ∈ B.freeVarFinset,
              FirstOrderAssignment.update σ y a z = σ z := by
            intro z hz
            have hzy : z ≠ y := by
              intro hzy
              subst z
              exact hNoY hz
            simp [FirstOrderAssignment.update, hzy]
          exact (FirstOrderSatisfies.congr_freeVars B hAgree).mpr (hΓ B hBΓ)
      have hC' := ihBody (FirstOrderAssignment.update σ y a) hBodyCtx
      have hNoY_C : y ∉ C.freeVarFinset := by
        intro hyCFree
        exact hyC hyCFree
      have hAgreeC : ∀ z ∈ C.freeVarFinset,
          FirstOrderAssignment.update σ y a z = σ z := by
        intro z hz
        have hzy : z ≠ y := by
          intro hzy
          subst z
          exact hNoY_C hz
        simp [FirstOrderAssignment.update, hzy]
      exact (FirstOrderSatisfies.congr_freeVars C hAgreeC).mp hC'
  case eqI =>
      intro Γ t σ hΓ
      simp [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage]
  case eqE =>
      intro Γ' A x s t hEq hInst ihEq ihInst σ hΓ
      have hEqVal : s.realize σ = t.realize σ := by
        simpa [FirstOrderSatisfies, FirstOrderSyntax.ofMathlibLanguage] using ihEq σ hΓ
      have hInst' : FirstOrderSatisfies σ (FirstOrderSyntax.mathlibSubst A x s) := by
        simpa [FirstOrderSyntax.ofMathlibLanguage] using ihInst σ hΓ
      have hA := (FirstOrderSatisfies.substitution A x s σ).mp hInst'
      rw [hEqVal] at hA
      have hTarget := (FirstOrderSatisfies.substitution A x t σ).mpr hA
      simpa [FirstOrderSyntax.ofMathlibLanguage, FirstOrderSyntax.mathlibSubst] using hTarget

/-! ### Sentence-level soundness contract -/

/-- View a Mathlib sentence as a formula with named free variables. -/
def FirstOrderSyntax.sentenceFormula {L : FirstOrder.Language} (A : L.Sentence) :
    L.Formula Nat :=
  A.relabel (fun e : Empty => e.elim)

/-- The named-variable representation of a sentence has no free variables. -/
theorem FirstOrderSyntax.sentenceFormula_freeVarFinset {L : FirstOrder.Language}
    (A : L.Sentence) : (FirstOrderSyntax.sentenceFormula A).freeVarFinset = ∅ := by
  classical
  ext b
  change b ∈ (FirstOrder.Language.BoundedFormula.relabel
      (fun e : Empty => Sum.inl (e.elim : Nat)) A).freeVarFinset ↔
    b ∈ (∅ : Finset Nat)
  rw [FirstOrderMathlib.mem_freeVarFinset_relabel
    (g := fun e : Empty => Sum.inl (e.elim : Nat)) A b]
  simp

/-- Weakening a derivation by a finite context of closed formulas preserves every
eigenvariable side condition. -/
theorem FirstOrderND.weakenByClosed {L : FirstOrder.Language}
    {Γ : Finset (L.Formula Nat)} {φ : L.Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ φ) :
    ∀ Δ : Finset (L.Formula Nat),
      (∀ A ∈ Δ, A.freeVarFinset = ∅) →
      FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (Γ ∪ Δ) φ := by
  classical
  refine FirstOrderND.rec (S := FirstOrderSyntax.ofMathlibLanguage L)
      (motive := fun Γ φ _ =>
        ∀ Δ : Finset (L.Formula Nat),
          (∀ A ∈ Δ, A.freeVarFinset = ∅) →
          FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (Γ ∪ Δ) φ)
      (hyp := ?hyp) (impI := ?impI) (impE := ?impE) (andI := ?andI)
      (andELeft := ?andELeft) (andERight := ?andERight) (orILeft := ?orILeft)
      (orIRight := ?orIRight) (orE := ?orE) (botE := ?botE) (dne := ?dne)
      (forallI := ?forallI) (forallE := ?forallE) (existsI := ?existsI)
      (existsE := ?existsE) (eqI := ?eqI) (eqE := ?eqE) d
  all_goals dsimp [FirstOrderSyntax.ofMathlibLanguage] at *
  case hyp =>
      intro Γ' A hA Δ hClosed
      exact FirstOrderND.hyp (Finset.mem_union_left _ hA)
  case impI =>
      intro Γ' A B d ih Δ hClosed
      apply FirstOrderND.impI
      have hCtx : insert A Γ' ∪ Δ = insert A (Γ' ∪ Δ) := by
        ext C
        simp [or_assoc]
      exact hCtx ▸ ih Δ hClosed
  case impE =>
      intro Γ' A B hImp hArg ihImp ihArg Δ hClosed
      exact FirstOrderND.impE (ihImp Δ hClosed) (ihArg Δ hClosed)
  case andI =>
      intro Γ' A B hA hB ihA ihB Δ hClosed
      exact FirstOrderND.andI (ihA Δ hClosed) (ihB Δ hClosed)
  case andELeft =>
      intro Γ' A B hAnd ih Δ hClosed
      exact FirstOrderND.andELeft (ih Δ hClosed)
  case andERight =>
      intro Γ' A B hAnd ih Δ hClosed
      exact FirstOrderND.andERight (ih Δ hClosed)
  case orILeft =>
      intro Γ' A B hA ih Δ hClosed
      exact FirstOrderND.orILeft (ih Δ hClosed)
  case orIRight =>
      intro Γ' A B hB ih Δ hClosed
      exact FirstOrderND.orIRight (ih Δ hClosed)
  case orE =>
      intro Γ' A B C hOr hLeft hRight ihOr ihLeft ihRight Δ hClosed
      apply FirstOrderND.orE (ihOr Δ hClosed)
      · have hCtx : insert A Γ' ∪ Δ = insert A (Γ' ∪ Δ) := by
          ext D
          simp [or_assoc]
        exact hCtx ▸ ihLeft Δ hClosed
      · have hCtx : insert B Γ' ∪ Δ = insert B (Γ' ∪ Δ) := by
          ext D
          simp [or_assoc]
        exact hCtx ▸ ihRight Δ hClosed
  case botE =>
      intro Γ' A hBot ih Δ hClosed
      exact FirstOrderND.botE (ih Δ hClosed)
  case dne =>
      intro Γ' A hDne ih Δ hClosed
      exact FirstOrderND.dne (ih Δ hClosed)
  case forallI =>
      intro Γ' A x y d hyΓ hyA ih Δ hClosed
      apply FirstOrderND.forallI (ih Δ hClosed)
      · intro B hB
        rcases Finset.mem_union.mp hB with hBΓ | hBΔ
        · exact hyΓ B hBΓ
        · simp [hClosed B hBΔ]
      · exact hyA
  case forallE =>
      intro Γ' A x t hAll ih Δ hClosed
      exact FirstOrderND.forallE (ih Δ hClosed)
  case existsI =>
      intro Γ' A x t hBody ih Δ hClosed
      exact FirstOrderND.existsI (ih Δ hClosed)
  case existsE =>
      intro Γ' A x y C hExists hBody hyC hyExists hyΓ ihExists ihBody Δ hClosed
      apply FirstOrderND.existsE (ihExists Δ hClosed)
      · have hCtx :
          insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) Γ' ∪ Δ =
              insert (FirstOrderSyntax.mathlibSubst A x (FirstOrder.Language.Term.var y)) (Γ' ∪ Δ) := by
          ext D
          simp [or_assoc]
        exact hCtx ▸ ihBody Δ hClosed
      · exact hyC
      · exact hyExists
      · intro B hB
        rcases Finset.mem_union.mp hB with hBΓ | hBΔ
        · exact hyΓ B hBΓ
        · simp [hClosed B hBΔ]
  case eqI =>
      intro Γ' t Δ hClosed
      exact FirstOrderND.eqI
  case eqE =>
      intro Γ' A x s t hEq hInst ihEq ihInst Δ hClosed
      exact FirstOrderND.eqE (ihEq Δ hClosed) (ihInst Δ hClosed)

/-- Satisfaction of the named-variable presentation of a sentence is its sentence satisfaction. -/
theorem FirstOrderSatisfies.sentenceFormula {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] (A : L.Sentence) (σ : Nat → M) :
    FirstOrderSatisfies σ (FirstOrderSyntax.sentenceFormula A) ↔ M ⊨ A := by
  change FirstOrder.Language.Formula.Realize
    (A.relabel (fun e : Empty => e.elim)) σ ↔
    FirstOrder.Language.Formula.Realize A (default : Empty → M)
  rw [FirstOrder.Language.Formula.realize_relabel]
  have hassign : σ ∘ (fun e : Empty => e.elim) = (default : Empty → M) :=
    Subsingleton.elim _ _
  rw [hassign]

/-- First-order derivability restricted to sentences, represented by named-variable formulas. -/
def FirstOrderSentenceDerives {L : FirstOrder.Language} (Γ : Finset L.Sentence)
    (φ : L.Sentence) : Prop :=
  FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
    (Γ.image (FirstOrderSyntax.sentenceFormula (L := L)))
    (FirstOrderSyntax.sentenceFormula φ)

/-- The sentence calculus has its hypothesis derivation. -/
theorem FirstOrderSentenceDerives.hyp {L : FirstOrder.Language} (φ : L.Sentence) :
    FirstOrderSentenceDerives (L := L) {φ} φ := by
  classical
  change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
    (({φ} : Finset L.Sentence).image (FirstOrderSyntax.sentenceFormula (L := L)))
    (FirstOrderSyntax.sentenceFormula φ)
  apply FirstOrderND.hyp
  exact Finset.mem_image.mpr ⟨φ, Finset.mem_singleton_self _, rfl⟩

/-- Closed-context weakening specializes to sentence derivations. -/
theorem FirstOrderSentenceDerives.weaken {L : FirstOrder.Language}
    {Γ Δ : Finset L.Sentence} {φ : L.Sentence} (hΓ : Γ ⊆ Δ)
    (d : FirstOrderSentenceDerives (L := L) Γ φ) :
    FirstOrderSentenceDerives (L := L) Δ φ := by
  classical
  change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
    (Γ.image (FirstOrderSyntax.sentenceFormula (L := L)))
    (FirstOrderSyntax.sentenceFormula φ) at d
  change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
    (Δ.image (FirstOrderSyntax.sentenceFormula (L := L)))
    (FirstOrderSyntax.sentenceFormula φ)
  have hImage : Γ.image (FirstOrderSyntax.sentenceFormula (L := L)) ⊆
      Δ.image (FirstOrderSyntax.sentenceFormula (L := L)) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    exact Finset.mem_image.mpr ⟨B, hΓ hB, rfl⟩
  have hClosed : ∀ A ∈ Δ.image (FirstOrderSyntax.sentenceFormula (L := L)),
      A.freeVarFinset = ∅ := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    exact FirstOrderSyntax.sentenceFormula_freeVarFinset B
  have hWeakened := FirstOrderND.weakenByClosed d
    (Δ.image (FirstOrderSyntax.sentenceFormula (L := L))) hClosed
  exact (Finset.union_eq_right.mpr hImage) ▸ hWeakened

/-- Grafting sentence derivations is safe because sentence assumptions carry
no free variables that can violate an eigenvariable condition. -/
theorem FirstOrderSentenceDerives.graft {L : FirstOrder.Language}
    {Γ Δ : Finset L.Sentence} {φ : L.Sentence}
    (d : FirstOrderSentenceDerives (L := L) Γ φ)
    (hReplace : ∀ ψ ∈ Γ, FirstOrderSentenceDerives (L := L) Δ ψ) :
    FirstOrderSentenceDerives (L := L) Δ φ := by
  classical
  change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
    (Γ.image (FirstOrderSyntax.sentenceFormula (L := L)))
    (FirstOrderSyntax.sentenceFormula φ) at d
  change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
    (Δ.image (FirstOrderSyntax.sentenceFormula (L := L)))
    (FirstOrderSyntax.sentenceFormula φ)
  have hΓClosed : ∀ A ∈ Γ.image (FirstOrderSyntax.sentenceFormula (L := L)),
      A.freeVarFinset = ∅ := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨ψ, hψ, rfl⟩
    exact FirstOrderSyntax.sentenceFormula_freeVarFinset ψ
  have hΔClosed : ∀ A ∈ Δ.image (FirstOrderSyntax.sentenceFormula (L := L)),
      A.freeVarFinset = ∅ := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨ψ, hψ, rfl⟩
    exact FirstOrderSyntax.sentenceFormula_freeVarFinset ψ
  apply FirstOrderND.graftClosedAssumptions d hΓClosed hΔClosed
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨ψ, hψ, rfl⟩
  exact hReplace ψ hψ
/-- Reflexivity: a sentence in a theory is derivable from that theory. -/
theorem firstOrderSentenceProvableFrom_refl {L : FirstOrder.Language}
    {T : Set L.Sentence} {φ : L.Sentence} (hφ : φ ∈ T) :
    ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ :=
  ProvableFrom.of_mem hφ (FirstOrderSentenceDerives.hyp φ)

/-- Monotonicity: enlarging a theory preserves first-order sentence provability. -/
theorem firstOrderSentenceProvableFrom_mono {L : FirstOrder.Language}
    {T U : Set L.Sentence} {φ : L.Sentence} (hTU : T ⊆ U)
    (h : ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ) :
    ProvableFrom (FirstOrderSentenceDerives (L := L)) U φ :=
  ProvableFrom.mono hTU h

/-- Transitivity of sentence provability through derivable intermediate assumptions. -/
theorem firstOrderSentenceProvableFrom_trans {L : FirstOrder.Language}
    {T U : Set L.Sentence} {φ : L.Sentence}
    (hFromU : ProvableFrom (FirstOrderSentenceDerives (L := L)) U φ)
    (hFromT : ∀ ψ ∈ U, ProvableFrom (FirstOrderSentenceDerives (L := L)) T ψ) :
    ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ := by
  classical
  rcases hFromU with ⟨U₀, hU₀, d⟩
  have hEach : ∀ ψ ∈ U₀, ∃ V : Finset L.Sentence,
      (∀ θ ∈ V, θ ∈ T) ∧ FirstOrderSentenceDerives (L := L) V ψ := by
    intro ψ hψ
    exact hFromT ψ (hU₀ ψ hψ)
  let V : L.Sentence → Finset L.Sentence := fun ψ =>
    if hψ : ψ ∈ U₀ then Classical.choose (hEach ψ hψ) else ∅
  have hV : ∀ ψ ∈ U₀,
      (∀ θ ∈ V ψ, θ ∈ T) ∧ FirstOrderSentenceDerives (L := L) (V ψ) ψ := by
    intro ψ hψ
    simpa [V, hψ] using Classical.choose_spec (hEach ψ hψ)
  let T₀ : Finset L.Sentence := U₀.biUnion V
  have hT₀ : ∀ θ ∈ T₀, θ ∈ T := by
    intro θ hθ
    rcases Finset.mem_biUnion.mp hθ with ⟨ψ, hψ, hθV⟩
    exact (hV ψ hψ).1 θ hθV
  have hReplace : ∀ ψ ∈ U₀, FirstOrderSentenceDerives (L := L) T₀ ψ := by
    intro ψ hψ
    apply FirstOrderSentenceDerives.weaken
    · intro θ hθ
      exact Finset.mem_biUnion.mpr ⟨ψ, hψ, hθ⟩
    · exact (hV ψ hψ).2
  have dFinal := FirstOrderSentenceDerives.graft d hReplace
  exact ⟨T₀, hT₀, dFinal⟩

/-- First-order sentence derivability satisfies all three consequence-relation clauses. -/
@[book_ref "ch04-prop-consequence-relation"]
theorem firstOrder_provability_consequence_relation {L : FirstOrder.Language} :
    (∀ T : Set L.Sentence, ∀ φ : L.Sentence, φ ∈ T →
      ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ) ∧
    (∀ T U : Set L.Sentence, ∀ φ : L.Sentence,
      ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ → T ⊆ U →
      ProvableFrom (FirstOrderSentenceDerives (L := L)) U φ) ∧
    (∀ T U : Set L.Sentence, ∀ φ : L.Sentence,
      ProvableFrom (FirstOrderSentenceDerives (L := L)) U φ →
      (∀ ψ ∈ U, ProvableFrom (FirstOrderSentenceDerives (L := L)) T ψ) →
      ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T φ hφ
    exact firstOrderSentenceProvableFrom_refl hφ
  · intro T U φ hDerives hTU
    exact firstOrderSentenceProvableFrom_mono hTU hDerives
  · intro T U φ hDerives hSubstitute
    exact firstOrderSentenceProvableFrom_trans hDerives hSubstitute
/-- Soundness of first-order natural deduction for theories of sentences. -/
@[book_ref "ch04-thm-soundness-fo"]
theorem firstOrder_soundness {L : FirstOrder.Language} {T : Set L.Sentence}
    {φ : L.Sentence}
    (hDerives : ProvableFrom (FirstOrderSentenceDerives (L := L)) T φ) :
    ∀ (M : Type*) [L.Structure M] [Nonempty M], M ⊨ T → M ⊨ φ := by
  classical
  intro M hModelInstance hNonempty hM
  letI : L.Structure M := hModelInstance
  letI : Nonempty M := hNonempty
  rcases hDerives with ⟨T₀, hT₀, d⟩
  have hMT : ∀ A ∈ T, M ⊨ A := (FirstOrder.Language.Theory.model_iff T).mp hM
  let σ : Nat → M := fun _ => Classical.choice (inferInstance : Nonempty M)
  have hΓ : ∀ A ∈ T₀.image (FirstOrderSyntax.sentenceFormula (L := L)),
      FirstOrderSatisfies σ A := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    exact (FirstOrderSatisfies.sentenceFormula B σ).2 (hMT B (hT₀ B hB))
  have hFormula := FirstOrderND.soundness_open d σ hΓ
  exact (FirstOrderSatisfies.sentenceFormula φ σ).1 hFormula

/-- A theory with a model is consistent by first-order soundness. -/
@[book_ref "ch04-cor-soundness-consistency"]
theorem firstOrder_soundness_consistency {L : FirstOrder.Language} {T : Set L.Sentence}
    (M : Type*) [L.Structure M] [Nonempty M] (hM : M ⊨ T) :
    IsConsistent (FirstOrderSentenceDerives (L := L)) (⊥ : L.Sentence) T := by
  intro hBot
  have hFalse : M ⊨ (⊥ : L.Sentence) := (firstOrder_soundness hBot) M hM
  exact (FirstOrder.Language.Sentence.not_realize_bot M) hFalse

namespace Henkin

open FirstOrder FirstOrder.Language

variable {L : Language}

namespace Grounded

variable {α β γ : Type*}

theorem term_subst_after_relabel (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with
  | var => rfl
  | func f ts ih => simp [Term.relabel, ih]

theorem term_relabel_after_subst (t : L.Term α) (f : α → L.Term β) (g : β → γ) :
    (t.subst f).relabel g = t.subst (Term.relabel g ∘ f) := by
  induction t with
  | var => rfl
  | func f ts ih => simp [Term.relabel, ih]

private theorem term_subst_after_subst (t : L.Term α) (f : α → L.Term β) (g : β → L.Term γ) :
    (t.subst f).subst g = t.subst (fun i => (f i).subst g) := by
  induction t with
  | var => rfl
  | func f ts ih => simp [ih]

/-- Extend a simultaneous term substitution under one more binder. -/
def liftEnv {n k : ℕ} (f : α ⊕ Fin n → L.Term (β ⊕ Fin k)) :
    α ⊕ Fin (n + 1) → L.Term (β ⊕ Fin (k + 1))
  | .inl a => (f (.inl a)).relabel (Sum.map id Fin.castSucc)
  | .inr i => Fin.snoc (α := fun _ => L.Term (β ⊕ Fin (k + 1)))
      (fun j => (f (.inr j)).relabel (Sum.map id Fin.castSucc))
      (Term.var (Sum.inr (Fin.last k))) i

private theorem term_subst_liftEnv {k l : ℕ} (t : L.Term (β ⊕ Fin k))
    (g : β ⊕ Fin k → L.Term (γ ⊕ Fin l)) :
    (t.relabel (Sum.map id Fin.castSucc)).subst (liftEnv g) =
      (t.subst g).relabel (Sum.map id Fin.castSucc) := by
  rw [term_subst_after_relabel, term_relabel_after_subst]
  congr 1
  funext i
  cases i <;> simp [liftEnv]

private theorem liftEnv_comp {n k l : ℕ} (f : α ⊕ Fin n → L.Term (β ⊕ Fin k))
    (g : β ⊕ Fin k → L.Term (γ ⊕ Fin l)) :
    (fun i => (liftEnv f i).subst (liftEnv g)) = liftEnv (fun i => (f i).subst g) := by
  funext i
  cases i with
  | inl a => exact term_subst_liftEnv (f (.inl a)) g
  | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [liftEnv]
      · simpa [liftEnv] using term_subst_liftEnv (f (.inr j)) g

/-- Simultaneously replace free and in-scope bound variables, keeping nested bindings intact. -/
def substEnv : ∀ {n k : ℕ}, L.BoundedFormula α n →
     (α ⊕ Fin n → L.Term (β ⊕ Fin k)) → L.BoundedFormula β k
  | _, _, .falsum, _ => .falsum
  | _, _, .equal s t, f => .equal (s.subst f) (t.subst f)
  | _, _, .rel r ts, f => .rel r (fun i => (ts i).subst f)
  | _, _, .imp A B, f => .imp (substEnv A f) (substEnv B f)
  | _, _, .all A, f => .all (substEnv A (liftEnv f))

theorem substEnv_comp {n k l : ℕ} (A : L.BoundedFormula α n)
    (f : α ⊕ Fin n → L.Term (β ⊕ Fin k)) (g : β ⊕ Fin k → L.Term (γ ⊕ Fin l)) :
    substEnv (substEnv A f) g = substEnv A (fun i => (f i).subst g) := by
  induction A generalizing k l with
  | falsum => rfl
  | equal => simp [substEnv, term_subst_after_subst]
  | rel => simp [substEnv, term_subst_after_subst]
  | imp A B ihA ihB => simp [substEnv, ihA, ihB]
  | all A ih => simp only [substEnv, ih, liftEnv_comp]

private theorem term_subst_var_aux {α : Type*} (t : L.Term α) :
    t.subst Term.var = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp [Term.subst, ih]

private theorem liftEnv_var_relabelAux_aux {m n : Nat} (e : α → β ⊕ Fin m) :
    liftEnv (fun i : α ⊕ Fin n =>
      Term.var (L := L) (FirstOrder.Language.BoundedFormula.relabelAux e n i)) =
    (fun i : α ⊕ Fin (n + 1) =>
      Term.var (L := L) (FirstOrder.Language.BoundedFormula.relabelAux e (n + 1) i)) := by
  funext i
  cases i with
  | inl a =>
      cases h : e a with
      | inl b => simp [liftEnv, FirstOrder.Language.BoundedFormula.relabelAux, h]
      | inr j => simp [liftEnv, FirstOrder.Language.BoundedFormula.relabelAux, h, Fin.castSucc_castAdd]
  | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [liftEnv, FirstOrder.Language.BoundedFormula.relabelAux]
      · simp [liftEnv, FirstOrder.Language.BoundedFormula.relabelAux, Fin.castSucc_castAdd]

theorem substEnv_var_relabelAux {n m : Nat} (A : L.BoundedFormula α n)
    (e : α → β ⊕ Fin m) :
    substEnv A (fun i : α ⊕ Fin n =>
      Term.var (L := L) (FirstOrder.Language.BoundedFormula.relabelAux e n i)) = A.relabel e := by
  induction A with
  | falsum => rfl
  | equal s t =>
      simp only [substEnv, FirstOrder.Language.BoundedFormula.relabel]
      congr 1
      · have h := FirstOrderMathlib.term_subst_after_relabel s
          (FirstOrder.Language.BoundedFormula.relabelAux e _) Term.var
        rw [term_subst_var_aux] at h
        exact h.symm
      · have h := FirstOrderMathlib.term_subst_after_relabel t
          (FirstOrder.Language.BoundedFormula.relabelAux e _) Term.var
        rw [term_subst_var_aux] at h
        exact h.symm
  | rel R ts =>
      simp only [substEnv, FirstOrder.Language.BoundedFormula.relabel]
      congr 1
      funext i
      have h := FirstOrderMathlib.term_subst_after_relabel (ts i)
        (FirstOrder.Language.BoundedFormula.relabelAux e _) Term.var
      rw [term_subst_var_aux] at h
      exact h.symm
  | imp A B ihA ihB => simp [substEnv, ihA, ihB]
  | all A ih =>
      simp only [substEnv, FirstOrder.Language.BoundedFormula.relabel_all]
      rw [liftEnv_var_relabelAux_aux, ih]

def freeEnv {n : ℕ} (f : α → L.Term β) : α ⊕ Fin n → L.Term (β ⊕ Fin n) :=
  Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)

private theorem liftEnv_free {n : ℕ} (f : α → L.Term β) :
    liftEnv (freeEnv (n := n) f) = freeEnv f := by
  funext i
  cases i with
  | inl a => simp [liftEnv, freeEnv, Term.relabel_relabel, Function.comp_def]
  | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [liftEnv, freeEnv]
      · simp [liftEnv, freeEnv, Term.relabel]

theorem substEnv_free {n : ℕ} (A : L.BoundedFormula α n) (f : α → L.Term β) :
    substEnv A (freeEnv f) = A.subst f := by
  induction A with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | imp A B ihA ihB =>
      change (substEnv A (freeEnv f)).imp (substEnv B (freeEnv f)) = (A.subst f).imp (B.subst f)
      rw [ihA, ihB]
  | all B ih =>
      change (substEnv B (liftEnv (freeEnv f))).all = (B.subst f).all
      rw [liftEnv_free, ih]

def closedEnv {n : ℕ} (v : α → L.Term Empty) (xs : Fin n → L.Term Empty) :
    α ⊕ Fin n → L.Term (Empty ⊕ Fin 0) := Term.relabel Sum.inl ∘ Sum.elim v xs

/-- Substitute closed terms for all variables in a bounded formula. -/
def ground {n : ℕ} (A : L.BoundedFormula α n) (v : α → L.Term Empty)
    (xs : Fin n → L.Term Empty) : L.Sentence := substEnv A (closedEnv v xs)

theorem ground_formula_eq_subst (A : L.Formula α) (v : α → L.Term Empty)
    (xs : Fin 0 → L.Term Empty) : ground A v xs = A.subst v := by
  unfold ground
  rw [← substEnv_free]
  congr 1
  funext i
  cases i with
  | inl a => rfl
  | inr j => exact Fin.elim0 j

/-- The closed instance of a one-binder formula at a closed term. -/
def instantiateClosedTerm (B : L.BoundedFormula Empty 1) (t : L.Term Empty) : L.Sentence :=
  ground B Empty.elim (fun _ => t)

end Grounded

/-- Substitute a fresh constant for the sole bound variable in a Henkin implication. -/
abbrev instantiateConstant (A : L.BoundedFormula Empty 1) (c : L.Constants) : L.Sentence :=
  Grounded.instantiateClosedTerm A c.term

/-- Replace the sole in-scope variable of a one-binder body by a named free variable. -/
def openedBody {L : Language} (A : L.BoundedFormula Empty 1) (y : Nat) : L.Formula Nat :=
  Grounded.substEnv A (fun _ => Term.var (Sum.inl y))

/-- Reabstracting a named opening recovers the original locally nameless body. -/
theorem openedBody_reabstract {L : Language} (A : L.BoundedFormula Empty 1) (y : Nat) :
    FirstOrderSyntax.mathlibBoundBody y (openedBody A y) =
      A.relabel (fun e : Empty => Sum.inl (e.elim : Nat)) := by
  change FirstOrder.Language.BoundedFormula.relabel (FirstOrderSyntax.mathlibBinder y) (openedBody A y) =
    FirstOrder.Language.BoundedFormula.relabel (fun e : Empty => Sum.inl (e.elim : Nat)) A
  rw [← Grounded.substEnv_var_relabelAux (openedBody A y) (FirstOrderSyntax.mathlibBinder y)]
  unfold openedBody
  rw [Grounded.substEnv_comp]
  let q : Nat ⊕ Fin 0 → L.Term (Nat ⊕ Fin 1) := fun z =>
    Term.var (FirstOrder.Language.BoundedFormula.relabelAux (FirstOrderSyntax.mathlibBinder y) 0 z)
  have hEnv : (fun i : Empty ⊕ Fin 1 =>
      (Term.var (Sum.inl y) : L.Term (Nat ⊕ Fin 0)).subst q) =
    (fun i => Term.var (FirstOrder.Language.BoundedFormula.relabelAux
      (fun e : Empty => Sum.inl (e.elim : Nat)) 1 i)) := by
    funext i
    cases i with
    | inl e => cases e
    | inr i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Term.subst, q, FirstOrderSyntax.mathlibBinder,
            FirstOrder.Language.BoundedFormula.relabelAux, Equiv.sumAssoc, finSumFinEquiv]
        · exact Fin.elim0 j
  rw [hEnv]
  exact Grounded.substEnv_var_relabelAux A (fun e : Empty => Sum.inl (e.elim : Nat))

/-- Existentially closing the opened body is the original sentence. -/
theorem sentenceFormula_ex_eq_mathlibExists_openedBody {L : Language}
    (A : L.BoundedFormula Empty 1) (y : Nat) :
    FirstOrderSyntax.sentenceFormula A.ex = FirstOrderSyntax.mathlibExists y (openedBody A y) := by
  change FirstOrder.Language.BoundedFormula.relabel
      (fun e : Empty => Sum.inl (e.elim : Nat)) A.ex =
    (FirstOrderSyntax.mathlibBoundBody y (openedBody A y)).ex
  rw [FirstOrder.Language.BoundedFormula.relabel_ex, openedBody_reabstract]

/-- The named opening can have no free variable except the one opened. -/
theorem openedBody_freeVarFinset_subset {L : Language} (A : L.BoundedFormula Empty 1) (y : Nat) :
    (openedBody A y).freeVarFinset ⊆ {y} := by
  intro z hz
  by_contra hzy
  have hne : z ≠ y := by
    intro hEq
    apply hzy
    simp [hEq]
  have hzBody : z ∈ (FirstOrderSyntax.mathlibBoundBody y (openedBody A y)).freeVarFinset := by
    change z ∈ (FirstOrder.Language.BoundedFormula.relabel (FirstOrderSyntax.mathlibBinder y)
      (openedBody A y)).freeVarFinset
    rw [FirstOrderMathlib.mem_freeVarFinset_relabel]
    exact ⟨z, hz, by simp [FirstOrderSyntax.mathlibBinder, hne]⟩
  rw [openedBody_reabstract] at hzBody
  rw [FirstOrderMathlib.mem_freeVarFinset_relabel] at hzBody
  simp at hzBody

/-- The new constant is represented by free variable zero; old free variables are shifted. -/
def constantParameterLabel (x : Unit ⊕ Nat) : Nat := Sum.elim (fun _ => 0) Nat.succ x

private theorem constantParameterLabel_sumInr {n : ℕ} :
    Sum.map (constantParameterLabel ∘ (Sum.inr : Nat → Unit ⊕ Nat)) (id : Fin n → Fin n) =
      Sum.map Nat.succ (id : Fin n → Fin n) := by
  funext x
  cases x <;> rfl

/-- Translate a term in the one-constant extension to the original language with a parameter. -/
def constantParameterTerm {L : Language} (t : L[[Unit]].Term Nat) : L.Term Nat :=
  t.constantsToVars.relabel constantParameterLabel

/-- Translate a formula in the one-constant extension to the original language with a parameter. -/
def constantParameterFormula {L : Language} (A : L[[Unit]].Formula Nat) : L.Formula Nat :=
  FirstOrder.Language.Formula.relabel constantParameterLabel A.constantsVarsEquiv
def constantParameterBounded {L : Language} {n : ℕ}
    (A : L[[Unit]].BoundedFormula Nat n) : L.BoundedFormula Nat n :=
  FirstOrderMathlib.relabelFree constantParameterLabel A.constantsVarsEquiv
theorem lhomWithConstants_onTerm_constantsVarsEquivLeft {L : Language} {n : ℕ}
    (t : L.Term (Nat ⊕ Fin n)) :
    ((L.lhomWithConstants Unit).onTerm t).constantsVarsEquivLeft =
      t.relabel (Sum.map (Sum.inr : Nat → Unit ⊕ Nat) (id : Fin n → Fin n)) := by
  induction t with
  | var v => cases v <;> simp [FirstOrder.Language.Term.constantsVarsEquivLeft_apply,
      FirstOrder.Language.Term.constantsToVars, FirstOrder.Language.Term.relabel, Equiv.sumAssoc]
  | @func k f ts ih =>
      cases k with
      | zero =>
          simp [FirstOrder.Language.LHom.onTerm, FirstOrder.Language.lhomWithConstants,
            FirstOrder.Language.LHom.sumInl, FirstOrder.Language.Term.constantsVarsEquivLeft_apply,
            FirstOrder.Language.Term.constantsToVars, FirstOrder.Language.Term.relabel,
            FirstOrder.Language.Term.relabel_relabel, Equiv.sumAssoc]
          funext i
          exact Fin.elim0 i
      | succ k =>
          simp [FirstOrder.Language.LHom.onTerm, FirstOrder.Language.lhomWithConstants,
            FirstOrder.Language.LHom.sumInl, FirstOrder.Language.Term.constantsVarsEquivLeft_apply,
            FirstOrder.Language.Term.constantsToVars, FirstOrder.Language.Term.relabel,
            FirstOrder.Language.Term.relabel_relabel, Equiv.sumAssoc]
          funext i
          simpa [FirstOrder.Language.lhomWithConstants, FirstOrder.Language.LHom.sumInl, FirstOrder.Language.Term.constantsVarsEquivLeft_apply, Equiv.sumAssoc] using ih i


/-- On formulas from the old language, parameter translation only shifts free variables. -/
theorem constantParameterBounded_lhomWithConstants {L : Language} {n : ℕ}
    (A : L.BoundedFormula Nat n) :
    constantParameterBounded ((L.lhomWithConstants Unit).onBoundedFormula A) =
      FirstOrderMathlib.relabelFree Nat.succ A := by
  induction A with
  | falsum => rfl
  | equal t₁ t₂ =>
      change FirstOrder.Language.BoundedFormula.equal
        (FirstOrder.Language.Term.relabel (Sum.map constantParameterLabel (id : Fin _ → Fin _))
          (((L.lhomWithConstants Unit).onTerm t₁).constantsVarsEquivLeft))
        (FirstOrder.Language.Term.relabel (Sum.map constantParameterLabel (id : Fin _ → Fin _))
          (((L.lhomWithConstants Unit).onTerm t₂).constantsVarsEquivLeft)) =
        FirstOrder.Language.BoundedFormula.equal
          (FirstOrder.Language.Term.relabel (Sum.map Nat.succ (id : Fin _ → Fin _)) t₁)
          (FirstOrder.Language.Term.relabel (Sum.map Nat.succ (id : Fin _ → Fin _)) t₂)
      rw [lhomWithConstants_onTerm_constantsVarsEquivLeft,
        lhomWithConstants_onTerm_constantsVarsEquivLeft]
      simp [FirstOrder.Language.Term.relabel_relabel, constantParameterLabel_sumInr]
  | rel R ts =>
      change FirstOrder.Language.BoundedFormula.rel R (fun i =>
        FirstOrder.Language.Term.relabel (Sum.map constantParameterLabel (id : Fin _ → Fin _))
          (((L.lhomWithConstants Unit).onTerm (ts i)).constantsVarsEquivLeft)) =
        FirstOrder.Language.BoundedFormula.rel R (fun i =>
          FirstOrder.Language.Term.relabel (Sum.map Nat.succ (id : Fin _ → Fin _)) (ts i))
      congr 1
      funext i
      rw [lhomWithConstants_onTerm_constantsVarsEquivLeft]
      simp [FirstOrder.Language.Term.relabel_relabel, constantParameterLabel_sumInr]
  | imp f₁ f₂ ihA ihB =>
      change (constantParameterBounded ((L.lhomWithConstants Unit).onBoundedFormula f₁)).imp
          (constantParameterBounded ((L.lhomWithConstants Unit).onBoundedFormula f₂)) =
        (FirstOrderMathlib.relabelFree Nat.succ f₁).imp
          (FirstOrderMathlib.relabelFree Nat.succ f₂)
      rw [ihA, ihB]
  | all f ih =>
      change (constantParameterBounded ((L.lhomWithConstants Unit).onBoundedFormula f)).all =
        (FirstOrderMathlib.relabelFree Nat.succ f).all
      rw [ih]
theorem constantParameterFormula_lhomWithConstants {L : Language} (A : L.Formula Nat) :
    constantParameterFormula ((L.lhomWithConstants Unit).onFormula A) =
      FirstOrderMathlib.relabelFree Nat.succ A := by
  change FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ constantParameterLabel)
      (((L.lhomWithConstants Unit).onFormula A).constantsVarsEquiv) =
    FirstOrderMathlib.relabelFree Nat.succ A
  rw [FirstOrderMathlib.relabel_to_relabelFree]
  simpa [constantParameterBounded, FirstOrder.Language.LHom.onFormula] using
    (constantParameterBounded_lhomWithConstants (L := L) (n := 0) A)
private theorem lhom_onTerm_relabelFree {L L' : Language} {α β : Type*} (g : L →ᴸ L')
    {n : ℕ} (e : α → β) (t : L.Term (α ⊕ Fin n)) :
    g.onTerm (t.relabel (Sum.map e (id : Fin n → Fin n))) =
      (g.onTerm t).relabel (Sum.map e (id : Fin n → Fin n)) := by
  induction t with
  | var v => cases v <;> rfl
  | @func k f ts ih =>
      simp [FirstOrder.Language.LHom.onTerm, FirstOrder.Language.Term.relabel, ih]

private theorem lhom_onBoundedFormula_relabelFree {L L' : Language} {α β : Type*}
    (g : L →ᴸ L') {n : ℕ} (A : L.BoundedFormula α n) (e : α → β) :
    g.onBoundedFormula (FirstOrderMathlib.relabelFree e A) =
      FirstOrderMathlib.relabelFree e (g.onBoundedFormula A) := by
  induction A with
  | falsum => rfl
  | equal t₁ t₂ =>
      change FirstOrder.Language.BoundedFormula.equal
        (g.onTerm (t₁.relabel (Sum.map e (id : Fin _ → Fin _))))
        (g.onTerm (t₂.relabel (Sum.map e (id : Fin _ → Fin _)))) =
        FirstOrder.Language.BoundedFormula.equal
          ((g.onTerm t₁).relabel (Sum.map e (id : Fin _ → Fin _)))
          ((g.onTerm t₂).relabel (Sum.map e (id : Fin _ → Fin _)))
      rw [lhom_onTerm_relabelFree, lhom_onTerm_relabelFree]
  | rel R ts =>
      change FirstOrder.Language.BoundedFormula.rel (g.onRelation R) (fun i =>
        g.onTerm ((ts i).relabel (Sum.map e (id : Fin _ → Fin _)))) =
        FirstOrder.Language.BoundedFormula.rel (g.onRelation R) (fun i =>
          (g.onTerm (ts i)).relabel (Sum.map e (id : Fin _ → Fin _)))
      congr 1
      funext i
      exact lhom_onTerm_relabelFree g e (ts i)
  | imp f₁ f₂ ihA ihB =>
      change (g.onBoundedFormula (FirstOrderMathlib.relabelFree e f₁)).imp
          (g.onBoundedFormula (FirstOrderMathlib.relabelFree e f₂)) =
        (FirstOrderMathlib.relabelFree e (g.onBoundedFormula f₁)).imp
          (FirstOrderMathlib.relabelFree e (g.onBoundedFormula f₂))
      rw [ihA, ihB]
  | all f ih =>
      change (g.onBoundedFormula (FirstOrderMathlib.relabelFree e f)).all =
        (FirstOrderMathlib.relabelFree e (g.onBoundedFormula f)).all
      rw [ih]

private theorem formula_relabel_eq_relabelFree {L : Language} {α β : Type*}
    (A : L.Formula α) (e : α → β) :
    FirstOrder.Language.Formula.relabel e A = FirstOrderMathlib.relabelFree e A := by
  simpa [FirstOrder.Language.Formula.relabel] using
    (FirstOrderMathlib.relabel_to_relabelFree A e)
private theorem sentenceFormula_onSentence_lhomWithConstants {L : Language} (φ : L.Sentence) :
    FirstOrderSyntax.sentenceFormula ((L.lhomWithConstants Unit).onSentence φ) =
      (L.lhomWithConstants Unit).onFormula (FirstOrderSyntax.sentenceFormula φ) := by
  change FirstOrder.Language.Formula.relabel (fun e : Empty => e.elim)
      ((L.lhomWithConstants Unit).onFormula φ) =
    (L.lhomWithConstants Unit).onFormula
      (FirstOrder.Language.Formula.relabel (fun e : Empty => e.elim) φ)
  calc
    FirstOrder.Language.Formula.relabel (fun e : Empty => e.elim)
        ((L.lhomWithConstants Unit).onFormula φ) =
        FirstOrderMathlib.relabelFree (fun e : Empty => e.elim)
          ((L.lhomWithConstants Unit).onFormula φ) :=
      formula_relabel_eq_relabelFree _ _
    _ = (L.lhomWithConstants Unit).onFormula
        (FirstOrderMathlib.relabelFree (fun e : Empty => e.elim) φ) := by
      exact (lhom_onBoundedFormula_relabelFree (L.lhomWithConstants Unit) φ
        (fun e : Empty => e.elim)).symm
    _ = (L.lhomWithConstants Unit).onFormula
        (FirstOrder.Language.Formula.relabel (fun e : Empty => e.elim) φ) := by
      rw [formula_relabel_eq_relabelFree]





theorem constantsVarsEquivLeft_relabel {L : Language} {γ α β : Type*} {n : Nat}
    (t : L[[γ]].Term (α ⊕ Fin n)) (e : α → β) :
    (t.constantsVarsEquivLeft).relabel (Sum.map (Sum.map (id : γ → γ) e) (id : Fin n → Fin n)) =
      (t.relabel (Sum.map e (id : Fin n → Fin n))).constantsVarsEquivLeft := by
  induction t with
  | var a => cases a <;> rfl
  | @func n f ts ih =>
    cases n with
    | zero =>
      cases f with
      | inl f =>
        simp only [FirstOrder.Language.Term.constantsVarsEquivLeft_apply,
          FirstOrder.Language.Term.constantsToVars, FirstOrder.Language.Term.relabel]
        congr 1
        funext i
        exact Fin.elim0 i
      | inr c =>
        simp only [FirstOrder.Language.Term.constantsVarsEquivLeft_apply,
          FirstOrder.Language.Term.constantsToVars, FirstOrder.Language.Term.relabel]
        simp [Equiv.sumAssoc, Function.comp_def]
        rfl
    | succ n =>
      cases f with
      | inl f =>
        simp only [FirstOrder.Language.Term.constantsVarsEquivLeft_apply,
          FirstOrder.Language.Term.constantsToVars, FirstOrder.Language.Term.relabel]
        congr 1
        funext i
        exact ih i
      | inr c => cases c

def constantsReindexAux {γ α β : Type*} {m : Nat} (g : α → β ⊕ Fin m) :
    γ ⊕ α → (γ ⊕ β) ⊕ Fin m :=
  Sum.elim (Sum.inl ∘ Sum.inl) (fun a => Sum.map Sum.inr id (g a))

theorem constantsToVars_relabel {L : Language} {γ α β : Type*}
    (t : L[[γ]].Term α) (e : α → β) :
    (t.relabel e).constantsToVars = (t.constantsToVars).relabel (Sum.map id e) := by
  induction t with
  | var => rfl
  | @func n f ts ih =>
      cases n with
      | zero =>
          cases f with
          | inl f =>
              simp only [Term.relabel, Term.constantsToVars]
              congr 1
              funext i
              exact ih i
          | inr c => rfl
      | succ n =>
          cases f with
          | inl f => simp [Term.relabel, Term.constantsToVars, ih]
          | inr c => cases c

theorem constantsReindexAux_relabelAux {γ α β : Type*} {m n : Nat}
    (g : α → β ⊕ Fin m) :
    (Equiv.sumAssoc γ β (Fin (m + n))).symm ∘
        Sum.map id (BoundedFormula.relabelAux g n) =
      BoundedFormula.relabelAux (constantsReindexAux g) n ∘
        (Equiv.sumAssoc γ α (Fin n)).symm := by
  funext x
  cases x with
  | inl c => rfl
  | inr x =>
      cases x with
      | inl a =>
          rcases h : g a with b | j <;>
            simp [BoundedFormula.relabelAux, constantsReindexAux, Equiv.sumAssoc,
              Sum.map, Function.comp_def, h]
      | inr i => simp [BoundedFormula.relabelAux, constantsReindexAux, Equiv.sumAssoc]

theorem constantsVarsEquivLeft_relabelAux {L : Language} {γ α β : Type*} {m n : Nat}
    (g : α → β ⊕ Fin m) (t : L[[γ]].Term (α ⊕ Fin n)) :
    (t.relabel (BoundedFormula.relabelAux g n)).constantsVarsEquivLeft =
      (t.constantsVarsEquivLeft).relabel
        (BoundedFormula.relabelAux (constantsReindexAux g) n) := by
  rw [Term.constantsVarsEquivLeft_apply, Term.constantsVarsEquivLeft_apply]
  rw [constantsToVars_relabel]
  simp only [Term.relabel_relabel]
  rw [constantsReindexAux_relabelAux]

theorem constantsVarsEquiv_relabelAux {L : Language} {γ α β : Type*} {m n : Nat}
    (g : α → β ⊕ Fin m) (A : L[[γ]].BoundedFormula α n) :
    BoundedFormula.constantsVarsEquiv (A.relabel g) =
      (BoundedFormula.constantsVarsEquiv A).relabel (constantsReindexAux g) := by
  induction A with
  | falsum => rfl
  | equal t u =>
      simpa [BoundedFormula.relabel, BoundedFormula.constantsVarsEquiv,
        BoundedFormula.mapTermRelEquiv, BoundedFormula.mapTermRel,
        Term.constantsVarsEquivLeft_apply] using
          And.intro (constantsVarsEquivLeft_relabelAux g t)
            (constantsVarsEquivLeft_relabelAux g u)
  | rel R ts =>
      simpa [BoundedFormula.relabel, BoundedFormula.constantsVarsEquiv,
        BoundedFormula.mapTermRelEquiv, BoundedFormula.mapTermRel,
        Term.constantsVarsEquivLeft_apply] using
          funext (fun i => constantsVarsEquivLeft_relabelAux g (ts i))
  | imp A B ihA ihB =>
      change (A.relabel g).constantsVarsEquiv.imp (B.relabel g).constantsVarsEquiv =
        ((A.constantsVarsEquiv).relabel (constantsReindexAux g)).imp
          ((B.constantsVarsEquiv).relabel (constantsReindexAux g))
      rw [ihA, ihB]
  | all A ih =>
      rw [BoundedFormula.relabel_all]
      change ((A.relabel g).constantsVarsEquiv).all =
        ((A.constantsVarsEquiv).all).relabel (constantsReindexAux g)
      rw [BoundedFormula.relabel_all, ih]

/-- Extend the source-variable substitution through the added constant variables. -/
def constantsToVarsSubstMap {L : Language} {γ α β : Type*}
    (f : α → L[[γ]].Term β) : γ ⊕ α → L.Term (γ ⊕ β) :=
  Sum.elim (Term.var ∘ Sum.inl) (Term.constantsToVars ∘ f)

/-- The term translation commutes with simultaneous substitution. -/
theorem constantsToVars_subst {L : Language} {γ α β : Type*}
    (t : L[[γ]].Term α) (f : α → L[[γ]].Term β) :
    (t.subst f).constantsToVars = t.constantsToVars.subst (constantsToVarsSubstMap f) := by
  induction t with
  | var => rfl
  | @func n g ts ih =>
      cases n with
      | zero =>
          cases g with
          | inl g => simp [Term.subst, Term.constantsToVars, constantsToVarsSubstMap, ih]
          | inr c => rfl
      | succ n =>
          cases g with
          | inl g => simp [Term.subst, Term.constantsToVars, constantsToVarsSubstMap, ih]
          | inr c => cases c

/-- The source-side substitution extended across in-scope bound variables. -/
def constantsSubstSource {L : Language} {γ α β : Type*} {n : Nat}
    (f : α → L[[γ]].Term β) : α ⊕ Fin n → L[[γ]].Term (β ⊕ Fin n) :=
  Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)

/-- The translated substitution extended across in-scope bound variables. -/
def constantsSubstBoundMap {L : Language} {γ α β : Type*} {n : Nat}
    (f : α → L[[γ]].Term β) : (γ ⊕ α) ⊕ Fin n → L.Term ((γ ⊕ β) ⊕ Fin n) :=
  Sum.elim (Term.relabel Sum.inl ∘ constantsToVarsSubstMap f) (Term.var ∘ Sum.inr)

theorem sumAssoc_mapInl {γ β : Type*} {n : Nat} :
    (Equiv.sumAssoc γ β (Fin n)).symm ∘ Sum.map id (Sum.inl : β → β ⊕ Fin n) =
      (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ Fin n) := by
  funext z
  cases z <;> rfl

theorem constantsSubst_relabelAux_square {L : Language} {γ α β : Type*} {n : Nat}
    (f : α → L[[γ]].Term β) :
    Term.relabel (Equiv.sumAssoc γ β (Fin n)).symm ∘
        constantsToVarsSubstMap (constantsSubstSource f) =
      constantsSubstBoundMap f ∘ (Equiv.sumAssoc γ α (Fin n)).symm := by
  funext z
  cases z with
  | inl c => rfl
  | inr z =>
      cases z with
      | inl a =>
          change Term.relabel (Equiv.sumAssoc γ β (Fin n)).symm
              (Term.constantsToVars (Term.relabel Sum.inl (f a))) =
            Term.relabel Sum.inl (Term.constantsToVars (f a))
          rw [constantsToVars_relabel, Term.relabel_relabel, sumAssoc_mapInl]
      | inr i => rfl

theorem constantsVarsEquivLeft_subst {L : Language} {γ α β : Type*} {n : Nat}
    (t : L[[γ]].Term (α ⊕ Fin n)) (f : α → L[[γ]].Term β) :
    (t.subst (constantsSubstSource f)).constantsVarsEquivLeft =
      t.constantsVarsEquivLeft.subst (constantsSubstBoundMap f) := by
  rw [Term.constantsVarsEquivLeft_apply, Term.constantsVarsEquivLeft_apply]
  rw [constantsToVars_subst]
  rw [Grounded.term_relabel_after_subst, Grounded.term_subst_after_relabel]
  rw [constantsSubst_relabelAux_square]

theorem constantsVarsEquivLeft_mem_varFinsetLeft {L : Language} {γ α : Type*} {n : Nat}
    [DecidableEq γ] [DecidableEq α]
    (t : L[[γ]].Term (α ⊕ Fin n)) (a : α) :
    a ∈ t.varFinsetLeft ↔ Sum.inr a ∈ t.constantsVarsEquivLeft.varFinsetLeft := by
  induction t with
  | var z =>
      cases z <;> simp [Term.constantsVarsEquivLeft_apply, Term.constantsToVars,
        Term.relabel, Term.varFinsetLeft, Equiv.sumAssoc, Function.comp_def]
  | @func k g ts ih =>
      cases k with
      | zero =>
          cases g with
          | inl g =>
              simp [Term.constantsVarsEquivLeft_apply, Term.constantsToVars,
                Term.relabel, Term.varFinsetLeft, Equiv.sumAssoc, ih]
          | inr c =>
              change a ∈ (∅ : Finset α) ↔
                Sum.inr a ∈ ({Sum.inl c} : Finset ((constantsOn γ).Functions 0 ⊕ α))
              simp only [Finset.mem_singleton]
              constructor
              · simp
              · intro hEq
                cases hEq
      | succ k =>
          cases g with
          | inl g =>
              simp [Term.constantsVarsEquivLeft_apply, Term.constantsToVars,
                Term.relabel, Term.varFinsetLeft, Equiv.sumAssoc, ih]
          | inr c => cases c

theorem constantsVarsEquiv_mem_freeVarFinset {L : Language} {γ α : Type*}
    [DecidableEq γ] [DecidableEq α] {n : Nat}
    (A : L[[γ]].BoundedFormula α n) (a : α) :
    a ∈ A.freeVarFinset ↔ Sum.inr a ∈ A.constantsVarsEquiv.freeVarFinset := by
  induction A with
  | falsum =>
      simp [Language.BoundedFormula.constantsVarsEquiv, Language.BoundedFormula.mapTermRelEquiv,
        Language.BoundedFormula.mapTermRel, Language.BoundedFormula.freeVarFinset]
  | equal t u =>
      simp [Language.BoundedFormula.freeVarFinset, Language.BoundedFormula.constantsVarsEquiv,
        Language.BoundedFormula.mapTermRelEquiv, Language.BoundedFormula.mapTermRel, Finset.mem_union,
        constantsVarsEquivLeft_mem_varFinsetLeft]
  | rel R ts =>
      simp [Language.BoundedFormula.freeVarFinset, Language.BoundedFormula.constantsVarsEquiv,
        Language.BoundedFormula.mapTermRelEquiv, Language.BoundedFormula.mapTermRel,
        Finset.mem_biUnion, Finset.mem_univ, constantsVarsEquivLeft_mem_varFinsetLeft]
  | imp A B ihA ihB =>
      simp [Language.BoundedFormula.freeVarFinset, Language.BoundedFormula.constantsVarsEquiv,
        Language.BoundedFormula.mapTermRelEquiv, Language.BoundedFormula.mapTermRel,
        Finset.mem_union, ihA, ihB]
  | all A ih =>
      simpa [Language.BoundedFormula.constantsVarsEquiv, Language.BoundedFormula.mapTermRelEquiv,
        Language.BoundedFormula.mapTermRel, Language.BoundedFormula.freeVarFinset] using ih

theorem constantsVarsEquiv_subst {L : Language} {γ α β : Type*} {n : Nat}
    (A : L[[γ]].BoundedFormula α n) (f : α → L[[γ]].Term β) :
    Language.BoundedFormula.constantsVarsEquiv (A.subst f) =
      (Language.BoundedFormula.constantsVarsEquiv A).subst (constantsToVarsSubstMap f) := by
  induction A with
  | falsum => rfl
  | equal t u =>
      change Language.BoundedFormula.equal
          ((t.subst (constantsSubstSource f)).constantsVarsEquivLeft)
          ((u.subst (constantsSubstSource f)).constantsVarsEquivLeft) =
        Language.BoundedFormula.equal
          (t.constantsVarsEquivLeft.subst (constantsSubstBoundMap f))
          (u.constantsVarsEquivLeft.subst (constantsSubstBoundMap f))
      congr 1
      · exact constantsVarsEquivLeft_subst t f
      · exact constantsVarsEquivLeft_subst u f
  | rel R ts =>
      change Language.BoundedFormula.rel _
          (fun i => (ts i).subst (constantsSubstSource f) |>.constantsVarsEquivLeft) =
        Language.BoundedFormula.rel _
          (fun i => (ts i).constantsVarsEquivLeft.subst (constantsSubstBoundMap f))
      congr 1
      funext i
      exact constantsVarsEquivLeft_subst (ts i) f
  | imp A B ihA ihB =>
      change (A.subst f).constantsVarsEquiv.imp (B.subst f).constantsVarsEquiv =
        ((A.constantsVarsEquiv).subst (constantsToVarsSubstMap f)).imp
          ((B.constantsVarsEquiv).subst (constantsToVarsSubstMap f))
      rw [ihA, ihB]
  | all A ih =>
      change ((A.subst f).constantsVarsEquiv).all =
        ((A.constantsVarsEquiv).subst (constantsToVarsSubstMap f)).all
      rw [ih]
theorem constantParameterBoundBody {L : Language} (A : L[[Unit]].Formula Nat) (x : Nat) :
    FirstOrder.Language.BoundedFormula.constantsVarsEquiv
        (FirstOrderSyntax.mathlibBoundBody x A) =
      FirstOrder.Language.BoundedFormula.relabel
        (FirstOrderMathlib.namedBinder (Sum.inr x)) A.constantsVarsEquiv := by
  have h : constantsReindexAux (FirstOrderSyntax.mathlibBinder x) =
      FirstOrderMathlib.namedBinder (α := Unit ⊕ Nat) (Sum.inr x) := by
    funext a
    cases a with
    | inl u => cases u; simp [constantsReindexAux, FirstOrderSyntax.mathlibBinder, FirstOrderMathlib.namedBinder]
    | inr y =>
        by_cases hy : y = x
        · subst y; simp [constantsReindexAux, FirstOrderSyntax.mathlibBinder, FirstOrderMathlib.namedBinder]
        · simp [constantsReindexAux, FirstOrderSyntax.mathlibBinder, FirstOrderMathlib.namedBinder, hy]
  calc
    FirstOrder.Language.BoundedFormula.constantsVarsEquiv
        (FirstOrderSyntax.mathlibBoundBody x A) =
        (A.constantsVarsEquiv).relabel (constantsReindexAux (FirstOrderSyntax.mathlibBinder x)) :=
      constantsVarsEquiv_relabelAux (FirstOrderSyntax.mathlibBinder x) A
    _ = (A.constantsVarsEquiv).relabel
          (FirstOrderMathlib.namedBinder (Sum.inr x)) := by rw [h]
theorem constantParameterLabel_injective : Function.Injective constantParameterLabel := by
  intro a b h
  cases a with
  | inl u =>
    cases b with
    | inl v => cases u; cases v; rfl
    | inr n => simp [constantParameterLabel] at h
  | inr n =>
    cases b with
    | inl v => simp [constantParameterLabel] at h
    | inr m => simpa [constantParameterLabel] using h

@[simp] theorem constantParameterTerm_var {L : Language} (x : Nat) :
    constantParameterTerm (L := L) (Term.var x : L[[Unit]].Term Nat) =
      (Term.var (x + 1) : L.Term Nat) := by
  simp [constantParameterTerm, constantParameterLabel]

@[simp] theorem constantParameterFormula_bot {L : Language} :
    constantParameterFormula (L := L) (⊥ : L[[Unit]].Formula Nat) = ⊥ := by
  rfl

@[simp] theorem constantParameterFormula_imp {L : Language} (A B : L[[Unit]].Formula Nat) :
    constantParameterFormula (L := L) (A.imp B) =
      (constantParameterFormula A).imp (constantParameterFormula B) := by
  rfl

@[simp] theorem constantParameterFormula_inf {L : Language} (A B : L[[Unit]].Formula Nat) :
    constantParameterFormula (A ⊓ B) = constantParameterFormula A ⊓ constantParameterFormula B := by
  rfl

@[simp] theorem constantParameterFormula_sup {L : Language} (A B : L[[Unit]].Formula Nat) :
    constantParameterFormula (A ⊔ B) = constantParameterFormula A ⊔ constantParameterFormula B := by
  rfl

theorem constantParameterTerm_relabelEquality {L : Language} (t : L[[Unit]].Term Nat) :
    ((t.relabel (Sum.inl : Nat → Nat ⊕ Fin 0)).constantsVarsEquivLeft).relabel
        (FirstOrder.Language.BoundedFormula.relabelAux (Sum.inl ∘ constantParameterLabel) 0) =
      (constantParameterTerm t).relabel (Sum.inl : Nat → Nat ⊕ Fin 0) := by
  have hMaps :
      FirstOrder.Language.BoundedFormula.relabelAux (Sum.inl ∘ constantParameterLabel) 0 ∘
          (Equiv.sumAssoc Unit Nat (Fin 0)).symm ∘
          Sum.map id (Sum.inl : Nat → Nat ⊕ Fin 0) =
        (Sum.inl : Nat → Nat ⊕ Fin 0) ∘ constantParameterLabel := by
    funext z
    cases z with
    | inl u => cases u; simp [FirstOrder.Language.BoundedFormula.relabelAux, constantParameterLabel,
        Equiv.sumAssoc]
    | inr y => simp [FirstOrder.Language.BoundedFormula.relabelAux, constantParameterLabel,
        Equiv.sumAssoc]
  unfold constantParameterTerm
  rw [Term.constantsVarsEquivLeft_apply, constantsToVars_relabel]
  simp only [Term.relabel_relabel]
  rw [hMaps]

@[simp] theorem constantParameterFormula_equal {L : Language} (s t : L[[Unit]].Term Nat) :
    constantParameterFormula (s.equal t) =
      (constantParameterTerm s).equal (constantParameterTerm t) := by
  change FirstOrder.Language.BoundedFormula.equal
      (((s.relabel Sum.inl).constantsVarsEquivLeft).relabel
        (FirstOrder.Language.BoundedFormula.relabelAux (Sum.inl ∘ constantParameterLabel) 0))
      (((t.relabel Sum.inl).constantsVarsEquivLeft).relabel
        (FirstOrder.Language.BoundedFormula.relabelAux (Sum.inl ∘ constantParameterLabel) 0)) =
    FirstOrder.Language.BoundedFormula.equal
      ((constantParameterTerm s).relabel (Sum.inl : Nat → Nat ⊕ Fin 0))
      ((constantParameterTerm t).relabel (Sum.inl : Nat → Nat ⊕ Fin 0))
  rw [constantParameterTerm_relabelEquality, constantParameterTerm_relabelEquality]
@[simp] theorem constantParameterTerm_newConstant {L : Language} :
    constantParameterTerm (L := L) ((FirstOrder.Language.con L () : L[[Unit]].Constants).term) =
      (Term.var 0 : L.Term Nat) := by
  rfl

theorem constantParameterBoundBody_relabel {L : Language}
    (A : L[[Unit]].Formula Nat) (x : Nat) :
    FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ constantParameterLabel)
        (FirstOrder.Language.BoundedFormula.relabel
          (FirstOrderMathlib.namedBinder (Sum.inr x)) A.constantsVarsEquiv) =
      FirstOrderSyntax.mathlibBoundBody (x + 1) (constantParameterFormula A) := by
  calc
    FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ constantParameterLabel)
        (FirstOrder.Language.BoundedFormula.relabel
          (FirstOrderMathlib.namedBinder (Sum.inr x)) A.constantsVarsEquiv) =
        FirstOrderMathlib.relabelFree constantParameterLabel
          (FirstOrder.Language.BoundedFormula.relabel
            (FirstOrderMathlib.namedBinder (Sum.inr x)) A.constantsVarsEquiv) := by
      rw [FirstOrderMathlib.relabel_to_relabelFree]
      simp only [FirstOrder.Language.BoundedFormula.castLE_rfl]
    _ = FirstOrder.Language.BoundedFormula.relabel
          (FirstOrderMathlib.namedBinder (constantParameterLabel (Sum.inr x)))
          (FirstOrderMathlib.relabelFree constantParameterLabel A.constantsVarsEquiv) :=
        FirstOrderMathlib.relabelFree_namedBinder
          (A := A.constantsVarsEquiv) (x := Sum.inr x)
          (e := constantParameterLabel) constantParameterLabel_injective
    _ = FirstOrderSyntax.mathlibBoundBody (x + 1) (constantParameterFormula A) := by
      change FirstOrder.Language.BoundedFormula.relabel
          (FirstOrderMathlib.namedBinder (constantParameterLabel (Sum.inr x)))
          (FirstOrderMathlib.relabelFree constantParameterLabel A.constantsVarsEquiv) =
        FirstOrder.Language.BoundedFormula.relabel
          (FirstOrderSyntax.mathlibBinder (x + 1))
          (FirstOrder.Language.Formula.relabel constantParameterLabel A.constantsVarsEquiv)
      have hBinder : FirstOrderMathlib.namedBinder (constantParameterLabel (Sum.inr x)) =
          FirstOrderSyntax.mathlibBinder (x + 1) := by
        funext y
        simp [FirstOrderMathlib.namedBinder, FirstOrderSyntax.mathlibBinder, constantParameterLabel]
      rw [← hBinder, FirstOrderMathlib.formula_relabel_eq_relabelFree]

theorem constantParameterFormula_forall {L : Language} (A : L[[Unit]].Formula Nat) (x : Nat) :
    constantParameterFormula (L := L) (FirstOrderSyntax.mathlibForall x A) =
      FirstOrderSyntax.mathlibForall (x + 1) (constantParameterFormula A) := by
  change FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ constantParameterLabel)
      ((FirstOrder.Language.BoundedFormula.constantsVarsEquiv
          (FirstOrderSyntax.mathlibBoundBody x A)).all) =
    (FirstOrderSyntax.mathlibBoundBody (x + 1) (constantParameterFormula A)).all
  rw [FirstOrder.Language.BoundedFormula.relabel_all, constantParameterBoundBody]
  exact congrArg FirstOrder.Language.BoundedFormula.all
    (constantParameterBoundBody_relabel A x)

theorem constantParameterFormula_exists {L : Language} (A : L[[Unit]].Formula Nat) (x : Nat) :
    constantParameterFormula (L := L) (FirstOrderSyntax.mathlibExists x A) =
      FirstOrderSyntax.mathlibExists (x + 1) (constantParameterFormula A) := by
  change FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ constantParameterLabel)
      ((FirstOrder.Language.BoundedFormula.constantsVarsEquiv
          (FirstOrderSyntax.mathlibBoundBody x A)).ex) =
    (FirstOrderSyntax.mathlibBoundBody (x + 1) (constantParameterFormula A)).ex
  rw [FirstOrder.Language.BoundedFormula.relabel_ex, constantParameterBoundBody]
  exact congrArg FirstOrder.Language.BoundedFormula.ex
    (constantParameterBoundBody_relabel A x)

/-- Substitution in an extended-language term is transported while fixing parameter zero. -/
def constantParameterSubstMap {L : Language} (f : Nat → L[[Unit]].Term Nat) :
    Nat → L.Term Nat
  | 0 => Term.var 0
  | n + 1 => constantParameterTerm (f n)

theorem constantParameterSubstMap_square {L : Language} (f : Nat → L[[Unit]].Term Nat) :
    Term.relabel constantParameterLabel ∘ constantsToVarsSubstMap f =
      constantParameterSubstMap f ∘ constantParameterLabel := by
  funext z
  cases z with
  | inl u => cases u; rfl
  | inr n => rfl

theorem constantParameterFormula_subst {L : Language} (A : L[[Unit]].Formula Nat)
    (f : Nat → L[[Unit]].Term Nat) :
    constantParameterFormula (A.subst f) =
      (constantParameterFormula A).subst (constantParameterSubstMap f) := by
  unfold constantParameterFormula
  rw [constantsVarsEquiv_subst, FirstOrderMathlib.formula_subst_relabel,
    FirstOrderMathlib.formula_relabel_subst]
  congr 1
  exact constantParameterSubstMap_square f

theorem constantParameterFormula_mathlibSubst {L : Language}
    (A : L[[Unit]].Formula Nat) (x : Nat) (t : L[[Unit]].Term Nat) :
    constantParameterFormula (FirstOrderSyntax.mathlibSubst A x t) =
      FirstOrderSyntax.mathlibSubst (constantParameterFormula A) (x + 1)
        (constantParameterTerm t) := by
  change constantParameterFormula (A.subst (fun y =>
    if y = x then t else (Term.var y : L[[Unit]].Term Nat))) =
      (constantParameterFormula A).subst (fun y =>
        if y = x + 1 then constantParameterTerm t else (Term.var y : L.Term Nat))
  rw [constantParameterFormula_subst]
  congr 1
  funext z
  cases z with
  | zero => rfl
  | succ y =>
      by_cases hy : y = x
      · subst y
        simp [constantParameterSubstMap, constantParameterTerm_var]
      · simp [constantParameterSubstMap, hy, constantParameterTerm_var]

theorem constantParameterFormula_mem_freeVarFinset_succ {L : Language}
    (A : L[[Unit]].Formula Nat) (x : Nat) :
    x + 1 ∈ (constantParameterFormula A).freeVarFinset ↔ x ∈ A.freeVarFinset := by
  classical
  change x + 1 ∈
      (FirstOrder.Language.BoundedFormula.relabel (Sum.inl ∘ constantParameterLabel)
        A.constantsVarsEquiv).freeVarFinset ↔ x ∈ A.freeVarFinset
  rw [FirstOrderMathlib.mem_freeVarFinset_relabel (Sum.inl ∘ constantParameterLabel)
    A.constantsVarsEquiv (x + 1)]
  constructor
  · rintro ⟨a, ha, hLabel⟩
    cases a with
    | inl u => cases u; simp [constantParameterLabel] at hLabel
    | inr y =>
        have hNat : y + 1 = x + 1 := by
          simpa [constantParameterLabel] using Sum.inl.inj hLabel
        have hy : y = x := Nat.succ.inj hNat
        subst y
        exact (constantsVarsEquiv_mem_freeVarFinset A x).mpr ha
  · intro hx
    exact ⟨Sum.inr x, (constantsVarsEquiv_mem_freeVarFinset A x).mp hx, by
      simp [constantParameterLabel]⟩

/-- Transport every natural-deduction rule through the fresh-constant parameter translation. -/
theorem FirstOrderND.constantParameter {L : Language}
    {Γ : Finset (L[[Unit]].Formula Nat)} {φ : L[[Unit]].Formula Nat}
    (d : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage (L[[Unit]])) Γ φ) :
    FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (constantParameterFormula (L := L))) (constantParameterFormula φ) := by
  classical
  refine FirstOrderND.rec (S := FirstOrderSyntax.ofMathlibLanguage (L[[Unit]]))
    (motive := fun Γ φ _ => FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (Γ.image (constantParameterFormula (L := L))) (constantParameterFormula φ))
    (hyp := ?hyp) (impI := ?impI) (impE := ?impE) (andI := ?andI)
    (andELeft := ?andELeft) (andERight := ?andERight) (orILeft := ?orILeft)
    (orIRight := ?orIRight) (orE := ?orE) (botE := ?botE) (dne := ?dne)
    (forallI := ?forallI) (forallE := ?forallE) (existsI := ?existsI)
    (existsE := ?existsE) (eqI := ?eqI) (eqE := ?eqE) d
  all_goals dsimp [FirstOrderSyntax.ofMathlibLanguage] at *
  case hyp =>
    intro Γ A hA
    exact FirstOrderND.hyp (Finset.mem_image_of_mem _ hA)
  case impI =>
    intro Γ A B h ih
    have hCtx : (insert A Γ).image (constantParameterFormula (L := L)) =
        insert (constantParameterFormula A) (Γ.image (constantParameterFormula (L := L))) := by simp
    rw [constantParameterFormula_imp]
    exact FirstOrderND.impI (hCtx.symm ▸ ih)
  case impE =>
    intro Γ A B hImp hArg ihImp ihArg
    rw [constantParameterFormula_imp] at ihImp
    exact FirstOrderND.impE ihImp ihArg
  case andI =>
    intro Γ A B hA hB ihA ihB
    rw [constantParameterFormula_inf]
    exact FirstOrderND.andI ihA ihB
  case andELeft =>
    intro Γ A B h ih
    rw [constantParameterFormula_inf] at ih
    exact FirstOrderND.andELeft ih
  case andERight =>
    intro Γ A B h ih
    rw [constantParameterFormula_inf] at ih
    exact FirstOrderND.andERight ih
  case orILeft =>
    intro Γ A B h ih
    rw [constantParameterFormula_sup]
    exact FirstOrderND.orILeft ih
  case orIRight =>
    intro Γ A B h ih
    rw [constantParameterFormula_sup]
    exact FirstOrderND.orIRight ih
  case orE =>
    intro Γ A B C hOr hLeft hRight ihOr ihLeft ihRight
    have hCtxA : (insert A Γ).image (constantParameterFormula (L := L)) =
        insert (constantParameterFormula A) (Γ.image (constantParameterFormula (L := L))) := by simp
    have hCtxB : (insert B Γ).image (constantParameterFormula (L := L)) =
        insert (constantParameterFormula B) (Γ.image (constantParameterFormula (L := L))) := by simp
    rw [constantParameterFormula_sup] at ihOr
    exact FirstOrderND.orE ihOr (hCtxA.symm ▸ ihLeft) (hCtxB.symm ▸ ihRight)
  case botE =>
    intro Γ A h ih
    rw [constantParameterFormula_bot] at ih
    exact FirstOrderND.botE ih
  case dne =>
    intro Γ A h ih
    simp only [constantParameterFormula_imp, constantParameterFormula_bot] at ih
    exact FirstOrderND.dne ih
  case forallI =>
    intro Γ A x y hBody hyΓ hyA ih
    have hAll := constantParameterFormula_forall (L := L) A x
    have hSub := constantParameterFormula_mathlibSubst A x (Term.var y)
    rw [constantParameterTerm_var] at hSub
    have hPrem := hSub ▸ ih
    have hSideΓ : ∀ B ∈ Γ.image (constantParameterFormula (L := L)),
        y + 1 ∉ B.freeVarFinset := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
      intro hMem
      exact (hyΓ B₀ hB₀)
        ((constantParameterFormula_mem_freeVarFinset_succ B₀ y).mp hMem)
    have hSideA : y + 1 ∉ (FirstOrderSyntax.mathlibForall (x + 1)
        (constantParameterFormula A)).freeVarFinset ∨ y + 1 = x + 1 := by
      change y ∉ (FirstOrderSyntax.mathlibForall x A).freeVarFinset ∨ y = x at hyA
      rcases hyA with hyA | hyx
      · left
        rw [← hAll]
        intro hMem
        exact hyA ((constantParameterFormula_mem_freeVarFinset_succ
          (FirstOrderSyntax.mathlibForall x A) y).mp hMem)
      · right
        exact congrArg Nat.succ hyx
    rw [hAll]
    exact FirstOrderND.forallI hPrem hSideΓ hSideA
  case forallE =>
    intro Γ A x t hAll ih
    have hQuant := constantParameterFormula_forall (L := L) A x
    have hSub := constantParameterFormula_mathlibSubst A x t
    rw [hQuant] at ih
    rw [hSub]
    exact FirstOrderND.forallE ih
  case existsI =>
    intro Γ A x t hBody ih
    have hQuant := constantParameterFormula_exists (L := L) A x
    have hSub := constantParameterFormula_mathlibSubst A x t
    rw [hSub] at ih
    rw [hQuant]
    exact FirstOrderND.existsI ih
  case existsE =>
    intro Γ A x y C hExists hBody hyC hyExists hyΓ ihExists ihBody
    have hEx := constantParameterFormula_exists (L := L) A x
    have hSub := constantParameterFormula_mathlibSubst A x (Term.var y)
    rw [constantParameterTerm_var] at hSub
    rw [hEx] at ihExists
    have hCtx : (insert (FirstOrderSyntax.mathlibSubst A x (Term.var y)) Γ).image
        (constantParameterFormula (L := L)) =
      insert (FirstOrderSyntax.mathlibSubst (constantParameterFormula A) (x + 1)
        (Term.var (y + 1))) (Γ.image (constantParameterFormula (L := L))) := by simp [hSub]
    have hBodyD := hCtx.symm ▸ ihBody
    have hSideC : y + 1 ∉ (constantParameterFormula C).freeVarFinset := by
      intro hMem
      exact hyC ((constantParameterFormula_mem_freeVarFinset_succ C y).mp hMem)
    have hSideEx : y + 1 ∉
        (FirstOrderSyntax.mathlibExists (x + 1) (constantParameterFormula A)).freeVarFinset := by
      change y ∉ (FirstOrderSyntax.mathlibExists x A).freeVarFinset at hyExists
      rw [← hEx]
      intro hMem
      exact hyExists ((constantParameterFormula_mem_freeVarFinset_succ
        (FirstOrderSyntax.mathlibExists x A) y).mp hMem)
    have hSideΓ : ∀ B ∈ Γ.image (constantParameterFormula (L := L)),
        y + 1 ∉ B.freeVarFinset := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
      intro hMem
      exact (hyΓ B₀ hB₀)
        ((constantParameterFormula_mem_freeVarFinset_succ B₀ y).mp hMem)
    exact FirstOrderND.existsE ihExists hBodyD hSideC hSideEx hSideΓ
  case eqI =>
    intro Γ t
    rw [constantParameterFormula_equal]
    exact FirstOrderND.eqI
  case eqE =>
    intro Γ A x s t hEq hInst ihEq ihInst
    rw [constantParameterFormula_equal] at ihEq
    have hSubS := constantParameterFormula_mathlibSubst A x s
    have hSubT := constantParameterFormula_mathlibSubst A x t
    rw [hSubS] at ihInst
    have hTarget := FirstOrderND.eqE ihEq ihInst
    rw [hSubT]
    exact hTarget
private theorem mathlibExists_closed_of_support {L : Language} (x : Nat)
    (A : L.Formula Nat) (hA : A.freeVarFinset ⊆ {x}) :
    (FirstOrderSyntax.mathlibExists x A).freeVarFinset = ∅ := by
  ext y
  rw [FirstOrderSyntax.mathlibExists_freeVarFinset]
  constructor
  · rintro ⟨hyx, hyA⟩
    exact False.elim (hyx (by simpa only [Finset.mem_singleton] using hA hyA))
  · simp

/-- Classical first-order logic proves the existential witness implication for any one-variable body. -/
theorem henkinWitnessExistence {L : Language} (A : L.Formula Nat)
    (hA : A.freeVarFinset ⊆ {0}) :
    FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) ∅
      (FirstOrderSyntax.mathlibExists 0
        ((FirstOrderSyntax.mathlibExists 0 A).imp A)) := by
  classical
  let Q : L.Formula Nat := FirstOrderSyntax.mathlibExists 0 A
  let D : L.Formula Nat := FirstOrderSyntax.mathlibExists 0 (Q.imp A)
  let nD : L.Formula Nat := D.imp ⊥
  have hSubstIdVar (B : L.Formula Nat) :
      (FirstOrderSyntax.ofMathlibLanguage L).subst B (0 : Nat)
        ((Term.var (0 : Nat) : L.Term Nat)) = B := by
    dsimp [FirstOrderSyntax.ofMathlibLanguage, FirstOrderSyntax.mathlibSubst]
    have hmap : (fun y : Nat => if y = 0 then (Term.var 0 : L.Term Nat) else Term.var y) = Term.var := by
      funext y
      by_cases hy : y = 0
      · subst y; rfl
      · simp [hy]
    rw [hmap, FirstOrderMathlib.formula_subst_var]
  have hSubstId (B : L.Formula Nat) :
      (FirstOrderSyntax.ofMathlibLanguage L).subst B (0 : Nat)
        ((FirstOrderSyntax.ofMathlibLanguage L).varTerm (0 : Nat)) = B := by
    simpa [FirstOrderSyntax.ofMathlibLanguage] using hSubstIdVar B
  have hQclosed : Q.freeVarFinset = ∅ := by
    exact mathlibExists_closed_of_support 0 A hA
  have hImpSupport : (Q.imp A).freeVarFinset ⊆ {0} := by
    intro y hy
    have hy' : y ∈ Q.freeVarFinset ∨ y ∈ A.freeVarFinset := by
      simpa [FirstOrder.Language.BoundedFormula.freeVarFinset] using hy
    rcases hy' with hyQ | hyA
    · simp [hQclosed] at hyQ
    · exact hA hyA
  have hDclosed : D.freeVarFinset = ∅ := by
    exact mathlibExists_closed_of_support 0 (Q.imp A) hImpSupport
  have hNotDclosed : nD.freeVarFinset = ∅ := by
    simp [nD, FirstOrder.Language.BoundedFormula.freeVarFinset, hDclosed]
  have hZeroNotQ : 0 ∉ Q.freeVarFinset := by rw [hQclosed]; simp
  have hZeroNotD : 0 ∉ D.freeVarFinset := by rw [hDclosed]; simp
  have hZeroNotNotD : 0 ∉ nD.freeVarFinset := by rw [hNotDclosed]; simp
  have hNotQ : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) {nD} (Q.imp ⊥) := by
    dsimp [FirstOrderSyntax.ofMathlibLanguage]
    apply FirstOrderND.impI
    have hQhyp : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert Q {nD}) Q := by
      dsimp [FirstOrderSyntax.ofMathlibLanguage]
      exact FirstOrderND.hyp (Finset.mem_insert_self Q {nD})
    have hBranch : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert A (insert Q {nD})) D := by
      dsimp [FirstOrderSyntax.ofMathlibLanguage]
      change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert A (insert Q {nD}))
        ((FirstOrderSyntax.ofMathlibLanguage L).ex (0 : Nat) (Q.imp A))
      apply FirstOrderND.existsI (S := FirstOrderSyntax.ofMathlibLanguage L) (A := Q.imp A) (x := (0 : Nat)) (t := (Term.var (0 : Nat) : L.Term Nat))
      have hImp : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert A (insert Q {nD})) (Q.imp A) := by
        dsimp [FirstOrderSyntax.ofMathlibLanguage]
        apply FirstOrderND.impI
        exact FirstOrderND.hyp (Finset.mem_insert_of_mem (Finset.mem_insert_self A (insert Q {nD})))
      rw [hSubstIdVar _]
      exact hImp
    have hDfromQ : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert Q {nD}) D := by
      dsimp [FirstOrderSyntax.ofMathlibLanguage]
      apply FirstOrderND.existsE (S := FirstOrderSyntax.ofMathlibLanguage L) (A := A) (x := (0 : Nat)) (y := (0 : Nat)) hQhyp
      · rw [hSubstId A]
        exact hBranch
      · exact hZeroNotD
      · exact hZeroNotQ
      · intro B hB
        rcases Finset.mem_insert.mp hB with hB | hB
        · subst B; exact hZeroNotQ
        · have hB := Finset.mem_singleton.mp hB
          subst B; exact hZeroNotNotD
    have hNotDhyp : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert Q {nD}) nD := by
      dsimp [FirstOrderSyntax.ofMathlibLanguage]
      exact FirstOrderND.hyp (Finset.mem_insert_of_mem (Finset.mem_singleton_self nD))
    exact FirstOrderND.impE hNotDhyp hDfromQ
  have hDunderNotD : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) {nD} D := by
    dsimp [FirstOrderSyntax.ofMathlibLanguage]
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) {nD}
      ((FirstOrderSyntax.ofMathlibLanguage L).ex (0 : Nat) (Q.imp A))
    apply FirstOrderND.existsI (S := FirstOrderSyntax.ofMathlibLanguage L) (A := Q.imp A) (x := (0 : Nat)) (t := (Term.var (0 : Nat) : L.Term Nat))
    have hImp : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) {nD} (Q.imp A) := by
      dsimp [FirstOrderSyntax.ofMathlibLanguage]
      apply FirstOrderND.impI
      have hNotQ' : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert Q {nD}) (Q.imp ⊥) := by
        have hCtx : ({nD} ∪ {Q} : Finset (L.Formula Nat)) = insert Q {nD} := by
          ext B
          simp [or_comm]
        exact hCtx ▸ (FirstOrderND.weakenByClosed hNotQ {Q} (by
          intro B hB
          have hBQ : B = Q := Finset.mem_singleton.mp hB
          subst B
          exact hQclosed))
      have hQhyp : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert Q {nD}) Q := by
        dsimp [FirstOrderSyntax.ofMathlibLanguage]
        exact FirstOrderND.hyp (Finset.mem_insert_self Q {nD})
      exact FirstOrderND.botE (FirstOrderND.impE hNotQ' hQhyp)
    rw [hSubstIdVar _]
    exact hImp
  have hResult : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) ∅ D := by
    apply FirstOrderND.dne
    apply FirstOrderND.impI
    have hNotDhyp : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) (insert nD ∅) nD := by
      exact FirstOrderND.hyp (Finset.mem_insert_self nD ∅)
    exact FirstOrderND.impE hNotDhyp hDunderNotD
  simpa [D, Q] using hResult


def HenkinSet (T : L.Theory) : Prop :=
  ∀ A : L.BoundedFormula Empty 1, ∃ c : L.Constants, A.ex.imp (instantiateConstant A c) ∈ T

/-- Every existential sentence in the theory has a constant witness instance in the theory. -/
@[book_ref "ch04-def-henkin"]
def HenkinWitnessProperty (T : L.Theory) : Prop :=
  ∀ A : L.BoundedFormula Empty 1, A.ex ∈ T → ∃ c : L.Constants, instantiateConstant A c ∈ T

/-- The closed-term interpretation of a theory, before any equality quotient. -/
@[book_ref "ch04-def-term-model", instance_reducible]
def henkinTermModel (T : L.Theory) : L.Structure (L.Term Empty) where
  funMap f ts := .func f ts
  RelMap R ts := R.formula ts ∈ T

/-- The Henkin axiom for an existential contradiction already supplies a constant, so the
closed-term structure has a nonempty domain. -/
theorem HenkinSet.nonempty_term {T : L.Theory} (h : HenkinSet T) : Nonempty (L.Term Empty) := by
  obtain ⟨c, _⟩ := h ⊥
  exact ⟨c.term⟩

/-- Evaluation in the closed-term structure is syntactic substitution. -/
theorem realize_henkinTermModel {α : Type*} (T : L.Theory) (t : L.Term α)
    (v : α → L.Term Empty) :
    letI := henkinTermModel T
    t.realize v = t.subst v := by
  let := henkinTermModel T
  induction t with
  | var x => rfl
  | func f ts ih =>
      change Term.func f (fun i => (ts i).realize v) = Term.func f (fun i => (ts i).subst v)
      simp_rw [ih]

namespace Grounded

variable {α β γ : Type*}

private theorem term_empty_subst_eq_relabel (t : L.Term Empty) (f : Empty → L.Term β)
    (g : Empty → β) : t.subst f = t.relabel g := by
  induction t with
  | var a => exact a.elim
  | func f ts ih => simp [Term.relabel, ih]

private theorem lifted_closedTerm_subst {k : ℕ} (s : L.Term Empty)
    (f : Empty ⊕ Fin (k + 1) → L.Term (Empty ⊕ Fin 0)) :
    ((s.relabel (Sum.inl : Empty → Empty ⊕ Fin k)).relabel (Sum.map id Fin.castSucc)).subst f =
      s.relabel Sum.inl := by
  rw [Term.relabel_relabel, term_subst_after_relabel, term_empty_subst_eq_relabel]

theorem instantiateClosedTerm_ground_binder {n : ℕ} (B : L.BoundedFormula α (n + 1))
    (v : α → L.Term Empty) (xs : Fin n → L.Term Empty) (t : L.Term Empty) :
    instantiateClosedTerm (substEnv B (liftEnv (closedEnv v xs))) t =
      ground B v (Fin.snoc xs t) := by
  unfold instantiateClosedTerm ground
  rw [substEnv_comp]
  congr 1
  funext i
  cases i with
  | inl a => exact lifted_closedTerm_subst (v a) _
  | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [closedEnv, liftEnv]
      · simpa only [closedEnv, liftEnv, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc]
          using lifted_closedTerm_subst (xs j) (closedEnv Empty.elim (fun _ : Fin 1 => t))

/-- A bounded formula in the equality-free fragment. -/
def EqualityFree : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | _, .falsum => True
  | _, .equal _ _ => False
  | _, .rel _ _ => True
  | _, .imp A B => EqualityFree A ∧ EqualityFree B
  | _, .all A => EqualityFree A

/-- The membership rules supplied by deductive maximal consistency and the Henkin witnesses.
This records purely syntactic closure, not the term-model truth statement. -/
structure TermModelClosure (T : L.Theory) : Prop where
  falsum : (⊥ : L.Sentence) ∉ T
  imp : ∀ A B : L.Sentence, A.imp B ∈ T ↔ (A ∈ T → B ∈ T)
  all : ∀ A : L.BoundedFormula Empty 1, A.all ∈ T ↔
    ∀ t : L.Term Empty, instantiateClosedTerm A t ∈ T

theorem termModel_truth_bounded (T : L.Theory) (hT : TermModelClosure T)
    {n : ℕ} (A : L.BoundedFormula α n) (hA : EqualityFree A)
    (v : α → L.Term Empty) (xs : Fin n → L.Term Empty) :
    letI := henkinTermModel T
    A.Realize v xs ↔ ground A v xs ∈ T := by
  let := henkinTermModel T
  induction A with
  | falsum => exact ⟨False.elim, hT.falsum⟩
  | equal => exact hA.elim
  | rel R ts =>
      change R.formula (fun i => (ts i).realize (Sum.elim v xs)) ∈ T ↔
        BoundedFormula.rel R (fun i => (ts i).subst (closedEnv v xs)) ∈ T
      have hterms (i : _) : ((ts i).realize (Sum.elim v xs)).relabel Sum.inl =
          (ts i).subst (closedEnv v xs) := by
        rw [realize_henkinTermModel T, term_relabel_after_subst]
        rfl
      simp only [Relations.formula, Relations.boundedFormula, hterms]
  | imp A B ihA ihB =>
      rw [BoundedFormula.realize_imp]
      change (A.Realize v xs → B.Realize v xs) ↔ (ground A v xs).imp (ground B v xs) ∈ T
      exact (imp_congr (ihA hA.1 xs) (ihB hA.2 xs)).trans (hT.imp _ _).symm
  | all B ih =>
      rw [BoundedFormula.realize_all]
      change (∀ t, B.Realize v (Fin.snoc xs t)) ↔
        (substEnv B (liftEnv (closedEnv v xs))).all ∈ T
      rw [hT.all]
      exact forall_congr' fun t =>
        (ih hA (Fin.snoc xs t)).trans (by rw [instantiateClosedTerm_ground_binder])

/-- Truth of an equality-free open formula in the term model is membership of its ordinary
closed instance. Only the three syntactic membership rules are used. -/
theorem termModel_truth_formula (T : L.Theory) (hT : TermModelClosure T)
    (A : L.Formula α) (hA : EqualityFree A) (v : α → L.Term Empty) :
    letI := henkinTermModel T
    A.Realize v ↔ A.subst v ∈ T := by
  rw [← ground_formula_eq_subst A v Fin.elim0]
  exact termModel_truth_bounded T hT A hA v Fin.elim0

end Grounded


/-- Language homomorphisms commute with term substitution. -/
theorem term_onTerm_subst {L L' : Language} (φ : L →ᴸ L') {α β : Type*}
    (t : L.Term α) (f : α → L.Term β) :
    φ.onTerm (t.subst f) = (φ.onTerm t).subst (φ.onTerm ∘ f) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [FirstOrder.Language.LHom.onTerm, ih]

/-- Language homomorphisms commute with free-variable relabeling of terms. -/
theorem term_onTerm_relabel {L L' : Language} (φ : L →ᴸ L') {α β : Type*}
    (t : L.Term α) (e : α → β) :
    φ.onTerm (t.relabel e) = (φ.onTerm t).relabel e := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [FirstOrder.Language.LHom.onTerm, ih]

/-- Lifting a substitution under a binder commutes with applying a language homomorphism. -/
theorem liftEnv_onTerm {L L' : Language} (φ : L →ᴸ L') {α β : Type*} {n k : Nat}
    (f : α ⊕ Fin n → L.Term (β ⊕ Fin k)) :
    Grounded.liftEnv (fun i => φ.onTerm (f i)) =
      (fun i => φ.onTerm (Grounded.liftEnv f i)) := by
  funext i
  cases i with
  | inl a => simp [Grounded.liftEnv, term_onTerm_relabel]
  | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Grounded.liftEnv, FirstOrder.Language.LHom.onTerm]
      · simp [Grounded.liftEnv, term_onTerm_relabel]

/-- Language homomorphisms commute with simultaneous substitution in bounded formulas. -/
theorem onBoundedFormula_substEnv {L L' : Language} (φ : L →ᴸ L') {α β : Type*} {n k : Nat}
    (A : L.BoundedFormula α n) (f : α ⊕ Fin n → L.Term (β ⊕ Fin k)) :
    φ.onBoundedFormula (Grounded.substEnv A f) =
      Grounded.substEnv (φ.onBoundedFormula A) (φ.onTerm ∘ f) := by
  induction A generalizing k with
  | falsum => rfl
  | equal s t =>
      change (φ.onTerm (s.subst f)).bdEqual (φ.onTerm (t.subst f)) =
        ((φ.onTerm s).subst (φ.onTerm ∘ f)).bdEqual ((φ.onTerm t).subst (φ.onTerm ∘ f))
      rw [term_onTerm_subst, term_onTerm_subst]
  | rel R ts =>
      change BoundedFormula.rel (φ.onRelation R) (fun i => φ.onTerm ((ts i).subst f)) =
        BoundedFormula.rel (φ.onRelation R) (fun i => (φ.onTerm (ts i)).subst (φ.onTerm ∘ f))
      congr 1
      funext i
      exact term_onTerm_subst φ (ts i) f
  | imp A B ihA ihB =>
      simp only [Grounded.substEnv, FirstOrder.Language.LHom.onBoundedFormula]
      rw [ihA, ihB]
  | all A ih =>
      simp only [Grounded.substEnv, FirstOrder.Language.LHom.onBoundedFormula]
      rw [ih]
      congr 1
      exact congrArg (fun g => Grounded.substEnv (φ.onBoundedFormula A) g)
        (liftEnv_onTerm φ f).symm

private theorem closed_term_subst_relabel {L : Language} (t : L.Term Empty)
    (f : Empty ⊕ Fin 0 → L.Term (Nat ⊕ Fin 0)) :
    (t.relabel (Sum.inl : Empty → Empty ⊕ Fin 0)).subst f =
      t.relabel (fun e : Empty => Sum.inl (e.elim : Nat)) := by
  induction t with
  | var e => cases e
  | func g ts ih => simp [FirstOrder.Language.Term.relabel, ih]

private theorem constant_term_relabel_irrel {L : Language} (c : L.Constants) :
    (c.term : L.Term Empty).relabel (fun e : Empty => Sum.inl (e.elim : Nat)) =
      (c.term : L.Term Nat).relabel (Sum.inl : Nat → Nat ⊕ Fin 0) := by
  simp [FirstOrder.Language.Constants.term, FirstOrder.Language.Term.relabel]
  funext i
  exact Fin.elim0 i

/-- The opened one-variable body is unchanged by any substitution fixing its parameter. -/
theorem openedBody_subst_fix_zero {L : Language} (A : L.BoundedFormula Empty 1)
    (f : Nat → L.Term Nat) (hf : f 0 = Term.var 0) :
    (openedBody A 0).subst f = openedBody A 0 := by
  let openEnv : Empty ⊕ Fin 1 → L.Term (Nat ⊕ Fin 0) := fun _ => Term.var (Sum.inl 0)
  rw [← Grounded.substEnv_free (A := openedBody A 0) (f := f)]
  unfold openedBody
  rw [Grounded.substEnv_comp]
  have hEnv : (fun i : Empty ⊕ Fin 1 => (openEnv i).subst (Grounded.freeEnv f)) = openEnv := by
    funext i
    cases i with
    | inl e => cases e
    | inr j =>
        have hj : j = Fin.last 0 := Subsingleton.elim _ _
        subst j
        simp [openEnv, Grounded.freeEnv, hf]
  rw [hEnv]

/-- A fresh constant instance is the named opening of its bounded body. -/
theorem sentence_instance_eq_subst_open {L : Language} (A : L.BoundedFormula Empty 1) :
    FirstOrderSyntax.sentenceFormula
      (instantiateConstant
        ((L.lhomWithConstants Unit).onBoundedFormula A)
        ((FirstOrder.Language.con L () : L[[Unit]].Constants))) =
    FirstOrderSyntax.mathlibSubst
      ((L.lhomWithConstants Unit).onFormula (openedBody A 0)) 0
      ((FirstOrder.Language.con L () : L[[Unit]].Constants).term) := by
  let φ : L →ᴸ L[[Unit]] := L.lhomWithConstants Unit
  let c : L[[Unit]].Constants := FirstOrder.Language.con L ()
  let openEnv : Empty ⊕ Fin 1 → L.Term (Nat ⊕ Fin 0) := fun _ => Term.var (Sum.inl 0)
  let openEnvExt : Empty ⊕ Fin 1 → L[[Unit]].Term (Nat ⊕ Fin 0) := φ.onTerm ∘ openEnv
  let closeEnv : Empty ⊕ Fin 1 → L[[Unit]].Term (Empty ⊕ Fin 0) :=
    Grounded.closedEnv Empty.elim (fun _ => c.term)
  let sentenceEnv : Empty ⊕ Fin 0 → L[[Unit]].Term (Nat ⊕ Fin 0) :=
    fun i => Term.var (BoundedFormula.relabelAux (Sum.inl ∘ (fun e : Empty => e.elim)) 0 i)
  let substMap : Nat → L[[Unit]].Term Nat := fun x =>
    if x = 0 then c.term else Term.var x
  let formulaEnv := Grounded.freeEnv (n := 0) substMap
  have hOpen : φ.onFormula (openedBody A 0) =
      Grounded.substEnv (φ.onBoundedFormula A) openEnvExt := by
    change φ.onBoundedFormula (openedBody A 0) = _
    unfold openedBody
    exact onBoundedFormula_substEnv φ A openEnv
  have hEnv : (fun i => (closeEnv i).subst sentenceEnv) =
      (fun i => (openEnvExt i).subst formulaEnv) := by
    funext i
    cases i with
    | inl e => cases e
    | inr j =>
        have hj : j = Fin.last 0 := Subsingleton.elim _ _
        subst j
        simpa [closeEnv, openEnvExt, openEnv, φ, sentenceEnv, formulaEnv, substMap,
          Grounded.closedEnv, Grounded.freeEnv, FirstOrder.Language.LHom.onTerm,
          FirstOrder.Language.Term.subst, FirstOrder.Language.Term.relabel, closed_term_subst_relabel]
          using constant_term_relabel_irrel (L := L[[Unit]]) c
  unfold FirstOrderSyntax.sentenceFormula instantiateConstant Grounded.instantiateClosedTerm Grounded.ground FirstOrder.Language.Formula.relabel FirstOrderSyntax.mathlibSubst
  change FirstOrder.Language.BoundedFormula.relabel
      (Sum.inl ∘ (fun e : Empty => e.elim))
      (Grounded.substEnv (φ.onBoundedFormula A) closeEnv) =
    FirstOrder.Language.BoundedFormula.subst (φ.onFormula (openedBody A 0))
      (fun y => if y = 0 then c.term else (Term.var y : L[[Unit]].Term Nat))
  rw [← Grounded.substEnv_var_relabelAux
    (A := Grounded.substEnv (φ.onBoundedFormula A) closeEnv)
    (e := (Sum.inl ∘ (fun e : Empty => e.elim)))]
  rw [Grounded.substEnv_comp]
  rw [← Grounded.substEnv_free
    (A := φ.onFormula (openedBody A 0)) (f := substMap)]
  rw [hOpen, Grounded.substEnv_comp]
  exact congrArg (fun g => Grounded.substEnv (φ.onBoundedFormula A) g) hEnv

/-- Replacing the new constant by its named parameter opens the Henkin body. -/
theorem constantParameter_freshInstance_openedBody {L : Language}
    (A : L.BoundedFormula Empty 1) :
    constantParameterFormula (L := L)
      (FirstOrderSyntax.sentenceFormula
        (instantiateConstant ((L.lhomWithConstants Unit).onBoundedFormula A)
          ((FirstOrder.Language.con L () : L[[Unit]].Constants)))) = openedBody A 0 := by
  rw [sentence_instance_eq_subst_open, constantParameterFormula_mathlibSubst,
    constantParameterTerm_newConstant, constantParameterFormula_lhomWithConstants]
  unfold FirstOrderSyntax.mathlibSubst
  rw [← FirstOrderMathlib.formula_relabel_eq_relabelFree]
  rw [FirstOrderMathlib.formula_relabel_subst]
  apply openedBody_subst_fix_zero A
  simp

/-- Translation by the fresh-constant parameter map fixes every included old sentence. -/
theorem constantParameterFormula_lhomWithConstants_sentence {L : Language} (φ : L.Sentence) :
    constantParameterFormula (L := L)
      ((L.lhomWithConstants Unit).onFormula (FirstOrderSyntax.sentenceFormula φ)) =
        FirstOrderSyntax.sentenceFormula φ := by
  rw [constantParameterFormula_lhomWithConstants]
  unfold FirstOrderSyntax.sentenceFormula
  rw [FirstOrderMathlib.formula_relabel_eq_relabelFree]
  rw [FirstOrderMathlib.relabelFree_comp]
  have hEmpty : Nat.succ ∘ (fun e : Empty => e.elim) = (fun e : Empty => e.elim) := by
    funext e
    cases e
  rw [hEmpty]

/-- Adjoining the canonical fresh Henkin constant preserves derivability of old sentences. -/
@[book_ref "ch04-lem-henkin-conservative"]
theorem oneHenkinConstant_conservative {L : Language}
    (T : L.Theory) (A : L.BoundedFormula Empty 1) (B : L.Sentence)
    (h : ProvableFrom (FirstOrderSentenceDerives (L := L[[Unit]]))
      (((L.lhomWithConstants Unit).onSentence '' T) ∪
        {((L.lhomWithConstants Unit).onSentence A.ex).imp
          (instantiateConstant ((L.lhomWithConstants Unit).onBoundedFormula A)
            (FirstOrder.Language.con L () : L[[Unit]].Constants))})
      ((L.lhomWithConstants Unit).onSentence B)) :
    ProvableFrom (FirstOrderSentenceDerives (L := L)) T B := by
  classical
  let φ : L →ᴸ L[[Unit]] := L.lhomWithConstants Unit
  let c : L[[Unit]].Constants := FirstOrder.Language.con L ()
  let H : L[[Unit]].Sentence :=
    (φ.onSentence A.ex).imp (instantiateConstant (φ.onBoundedFormula A) c)
  let M : L[[Unit]].Sentence → L.Formula Nat :=
    fun ψ => constantParameterFormula (L := L) (FirstOrderSyntax.sentenceFormula ψ)
  let P : L.Formula Nat :=
    (FirstOrderSyntax.mathlibExists 0 (openedBody A 0)).imp (openedBody A 0)
  have hDerives : ProvableFrom (FirstOrderSentenceDerives (L := L[[Unit]]))
      ((φ.onSentence '' T) ∪ {H}) (φ.onSentence B) := by
    simpa [φ, c, H] using h
  rcases hDerives with ⟨F, hF, d⟩
  let F₀ : Finset L[[Unit]].Sentence := F.erase H
  have hFbase (ψ : L[[Unit]].Sentence) (hψ : ψ ∈ F₀) :
      ∃ θ : L.Sentence, θ ∈ T ∧ φ.onSentence θ = ψ := by
    rcases Finset.mem_erase.mp hψ with ⟨hne, hψF⟩
    rcases hF ψ hψF with hImage | hHenkin
    · rcases hImage with ⟨θ, hθ, hEq⟩
      exact ⟨θ, hθ, hEq⟩
    · exact False.elim (hne (Set.mem_singleton_iff.mp hHenkin))
  let preimage : L[[Unit]].Sentence → L.Sentence := fun ψ =>
    if hψ : ∃ θ : L.Sentence, θ ∈ T ∧ φ.onSentence θ = ψ then
      Classical.choose hψ
    else B
  let T₀ : Finset L.Sentence := F₀.image preimage
  let Γ₀ : Finset (L.Formula Nat) := T₀.image (FirstOrderSyntax.sentenceFormula (L := L))
  let ΓF : Finset (L.Formula Nat) := F₀.image M
  have hTranslateSentence (θ : L.Sentence) :
      M (φ.onSentence θ) = FirstOrderSyntax.sentenceFormula θ := by
    dsimp [M]
    rw [sentenceFormula_onSentence_lhomWithConstants]
    exact constantParameterFormula_lhomWithConstants_sentence θ
  have hTranslateOld (ψ : L[[Unit]].Sentence) (hψ : ψ ∈ F₀) :
      M ψ = FirstOrderSyntax.sentenceFormula (preimage ψ) := by
    let hpre := hFbase ψ hψ
    have hpreEq : preimage ψ = Classical.choose hpre := by
      dsimp [preimage]
      rw [dif_pos hpre]
    calc
      M ψ = M (φ.onSentence (Classical.choose hpre)) :=
        congrArg M (Classical.choose_spec hpre).2.symm
      _ = FirstOrderSyntax.sentenceFormula (Classical.choose hpre) :=
        hTranslateSentence _
      _ = FirstOrderSyntax.sentenceFormula (preimage ψ) := by rw [hpreEq]
  have hTranslateHenkin : M H = P := by
    change constantParameterFormula
      (FirstOrder.Language.BoundedFormula.relabel
        (fun e : Empty => Sum.inl (e.elim : Nat))
        ((φ.onSentence A.ex).imp (instantiateConstant (φ.onBoundedFormula A) c))) =
      (FirstOrderSyntax.mathlibExists 0 (openedBody A 0)).imp (openedBody A 0)
    rw [FirstOrder.Language.BoundedFormula.relabel_imp, constantParameterFormula_imp]
    change (constantParameterFormula
      (FirstOrderSyntax.sentenceFormula
        ((L.lhomWithConstants Unit).onSentence A.ex))).imp
      (constantParameterFormula
        (FirstOrderSyntax.sentenceFormula
          (instantiateConstant ((L.lhomWithConstants Unit).onBoundedFormula A)
            (FirstOrder.Language.con L ())))) =
      (FirstOrderSyntax.mathlibExists 0 (openedBody A 0)).imp (openedBody A 0)
    rw [sentenceFormula_onSentence_lhomWithConstants]
    rw [constantParameterFormula_lhomWithConstants_sentence]
    rw [sentenceFormula_ex_eq_mathlibExists_openedBody]
    rw [constantParameter_freshInstance_openedBody]
  have hF0Subset : F ⊆ insert H F₀ := by
    intro ψ hψ
    by_cases hEq : ψ = H
    · rw [hEq]
      exact Finset.mem_insert_self H F₀
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, hψ⟩)
  have dSentence := FirstOrderSentenceDerives.weaken hF0Subset d
  change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage (L[[Unit]]))
    ((insert H F₀).image (FirstOrderSyntax.sentenceFormula (L := L[[Unit]])))
    (FirstOrderSyntax.sentenceFormula (φ.onSentence B)) at dSentence
  have hSentenceContext :
      (insert H F₀).image (FirstOrderSyntax.sentenceFormula (L := L[[Unit]])) =
        insert (FirstOrderSyntax.sentenceFormula H)
          (F₀.image (FirstOrderSyntax.sentenceFormula (L := L[[Unit]]))) := by simp
  have dSentence' : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage (L[[Unit]]))
      (insert (FirstOrderSyntax.sentenceFormula H)
        (F₀.image (FirstOrderSyntax.sentenceFormula (L := L[[Unit]]))))
      (FirstOrderSyntax.sentenceFormula (φ.onSentence B)) := hSentenceContext ▸ dSentence
  let Γparam : Finset (L.Formula Nat) :=
    Finset.image constantParameterFormula (insert (FirstOrderSyntax.sentenceFormula H)
      (Finset.image FirstOrderSyntax.sentenceFormula F₀))
  have dParam₀ : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      Γparam (M (φ.onSentence B)) := FirstOrderND.constantParameter dSentence'
  have hContext : Γparam = insert (M H) ΓF := by
    dsimp [Γparam]
    ext Q
    simp [M, ΓF, Finset.mem_image]
  have dParam : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (insert (M H) ΓF) (M (φ.onSentence B)) := hContext ▸ dParam₀
  rw [hTranslateHenkin, hTranslateSentence B] at dParam
  have hF0ToT₀ : ∀ ψ ∈ F₀, preimage ψ ∈ T₀ := by
    intro ψ hψ
    exact Finset.mem_image.mpr ⟨ψ, hψ, rfl⟩
  have hΓFSubset : ΓF ⊆ Γ₀ := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨ψ, hψ, rfl⟩
    rw [hTranslateOld ψ hψ]
    exact Finset.mem_image_of_mem _ (hF0ToT₀ ψ hψ)
  have hT₀ : ∀ θ ∈ T₀, θ ∈ T := by
    intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨ψ, hψ, rfl⟩
    let hpre := hFbase ψ hψ
    have hpreEq : preimage ψ = Classical.choose hpre := by
      dsimp [preimage]
      rw [dif_pos hpre]
    rw [hpreEq]
    exact (Classical.choose_spec hpre).1
  have hΓ₀Closed : ∀ Q ∈ Γ₀, Q.freeVarFinset = ∅ := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨θ, hθ, rfl⟩
    exact FirstOrderSyntax.sentenceFormula_freeVarFinset θ
  have dWeak := FirstOrderND.weakenByClosed dParam Γ₀ hΓ₀Closed
  have hContext : insert P ΓF ∪ Γ₀ = insert P Γ₀ := by
    ext Q
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((hQP | hQF) | hQ₀)
      · exact Or.inl hQP
      · exact Or.inr (hΓFSubset hQF)
      · exact Or.inr hQ₀
    · rintro (hQP | hQ₀)
      · exact Or.inl (Or.inl hQP)
      · exact Or.inr hQ₀
  have dBody : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (insert P Γ₀) (FirstOrderSyntax.sentenceFormula B) := hContext ▸ dWeak
  have hWitness : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) ∅
      (FirstOrderSyntax.mathlibExists 0 P) := by
    dsimp [P]
    exact henkinWitnessExistence (openedBody A 0)
      (openedBody_freeVarFinset_subset A 0)
  have hSubstIdVar (C : L.Formula Nat) :
      (FirstOrderSyntax.ofMathlibLanguage L).subst C (0 : Nat)
        ((Term.var (0 : Nat) : L.Term Nat)) = C := by
    dsimp [FirstOrderSyntax.ofMathlibLanguage, FirstOrderSyntax.mathlibSubst]
    have hmap : (fun y : Nat => if y = 0 then (Term.var 0 : L.Term Nat) else Term.var y) = Term.var := by
      funext y
      by_cases hy : y = 0
      · subst y; rfl
      · simp [hy]
    rw [hmap, FirstOrderMathlib.formula_subst_var]
  have hSubstId (C : L.Formula Nat) :
      (FirstOrderSyntax.ofMathlibLanguage L).subst C (0 : Nat)
        ((FirstOrderSyntax.ofMathlibLanguage L).varTerm (0 : Nat)) = C := by
    simpa [FirstOrderSyntax.ofMathlibLanguage] using hSubstIdVar C
  have dBodySubst : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (insert ((FirstOrderSyntax.ofMathlibLanguage L).subst P (0 : Nat)
        ((FirstOrderSyntax.ofMathlibLanguage L).varTerm (0 : Nat))) Γ₀)
      (FirstOrderSyntax.sentenceFormula B) := by
    rw [hSubstId]
    exact dBody
  have hBNoZero : 0 ∉ (FirstOrderSyntax.sentenceFormula B).freeVarFinset := by
    rw [FirstOrderSyntax.sentenceFormula_freeVarFinset]
    simp
  have hExistsNoZero : 0 ∉ (FirstOrderSyntax.mathlibExists 0 P).freeVarFinset := by
    rw [FirstOrderSyntax.mathlibExists_freeVarFinset]
    simp
  have hΓ₀NoZero : ∀ Q ∈ Γ₀, 0 ∉ Q.freeVarFinset := by
    intro Q hQ
    rw [hΓ₀Closed Q hQ]
    simp
  have hWitnessWeak : FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L) Γ₀
      (FirstOrderSyntax.mathlibExists 0 P) := by
    have h := FirstOrderND.weakenByClosed hWitness Γ₀ hΓ₀Closed
    have hEmptyUnion : (∅ : Finset (L.Formula Nat)) ∪ Γ₀ = Γ₀ := by
      ext Q
      simp
    exact hEmptyUnion ▸ h
  have dResult := FirstOrderND.existsE (S := FirstOrderSyntax.ofMathlibLanguage L)
    (A := P) (x := (0 : Nat)) (y := (0 : Nat)) hWitnessWeak dBodySubst hBNoZero hExistsNoZero hΓ₀NoZero
  have dOld : FirstOrderSentenceDerives (L := L) T₀ B := by
    change FirstOrderND (FirstOrderSyntax.ofMathlibLanguage L)
      (T₀.image (FirstOrderSyntax.sentenceFormula (L := L)))
      (FirstOrderSyntax.sentenceFormula B)
    exact dResult
  exact ⟨T₀, hT₀, dOld⟩
private theorem maximally_consistent_sentence_deductively_closed {L : Language}
    {Sigma : Set L.Sentence} {B : L.Sentence}
    (hSigma : MaximallyConsistent (FirstOrderSentenceDerives (L := L)) (⊥ : L.Sentence) Sigma)
    (hB : ProvableFrom (FirstOrderSentenceDerives (L := L)) Sigma B) : B ∈ Sigma := by
  classical
  by_contra hBNot
  have hContr := hSigma.2 B hBNot
  have hEach : ∀ ψ ∈ Sigma ∪ {B}, ProvableFrom (FirstOrderSentenceDerives (L := L)) Sigma ψ := by
    intro ψ hψ
    rcases hψ with hSigmaψ | hBψ
    · exact ProvableFrom.of_mem hSigmaψ (FirstOrderSentenceDerives.hyp ψ)
    · have hEq : ψ = B := Set.mem_singleton_iff.mp hBψ
      subst ψ
      exact hB
  have hBot := firstOrderSentenceProvableFrom_trans hContr hEach
  exact hSigma.1 hBot
end Henkin

/-- Every consistent theory in a finitary calculus has a maximally consistent
extension. Countability is unnecessary when maximality is obtained by Zorn's lemma. -/
@[book_ref "ch04-lem-lindenbaum"]
theorem lindenbaum_extension {F : Type} (Derives : Finset F → F → Prop) (bot : F)
    (Γ : Set F) (hΓ : IsConsistent Derives bot Γ) :
    ∃ Sigma : Set F, Γ ⊆ Sigma ∧ MaximallyConsistent Derives bot Sigma := by
  classical
  let good : Set (Set F) := {S | Γ ⊆ S ∧ IsConsistent Derives bot S}
  have hΓgood : Γ ∈ good := ⟨Set.Subset.rfl, hΓ⟩
  obtain ⟨Sigma, hΓSigma, hmax⟩ := zorn_subset_nonempty good (by
    intro C hC hchain hne
    refine ⟨⋃₀ C, ?_, ?_⟩
    · constructor
      · intro φ hφ
        rcases hne with ⟨U, hU⟩
        exact Set.mem_sUnion.mpr ⟨U, hU, (hC hU).1 hφ⟩
      · intro hder
        rcases hder with ⟨Δ, hΔ, hproof⟩
        have hcover : ∃ U ∈ C, ∀ ψ ∈ Δ, ψ ∈ U := by
          have hcover' : ∀ E : Finset F, (∀ ψ ∈ E, ψ ∈ ⋃₀ C) →
              ∃ U ∈ C, ∀ ψ ∈ E, ψ ∈ U := by
            intro E
            induction E using Finset.induction_on with
            | empty =>
                intro _
                rcases hne with ⟨U, hU⟩
                exact ⟨U, hU, by simp⟩
            | @insert a E ha ih =>
                intro hE
                have haUnion : a ∈ ⋃₀ C := hE a (by simp)
                obtain ⟨U₁, hU₁, haU₁⟩ := Set.mem_sUnion.mp haUnion
                have hESub : ∀ ψ ∈ E, ψ ∈ ⋃₀ C := by
                  intro ψ hψ
                  exact hE ψ (by simp [hψ])
                obtain ⟨U₂, hU₂, hcoverE⟩ := ih hESub
                have hcomp : U₁ ⊆ U₂ ∨ U₂ ⊆ U₁ := by
                  by_cases heq : U₁ = U₂
                  · subst U₂
                    left
                    exact Set.Subset.rfl
                  · exact hchain hU₁ hU₂ heq
                rcases hcomp with h12 | h21
                · refine ⟨U₂, hU₂, ?_⟩
                  intro ψ hψ
                  rcases Finset.mem_insert.mp hψ with hψa | hψE
                  · subst ψ
                    exact h12 haU₁
                  · exact hcoverE ψ hψE
                · refine ⟨U₁, hU₁, ?_⟩
                  intro ψ hψ
                  rcases Finset.mem_insert.mp hψ with hψa | hψE
                  · subst ψ
                    exact haU₁
                  · exact h21 (hcoverE ψ hψE)
          exact hcover' Δ hΔ
        obtain ⟨U, hU, hΔU⟩ := hcover
        exact (hC hU).2 ⟨Δ, hΔU, hproof⟩
    · intro U hU ψ hψ
      exact Set.mem_sUnion.mpr ⟨U, hU, hψ⟩
  ) Γ hΓgood
  refine ⟨Sigma, hΓSigma, ?_⟩
  constructor
  · exact hmax.1.2
  · intro φ hφ
    by_contra hnot
    have hSigmaSubset : Sigma ⊆ Sigma ∪ {φ} := by
      intro ψ hψ
      exact Or.inl hψ
    have hGammaSubset : Γ ⊆ Sigma ∪ {φ} := by
      intro ψ hψ
      exact Or.inl (hΓSigma hψ)
    have hExtGood : Sigma ∪ {φ} ∈ good := ⟨hGammaSubset, hnot⟩
    have hExtSub : Sigma ∪ {φ} ⊆ Sigma := by
      intro ψ hψ
      exact (hmax.eq_of_subset hExtGood hSigmaSubset).symm ▸ hψ
    have hφExt : φ ∈ Sigma ∪ {φ} := by simp
    exact hφ (hExtSub hφExt)
/-- If a formula is outside a maximally consistent propositional theory, its
negation is derivable from that theory. -/
theorem maximal_consistent_negation {Sigma : Set PropFormula} {A : PropFormula}
    (hSigma : MaximallyConsistent ND PropFormula.bot Sigma) (hA : A ∉ Sigma) :
    ProvableFrom ND Sigma (PropFormula.imp A PropFormula.bot) := by
  classical
  obtain ⟨Delta, hDelta, d⟩ := hSigma.2 A hA
  have hGammaSigma : ∀ psi ∈ Delta.erase A, psi ∈ Sigma := by
    intro psi hpsi
    have hErase := Finset.mem_erase.mp hpsi
    have hExt := hDelta psi hErase.2
    have hExt' : psi ∈ Sigma ∨ psi ∈ ({A} : Set PropFormula) := by simpa only [Set.mem_union] using hExt
    rcases hExt' with hInSigma | hInSingleton
    · exact hInSigma
    · exact False.elim (hErase.1 (Set.mem_singleton_iff.mp hInSingleton))
  have hDeltaSub : Delta ⊆ insert A (Delta.erase A) := by
    intro psi hpsi
    by_cases hEq : psi = A
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hEq, hpsi⟩))
  refine ⟨Delta.erase A, hGammaSigma, ND.impI ?_⟩
  exact nd_weakening hDeltaSub d

/-- A maximally consistent propositional theory is deductively closed. -/
theorem maximal_consistent_deductive_closure {Sigma : Set PropFormula}
    (hSigma : MaximallyConsistent ND PropFormula.bot Sigma) {A : PropFormula}
    (hDerives : ProvableFrom ND Sigma A) : A ∈ Sigma := by
  classical
  by_contra hA
  obtain ⟨Gamma, hGamma, dA⟩ := hDerives
  obtain ⟨Delta, hDelta, dBot⟩ := hSigma.2 A hA
  let G : Finset PropFormula := Gamma ∪ Delta.erase A
  have hGsub : ∀ psi ∈ G, psi ∈ Sigma := by
    intro psi hpsi
    rcases Finset.mem_union.mp hpsi with hGammaPsi | hDeltaPsi
    · exact hGamma psi hGammaPsi
    · have hErase := Finset.mem_erase.mp hDeltaPsi
      have hExt := hDelta psi hErase.2
      have hExt' : psi ∈ Sigma ∨ psi ∈ ({A} : Set PropFormula) := by simpa only [Set.mem_union] using hExt
      rcases hExt' with hInSigma | hInSingleton
      · exact hInSigma
      · exact False.elim (hErase.1 (Set.mem_singleton_iff.mp hInSingleton))
  have hGammaSub : Gamma ⊆ G := by
    intro psi hpsi
    exact Finset.mem_union.mpr (Or.inl hpsi)
  have hDeltaSub : Delta ⊆ insert A G := by
    intro psi hpsi
    by_cases hEq : psi = A
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hEq, hpsi⟩))))
  have dA' : ND G A := nd_weakening hGammaSub dA
  have dBot' : ND (insert A G) PropFormula.bot := nd_weakening hDeltaSub dBot
  have dBotG : ND G PropFormula.bot := ND.impE (ND.impI dBot') dA'
  exact hSigma.1 ⟨G, hGsub, dBotG⟩
/-- The usual closure and connective laws of a maximally consistent
propositional theory. -/
@[book_ref "ch04-lem-mcs-properties"]
theorem maximally_consistent_properties {Sigma : Set PropFormula}
    (hSigma : MaximallyConsistent ND PropFormula.bot Sigma) :
    IsDeductivelyClosed ND Sigma ∧
    PropFormula.bot ∉ Sigma ∧
    (∀ A B, (PropFormula.and A B ∈ Sigma ↔ A ∈ Sigma ∧ B ∈ Sigma)) ∧
    (∀ A B, (PropFormula.or A B ∈ Sigma ↔ A ∈ Sigma ∨ B ∈ Sigma)) ∧
    (∀ A B, (PropFormula.imp A B ∈ Sigma ↔ A ∉ Sigma ∨ B ∈ Sigma)) ∧
    (∀ A, (PropFormula.imp A PropFormula.bot ∈ Sigma ↔ A ∉ Sigma)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact maximal_consistent_deductive_closure hSigma hA
  · intro hbot
    apply hSigma.1
    refine ⟨{PropFormula.bot}, ?_, ND.hyp (by simp)⟩
    intro psi hpsi
    have hEq : psi = PropFormula.bot := Finset.mem_singleton.mp hpsi
    simpa [hEq] using hbot
  · intro A B
    constructor
    · intro hAnd
      have hAProv : ProvableFrom ND Sigma A := by
        refine ⟨{PropFormula.and A B}, ?_, ND.andELeft (ND.hyp (Γ := {PropFormula.and A B}) (A := PropFormula.and A B) (by simp))⟩
        intro psi hpsi
        have hEq : psi = PropFormula.and A B := Finset.mem_singleton.mp hpsi
        simpa [hEq] using hAnd
      have hBProv : ProvableFrom ND Sigma B := by
        refine ⟨{PropFormula.and A B}, ?_, ND.andERight (ND.hyp (Γ := {PropFormula.and A B}) (A := PropFormula.and A B) (by simp))⟩
        intro psi hpsi
        have hEq : psi = PropFormula.and A B := Finset.mem_singleton.mp hpsi
        simpa [hEq] using hAnd
      exact ⟨maximal_consistent_deductive_closure hSigma hAProv,
        maximal_consistent_deductive_closure hSigma hBProv⟩
    · rintro ⟨hA, hB⟩
      apply maximal_consistent_deductive_closure hSigma
      refine ⟨{A, B}, ?_, ND.andI
        (ND.hyp (Γ := {A, B}) (A := A) (by simp))
        (ND.hyp (Γ := {A, B}) (A := B) (by simp))⟩
      intro psi hpsi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpsi
      rcases hpsi with hpsiA | hpsiB
      · simpa [hpsiA] using hA
      · simpa [hpsiB] using hB
  · intro A B
    constructor
    · intro hOr
      by_contra hNot
      have hA : A ∉ Sigma := fun h => hNot (Or.inl h)
      have hB : B ∉ Sigma := fun h => hNot (Or.inr h)
      obtain ⟨GammaA, hGammaA, dNotA⟩ := maximal_consistent_negation hSigma hA
      obtain ⟨GammaB, hGammaB, dNotB⟩ := maximal_consistent_negation hSigma hB
      let G : Finset PropFormula := GammaA ∪ GammaB ∪ {PropFormula.or A B}
      have hGsub : ∀ psi ∈ G, psi ∈ Sigma := by
        intro psi hpsi
        simp only [G, Finset.mem_union, Finset.mem_singleton] at hpsi
        rcases hpsi with hLeft | hRight
        · rcases hLeft with hA' | hB'
          · exact hGammaA psi hA'
          · exact hGammaB psi hB'
        · simpa [hRight] using hOr
      have hGA : GammaA ⊆ insert A G := by
        intro psi hpsi
        exact Finset.mem_insert.mpr (Or.inr (by simp [G, hpsi]))
      have hGB : GammaB ⊆ insert B G := by
        intro psi hpsi
        exact Finset.mem_insert.mpr (Or.inr (by simp [G, hpsi]))
      have dOr : ND G (PropFormula.or A B) := ND.hyp (by simp [G])
      have dLeft : ND (insert A G) PropFormula.bot :=
        ND.impE (nd_weakening hGA dNotA) (ND.hyp (by simp))
      have dRight : ND (insert B G) PropFormula.bot :=
        ND.impE (nd_weakening hGB dNotB) (ND.hyp (by simp))
      exact hSigma.1 ⟨G, hGsub, ND.orE dOr dLeft dRight⟩
    · rintro (hA | hB)
      · apply maximal_consistent_deductive_closure hSigma
        refine ⟨{A}, ?_, ND.orILeft (ND.hyp (by simp))⟩
        intro psi hpsi
        have hEq : psi = A := Finset.mem_singleton.mp hpsi
        simpa [hEq] using hA
      · apply maximal_consistent_deductive_closure hSigma
        refine ⟨{B}, ?_, ND.orIRight (ND.hyp (by simp))⟩
        intro psi hpsi
        have hEq : psi = B := Finset.mem_singleton.mp hpsi
        simpa [hEq] using hB
  · intro A B
    constructor
    · intro hImp
      by_cases hA : A ∈ Sigma
      · right
        apply maximal_consistent_deductive_closure hSigma
        refine ⟨{PropFormula.imp A B, A}, ?_, ND.impE
          (ND.hyp (Γ := {PropFormula.imp A B, A}) (A := PropFormula.imp A B) (by simp))
          (ND.hyp (Γ := {PropFormula.imp A B, A}) (A := A) (by simp))⟩
        intro psi hpsi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpsi
        rcases hpsi with hImpEq | hAEq
        · simpa [hImpEq] using hImp
        · simpa [hAEq] using hA
      · exact Or.inl hA
    · rintro (hA | hB)
      · obtain ⟨Gamma, hGamma, dNotA⟩ := maximal_consistent_negation hSigma hA
        have hGammaInsert : Gamma ⊆ insert A Gamma := by
          intro psi hpsi
          exact Finset.mem_insert.mpr (Or.inr hpsi)
        have dNotA' : ND (insert A Gamma) (PropFormula.imp A PropFormula.bot) :=
          nd_weakening hGammaInsert dNotA
        have dB : ND (insert A Gamma) B :=
          ND.botE (ND.impE dNotA' (ND.hyp (by simp)))
        apply maximal_consistent_deductive_closure hSigma
        exact ⟨Gamma, hGamma, ND.impI dB⟩
      · apply maximal_consistent_deductive_closure hSigma
        refine ⟨{B}, ?_, ND.impI (ND.hyp (by simp))⟩
        intro psi hpsi
        have hEq : psi = B := Finset.mem_singleton.mp hpsi
        simpa [hEq] using hB
  · intro A
    constructor
    · intro hNotA
      by_contra hA
      apply hSigma.1
      refine ⟨{PropFormula.imp A PropFormula.bot, A}, ?_, ND.impE
        (ND.hyp (Γ := {PropFormula.imp A PropFormula.bot, A}) (A := PropFormula.imp A PropFormula.bot) (by simp))
        (ND.hyp (Γ := {PropFormula.imp A PropFormula.bot, A}) (A := A) (by simp))⟩
      intro psi hpsi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpsi
      rcases hpsi with hNotEq | hAEq
      · simpa [hNotEq] using hNotA
      · simpa [hAEq] using hA
    · intro hA
      exact maximal_consistent_deductive_closure hSigma (maximal_consistent_negation hSigma hA)
/-- The valuation induced by a maximally consistent propositional theory. -/
noncomputable def maximallyConsistentValuation (Sigma : Set PropFormula) : Nat → Bool := by
  classical
  exact fun n => if PropFormula.atom n ∈ Sigma then true else false

/-- Truth in the valuation induced by a maximally consistent theory agrees with
membership in that theory. -/
@[book_ref "ch04-lem-truth-lemma"]
theorem propositional_truth_lemma {Sigma : Set PropFormula}
    (hSigma : MaximallyConsistent ND PropFormula.bot Sigma) (A : PropFormula) :
    eval (maximallyConsistentValuation Sigma) A = true ↔ A ∈ Sigma := by
  classical
  have hProps := maximally_consistent_properties hSigma
  rcases hProps with ⟨_, hbot, hand, hor, himp, hneg⟩
  induction A with
  | atom n =>
      simp [maximallyConsistentValuation, eval]
  | bot =>
      constructor
      · intro h
        cases h
      · intro h
        exact False.elim (hbot h)
  | and A B ihA ihB =>
      constructor
      · intro h
        have hAnd : eval (maximallyConsistentValuation Sigma) A &&
            eval (maximallyConsistentValuation Sigma) B = true := by simpa [eval] using h
        have hAtrue : eval (maximallyConsistentValuation Sigma) A = true := by
          cases hA : eval (maximallyConsistentValuation Sigma) A <;> simp [hA] at hAnd ⊢
        have hBtrue : eval (maximallyConsistentValuation Sigma) B = true := by
          rw [hAtrue] at hAnd
          simpa using hAnd
        exact (hand A B).2 ⟨ihA.mp hAtrue, ihB.mp hBtrue⟩
      · intro h
        have hAB := (hand A B).1 h
        simp [eval, ihA.mpr hAB.1, ihB.mpr hAB.2]
  | or A B ihA ihB =>
      constructor
      · intro h
        have hOr : eval (maximallyConsistentValuation Sigma) A = true ∨
            eval (maximallyConsistentValuation Sigma) B = true := by simpa [eval] using h
        rcases hOr with hA | hB
        · exact (hor A B).2 (Or.inl (ihA.mp hA))
        · exact (hor A B).2 (Or.inr (ihB.mp hB))
      · intro h
        have hAB := (hor A B).1 h
        rcases hAB with hA | hB
        · simp [eval, ihA.mpr hA]
        · simp [eval, ihB.mpr hB]
  | imp A B ihA ihB =>
      constructor
      · intro h
        have hCases : eval (maximallyConsistentValuation Sigma) A = false ∨
            eval (maximallyConsistentValuation Sigma) B = true := by simpa [eval] using h
        rcases hCases with hA | hB
        · have hAout : A ∉ Sigma := by
            intro hAin
            have hAtrue := ihA.mpr hAin
            rw [hAtrue] at hA
            contradiction
          exact (himp A B).2 (Or.inl hAout)
        · exact (himp A B).2 (Or.inr (ihB.mp hB))
      · intro h
        have hAB := (himp A B).1 h
        rcases hAB with hAout | hBin
        · have hAfalse : eval (maximallyConsistentValuation Sigma) A = false := by
            cases hA : eval (maximallyConsistentValuation Sigma) A with
            | false => rfl
            | true => exact False.elim (hAout (ihA.mp hA))
          simp [eval, hAfalse]
        · simp [eval, ihB.mpr hBin]
/-- Classical completeness of natural deduction for the full propositional
language with countably many atomic formulas. -/
@[book_ref "ch04-thm-completeness-prop"]
theorem propositional_completeness (Gamma : Set PropFormula) (phi : PropFormula)
    (hSem : ∀ v : Nat → Bool, (∀ A ∈ Gamma, eval v A = true) → eval v phi = true) :
    ProvableFrom ND Gamma phi := by
  classical
  by_contra hNotDerivable
  let negPhi : PropFormula := PropFormula.imp phi PropFormula.bot
  have hCons : IsConsistent ND PropFormula.bot (Gamma ∪ {negPhi}) := by
    intro hInconsistent
    obtain ⟨Delta, hDelta, dBot⟩ := hInconsistent
    have hGamma : ∀ psi ∈ Delta.erase negPhi, psi ∈ Gamma := by
      intro psi hpsi
      have hErase := Finset.mem_erase.mp hpsi
      have hExt := hDelta psi hErase.2
      have hExt' : psi ∈ Gamma ∨ psi ∈ ({negPhi} : Set PropFormula) := by
        simpa only [Set.mem_union] using hExt
      rcases hExt' with hInGamma | hInNeg
      · exact hInGamma
      · exact False.elim (hErase.1 (Set.mem_singleton_iff.mp hInNeg))
    have hDeltaSub : Delta ⊆ insert negPhi (Delta.erase negPhi) := by
      intro psi hpsi
      by_cases hEq : psi = negPhi
      · exact Finset.mem_insert.mpr (Or.inl hEq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hEq, hpsi⟩))
    have dBottom : ND (insert negPhi (Delta.erase negPhi)) PropFormula.bot :=
      nd_weakening hDeltaSub dBot
    have hProvable : ProvableFrom ND Gamma phi :=
      ⟨Delta.erase negPhi, hGamma, ND.dne (ND.impI dBottom)⟩
    exact hNotDerivable hProvable
  obtain ⟨Sigma, hBase, hSigma⟩ :=
    lindenbaum_extension ND PropFormula.bot (Gamma ∪ {negPhi}) hCons
  let v := maximallyConsistentValuation Sigma
  have hNegSigma : negPhi ∈ Sigma := hBase (by simp)
  have hNegTrue : eval v negPhi = true := by
    simpa [v] using (propositional_truth_lemma hSigma negPhi).2 hNegSigma
  have hGammaTrue : ∀ A ∈ Gamma, eval v A = true := by
    intro A hA
    have hASigma : A ∈ Sigma := hBase (Or.inl hA)
    simpa [v] using (propositional_truth_lemma hSigma A).2 hASigma
  have hPhiFalse : eval v phi = false := by
    cases hPhi : eval v phi with
    | false => rfl
    | true =>
        have h := hNegTrue
        simp [negPhi, eval, hPhi] at h
  have hContradiction := hSem v hGammaTrue
  rw [hPhiFalse] at hContradiction
  cases hContradiction
/-- Semantic satisfiability for propositional theories. -/
def PropSatisfiable (Gamma : Set PropFormula) : Prop :=
  ∃ v : Nat → Bool, ∀ A ∈ Gamma, eval v A = true

/-- Semantic consequence for propositional theories. -/
def PropSemanticallyEntails (Gamma : Set PropFormula) (phi : PropFormula) : Prop :=
  ∀ v : Nat → Bool, (∀ A ∈ Gamma, eval v A = true) → eval v phi = true

/-- Compactness for propositional logic, including its finite-consequence form. -/
@[book_ref "ch04-cor-compactness-prop"]
theorem propositional_compactness (Gamma : Set PropFormula) :
    (PropSatisfiable Gamma ↔
      ∀ Gamma0 : Finset PropFormula, (∀ A ∈ Gamma0, A ∈ Gamma) →
        PropSatisfiable {A | A ∈ Gamma0}) ∧
    (∀ phi : PropFormula, PropSemanticallyEntails Gamma phi →
      ∃ Gamma0 : Finset PropFormula, (∀ A ∈ Gamma0, A ∈ Gamma) ∧
        PropSemanticallyEntails {A | A ∈ Gamma0} phi) := by
  constructor
  · constructor
    · rintro ⟨v, hv⟩ Gamma0 hSub
      exact ⟨v, fun A hA => hv A (hSub A hA)⟩
    · intro hFinite
      classical
      by_contra hNoModel
      have hSem : ∀ v : Nat → Bool, (∀ A ∈ Gamma, eval v A = true) →
          eval v PropFormula.bot = true := by
        intro v hv
        exact False.elim (hNoModel ⟨v, hv⟩)
      have hDerives := propositional_completeness Gamma PropFormula.bot hSem
      obtain ⟨Gamma0, hSub, d⟩ := hDerives
      obtain ⟨v, hv⟩ := hFinite Gamma0 hSub
      have hBot := nd_soundness d v (fun A hA => hv A hA)
      simp [eval] at hBot
  · intro phi hSem
    obtain ⟨Gamma0, hSub, d⟩ := propositional_completeness Gamma phi hSem
    refine ⟨Gamma0, hSub, ?_⟩
    intro v hv
    exact nd_soundness d v hv
/-- First-order compactness, including the finite-consequence formulation. Mathlib's
model-theoretic proof applies to arbitrary languages, so countability is not needed. -/
@[book_ref "ch04-thm-compactness"]
theorem firstOrder_compactness {L : FirstOrder.Language} (T : L.Theory) :
    (FirstOrder.Language.Theory.IsSatisfiable T ↔
      FirstOrder.Language.Theory.IsFinitelySatisfiable T) ∧
    (∀ phi : L.Sentence, T ⊨ᵇ phi ↔
      ∃ T0 : Finset L.Sentence, (T0 : L.Theory) ⊆ T ∧ (T0 : L.Theory) ⊨ᵇ phi) := by
  refine ⟨FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable, ?_⟩
  intro phi
  exact FirstOrder.Language.Theory.models_iff_finset_models
/-- The least cardinality threshold witnessed by a sentence in the theory of
infinite structures. -/
noncomputable def infiniteTheoryIndex {L : FirstOrder.Language} (phi : L.Sentence) : Nat := by
  classical
  exact if h : phi ∈ L.infiniteTheory then Classical.choose (Set.mem_range.mp h) else 0

theorem infiniteTheoryIndex_spec {L : FirstOrder.Language} {phi : L.Sentence}
    (h : phi ∈ L.infiniteTheory) :
    FirstOrder.Language.Sentence.cardGe L (infiniteTheoryIndex phi) = phi := by
  classical
  unfold infiniteTheoryIndex
  rw [dif_pos h]
  exact Classical.choose_spec (Set.mem_range.mp h)

universe u v

/-- If a first-order theory has models of every positive finite cardinality, it
has an infinite model. The proof adjoins Mathlib's standard theory of infinitude
and applies first-order compactness. -/
@[book_ref "ch04-thm-infinite-model"]
theorem arbitrarily_large_finite_models_give_infinite_model
    {L : FirstOrder.Language.{u, v}} (T : L.Theory)
    (hEvery : ∀ n : Nat, ∃ M : FirstOrder.Language.Theory.ModelType.{u, v, max u v} T,
      ∃ f : Fintype M, @Fintype.card M f = n + 1) :
    ∃ M : FirstOrder.Language.Theory.ModelType.{u, v, max u v} T, Infinite M := by
  classical
  have hFinite : (T ∪ L.infiniteTheory).IsFinitelySatisfiable := by
    rw [FirstOrder.Language.Theory.IsFinitelySatisfiable]
    intro T0 hT0
    let k : Nat := T0.sup (infiniteTheoryIndex (L := L))
    obtain ⟨M, hFintype, hCard⟩ := hEvery k
    letI : Fintype M := hFintype
    have hMT : M ⊨ T := inferInstance
    have hMT0 : M ⊨ (T0 : L.Theory) := by
      rw [FirstOrder.Language.Theory.model_iff]
      intro phi hphi
      have hIn : phi ∈ T ∨ phi ∈ L.infiniteTheory := by
        simpa only [Set.mem_union] using hT0 hphi
      rcases hIn with hT | hInf
      · exact (T.model_iff.mp hMT) phi hT
      · have hIndexLe : infiniteTheoryIndex phi ≤ k := by
          dsimp [k]
          exact Finset.le_sup (f := infiniteTheoryIndex) hphi
        have hCardLe : infiniteTheoryIndex phi ≤ Fintype.card M := by
          rw [hCard]
          exact hIndexLe.trans (Nat.le_succ k)
        have hCardinalLe : (infiniteTheoryIndex phi : Cardinal) ≤ Cardinal.mk M := by
          rw [Cardinal.mk_fintype]
          exact_mod_cast hCardLe
        have hCardGe : M ⊨ FirstOrder.Language.Sentence.cardGe L (infiniteTheoryIndex phi) :=
          (FirstOrder.Language.Sentence.realize_cardGe L _).2 hCardinalLe
        rw [infiniteTheoryIndex_spec hInf] at hCardGe
        exact hCardGe
    letI : M ⊨ (T0 : L.Theory) := hMT0
    exact ⟨FirstOrder.Language.Theory.ModelType.of (T0 : L.Theory) M⟩
  have hSatisfiable : (T ∪ L.infiniteTheory).IsSatisfiable :=
    (FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable).2 hFinite
  let M : FirstOrder.Language.Theory.ModelType (T ∪ L.infiniteTheory) := hSatisfiable.some
  have hMUnion : M ⊨ T ∪ L.infiniteTheory := inferInstance
  have hMInfiniteTheory : M ⊨ L.infiniteTheory := by
    apply L.infiniteTheory.model_iff.mpr
    intro phi hphi
    exact (T ∪ L.infiniteTheory).model_iff.mp hMUnion phi (Or.inr hphi)
  have hInfinite : Infinite M := (FirstOrder.Language.model_infiniteTheory_iff L).1 hMInfiniteTheory
  have hMT : M ⊨ T := by
    apply T.model_iff.mpr
    intro phi hphi
    exact (T ∪ L.infiniteTheory).model_iff.mp hMUnion phi (Or.inl hphi)
  letI : M ⊨ T := hMT
  exact ⟨FirstOrder.Language.Theory.ModelType.of T M, hInfinite⟩

/-- Over any fixed first-order signature, no theory axiomatizes exactly the finite structures,
and no finite theory axiomatizes exactly the infinite structures. The quantification is over
all interpretations of the signature on nonempty carriers. -/
@[book_ref "ch04-cor-finiteness"]
theorem finiteness_not_firstOrder_definable (L : FirstOrder.Language.{u, v}) :
    (∀ T : L.Theory, ¬ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
      (M ⊨ T) ↔ Finite M) ∧
    (∀ T : Finset L.Sentence, ¬ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
      (M ⊨ (T : L.Theory)) ↔ Infinite M) := by
  classical
  have noFinite (T : L.Theory) :
      ¬ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], (M ⊨ T) ↔ Finite M := by
    intro hT
    have hEvery (n : Nat) : ∃ M : FirstOrder.Language.Theory.ModelType.{u, v, max u v} T,
        ∃ f : Fintype M, @Fintype.card M f = n + 1 := by
      let A := ULift.{max u v} (Fin (n + 1))
      letI : L.Structure A := FirstOrder.Language.Inhabited.trivialStructure L
      letI : A ⊨ T := (hT A).mpr inferInstance
      refine ⟨FirstOrder.Language.Theory.ModelType.of T A, inferInstanceAs (Fintype A), ?_⟩
      change Fintype.card A = n + 1
      simp [A]
    obtain ⟨M, hM⟩ := arbitrarily_large_finite_models_give_infinite_model T hEvery
    letI : Infinite M := hM
    letI : Finite M := (hT M).mp inferInstance
    exact not_finite M
  refine ⟨noFinite, ?_⟩
  intro T hT
  let σ : L.Sentence := FirstOrder.Language.BoundedFormula.iInf (fun s : T => s.val)
  have hσ (M : Type (max u v)) [L.Structure M] : (M ⊨ σ) ↔ M ⊨ (T : L.Theory) := by
    simp [σ, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Theory.model_iff]
  apply noFinite {σ.not}
  intro M _ _
  rw [FirstOrder.Language.Theory.model_singleton_iff, FirstOrder.Language.Sentence.realize_not,
    hσ M, hT M]
  exact not_infinite_iff_finite

end Foundations.ProofSystems
