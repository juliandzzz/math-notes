module

public meta import WebMeta
public import Mathlib.Data.Multiset.Basic



@[expose]
public section

/-!
# Proof theory: sequents and metatheory

This module records the multiset notion of a sequent and one concrete
first-order countermodel exercise. It deliberately does not encode the
general LK/LJ derivation systems or claim their metatheorems from the
propositional fragments elsewhere in the project.
-/

namespace Foundations.ProofTheory

universe u

/-- A sequent over a formula type consists of finite multisets of
assumptions and conclusions. -/
@[book_ref "ch03-def-sequent"]
structure Sequent (Formula : Type u) where
  antecedent : Multiset Formula
  succedent : Multiset Formula

/-- The succedent discipline for intuitionistic sequents: it contains at
most one formula. Classical sequents impose no such restriction. -/
@[book_ref "ch03-def-sequent"]
def IsIntuitionisticSequent {Formula : Type u} (s : Sequent Formula) : Prop :=
  s.succedent.card ≤ 1

namespace Sequent

variable {Formula : Type u}

/-- One left-weakening instance, from the first sequent to the second. -/
@[book_ref "ch03-def-structural"]
def weakeningLeft (Γ Δ : Multiset Formula) (A : Formula) :
    Sequent Formula × Sequent Formula :=
  (⟨Γ, Δ⟩, ⟨Multiset.cons A Γ, Δ⟩)

/-- One right-weakening instance, from the first sequent to the second. -/
@[book_ref "ch03-def-structural"]
def weakeningRight (Γ Δ : Multiset Formula) (A : Formula) :
    Sequent Formula × Sequent Formula :=
  (⟨Γ, Δ⟩, ⟨Γ, Multiset.cons A Δ⟩)

/-- One left-contraction instance, from the duplicated formula to one copy. -/
@[book_ref "ch03-def-structural"]
def contractionLeft (Γ Δ : Multiset Formula) (A : Formula) :
    Sequent Formula × Sequent Formula :=
  (⟨Multiset.cons A (Multiset.cons A Γ), Δ⟩, ⟨Multiset.cons A Γ, Δ⟩)

/-- One right-contraction instance, from the duplicated formula to one copy. -/
@[book_ref "ch03-def-structural"]
def contractionRight (Γ Δ : Multiset Formula) (A : Formula) :
    Sequent Formula × Sequent Formula :=
  (⟨Γ, Multiset.cons A (Multiset.cons A Δ)⟩, ⟨Γ, Multiset.cons A Δ⟩)

/-- The identity axiom has the same formula on both sides; the other
antecedent and succedent formulas are arbitrary contexts. -/
@[book_ref "ch03-def-structural"]
def identityInstance (Γ Δ : Multiset Formula) (A : Formula) : Sequent Formula :=
  ⟨Multiset.cons A Γ, Multiset.cons A Δ⟩

/-- A cut instance lists the left premise, right premise, and conclusion.
The cut formula is the added succedent formula of the left premise and the
added antecedent formula of the right premise. -/
@[book_ref "ch03-def-structural"]
def cutInstance (Γ Δ : Multiset Formula) (A : Formula) :
    Sequent Formula × Sequent Formula × Sequent Formula :=
  (⟨Γ, Multiset.cons A Δ⟩, ⟨Multiset.cons A Γ, Δ⟩, ⟨Γ, Δ⟩)

end Sequent

/-- A nonempty first-order structure for a language with one binary relation.
The carrier is required to be nonempty, as in the usual semantics of
first-order structures. -/
structure BinaryRelationModel where
  Carrier : Type
  nonempty : Nonempty Carrier
  relation : Carrier → Carrier → Prop

namespace BinaryRelationModel

/-- The sentence `∀ x, ∃ y, R(x,y)` in a binary-relation structure. -/
def EveryPointHasSuccessor (M : BinaryRelationModel) : Prop :=
  ∀ x : M.Carrier, ∃ y : M.Carrier, M.relation x y

/-- The sentence `∃ y, ∀ x, R(x,y)` in a binary-relation structure. -/
def HasCommonSuccessor (M : BinaryRelationModel) : Prop :=
  ∃ y : M.Carrier, ∀ x : M.Carrier, M.relation x y

end BinaryRelationModel

/-- The exercise's countermodel and converse entailment. The diagonal relation
on a two-element domain satisfies `∀ x ∃ y R(x,y)` but no one element is
related to every element. Conversely, any common witness supplies an
individual witness for each element; the proof is the natural-deduction
derivation by existential elimination followed by universal introduction.
-/
@[book_ref "ch04-exer-countermodel"]
theorem countermodelAndConverse :
    (∃ M : BinaryRelationModel,
      M.EveryPointHasSuccessor ∧ ¬ M.HasCommonSuccessor) ∧
    (∀ M : BinaryRelationModel,
      M.HasCommonSuccessor → M.EveryPointHasSuccessor) := by
  constructor
  · let diagonal : BinaryRelationModel :=
      ⟨Bool, ⟨false⟩, fun x y => x = y⟩
    refine ⟨diagonal, ?_, ?_⟩
    · intro x
      exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩
      cases y with
      | false =>
          have h := hy true
          cases h
      | true =>
          have h := hy false
          cases h
  · intro M h x
    rcases h with ⟨y, hy⟩
    exact ⟨y, hy x⟩

end Foundations.ProofTheory
