module

public meta import WebMeta
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem



@[expose]
public section

/-!
# Advanced model theory and intuitionistic semantics

The module records statements that can be represented directly and proved
without replacing them by weaker assertions. First-order results use Mathlib's
syntax and semantic APIs; the propositional Kripke fragment is defined here.
-/

universe u v z

namespace Foundations.ModelTheory

open FirstOrder

/-! ## BHK proof conditions -/

/-- Propositional and first-order formula shapes for the BHK proof reading. -/
inductive BHKFormula (Atom : Type u) (Object : Type u) : Type u where
  | atom : Atom → BHKFormula Atom Object
  | bot : BHKFormula Atom Object
  | and : BHKFormula Atom Object → BHKFormula Atom Object → BHKFormula Atom Object
  | or : BHKFormula Atom Object → BHKFormula Atom Object → BHKFormula Atom Object
  | imp : BHKFormula Atom Object → BHKFormula Atom Object → BHKFormula Atom Object
  | all : (Object → BHKFormula Atom Object) → BHKFormula Atom Object
  | ex : (Object → BHKFormula Atom Object) → BHKFormula Atom Object

/--
`BHKProof V φ` is exactly the BHK proof object specified by the chapter: products
for conjunction, tagged sums for disjunction, functions for implication and
universal quantification, witnesses with proofs for existence, and no inhabitant
for falsity. Atomic proof objects are supplied by `V`.
-/
@[book_ref "ch02-def-bhk"]
def BHKProof (V : Atom → Type u) : BHKFormula Atom Object → Type u
  | .atom a => V a
  | .bot => PEmpty.{u + 1}
  | .and p q => BHKProof V p × BHKProof V q
  | .or p q => Sum (BHKProof V p) (BHKProof V q)
  | .imp p q => BHKProof V p → BHKProof V q
  | .all f => (x : Object) → BHKProof V (f x)
  | .ex f => Σ x : Object, BHKProof V (f x)

/-- Validity in the BHK reading means having a proof for every atomic assignment. -/
def BHKValid (φ : BHKFormula Atom Object) : Prop :=
  ∀ V : Atom → Type u, Nonempty (BHKProof V φ)

/-- Splitting the last coordinate of a finite tuple is `Fin.snoc`. -/
private theorem finSumFinEquiv_snoc {n : ℕ} {α : Type z} (v : Fin n → α) (a : α) :
    Sum.elim v (fun _ : Fin 1 => a) ∘ finSumFinEquiv.symm = Fin.snoc v a := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [finSumFinEquiv_symm_last]
  | cast j => simp [finSumFinEquiv_symm_apply_castSucc]

/-! ## First-order model theory -/

/-- The Tarski--Vaught witness criterion for an elementary substructure. -/
@[book_ref "ch03-thm-tarski-vaught"]
theorem tarskiVaughtCriterion (L : FirstOrder.Language.{u, v}) {M : Type w}
    [L.Structure M] (S : L.Substructure M) :
    S.IsElementary ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → S) (a : M),
        φ.Realize default (Fin.snoc ((↑) ∘ x) a : _ → M) →
          ∃ b : S, φ.Realize default (Fin.snoc ((↑) ∘ x) b : _ → M) := by
  constructor
  · intro h n φ x a hφ
    let f : Empty ⊕ Fin (n + 1) → Fin n ⊕ Fin 1 :=
      Sum.elim Empty.elim finSumFinEquiv.symm
    let ψ : L.Formula (Fin n ⊕ Fin 1) := φ.toFormula.relabel f
    let v : Fin n → M := fun j => (x j : M)
    have hM : (ψ.iExs (Fin 1)).Realize (fun j => (x j : M)) := by
      rw [FirstOrder.Language.Formula.realize_iExs]
      refine ⟨fun _ => a, ?_⟩
      rw [FirstOrder.Language.Formula.realize_relabel,
        FirstOrder.Language.BoundedFormula.realize_toFormula]
      have hEnv : ((Sum.elim v (fun _ : Fin 1 => a) ∘ f) ∘ Sum.inl) =
          (default : Empty → M) := by
        funext e
        exact Empty.elim e
      have hBound : ((Sum.elim v (fun _ : Fin 1 => a) ∘ f) ∘ Sum.inr) = Fin.snoc v a := by
        simpa [f, Function.comp_def] using finSumFinEquiv_snoc v a
      rw [hEnv, hBound]
      exact hφ
    have hS := (h (ψ.iExs (Fin 1)) x).mp hM
    rw [FirstOrder.Language.Formula.realize_iExs] at hS
    obtain ⟨i, hi⟩ := hS
    let b := i 0
    have hiConst : i = fun _ : Fin 1 => b := by
      funext j
      have hj : j = 0 := by ext; omega
      rw [hj]
    have hEnvS : ((Sum.elim x i ∘ f) ∘ Sum.inl) = (default : Empty → S) := by
      funext e
      exact Empty.elim e
    have hBoundS : ((Sum.elim x i ∘ f) ∘ Sum.inr) = Fin.snoc x b := by
      change Sum.elim x i ∘ finSumFinEquiv.symm = Fin.snoc x b
      rw [hiConst]
      exact finSumFinEquiv_snoc x b
    have hφS : φ.Realize default (Fin.snoc x b : _ → S) := by
      rw [FirstOrder.Language.Formula.realize_relabel,
        FirstOrder.Language.BoundedFormula.realize_toFormula] at hi
      rw [hEnvS, hBoundS] at hi
      exact hi
    let g : Empty ⊕ Fin (n + 1) → Fin (n + 1) := Sum.elim Empty.elim id
    let χ : L.Formula (Fin (n + 1)) := φ.toFormula.relabel g
    have hχS : χ.Realize (Fin.snoc x b) := by
      rw [FirstOrder.Language.Formula.realize_relabel,
        FirstOrder.Language.BoundedFormula.realize_toFormula]
      convert hφS using 1
      · rfl
    have hχM := (h χ (Fin.snoc x b)).2 hχS
    rw [FirstOrder.Language.Formula.realize_relabel,
      FirstOrder.Language.BoundedFormula.realize_toFormula] at hχM
    dsimp [g, Function.comp_def] at hχM
    refine ⟨b, ?_⟩
    convert hχM using 1
    all_goals
      funext j
      cases j using Fin.lastCases with
      | last => simp [Fin.snoc]
      | cast i => simp [Fin.snoc]
  · intro htv
    exact S.isElementary_of_exists htv

/--
Every infinite structure in a countable first-order language contains a countably
infinite elementary substructure (the cardinal form of the downward Löwenheim--Skolem theorem).
-/
@[book_ref "ch03-thm-downward-ls"]
theorem downwardLoewenheimSkolem (L : FirstOrder.Language.{u, v}) (M : Type w)
    [L.Structure M] [Infinite M] (hL : L.card ≤ Cardinal.aleph0) :
    ∃ S : L.ElementarySubstructure M,
      Cardinal.lift.{max u v w} (Cardinal.mk S) = Cardinal.aleph0 := by
  let κ : Cardinal.{max u v w} := Cardinal.aleph0
  obtain ⟨S, _, hS⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq.{u, v, w, max u v w}
      L (∅ : Set M) κ
      (by exact le_rfl)
      (by simp)
      (by simpa [κ, Cardinal.lift_id] using
        (Cardinal.lift_le.{max u v w, max u v}.2 hL))
      (by simp [κ])
  exact ⟨S, by simpa [κ, Cardinal.lift_id] using hS⟩

/-! ## Propositional Kripke semantics -/


/-- Syntax of propositional intuitionistic logic. -/
inductive Formula (Atom : Type u) : Type u where
  | atom : Atom → Formula Atom
  | bot : Formula Atom
  | and : Formula Atom → Formula Atom → Formula Atom
  | or : Formula Atom → Formula Atom → Formula Atom
  | imp : Formula Atom → Formula Atom → Formula Atom

/-- Negation is implication to falsity, as in the chapter's forcing clauses. -/
def Formula.neg (φ : Formula Atom) : Formula Atom := .imp φ .bot

/-- The classical two-valued evaluation of propositional formulas. -/
def ClassicalEval (valuation : Atom → Prop) : Formula Atom → Prop
  | .atom p => valuation p
  | .bot => False
  | .and p q => ClassicalEval valuation p ∧ ClassicalEval valuation q
  | .or p q => ClassicalEval valuation p ∨ ClassicalEval valuation q
  | .imp p q => ClassicalEval valuation p → ClassicalEval valuation q

/--
A propositional Kripke model is a partially ordered set of nodes with a
monotone two-valued valuation. The order is oriented as in the chapter: if
`β ≤ α`, truth at `α` persists at `β`.
-/
@[book_ref "ch02-def-kripke"]
structure KripkeModel (Atom : Type u) (World : Type v) [PartialOrder World] where
  valuation : World → Atom → Bool
  monotone : ∀ {β α : World}, β ≤ α → ∀ p, valuation α p = true → valuation β p = true

variable {Atom : Type u} {World : Type v} [PartialOrder World]

namespace KripkeModel

/-- Recursive forcing relation for propositional formulas in a Kripke model. -/
def Forces (M : KripkeModel Atom World) (w : World) :
    Formula Atom → Prop
  | .atom p => M.valuation w p = true
  | .bot => False
  | .and p q => M.Forces w p ∧ M.Forces w q
  | .or p q => M.Forces w p ∨ M.Forces w q
  | .imp p q => ∀ v, v ≤ w → M.Forces v p → M.Forces v q

/-- A formula is valid in a Kripke model if forced at every node. -/
def Valid (M : KripkeModel Atom World) (φ : Formula Atom) : Prop :=
  ∀ w, M.Forces w φ

/-- If a formula is forced at a node, it is forced at every earlier node. -/
@[book_ref "ch02-lem-monotonicity"]
theorem forces_monotone (M : KripkeModel Atom World)
    {α β : World} (φ : Formula Atom) (hβα : β ≤ α) (hφ : M.Forces α φ) :
    M.Forces β φ := by
  induction φ with
  | atom p => exact M.monotone hβα p hφ
  | bot => exact hφ
  | and p q ihp ihq => exact ⟨ihp hφ.1, ihq hφ.2⟩
  | or p q ihp ihq =>
      cases hφ with
      | inl hp => exact Or.inl (ihp hp)
      | inr hq => exact Or.inr (ihq hq)
  | imp p q ihp ihq =>
      intro γ hγβ hp
      exact hφ γ (le_trans hγβ hβα) hp

end KripkeModel

/-- The excluded-middle instance is classically true under every valuation. -/
theorem excludedMiddle_classically_valid (p : Atom) :
    ∀ valuation : Atom → Prop,
      ClassicalEval valuation (.or (.atom p) (Formula.neg (.atom p))) := by
  intro valuation
  by_cases hp : valuation p
  · exact Or.inl hp
  · exact Or.inr hp

/-- A two-node Kripke model with each atom true only at the lower node. -/
def twoNodeKripke (Atom : Type u) : KripkeModel Atom (Fin 2) where
  valuation := fun w _ => decide (w = 0)
  monotone := by
    intro β α h _ hα
    simp only [decide_eq_true_eq] at hα ⊢
    omega

/-- The upper node of the two-node countermodel does not force excluded middle. -/
theorem twoNode_not_forces_excludedMiddle (p : Atom) :
    ¬ (twoNodeKripke Atom).Forces (1 : Fin 2)
      (.or (.atom p) (Formula.neg (.atom p))) := by
  intro h
  rcases h with hp | hnp
  · simp [KripkeModel.Forces, twoNodeKripke] at hp
  · have hp0 : (twoNodeKripke Atom).Forces (0 : Fin 2) (.atom p) := by
      simp [KripkeModel.Forces, twoNodeKripke]
    exact hnp 0 (by omega) hp0

/--
Excluded middle is classically valid but is not forced at every node of every
Kripke model, as witnessed by the chapter's two-node model.
-/
@[book_ref "ch02-prop-lem-fails"]
theorem excludedMiddle_not_intuitionistically_valid (p : Atom) :
    (∀ valuation : Atom → Prop,
      ClassicalEval valuation (.or (.atom p) (Formula.neg (.atom p)))) ∧
    ∃ w : Fin 2,
      ¬ (twoNodeKripke Atom).Forces w (.or (.atom p) (Formula.neg (.atom p))) := by
  exact ⟨excludedMiddle_classically_valid p, ⟨1, twoNode_not_forces_excludedMiddle p⟩⟩

/-- Double negation of excluded middle is forced at every node in every model. -/
theorem forces_doubleNegation_excludedMiddle (M : KripkeModel Atom World)
    (w : World) (p : Atom) :
    M.Forces w (Formula.neg (Formula.neg (.or (.atom p) (Formula.neg (.atom p))))) := by
  intro v hv hNotEM
  apply hNotEM v le_rfl
  right
  intro z hzw hp
  exact hNotEM z hzw (Or.inl hp)

/-! ## Countermodel with two incomparable refinements -/

/-- Worlds for the countermodel to the disjunction of two implications. -/
abbrev BranchWorld := OrderDual (Finset (Fin 2))

/-- The root and two incomparable refinements in the branching frame. -/
def branchRoot : BranchWorld := OrderDual.toDual (∅ : Finset (Fin 2))
def branchP : BranchWorld := OrderDual.toDual ({(0 : Fin 2)} : Finset (Fin 2))
def branchQ : BranchWorld := OrderDual.toDual ({(1 : Fin 2)} : Finset (Fin 2))

/-- A branching model where one refinement establishes `P` and the other `Q`. -/
def branchingKripke : KripkeModel (Fin 2) BranchWorld where
  valuation := fun w p => decide (p ∈ OrderDual.ofDual w)
  monotone := by
    intro β α h p hα
    change OrderDual.ofDual α ⊆ OrderDual.ofDual β at h
    simp only [decide_eq_true_eq] at hα ⊢
    exact h hα

/-- Neither implication is forced at the root of the branching model. -/
theorem branching_implications_fail :
    ¬ branchingKripke.Forces branchRoot (.imp (.atom (0 : Fin 2)) (.atom 1)) ∧
    ¬ branchingKripke.Forces branchRoot (.imp (.atom 1) (.atom (0 : Fin 2))) := by
  constructor
  · intro h
    have hP : branchingKripke.Forces branchP (.atom (0 : Fin 2)) := by
      simp [KripkeModel.Forces, branchingKripke, branchP]
    have hQ : ¬ branchingKripke.Forces branchP (.atom 1) := by
      simp [KripkeModel.Forces, branchingKripke, branchP]
    apply hQ
    exact h branchP (by change (∅ : Finset (Fin 2)) ⊆ {(0 : Fin 2)}; simp) hP
  · intro h
    have hQ : branchingKripke.Forces branchQ (.atom 1) := by
      simp [KripkeModel.Forces, branchingKripke, branchQ]
    have hP : ¬ branchingKripke.Forces branchQ (.atom (0 : Fin 2)) := by
      simp [KripkeModel.Forces, branchingKripke, branchQ]
    apply hP
    exact h branchQ (by change (∅ : Finset (Fin 2)) ⊆ {(1 : Fin 2)}; simp) hQ

/--
The exercise's disjunction of implications is classically valid but fails at the
root of the branching Kripke model; double negation of excluded middle remains
forced at every node of every model.
-/
@[book_ref "ch02-exer-kripke"]
theorem kripkeCountermodelsExercise :
    (∀ P Q : Prop, (P → Q) ∨ (Q → P)) ∧
    (¬ branchingKripke.Forces branchRoot
      (.or (.imp (.atom (0 : Fin 2)) (.atom 1)) (.imp (.atom 1) (.atom (0 : Fin 2))))) ∧
    (∀ (M : KripkeModel Atom World) (w : World) (p : Atom),
      M.Forces w (Formula.neg (Formula.neg (.or (.atom p) (Formula.neg (.atom p)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P Q
    classical
    by_cases hP : P
    · exact Or.inr (fun _ => hP)
    · exact Or.inl (fun h => False.elim (hP h))
  · intro h
    rcases h with hpq | hqp
    · exact branching_implications_fail.1 hpq
    · exact branching_implications_fail.2 hqp
  · intro M w p
    exact forces_doubleNegation_excludedMiddle M w p

/-- The chapter's classical/intuitionistic example is the excluded-middle case. -/
@[book_ref "ch02-ex-classical-intuitionistic"]
theorem classicalIntuitionisticExample (p : Atom) :
    (∀ valuation : Atom → Prop,
      ClassicalEval valuation (.or (.atom p) (Formula.neg (.atom p)))) ∧
    ∃ w : Fin 2,
      ¬ (twoNodeKripke Atom).Forces w (.or (.atom p) (Formula.neg (.atom p))) :=
  excludedMiddle_not_intuitionistically_valid p

end Foundations.ModelTheory
