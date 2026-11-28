module

public import Mathlib
public import Mathlib.Probability.Kernel.Category.Stoch
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.CategoricalProbability

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u v w

@[book_ref "p11-cpr-def-kernel"]
abbrev MarkovKernel (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :=
  {κ : ProbabilityTheory.Kernel α β // ProbabilityTheory.IsMarkovKernel κ}

@[book_ref "p11-cpr-def-kernel"]
noncomputable def deterministicKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) : ProbabilityTheory.Kernel α β :=
  ProbabilityTheory.Kernel.deterministic f hf

@[book_ref "p11-cpr-def-kernel"]
noncomputable def probabilityState (α : Type*) [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : ProbabilityTheory.Kernel PUnit α :=
  ProbabilityTheory.Kernel.const PUnit μ

@[book_ref "p11-cpr-def-kernel"]
noncomputable def probabilityStateUnit (α : Type*) [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : ProbabilityTheory.Kernel Unit α :=
  ProbabilityTheory.Kernel.const Unit μ

@[book_ref "p11-cpr-def-kernel"]
theorem probabilityState_isMarkov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsMarkovKernel (probabilityState α μ) := by
  change IsMarkovKernel (ProbabilityTheory.Kernel.const PUnit μ)
  infer_instance

@[book_ref "p11-cpr-def-kernel"]
theorem deterministicKernel_isMarkov {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) : IsMarkovKernel (deterministicKernel f hf) := by
  change IsMarkovKernel (Kernel.deterministic f hf)
  infer_instance

@[book_ref "p11-cpr-def-kernel"]
theorem probabilityStateUnit_isMarkov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsMarkovKernel (probabilityStateUnit α μ) := by
  change IsMarkovKernel (Kernel.const Unit μ)
  infer_instance

@[book_ref "p11-cpr-def-comp"]
theorem comp_apply_integral {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) (η : Kernel β γ) (a : α) {s : Set γ}
    (hs : MeasurableSet s) :
    (η ∘ₖ κ) a s = ∫⁻ b, η b s ∂κ a :=
  Kernel.comp_apply' η κ a hs

@[book_ref "p11-cpr-thm-markov-cat"]
abbrev StochCategory := _root_.Stoch

@[book_ref "p11-cpr-thm-markov-cat"]
theorem comp_assoc {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (κ : Kernel α β) (η : Kernel β γ)
    (ξ : Kernel γ δ) : (ξ ∘ₖ η) ∘ₖ κ = ξ ∘ₖ (η ∘ₖ κ) :=
  Kernel.comp_assoc ξ η κ

@[book_ref "p11-cpr-thm-markov-cat"]
theorem comp_left_id {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : Kernel.id ∘ₖ κ = κ := Kernel.id_comp κ

@[book_ref "p11-cpr-thm-markov-cat"]
theorem comp_right_id {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : κ ∘ₖ Kernel.id = κ := Kernel.comp_id κ

@[book_ref "p11-cpr-thm-markov-cat"]
theorem deterministic_comp_deterministic {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (Kernel.deterministic g hg) ∘ₖ (Kernel.deterministic f hf) =
      Kernel.deterministic (g ∘ f) (hg.comp hf) :=
  Kernel.deterministic_comp_deterministic hf hg

@[book_ref "p11-cpr-prop-chapman-kolmogorov"]
theorem deterministic_marginal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) :
    Kernel.deterministic f hf ∘ₘ μ = μ.map f :=
  MeasureTheory.Measure.deterministic_comp_eq_map hf

@[book_ref "p11-cpr-prop-chapman-kolmogorov"]
theorem measure_comp_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (κ : Kernel α β) (η : Kernel β γ) :
    η ∘ₘ (κ ∘ₘ μ) = (η ∘ₖ κ) ∘ₘ μ :=
  MeasureTheory.Measure.comp_assoc

@[book_ref "p11-cpr-prop-chapman-kolmogorov"]
noncomputable def iterComp {α : Type*} [MeasurableSpace α] (P : Kernel α α) : ℕ → Kernel α α
  | 0 => Kernel.id
  | n + 1 => P ∘ₖ iterComp P n

@[book_ref "p11-cpr-prop-chapman-kolmogorov"]
theorem iterComp_add {α : Type*} [MeasurableSpace α] (P : Kernel α α) (m n : ℕ) :
    iterComp P (m + n) = iterComp P n ∘ₖ iterComp P m := by
  induction n with
  | zero => simp [iterComp]
  | succ n ih =>
      rw [Nat.add_succ]
      simp only [iterComp]
      rw [ih]
      exact (Kernel.comp_assoc P (iterComp P n) (iterComp P m)).symm

@[book_ref "p11-cpr-def-giry"]
noncomputable def giryMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) : Measure β := μ.map f

@[book_ref "p11-cpr-def-giry"]
noncomputable def giryUnit {α : Type*} [MeasurableSpace α] (a : α) : Measure α :=
  Measure.dirac a

@[book_ref "p11-cpr-def-giry"]
noncomputable def giryMultiplication {α : Type*} [MeasurableSpace α]
    (P : Measure (Measure α)) : Measure α := P.join

@[book_ref "p11-cpr-def-giry"]
theorem probabilityMeasure_pushforward {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) {f : α → β} (_hf : Measurable f) :
    IsProbabilityMeasure ((μ : Measure α).map f) := by
  infer_instance

@[book_ref "p11-cpr-thm-giry-monad"]
theorem giry_bind_dirac {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Measure.bind μ Measure.dirac = μ :=
  Measure.bind_dirac

@[book_ref "p11-cpr-thm-giry-monad"]
theorem giry_dirac_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → Measure β) (hf : Measurable f) (a : α) :
    Measure.bind (Measure.dirac a) f = f a :=
  Measure.dirac_bind hf a

@[book_ref "p11-cpr-thm-giry-monad"]
theorem giry_bind_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (f : α → Measure β) (g : β → Measure γ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g (Measure.bind μ f)) :
    Measure.bind (Measure.bind μ f) g = Measure.bind μ (fun a => Measure.bind (f a) g) :=
  Measure.bind_bind hf hg

@[book_ref "p11-cpr-thm-giry-monad"]
theorem giry_join_map_dirac {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    giryMultiplication (μ.map giryUnit) = μ := by
  change Measure.join (Measure.map Measure.dirac μ) = μ
  exact Measure.join_map_dirac μ

@[book_ref "p11-cpr-thm-giry-monad"]
theorem giry_join_assoc {α : Type*} [MeasurableSpace α]
    (P : Measure (Measure (Measure α))) :
    giryMultiplication (P.map giryMultiplication) =
      giryMultiplication (giryMultiplication P) := by
  change Measure.join (Measure.map Measure.join P) = Measure.join (Measure.join P)
  exact Measure.join_map_join P

@[book_ref "p11-cpr-def-markov-cat-axioms"]
noncomputable def copyKernel (α : Type*) [MeasurableSpace α] : Kernel α (α × α) :=
  Kernel.copy α

@[book_ref "p11-cpr-def-markov-cat-axioms"]
noncomputable def discardKernel (α : Type*) [MeasurableSpace α] : Kernel α PUnit :=
  Kernel.discard α

@[book_ref "p11-cpr-def-markov-cat-axioms"]
noncomputable def independentProductKernel {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (κ : Kernel α β) (η : Kernel γ δ) : Kernel (α × γ) (β × δ) := κ ∥ₖ η

@[book_ref "p11-cpr-def-markov-cat-axioms"]
theorem copyKernel_isMarkov (α : Type*) [MeasurableSpace α] :
    IsMarkovKernel (copyKernel α) := by
  rw [copyKernel]
  infer_instance

@[book_ref "p11-cpr-def-markov-cat-axioms"]
theorem discardKernel_isMarkov (α : Type*) [MeasurableSpace α] :
    IsMarkovKernel (discardKernel α) := by
  rw [discardKernel]
  infer_instance

@[book_ref "p11-cpr-def-markov-cat-axioms"]
theorem independentProductKernel_isMarkov {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (κ : Kernel α β)
    (η : Kernel γ δ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (independentProductKernel κ η) := by
  dsimp [independentProductKernel]
  infer_instance

@[book_ref "p11-cpr-def-markov-cat-axioms"]
theorem markov_causality {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    discardKernel β ∘ₖ κ = discardKernel α := by
  simp [discardKernel]

@[book_ref "p11-cpr-exer-det"]
theorem copying_iff_zero_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    IsDeterministic κ ↔ ∀ a s, MeasurableSet s → κ a s = 0 ∨ κ a s = 1 := by
  rw [Kernel.isDeterministic_iff_isZeroOneMeasure κ]
  constructor
  · intro h a s hs
    have hμ : MeasureTheory.IsZeroOneMeasure (κ a) := h a
    exact hμ.zero_one₀ hs
  · intro h a
    refine ⟨?_⟩
    intro s hs
    exact h a s hs

@[book_ref "p11-cpr-exer-det"]
theorem copying_iff_idempotent {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    IsDeterministic κ ↔ ∀ a s, MeasurableSet s → κ a s * κ a s = κ a s := by
  rw [copying_iff_zero_one]
  constructor
  · intro h a s hs
    rcases h a s hs with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro h a s hs
    by_cases hz : κ a s = 0
    · exact Or.inl hz
    · right
      exact (ENNReal.mul_eq_left hz (by simp)).mp (h a s hs)

@[book_ref "p11-cpr-thm-disintegration"]
theorem measure_disintegration {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] (ρ : Measure (α × Ω)) [IsFiniteMeasure ρ] :
    ρ.fst ⊗ₘ ρ.condKernel = ρ :=
  MeasureTheory.Measure.disintegrate ρ ρ.condKernel

@[book_ref "p11-cpr-thm-disintegration"]
theorem kernel_disintegration {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ : Kernel α (β × Ω)) [IsFiniteKernel κ] :
    Kernel.fst κ ⊗ₖ Kernel.condKernel κ = κ :=
  Kernel.disintegrate κ (Kernel.condKernel κ)

@[book_ref "p11-cpr-prop-sufficiency"]
def IsCategoricallySufficient {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (p : Kernel Θ X) (T : X → Y) (hT : Measurable T) : Prop :=
  ∃ q : Kernel Y X, IsMarkovKernel q ∧
    p = q ∘ₖ (Kernel.deterministic T hT ∘ₖ p)

@[book_ref "p11-cpr-prop-sufficiency"]
theorem identity_is_sufficient {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (p : Kernel Θ X) [IsMarkovKernel p] :
    IsCategoricallySufficient p id measurable_id := by
  refine ⟨Kernel.id, inferInstance, ?_⟩
  change p = Kernel.id ∘ₖ (Kernel.id ∘ₖ p)
  simp

@[book_ref "p11-cpr-prop-sufficiency"]
theorem measurableEquiv_is_sufficient {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (p : Kernel Θ X) [IsMarkovKernel p] (e : X ≃ᵐ Y) :
    IsCategoricallySufficient p e e.measurable := by
  let q : Kernel Y X := Kernel.deterministic e.symm e.symm.measurable
  have hq : IsMarkovKernel q := by dsimp [q]; infer_instance
  refine ⟨q, hq, ?_⟩
  have hqt : q ∘ₖ Kernel.deterministic e e.measurable = Kernel.id := by
    dsimp [q]
    rw [Kernel.deterministic_comp_deterministic]
    ext a s hs
    simp [Kernel.id]
  calc
    p = Kernel.id ∘ₖ p := (Kernel.id_comp p).symm
    _ = (q ∘ₖ Kernel.deterministic e e.measurable) ∘ₖ p :=
      congrArg (fun κ : Kernel X X => κ ∘ₖ p) hqt.symm
    _ = q ∘ₖ (Kernel.deterministic e e.measurable ∘ₖ p) :=
      Kernel.comp_assoc q (Kernel.deterministic e e.measurable) p

end ProbabilityStatistics.CategoricalProbability
