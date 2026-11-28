module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace Optimization.OptimalTransportAndWasserstein

open scoped BigOperators

noncomputable section

/-- A probability law on a finite type, represented by its point masses. -/
@[book_ref "p14-ot-def-kantorovich"]
structure FiniteLaw (X : Type*) [Fintype X] where
  mass : X → ℝ
  mass_nonneg : ∀ x, 0 ≤ mass x
  total_mass : ∑ x, mass x = 1

/-- The first marginal of a finite joint mass function. -/
@[book_ref "p14-ot-def-kantorovich"]
def firstMarginal {X Y : Type*} [Fintype Y] (π : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y, π (x, y)

/-- The second marginal of a finite joint mass function. -/
@[book_ref "p14-ot-def-kantorovich"]
def secondMarginal {X Y : Type*} [Fintype X] (π : X × Y → ℝ) (y : Y) : ℝ :=
  ∑ x, π (x, y)

/-- A nonnegative finite joint law with the prescribed marginals. -/
@[book_ref "p14-ot-def-kantorovich"]
def IsCoupling {X Y : Type*} [Fintype X] [Fintype Y] (μ : FiniteLaw X) (ν : FiniteLaw Y)
    (π : X × Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ π (x, y)) ∧
    (∀ x, firstMarginal π x = μ.mass x) ∧
    ∀ y, secondMarginal π y = ν.mass y

/-- The independent (product) plan is a coupling of any two finite laws. -/
@[book_ref "p14-ot-thm-duality"]
theorem productPlan_isCoupling {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (ν : FiniteLaw Y) :
    IsCoupling μ ν (fun xy => μ.mass xy.1 * ν.mass xy.2) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact mul_nonneg (μ.mass_nonneg x) (ν.mass_nonneg y)
  · intro x
    calc
      (∑ y : Y, μ.mass x * ν.mass y) = μ.mass x * ∑ y : Y, ν.mass y := by
        rw [← Finset.mul_sum]
      _ = μ.mass x := by rw [ν.total_mass, mul_one]
  · intro y
    calc
      (∑ x : X, μ.mass x * ν.mass y) = (∑ x : X, μ.mass x) * ν.mass y := by
        rw [Finset.sum_mul]
      _ = ν.mass y := by rw [μ.total_mass, one_mul]

/-- The finite pushforward condition for a map between two finite laws. -/
@[book_ref "p14-ot-def-kantorovich"]
def PushesForward {X Y : Type*} [Fintype X] [Fintype Y] (μ : FiniteLaw X)
    (T : X → Y) (ν : FiniteLaw Y) : Prop := by
  classical
  exact ∀ y, ν.mass y = ∑ x, if T x = y then μ.mass x else 0

/-- The deterministic Monge plan places each source mass at its image. -/
@[book_ref "p14-ot-def-kantorovich"]
noncomputable def mongePlan {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (T : X → Y) (xy : X × Y) : ℝ := by
  classical
  exact if T xy.1 = xy.2 then μ.mass xy.1 else 0

/-- A pushforward map induces a deterministic coupling. -/
@[book_ref "p14-ot-def-kantorovich"]
theorem mongePlan_isCoupling {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (ν : FiniteLaw Y) (T : X → Y)
    (hpush : PushesForward μ T ν) : IsCoupling μ ν (mongePlan μ T) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : T x = y
    · simpa [mongePlan, h] using μ.mass_nonneg x
    · simp [mongePlan, h]
  · intro x
    change (∑ y : Y, mongePlan μ T (x, y)) = μ.mass x
    simp only [mongePlan]
    rw [Finset.sum_eq_single (T x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact (h (Finset.mem_univ (T x))).elim
  · intro y
    change (∑ x : X, mongePlan μ T (x, y)) = ν.mass y
    simp only [mongePlan]
    rw [hpush y]


/-- The finite Kantorovich transport objective of a plan. -/
@[book_ref "p14-ot-def-kantorovich"]
def planCost {X Y : Type*} [Fintype (X × Y)] (cost : X → Y → ℝ)
    (π : X × Y → ℝ) : ℝ :=
  ∑ xy : X × Y, cost xy.1 xy.2 * π xy

/-- A deterministic plan has the same transport cost as its Monge map. -/
@[book_ref "p14-ot-def-kantorovich"]
theorem mongePlan_cost {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (T : X → Y) (cost : X → Y → ℝ) :
    planCost cost (mongePlan μ T) = ∑ x, cost x (T x) * μ.mass x := by
  classical
  unfold planCost
  rw [Fintype.sum_prod_type]
  dsimp
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (T x)]
  · simp [mongePlan]
  · intro y _ hy
    simp [mongePlan, Ne.symm hy]
  · intro h
    exact (h (Finset.mem_univ (T x))).elim


/-- Integrating a function of the first coordinate reduces to its first marginal. -/
@[book_ref "p14-ot-thm-duality"]
theorem planIntegral_first {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X × Y → ℝ) (φ : X → ℝ) :
    (∑ xy : X × Y, φ xy.1 * π xy) = ∑ x, φ x * firstMarginal π x := by
  classical
  simp only [firstMarginal]
  rw [Fintype.sum_prod_type]
  dsimp
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]

/-- Integrating a function of the second coordinate reduces to its second marginal. -/
@[book_ref "p14-ot-thm-duality"]
theorem planIntegral_second {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X × Y → ℝ) (ψ : Y → ℝ) :
    (∑ xy : X × Y, ψ xy.2 * π xy) = ∑ y, ψ y * secondMarginal π y := by
  classical
  simp only [secondMarginal]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]

/-- The two marginal constraints identify the integral of a separable potential. -/
@[book_ref "p14-ot-thm-duality"]
theorem coupling_dualPairing_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (ν : FiniteLaw Y) (π : X × Y → ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (hπ : IsCoupling μ ν π) :
    (∑ x, φ x * μ.mass x) + (∑ y, ψ y * ν.mass y) =
      ∑ xy : X × Y, (φ xy.1 + ψ xy.2) * π xy := by
  have hfst : (∑ xy : X × Y, φ xy.1 * π xy) = ∑ x, φ x * μ.mass x := by
    calc
      (∑ xy : X × Y, φ xy.1 * π xy) = ∑ x, φ x * firstMarginal π x :=
        planIntegral_first π φ
      _ = ∑ x, φ x * μ.mass x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hπ.2.1 x]
  have hsnd : (∑ xy : X × Y, ψ xy.2 * π xy) = ∑ y, ψ y * ν.mass y := by
    calc
      (∑ xy : X × Y, ψ xy.2 * π xy) = ∑ y, ψ y * secondMarginal π y :=
        planIntegral_second π ψ
      _ = ∑ y, ψ y * ν.mass y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hπ.2.2 y]
  calc
    (∑ x, φ x * μ.mass x) + (∑ y, ψ y * ν.mass y) =
        (∑ xy : X × Y, φ xy.1 * π xy) + (∑ xy : X × Y, ψ xy.2 * π xy) := by
          rw [← hfst, ← hsnd]
    _ = ∑ xy : X × Y, (φ xy.1 + ψ xy.2) * π xy := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro xy _
          ring

/-- Finite Kantorovich weak duality for every feasible plan and potential pair. -/
@[book_ref "p14-ot-thm-duality"]
theorem finiteKantorovichWeakDuality {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (ν : FiniteLaw Y) (cost : X → Y → ℝ)
    (φ : X → ℝ) (ψ : Y → ℝ) (π : X × Y → ℝ)
    (hπ : IsCoupling μ ν π) (hdual : ∀ x y, φ x + ψ y ≤ cost x y) :
    (∑ x, φ x * μ.mass x) + (∑ y, ψ y * ν.mass y) ≤ planCost cost π := by
  calc
    (∑ x, φ x * μ.mass x) + (∑ y, ψ y * ν.mass y) =
        ∑ xy : X × Y, (φ xy.1 + ψ xy.2) * π xy :=
          coupling_dualPairing_eq μ ν π φ ψ hπ
    _ ≤ planCost cost π := by
      unfold planCost
      apply Finset.sum_le_sum
      intro xy _
      exact mul_le_mul_of_nonneg_right (hdual xy.1 xy.2) (hπ.1 xy.1 xy.2)
/-- The finite Kantorovich value is the infimum over all couplings. -/
@[book_ref "p14-ot-def-kantorovich"]
noncomputable def kantorovichValue {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteLaw X) (ν : FiniteLaw Y) (cost : X → Y → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ π, IsCoupling μ ν π ∧ planCost cost π = r}

/-- The finite $p$-Wasserstein distance, for a real exponent $p ≥ 1$. -/
@[book_ref "p14-ot-def-wasserstein"]
noncomputable def wassersteinP {X : Type*} [Fintype X] [MetricSpace X]
    (p : {r : ℝ // 1 ≤ r}) (μ ν : FiniteLaw X) : ℝ :=
  Real.rpow (sInf {r : ℝ | ∃ π, IsCoupling μ ν π ∧
    planCost (fun x y => Real.rpow (dist x y) p.val) π = r}) (1 / p.val)

/-- The finite $W_1$ distance as a minimum transport cost. -/
@[book_ref "p14-ot-def-wasserstein"]
noncomputable def wassersteinOne {X : Type*} [Fintype X] [MetricSpace X]
    (μ ν : FiniteLaw X) : ℝ :=
  sInf {r : ℝ | ∃ π, IsCoupling μ ν π ∧
    planCost (fun x y => dist x y) π = r}

/-- Conditional product of two finite plans along a full-support middle law. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
def conditionalGlue {X Y Z : Type*} [Fintype Y] (ν : FiniteLaw Y)
    (π : X × Y → ℝ) (σ : Y × Z → ℝ) (x : X) (y : Y) (z : Z) : ℝ :=
  π (x, y) * σ (y, z) / ν.mass y

/-- The first two-coordinate marginal of the finite glued law is the first plan. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
theorem conditionalGlue_firstPair {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (ν : FiniteLaw Y) (ρ : FiniteLaw Z)
    (π : X × Y → ℝ) (σ : Y × Z → ℝ)
    (hσ : IsCoupling ν ρ σ) (hfull : ∀ y, 0 < ν.mass y) (x : X) (y : Y) :
    ∑ z, conditionalGlue ν π σ x y z = π (x, y) := by
  classical
  unfold conditionalGlue
  calc
    (∑ z, π (x, y) * σ (y, z) / ν.mass y) =
        (∑ z, π (x, y) * σ (y, z)) / ν.mass y := by rw [Finset.sum_div]
    _ = (π (x, y) * ∑ z, σ (y, z)) / ν.mass y := by rw [← Finset.mul_sum]
    _ = (π (x, y) * firstMarginal σ y) / ν.mass y := rfl
    _ = π (x, y) := by
      rw [hσ.2.1 y]
      field_simp [ne_of_gt (hfull y)]

/-- The last two-coordinate marginal of the finite glued law is the second plan. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
theorem conditionalGlue_secondPair {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (μ : FiniteLaw X) (ν : FiniteLaw Y)
    (π : X × Y → ℝ) (σ : Y × Z → ℝ)
    (hπ : IsCoupling μ ν π) (hfull : ∀ y, 0 < ν.mass y) (y : Y) (z : Z) :
    ∑ x, conditionalGlue ν π σ x y z = σ (y, z) := by
  classical
  unfold conditionalGlue
  calc
    (∑ x, π (x, y) * σ (y, z) / ν.mass y) =
        (∑ x, π (x, y) * σ (y, z)) / ν.mass y := by rw [Finset.sum_div]
    _ = ((∑ x, π (x, y)) * σ (y, z)) / ν.mass y := by rw [Finset.sum_mul]
    _ = (secondMarginal π y * σ (y, z)) / ν.mass y := rfl
    _ = σ (y, z) := by
      rw [hπ.2.2 y]
      field_simp [ne_of_gt (hfull y)]

/-- Gluing finite couplings along a common full-support marginal gives a coupling. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
theorem finiteGluing_isCoupling {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (μ : FiniteLaw X) (ν : FiniteLaw Y) (ρ : FiniteLaw Z)
    (π : X × Y → ℝ) (σ : Y × Z → ℝ)
    (hπ : IsCoupling μ ν π) (hσ : IsCoupling ν ρ σ)
    (hfull : ∀ y, 0 < ν.mass y) :
    IsCoupling μ ρ (fun xz => ∑ y, conditionalGlue ν π σ xz.1 y xz.2) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x z
    apply Finset.sum_nonneg
    intro y _
    exact div_nonneg (mul_nonneg (hπ.1 x y) (hσ.1 y z)) (le_of_lt (hfull y))
  · intro x
    change (∑ z, ∑ y, conditionalGlue ν π σ x y z) = μ.mass x
    rw [Finset.sum_comm]
    calc
      (∑ y, ∑ z, conditionalGlue ν π σ x y z) = ∑ y, π (x, y) := by
        apply Finset.sum_congr rfl
        intro y _
        exact conditionalGlue_firstPair ν ρ π σ hσ hfull x y
      _ = firstMarginal π x := rfl
      _ = μ.mass x := hπ.2.1 x
  · intro z
    change (∑ x, ∑ y, conditionalGlue ν π σ x y z) = ρ.mass z
    rw [Finset.sum_comm]
    calc
      (∑ y, ∑ x, conditionalGlue ν π σ x y z) = ∑ y, σ (y, z) := by
        apply Finset.sum_congr rfl
        intro y _
        exact conditionalGlue_secondPair μ ν π σ hπ hfull y z
      _ = secondMarginal σ z := rfl
      _ = ρ.mass z := hσ.2.2 z

/-- The $c$-transform on a finite metric space. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
noncomputable def cTransform {X : Type*} [Fintype X] [Nonempty X]
    [MetricSpace X] (φ : X → ℝ) (y : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun x => dist x y - φ x)

/-- For the distance cost, the $c$-transform equals `-φ` exactly for 1-Lipschitz potentials. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
theorem cTransform_eq_neg_iff {X : Type*} [Fintype X] [Nonempty X]
    [MetricSpace X] (φ : X → ℝ) :
    (∀ y, cTransform φ y = -φ y) ↔ ∀ x y, φ x - φ y ≤ dist x y := by
  classical
  constructor
  · intro h x y
    have hmin := Finset.inf'_le (s := Finset.univ) (f := fun z => dist z y - φ z)
      (Finset.mem_univ x)
    have hy := h y
    unfold cTransform at hy
    rw [hy] at hmin
    linarith
  · intro h y
    apply le_antisymm
    · unfold cTransform
      calc
        Finset.univ.inf' Finset.univ_nonempty (fun x => dist x y - φ x) ≤
            dist y y - φ y := Finset.inf'_le _ (Finset.mem_univ y)
        _ = -φ y := by simp
    · unfold cTransform
      rw [Finset.le_inf'_iff]
      intro x _
      have hxy := h x y
      linarith

/-- Every 1-Lipschitz potential gives a lower bound on finite $W_1$. -/
@[book_ref "p14-ot-thm-wasserstein-kr"]
theorem wassersteinOne_ge_dual {X : Type*} [Fintype X] [MetricSpace X]
    (μ ν : FiniteLaw X) (φ : X → ℝ)
    (hLip : ∀ x y, φ x - φ y ≤ dist x y) :
    (∑ x, φ x * μ.mass x) - (∑ y, φ y * ν.mass y) ≤ wassersteinOne μ ν := by
  classical
  unfold wassersteinOne
  apply le_csInf
  · refine ⟨planCost (fun x y => dist x y) (fun xy => μ.mass xy.1 * ν.mass xy.2), ?_⟩
    exact ⟨_, productPlan_isCoupling μ ν, rfl⟩
  · intro r hr
    rcases hr with ⟨π, hπ, hcost⟩
    have hdual : ∀ x y, φ x + -φ y ≤ dist x y := by
      intro x y
      simpa [sub_eq_add_neg] using hLip x y
    have hweak := finiteKantorovichWeakDuality μ ν (fun x y => dist x y)
      φ (fun y => -φ y) π hπ hdual
    have hneg : (∑ y, (-φ y) * ν.mass y) = -(∑ y, φ y * ν.mass y) := by
      calc
        (∑ y, (-φ y) * ν.mass y) = ∑ y, -(φ y * ν.mass y) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
        _ = -(∑ y, φ y * ν.mass y) := by rw [Finset.sum_neg_distrib]
    have hbound : (∑ x, φ x * μ.mass x) - (∑ y, φ y * ν.mass y) ≤
        planCost (fun x y => dist x y) π := by
      calc
        (∑ x, φ x * μ.mass x) - (∑ y, φ y * ν.mass y) =
            (∑ x, φ x * μ.mass x) + (∑ y, (-φ y) * ν.mass y) := by rw [hneg]; ring
        _ ≤ planCost (fun x y => dist x y) π := hweak
    exact hbound.trans hcost.le

/-- Squared Euclidean norm on finite real coordinate vectors. -/
@[book_ref "p14-ot-thm-brenier"]
def squaredNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * x i

/-- The coordinate inner product. -/
@[book_ref "p14-ot-thm-brenier"]
def coordinateInner {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

/-- Half the squared Euclidean transport cost in coordinates. -/
@[book_ref "p14-ot-thm-brenier"]
def quadraticCost {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (x i - y i) ^ 2

/-- The quadratic transport cost is a sum of two potentials minus the pairing. -/
@[book_ref "p14-ot-thm-brenier"]
theorem quadraticCost_eq_potential_sub_inner {n : ℕ} (x y : Fin n → ℝ) :
    quadraticCost x y = (1 / 2 : ℝ) * squaredNorm x +
      (1 / 2 : ℝ) * squaredNorm y - coordinateInner x y := by
  unfold quadraticCost squaredNorm coordinateInner
  calc
    (1 / 2 : ℝ) * ∑ i, (x i - y i) ^ 2 =
        (1 / 2 : ℝ) * ∑ i, (x i * x i + y i * y i - 2 * (x i * y i)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (1 / 2 : ℝ) *
        ((∑ i, x i * x i) + (∑ i, y i * y i) - 2 * (∑ i, x i * y i)) := by
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by ring

/-- The proximal objective used by a discrete JKO minimizing movement step. -/
@[book_ref "p14-ot-thm-jko"]
def proximalObjective (F : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (τ : ℝ)
    (ρ₀ ρ : ℝ) : ℝ :=
  F ρ + Q ρ ρ₀ / (2 * τ)

/-- A JKO step is a minimizer of the energy plus squared-distance penalty. -/
@[book_ref "p14-ot-thm-jko"]
def IsJKOMinimizer (F : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (τ ρ₀ ρ₁ : ℝ) : Prop :=
  0 < τ ∧ ∀ ρ, proximalObjective F Q τ ρ₀ ρ₁ ≤ proximalObjective F Q τ ρ₀ ρ

/-- The discrete JKO minimizing movement satisfies the one-step dissipation inequality. -/
@[book_ref "p14-ot-thm-jko"]
theorem jko_energy_dissipation (F : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (τ ρ₀ ρ₁ : ℝ)
    (hzero : Q ρ₀ ρ₀ = 0) (hmin : IsJKOMinimizer F Q τ ρ₀ ρ₁) :
    F ρ₁ + Q ρ₁ ρ₀ / (2 * τ) ≤ F ρ₀ := by
  rcases hmin with ⟨hτ, hmin⟩
  have hden : 2 * τ ≠ 0 := by positivity
  have hstep := hmin ρ₀
  change F ρ₁ + Q ρ₁ ρ₀ / (2 * τ) ≤ F ρ₀ + Q ρ₀ ρ₀ / (2 * τ) at hstep
  rw [hzero] at hstep
  simpa [hden] using hstep

/-- Discrete energy decreases along every JKO step, the variational core of Otto calculus. -/
@[book_ref "p14-ot-key-otto"]
theorem otto_energy_monotonicity (F : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (τ ρ₀ ρ₁ : ℝ)
    (hzero : Q ρ₀ ρ₀ = 0) (hnonneg : 0 ≤ Q ρ₁ ρ₀)
    (hmin : IsJKOMinimizer F Q τ ρ₀ ρ₁) : F ρ₁ ≤ F ρ₀ := by
  have h := jko_energy_dissipation F Q τ ρ₀ ρ₁ hzero hmin
  have hτ : 0 < τ := hmin.1
  have hpen : 0 ≤ Q ρ₁ ρ₀ / (2 * τ) := by
    exact div_nonneg hnonneg (by positivity)
  linarith

end

end Optimization.OptimalTransportAndWasserstein
