module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace Optimization.ConicSdpAndMinimax

open scoped BigOperators InnerProductSpace

noncomputable section

/-- A cone is proper when it is closed, convex, pointed, and has nonempty interior. -/
@[book_ref "p14-cs-def-conic"]
def IsProperCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ x, x ∈ K → -x ∈ K → x = 0) ∧ (interior K).Nonempty

/-- The dual cone consists of vectors having nonnegative pairing with every cone element. -/
@[book_ref "p14-cs-def-conic"]
def dualCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Set E) : Set E :=
  {y | ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ}

/-- A cone is self-dual when it equals its dual for the given inner product. -/
@[book_ref "p14-cs-def-conic"]
def IsSelfDual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Set E) : Prop :=
  dualCone K = K

/-- The nonnegative orthant in standard Euclidean coordinates. -/
@[book_ref "p14-cs-def-conic"]
def nonnegativeOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i}

/-- The nonnegative orthant is self-dual for the Euclidean inner product. -/
@[book_ref "p14-cs-prop-sdp-duality"]
theorem nonnegativeOrthant_selfDual (n : ℕ) : IsSelfDual (nonnegativeOrthant n) := by
  ext y
  constructor
  · intro hy
    change ∀ i, 0 ≤ y i
    intro i
    have hsingle : EuclideanSpace.single i (1 : ℝ) ∈ nonnegativeOrthant n := by
      intro j
      by_cases hji : j = i <;> simp [EuclideanSpace.single, PiLp.single_apply, hji]
    have h := hy (EuclideanSpace.single i (1 : ℝ)) hsingle
    simpa [EuclideanSpace.inner_single_left] using h
  · intro hy
    change ∀ i, 0 ≤ y i at hy
    intro x hx
    change ∀ i, 0 ≤ x i at hx
    rw [PiLp.inner_apply]
    apply Finset.sum_nonneg
    intro i hi
    simpa [mul_comm] using mul_nonneg (hx i) (hy i)

/-- The Lorentz cone on `ℝ × H`, equipped with the Hilbert product inner product. -/
@[book_ref "p14-cs-def-conic"]
def lorentzCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Set (WithLp 2 (ℝ × H)) :=
  {p | ‖(WithLp.ofLp p).2‖ ≤ (WithLp.ofLp p).1}

/-- The Lorentz cone is self-dual for the product inner product. -/
@[book_ref "p14-cs-prop-sdp-duality"]
theorem lorentzCone_selfDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsSelfDual (lorentzCone (H := H)) := by
  ext p
  constructor
  · intro hp
    let s := (WithLp.ofLp p).1
    let y := (WithLp.ofLp p).2
    change ‖y‖ ≤ s
    by_cases hy : y = 0
    · have hyNorm : ‖y‖ = 0 := by simp [hy]
      let q : WithLp 2 (ℝ × H) := WithLp.toLp 2 (1, (0 : H))
      have hq : q ∈ lorentzCone (H := H) := by simp [q, lorentzCone]
      have h := hp q hq
      have hpair : ⟪q, p⟫_ℝ = s := by simp [q, s, WithLp.prod_inner_apply]
      rw [hpair] at h
      rw [hyNorm]
      exact h
    · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let q : WithLp 2 (ℝ × H) := WithLp.toLp 2 (‖y‖, -y)
      have hq : q ∈ lorentzCone (H := H) := by simp [q, lorentzCone]
      have h := hp q hq
      have hpair : ⟪q, p⟫_ℝ = ‖y‖ * (s - ‖y‖) := by
        simp [q, s, y, WithLp.prod_inner_apply]
        ring
      have hprod : 0 ≤ ‖y‖ * (s - ‖y‖) := by rw [← hpair]; exact h
      have hle : 0 ≤ s - ‖y‖ := (mul_nonneg_iff_of_pos_left hr).mp hprod
      linarith
  · intro hp q hq
    let s := (WithLp.ofLp p).1
    let y := (WithLp.ofLp p).2
    let t := (WithLp.ofLp q).1
    let x := (WithLp.ofLp q).2
    have hs : ‖y‖ ≤ s := hp
    have ht : ‖x‖ ≤ t := hq
    have hprod : ‖x‖ * ‖y‖ ≤ s * t := by
      calc
        ‖x‖ * ‖y‖ ≤ t * s := mul_le_mul ht hs (norm_nonneg y) (le_trans (norm_nonneg x) ht)
        _ = s * t := by ring
    have hinner : -(‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm x y)
    have hsum : 0 ≤ s * t + ⟪x, y⟫_ℝ := by linarith
    simpa [WithLp.prod_inner_apply, s, y, t, x] using hsum

/-- The cone of positive-semidefinite real matrices. -/
@[book_ref "p14-cs-def-conic"]
def positiveSemidefiniteCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Y | Y.PosSemidef}

/-- A real matrix is positive semidefinite exactly when it is symmetric and has nonnegative quadratic form. -/
@[book_ref "p14-cs-prop-sdp-duality"]
theorem positiveSemidefinite_iff_quadratic {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    Y.PosSemidef ↔ Y.IsHermitian ∧ ∀ x, 0 ≤ dotProduct (star x) (Matrix.mulVec Y x) := by
  exact Matrix.posSemidef_iff_dotProduct_mulVec

/-- The adjoint pairing condition for a linear map and its proposed adjoint. -/
@[book_ref "p14-cs-def-conic"]
def IsAdjointPair {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) : Prop :=
  ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, Astar y⟫_ℝ

/-- Weak conic duality: primal feasibility and dual-cone feasibility imply the objective gap is nonnegative. -/
@[book_ref "p14-cs-prop-sdp-duality"]
theorem conic_weak_duality {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Set E) (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) (C : E) (b : F)
    (hAdj : IsAdjointPair A Astar) {X : E} {y : F}
    (hPrimal : A X = b) (hK : X ∈ K) (hDual : C - Astar y ∈ dualCone K) :
    ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = ⟪X, C - Astar y⟫_ℝ ∧
      0 ≤ ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ := by
  have hpair : ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = ⟪X, C - Astar y⟫_ℝ := by
    calc
      ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = ⟪C, X⟫_ℝ - ⟪X, Astar y⟫_ℝ := by rw [← hPrimal, hAdj X y]
      _ = ⟪X, C⟫_ℝ - ⟪X, Astar y⟫_ℝ := by rw [real_inner_comm]
      _ = ⟪X, C - Astar y⟫_ℝ := by rw [inner_sub_right]
  constructor
  · exact hpair
  · rw [hpair]
    exact hDual X hK

/-- The order-theoretic weak minimax inequality `sup inf ≤ inf sup`. -/
@[book_ref "p14-cs-thm-sion"]
theorem minimax_weak_duality {α : Type*} [CompleteLattice α] {X Y : Type*} (f : X → Y → α) :
    (⨆ x, ⨅ y, f x y) ≤ ⨅ y, ⨆ x, f x y := by
  apply iSup_le
  intro x
  apply le_iInf
  intro y
  exact le_iSup_of_le x (iInf_le (fun y' => f x y') y)

/-- A saddle point minimizes in the first variable and maximizes in the second. -/
@[book_ref "p14-cs-thm-sion"]
def IsSaddlePoint {α X Y : Type*} [CompleteLattice α] (f : X → Y → α) (x : X) (y : Y) : Prop :=
  (∀ y₁, f x y₁ ≤ f x y) ∧ ∀ x₁, f x y ≤ f x₁ y

/-- A saddle point realizes both minimax values, so the two values coincide. -/
@[book_ref "p14-cs-thm-sion"]
theorem saddlePoint_minimax_characterization {α X Y : Type*} [CompleteLattice α]
    (f : X → Y → α) (x : X) (y : Y) (hs : IsSaddlePoint f x y) :
    (⨅ x₁, ⨆ y₁, f x₁ y₁) = f x y ∧ (⨆ y₁, ⨅ x₁, f x₁ y₁) = f x y := by
  rcases hs with ⟨hy, hx⟩
  constructor
  · apply le_antisymm
    · calc
        (⨅ x₁, ⨆ y₁, f x₁ y₁) ≤ ⨆ y₁, f x y₁ := iInf_le _ x
        _ ≤ f x y := iSup_le hy
    · apply le_iInf
      intro x₁
      exact le_iSup_of_le y (hx x₁)
  · apply le_antisymm
    · apply iSup_le
      intro y₁
      exact (iInf_le (fun x₁ => f x₁ y₁) x).trans (hy y₁)
    · exact le_iSup_of_le y (le_iInf fun x₁ => hx x₁)

/-- Bregman divergence generated by a potential and its differential. -/
@[book_ref "p14-cs-def-mirror"]
def bregmanDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (dψ : E → E →L[ℝ] ℝ) (x y : E) : ℝ :=
  ψ x - ψ y - dψ y (x - y)

/-- The three-point identity for Bregman divergence. -/
@[book_ref "p14-cs-def-mirror"]
theorem bregman_three_point_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (dψ : E → E →L[ℝ] ℝ) (u x z : E) :
    dψ x (u - z) - dψ z (u - z) =
      bregmanDivergence ψ dψ u z + bregmanDivergence ψ dψ z x - bregmanDivergence ψ dψ u x := by
  simp [bregmanDivergence]
  ring

@[book_ref "p14-cs-thm-mirror-regret"]
private theorem sum_range_sub_succ (a : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (a t - a (t + 1))) = a 0 - a T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The full mirror-descent regret bound from first-order optimality and strong convexity. -/
@[book_ref "p14-cs-thm-mirror-regret"]
theorem mirrorDescent_regret_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ) (ψ : E → ℝ) (dψ : E → E →L[ℝ] ℝ) (f : E → ℝ)
    (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (u : E) (η G : ℝ)
    (hη : 0 < η)
    (hBregman : ∀ a b, 0 ≤ bregmanDivergence ψ dψ a b)
    (hStrong : ∀ t < T, (1 / 2 : ℝ) * ‖x (t + 1) - x t‖ ^ 2 ≤
      bregmanDivergence ψ dψ (x (t + 1)) (x t))
    (hDual : ∀ t < T, ∀ v, g t v ≤ G * ‖v‖)
    (hOptimal : ∀ t < T, 0 ≤ η * g t (u - x (t + 1)) +
      dψ (x (t + 1)) (u - x (t + 1)) - dψ (x t) (u - x (t + 1)))
    (hSubgradient : ∀ t < T, f (x t) - f u ≤ g t (x t - u)) :
    (∑ t ∈ Finset.range T, (f (x t) - f u)) ≤
      bregmanDivergence ψ dψ u (x 0) / η + (η * G ^ 2 * T) / 2 := by
  have hone : ∀ t ∈ Finset.range T, η * (f (x t) - f u) ≤
      bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) +
        (η ^ 2 * G ^ 2) / 2 := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    have hthree := bregman_three_point_identity ψ dψ u (x t) (x (t + 1))
    have hbase : η * g t (x (t + 1) - u) ≤
        bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) -
          bregmanDivergence ψ dψ (x (t + 1)) (x t) := by
      have hneg : g t (x (t + 1) - u) = -g t (u - x (t + 1)) := by simp
      rw [hneg]
      linarith [hOptimal t htT, hthree]
    have hsplit : g t (x t - u) = g t (x t - x (t + 1)) + g t (x (t + 1) - u) := by
      rw [← map_add]
      congr 1
      abel
    have hdual := hDual t htT (x t - x (t + 1))
    have hstrong := hStrong t htT
    have hYoung : η * g t (x t - x (t + 1)) -
        bregmanDivergence ψ dψ (x (t + 1)) (x t) ≤ (η ^ 2 * G ^ 2) / 2 := by
      have hnorm : ‖x t - x (t + 1)‖ = ‖x (t + 1) - x t‖ := norm_sub_rev _ _
      have hdualEta := mul_le_mul_of_nonneg_left hdual (le_of_lt hη)
      rw [hnorm] at hdualEta
      calc
        η * g t (x t - x (t + 1)) - bregmanDivergence ψ dψ (x (t + 1)) (x t) ≤
            η * (G * ‖x (t + 1) - x t‖) - (1 / 2 : ℝ) * ‖x (t + 1) - x t‖ ^ 2 := by
              nlinarith [hdualEta, hstrong]
        _ ≤ (η ^ 2 * G ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖x (t + 1) - x t‖ - η * G)]
    calc
      η * (f (x t) - f u) ≤ η * g t (x t - u) :=
        mul_le_mul_of_nonneg_left (hSubgradient t htT) (le_of_lt hη)
      _ = η * g t (x t - x (t + 1)) + η * g t (x (t + 1) - u) := by rw [hsplit]; ring
      _ ≤ η * g t (x t - x (t + 1)) +
          (bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) -
            bregmanDivergence ψ dψ (x (t + 1)) (x t)) := by nlinarith [hbase]
      _ = bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) +
          (η * g t (x t - x (t + 1)) - bregmanDivergence ψ dψ (x (t + 1)) (x t)) := by ring
      _ ≤ bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) +
          (η ^ 2 * G ^ 2) / 2 := by nlinarith [hYoung]
  have hsum := Finset.sum_le_sum hone
  have hsumEq : (∑ t ∈ Finset.range T,
      (bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) + (η ^ 2 * G ^ 2) / 2)) =
      bregmanDivergence ψ dψ u (x 0) - bregmanDivergence ψ dψ u (x T) +
        (T : ℝ) * ((η ^ 2 * G ^ 2) / 2) := by
    rw [Finset.sum_add_distrib, sum_range_sub_succ]
    simp
  have hscaled : η * (∑ t ∈ Finset.range T, (f (x t) - f u)) ≤
      bregmanDivergence ψ dψ u (x 0) + (T : ℝ) * ((η ^ 2 * G ^ 2) / 2) := by
    calc
      η * (∑ t ∈ Finset.range T, (f (x t) - f u)) =
          ∑ t ∈ Finset.range T, η * (f (x t) - f u) := by rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range T,
          (bregmanDivergence ψ dψ u (x t) - bregmanDivergence ψ dψ u (x (t + 1)) + (η ^ 2 * G ^ 2) / 2) := hsum
      _ = bregmanDivergence ψ dψ u (x 0) - bregmanDivergence ψ dψ u (x T) +
          (T : ℝ) * ((η ^ 2 * G ^ 2) / 2) := hsumEq
      _ ≤ bregmanDivergence ψ dψ u (x 0) + (T : ℝ) * ((η ^ 2 * G ^ 2) / 2) := by
          have hlast := hBregman u (x T)
          linarith
  calc
    (∑ t ∈ Finset.range T, (f (x t) - f u)) ≤
        (bregmanDivergence ψ dψ u (x 0) + (T : ℝ) * ((η ^ 2 * G ^ 2) / 2)) / η := by
          apply (le_div_iff₀ hη).2
          nlinarith [hscaled]
    _ = bregmanDivergence ψ dψ u (x 0) / η + (η * G ^ 2 * T) / 2 := by
          field_simp [ne_of_gt hη]

@[book_ref "p14-cs-def-monotone"]
def MonotoneOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E → Set E) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪u - v, x - y⟫_ℝ

@[book_ref "p14-cs-def-monotone"]
def IsMaximalMonotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E → Set E) : Prop :=
  MonotoneOperator A ∧ ∀ B, MonotoneOperator B → (∀ x, A x ⊆ B x) → B = A

@[book_ref "p14-cs-def-monotone"]
def ResolventRelation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E → Set E) (γ : ℝ) (z x : E) : Prop :=
  ∃ a ∈ A x, z = x + γ • a

@[book_ref "p14-cs-def-monotone"]
def IsResolvent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E → Set E) (γ : ℝ) (J : E → E) : Prop :=
  ∀ z, ResolventRelation A γ z (J z) ∧
    ∀ x, ResolventRelation A γ z x → x = J z

@[book_ref "p14-cs-def-monotone"]
def FirmlyNonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E → E) : Prop :=
  ∀ x y, ‖J x - J y‖ ^ 2 + ‖(x - J x) - (y - J y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

@[book_ref "p14-cs-def-monotone"]
def reflectedResolvent {E : Type*} [AddCommGroup E] [Module ℝ E] (J : E → E) (x : E) : E :=
  (2 : ℝ) • J x - x

@[book_ref "p14-cs-def-monotone"]
def operatorSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : E → Set E) (x : E) : Set E :=
  {w | ∃ a ∈ A x, ∃ b ∈ B x, a + b = w}

@[book_ref "p14-cs-def-monotone"]
def douglasRachfordOperator {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J_A J_B : E → E) (z : E) : E :=
  z + (1 / 2 : ℝ) • (reflectedResolvent J_A (reflectedResolvent J_B z) - z)

@[book_ref "p14-cs-prop-dr"]
theorem douglasRachford_fixed_iff_reflection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J_A J_B : E → E) (z : E) :
    douglasRachfordOperator J_A J_B z = z ↔
      reflectedResolvent J_A (reflectedResolvent J_B z) = z := by
  change z + (1 / 2 : ℝ) • (reflectedResolvent J_A (reflectedResolvent J_B z) - z) = z ↔
    reflectedResolvent J_A (reflectedResolvent J_B z) = z
  constructor
  · intro h
    have hadd : z + (1 / 2 : ℝ) •
        (reflectedResolvent J_A (reflectedResolvent J_B z) - z) = z + 0 := by simpa using h
    have hsmul := add_left_cancel hadd
    have hsub := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
    exact sub_eq_zero.mp hsub
  · intro h
    rw [h]
    simp

@[book_ref "p14-cs-def-monotone"]
def NonexpansiveMap {E : Type*} [NormedAddCommGroup E] (F : E → E) : Prop :=
  ∀ x y, ‖F x - F y‖ ≤ ‖x - y‖

/-- The average of the identity and a nonexpansive map is firmly nonexpansive. -/
@[book_ref "p14-cs-prop-dr"]
theorem average_nonexpansive_firmly_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (hF : NonexpansiveMap F) :
    FirmlyNonexpansive (fun x => (1 / 2 : ℝ) • (x + F x)) := by
  intro x y
  let d := x - y
  let e := F x - F y
  let T : E → E := fun z => (1 / 2 : ℝ) • (z + F z)
  have hnorm : ‖e‖ ≤ ‖d‖ := by simpa [d, e] using hF x y
  have hsq : ‖e‖ ^ 2 ≤ ‖d‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  have hsmul (v : E) : ‖(1 / 2 : ℝ) • v‖ ^ 2 = (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring_nf
  have hparallelogram : ‖d + e‖ ^ 2 + ‖d - e‖ ^ 2 =
      2 * ‖d‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
    calc
      ‖d + e‖ ^ 2 + ‖d - e‖ ^ 2 =
          (‖d‖ ^ 2 + 2 * ⟪d, e⟫_ℝ + ‖e‖ ^ 2) +
            (‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ + ‖e‖ ^ 2) := by
              rw [norm_add_sq_real d e, norm_sub_sq_real d e]
      _ = 2 * ‖d‖ ^ 2 + 2 * ‖e‖ ^ 2 := by ring
  have hfirst : T x - T y = (1 / 2 : ℝ) • (d + e) := by dsimp [T, d, e]; module
  have hsecond : (x - T x) - (y - T y) = (1 / 2 : ℝ) • (d - e) := by
    dsimp [T, d, e]
    module
  calc
    ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖d + e‖ ^ 2 + (1 / 4 : ℝ) * ‖d - e‖ ^ 2 := by rw [hfirst, hsecond, hsmul, hsmul]
    _ = (1 / 2 : ℝ) * (‖d‖ ^ 2 + ‖e‖ ^ 2) := by rw [← mul_add, hparallelogram]; ring
    _ ≤ ‖d‖ ^ 2 := by nlinarith [hsq, sq_nonneg (‖d‖)]
    _ = ‖x - y‖ ^ 2 := by rfl

/-- The Douglas–Rachford map is the average of the identity and the composition of the reflections. -/
@[book_ref "p14-cs-prop-dr"]
theorem douglasRachfordOperator_eq_average {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J_A J_B : E → E) (z : E) :
    douglasRachfordOperator J_A J_B z =
      (1 / 2 : ℝ) • (z + reflectedResolvent J_A (reflectedResolvent J_B z)) := by
  dsimp [douglasRachfordOperator]
  module

/-- The exact Douglas–Rachford fixed-point criterion for a resolvent of `A`.
The element `γ⁻¹ • (J_B z - z)` is the module form of `(x - z) / γ`. -/
@[book_ref "p14-cs-prop-dr"]
theorem douglasRachford_fixed_iff_A_membership {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E → Set E) (γ : ℝ) (J_A J_B : E → E) (hγ : 0 < γ)
    (hJA : IsResolvent A γ J_A) (z : E) :
    douglasRachfordOperator J_A J_B z = z ↔
      γ⁻¹ • (J_B z - z) ∈ A (J_B z) := by
  constructor
  · intro hfix
    have hR := (douglasRachford_fixed_iff_reflection J_A J_B z).mp hfix
    have hR' : (2 : ℝ) • J_A ((2 : ℝ) • J_B z - z) - ((2 : ℝ) • J_B z - z) = z := by
      simpa [reflectedResolvent] using hR
    have hvec : (2 : ℝ) • J_A ((2 : ℝ) • J_B z - z) = (2 : ℝ) • J_B z := by
      calc
        (2 : ℝ) • J_A ((2 : ℝ) • J_B z - z) =
            ((2 : ℝ) • J_A ((2 : ℝ) • J_B z - z) - ((2 : ℝ) • J_B z - z)) + ((2 : ℝ) • J_B z - z) := by abel
        _ = z + ((2 : ℝ) • J_B z - z) := by rw [hR']
        _ = (2 : ℝ) • J_B z := by abel
    have hJAeq : J_A ((2 : ℝ) • J_B z - z) = J_B z := by
      have hsub : (2 : ℝ) • (J_A ((2 : ℝ) • J_B z - z) - J_B z) = 0 := by
        calc
          (2 : ℝ) • (J_A ((2 : ℝ) • J_B z - z) - J_B z) =
              (2 : ℝ) • J_A ((2 : ℝ) • J_B z - z) - (2 : ℝ) • J_B z := smul_sub _ _ _
          _ = 0 := sub_eq_zero.mpr hvec
      rcases smul_eq_zero.mp hsub with hscalar | hvector
      · norm_num at hscalar
      · exact sub_eq_zero.mp hvector
    obtain ⟨a, ha, hrel⟩ := (hJA ((2 : ℝ) • J_B z - z)).1
    rw [hJAeq] at ha hrel
    have hscale : γ • a = J_B z - z := by
      calc
        γ • a = (J_B z + γ • a) - J_B z := by abel
        _ = ((2 : ℝ) • J_B z - z) - J_B z := by rw [hrel]
        _ = J_B z - z := by rw [two_smul]; abel
    have hinv : γ⁻¹ • (J_B z - z) = a := by
      rw [← hscale, smul_smul, inv_mul_cancel₀ (ne_of_gt hγ), one_smul]
    rw [hinv]
    exact ha
  · intro ha
    have hscale : γ • (γ⁻¹ • (J_B z - z)) = J_B z - z := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hγ), one_smul]
    have hrel : ResolventRelation A γ ((2 : ℝ) • J_B z - z) (J_B z) := by
      refine ⟨γ⁻¹ • (J_B z - z), ha, ?_⟩
      rw [hscale, two_smul]
      abel
    have hJAeq := (hJA ((2 : ℝ) • J_B z - z)).2 (J_B z) hrel
    have hR : reflectedResolvent J_A (reflectedResolvent J_B z) = z := by
      simp only [reflectedResolvent]
      rw [← hJAeq, two_smul]
      abel
    exact (douglasRachford_fixed_iff_reflection J_A J_B z).2 hR

/-- Zeros of `A + B` are exactly the `J_B`-images of Douglas–Rachford fixed points. -/
@[book_ref "p14-cs-prop-dr"]
theorem operatorSum_zero_eq_DR_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : E → Set E) (γ : ℝ) (J_A J_B : E → E) (hγ : 0 < γ)
    (hJA : IsResolvent A γ J_A) (hJB : IsResolvent B γ J_B) :
    {x | (0 : E) ∈ operatorSum A B x} =
      J_B '' {z | douglasRachfordOperator J_A J_B z = z} := by
  ext x
  constructor
  · intro hx
    change ∃ a ∈ A x, ∃ b ∈ B x, a + b = 0 at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    let z : E := x + γ • b
    have hrelB : ResolventRelation B γ z x := ⟨b, hb, rfl⟩
    have hJBz : J_B z = x := ((hJB z).2 x hrelB).symm
    have haNeg : a = -b := by
      calc
        a = (a + b) - b := by abel
        _ = 0 - b := by rw [hab]
        _ = -b := by simp
    have hscale : γ • a = x - z := by
      calc
        γ • a = γ • (-b) := by rw [haNeg]
        _ = -(γ • b) := by simp
        _ = x - z := by dsimp [z]; abel
    have hinv : γ⁻¹ • (x - z) = a := by
      rw [← hscale, smul_smul, inv_mul_cancel₀ (ne_of_gt hγ), one_smul]
    have hmem : γ⁻¹ • (J_B z - z) ∈ A (J_B z) := by
      simpa [hJBz] using (hinv ▸ ha)
    have hfix := (douglasRachford_fixed_iff_A_membership A γ J_A J_B hγ hJA z).2 hmem
    refine ⟨z, hfix, hJBz⟩
  · rintro ⟨z, hfix, rfl⟩
    have hmem := (douglasRachford_fixed_iff_A_membership A γ J_A J_B hγ hJA z).1 hfix
    obtain ⟨b, hb, hzb⟩ := (hJB z).1
    have hsub : z - J_B z = γ • b := by
      have h := congrArg (fun w : E => w - J_B z) hzb
      calc
        z - J_B z = (J_B z + γ • b) - J_B z := h
        _ = γ • b := by abel
    have hneg : J_B z - z = -(γ • b) := by
      calc
        J_B z - z = -(z - J_B z) := by abel
        _ = -(γ • b) := by rw [hsub]
    have hzero : γ⁻¹ • (J_B z - z) + b = 0 := by
      calc
        γ⁻¹ • (J_B z - z) + b = γ⁻¹ • (-(γ • b)) + b := by rw [hneg]
        _ = -(γ⁻¹ • (γ • b)) + b := by rw [smul_neg]
        _ = -b + b := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hγ), one_smul]
        _ = 0 := by abel
    change ∃ a ∈ A (J_B z), ∃ b ∈ B (J_B z), a + b = 0
    exact ⟨γ⁻¹ • (J_B z - z), hmem, b, hb, hzero⟩


/-- Monotonicity of the graph implies firm nonexpansiveness of an everywhere-defined resolvent. -/
@[book_ref "p14-cs-prop-dr"]
theorem resolvent_firmly_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E → Set E) (γ : ℝ) (J : E → E) (hγ : 0 < γ)
    (hA : MonotoneOperator A) (hJ : IsResolvent A γ J) : FirmlyNonexpansive J := by
  intro z₁ z₂
  let x₁ := J z₁
  let x₂ := J z₂
  obtain ⟨a₁, ha₁, hz₁⟩ := (hJ z₁).1
  obtain ⟨a₂, ha₂, hz₂⟩ := (hJ z₂).1
  change z₁ = x₁ + γ • a₁ at hz₁
  change z₂ = x₂ + γ • a₂ at hz₂
  have hmono := hA ha₁ ha₂
  have hdiff : (z₁ - x₁) - (z₂ - x₂) = γ • (a₁ - a₂) := by
    calc
      (z₁ - x₁) - (z₂ - x₂) = ((x₁ + γ • a₁) - x₁) - ((x₂ + γ • a₂) - x₂) := by rw [hz₁, hz₂]
      _ = γ • (a₁ - a₂) := by rw [smul_sub]; abel
  have hcross : 0 ≤ ⟪x₁ - x₂, (z₁ - x₁) - (z₂ - x₂)⟫_ℝ := by
    calc
      0 ≤ γ * ⟪a₁ - a₂, x₁ - x₂⟫_ℝ := mul_nonneg (le_of_lt hγ) hmono
      _ = ⟪x₁ - x₂, (z₁ - x₁) - (z₂ - x₂)⟫_ℝ := by
        rw [hdiff, real_inner_smul_right, real_inner_comm]
  have hsum : (x₁ - x₂) + ((z₁ - x₁) - (z₂ - x₂)) = z₁ - z₂ := by abel
  calc
    ‖x₁ - x₂‖ ^ 2 + ‖(z₁ - x₁) - (z₂ - x₂)‖ ^ 2 ≤
        ‖x₁ - x₂‖ ^ 2 + ‖(z₁ - x₁) - (z₂ - x₂)‖ ^ 2 +
          2 * ⟪x₁ - x₂, (z₁ - x₁) - (z₂ - x₂)⟫_ℝ := by nlinarith [hcross]
    _ = ‖(x₁ - x₂) + ((z₁ - x₁) - (z₂ - x₂))‖ ^ 2 := by rw [norm_add_sq_real]; ring
    _ = ‖z₁ - z₂‖ ^ 2 := by rw [hsum]

/-- The reflected resolvent of a firmly nonexpansive map is nonexpansive. -/
@[book_ref "p14-cs-prop-dr"]
theorem reflectedResolvent_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E → E) (hJ : FirmlyNonexpansive J) :
    NonexpansiveMap (reflectedResolvent J) := by
  intro x y
  let u := J x - J y
  let v := (x - J x) - (y - J y)
  have hfirm : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    simpa [u, v, FirmlyNonexpansive] using hJ x y
  have hsum : u + v = x - y := by dsimp [u, v]; abel
  have hcross : 0 ≤ ⟪u, v⟫_ℝ := by
    rw [← hsum, norm_add_sq_real] at hfirm
    nlinarith [hfirm]
  have hR : reflectedResolvent J x - reflectedResolvent J y = u - v := by
    simp only [reflectedResolvent]
    dsimp [u, v]
    module
  have hsq : ‖reflectedResolvent J x - reflectedResolvent J y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hR, norm_sub_sq_real, ← hsum, norm_add_sq_real]
    nlinarith [hcross]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end

/-- Douglas–Rachford is firmly nonexpansive when both resolvents are firmly nonexpansive. -/
@[book_ref "p14-cs-prop-dr"]
theorem douglasRachford_firmly_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J_A J_B : E → E) (hA : FirmlyNonexpansive J_A) (hB : FirmlyNonexpansive J_B) :
    FirmlyNonexpansive (douglasRachfordOperator J_A J_B) := by
  let R : E → E := fun z => reflectedResolvent J_A (reflectedResolvent J_B z)
  have hRA := reflectedResolvent_nonexpansive J_A hA
  have hRB := reflectedResolvent_nonexpansive J_B hB
  have hR : NonexpansiveMap R := by
    intro x y
    dsimp [R]
    calc
      ‖reflectedResolvent J_A (reflectedResolvent J_B x) -
          reflectedResolvent J_A (reflectedResolvent J_B y)‖ ≤
          ‖reflectedResolvent J_B x - reflectedResolvent J_B y‖ := hRA _ _
      _ ≤ ‖x - y‖ := hRB x y
  have havg := average_nonexpansive_firmly_nonexpansive R hR
  have hmap : douglasRachfordOperator J_A J_B = fun z => (1 / 2 : ℝ) • (z + R z) := by
    funext z
    simpa [R] using douglasRachfordOperator_eq_average J_A J_B z
  rw [hmap]
  exact havg

end Optimization.ConicSdpAndMinimax
