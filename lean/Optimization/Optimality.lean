module

public import Mathlib
public meta import WebMeta
public import Optimization.ConvexGeometry
public import RealAnalysis.Differentiation



@[expose]
public section

/-!
# Optimality conditions and convex-optimization certificates

This module formalizes first- and second-order local tests, tangent and normal-cone
criteria, strong-convex existence, and worked optimization certificates.
-/

namespace Optimization.Optimality

/-- The polynomial `3 + (x - 2)^2` is bounded below by `3`, with equality
exactly at `x = 2`. -/
-- BEGIN: quadratic_global_min
theorem quadratic_global_lower_bound (x : ℝ) : 3 ≤ 3 + (x - 2) ^ 2 := by
  nlinarith [sq_nonneg (x - 2)]

theorem quadratic_global_eq_iff (x : ℝ) : 3 + (x - 2) ^ 2 = 3 ↔ x = 2 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (x - 2)]
  · intro h
    simp [h]
-- END: quadratic_global_min

end Optimization.Optimality



@[expose] public section

namespace Optimization.Optimality

open Filter Set
open scoped Topology

/-! Definitions of the local, global, and differential notions of optimality. -/

@[book_ref "oc-u2-def-minimizer"]
def LocalMinimizer {E : Type*} [TopologicalSpace E] {F : Type*} [Preorder F]
    (C : Set E) (f : E → F) (x : E) : Prop :=
  x ∈ C ∧ IsLocalMinOn f C x

@[book_ref "oc-u2-def-minimizer"]
def StrictLocalMinimizer {E : Type*} [PseudoMetricSpace E]
    (C : Set E) (f : E → ℝ) (x : E) : Prop :=
  x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ C, 0 < dist y x → dist y x < ε → f x < f y

@[book_ref "oc-u2-def-minimizer"]
def GlobalMinimizer {E : Type*} {F : Type*} [Preorder F]
    (C : Set E) (f : E → F) (x : E) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, f x ≤ f y

@[book_ref "oc-u2-def-minimizer"]
def StationaryPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (f : E → ℝ) (x : E) : Prop :=
  x ∈ interior C ∧ HasFDerivAt f (0 : E →L[ℝ] ℝ) x

@[book_ref "oc-u2-thm-first-order-necessary"]
theorem firstOrderNecessary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {x : E} {L : E →L[ℝ] ℝ}
    (hmin : LocalMinimizer C f x) (hinterior : x ∈ interior C)
    (hf : HasFDerivAt f L x) : L = 0 := by
  have hC : C ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hinterior
  exact hmin.2.isLocalMin hC |>.hasFDerivAt_eq_zero hf

/-! Symmetric Hessian tests, written in coordinates as quadratic forms. -/

@[book_ref "oc-u2-def-psd"]
def QuadraticFormValue {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : ℝ :=
  ∑ i, d i * ∑ j, H i j * d j

@[book_ref "oc-u2-def-psd"]
def IsPositiveSemidefinite {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, H i j = H j i) ∧ ∀ d, 0 ≤ QuadraticFormValue H d

@[book_ref "oc-u2-def-psd"]
def IsPositiveDefinite {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, H i j = H j i) ∧ ∀ d, d ≠ 0 → 0 < QuadraticFormValue H d

@[book_ref "oc-u2-def-psd"]
def IsIndefinite {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, H i j = H j i) ∧ ∃ d₁ d₂, 0 < QuadraticFormValue H d₁ ∧ QuadraticFormValue H d₂ < 0

/-! Sequential tangent and convex normal cones in finite-dimensional Euclidean space. -/

@[book_ref "oc-u2-def-cones"]
def TangentCone {n : ℕ} (C : Set (Fin n → ℝ)) (x d : Fin n → ℝ) : Prop :=
  ∃ (xseq : ℕ → Fin n → ℝ) (t : ℕ → ℝ),
    (∀ k, xseq k ∈ C) ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun k => (t k)⁻¹ • (xseq k - x)) atTop (𝓝 d)

@[book_ref "oc-u2-def-cones"]
def NormalCone {n : ℕ} (C : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ y ∈ C, (∑ i, v i * (y i - x i)) ≤ 0}

@[book_ref "oc-u2-def-coercive"]
def IsCoerciveOn {E : Type*} [NormedAddCommGroup E] (C : Set E) (f : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x ∈ C, R < ‖x‖ → M < f x

@[book_ref "oc-u2-thm-existence"]
theorem exists_global_minimizer_of_compact {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC : IsCompact C) (hne : C.Nonempty) {f : E → ℝ}
    (hf : ContinuousOn f C) : ∃ x ∈ C, ∀ y ∈ C, f x ≤ f y := by
  obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn hne hf
  exact ⟨x, hx, hmin⟩

@[book_ref "oc-u2-thm-tangent-necessary"]
theorem firstOrderNecessaryOnTangent {n : ℕ} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
    (hmin : LocalMinimizer C f x) (hf : HasFDerivAt f L x) :
    ∀ d, TangentCone C x d → 0 ≤ L d := by
  intro d hd
  rcases hd with ⟨xseq, t, hxseq, htpos, htlim, hquot⟩
  let q : ℕ → Fin n → ℝ := fun k => (t k)⁻¹ • (xseq k - x)
  have hqmul (k : ℕ) : t k • q k = xseq k - x := by
    dsimp [q]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (htpos k)), one_smul]
  have hqnorm : Tendsto (fun k => ‖q k‖) atTop (𝓝 ‖d‖) :=
    (continuous_norm.tendsto d).comp hquot
  have hqbound : ∀ᶠ k in atTop, ‖q k‖ ≤ ‖d‖ + 1 := by
    have hball := hqnorm.eventually (Metric.ball_mem_nhds ‖d‖ (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with k hk
    have hk' : |‖q k‖ - ‖d‖| < 1 := by simpa [Real.dist_eq] using hk
    have := (abs_lt.mp hk').2
    linarith
  have hseq : Tendsto xseq atTop (𝓝 x) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    have hε' : 0 < ε / (‖d‖ + 1) := by positivity
    have htsmall : ∀ᶠ k in atTop, t k < ε / (‖d‖ + 1) :=
      htlim.eventually (Iio_mem_nhds hε')
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htsmall.and hqbound)
    refine ⟨N, ?_⟩
    intro k hk
    obtain ⟨ht, hqk⟩ := hN k hk
    rw [dist_eq_norm]
    calc
      ‖xseq k - x‖ = t k * ‖q k‖ := by
        rw [← hqmul k, norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)]
      _ ≤ t k * (‖d‖ + 1) := mul_le_mul_of_nonneg_left hqk (le_of_lt (htpos k))
      _ < ε := by
        calc
          t k * (‖d‖ + 1) < (ε / (‖d‖ + 1)) * (‖d‖ + 1) :=
            mul_lt_mul_of_pos_right ht (by positivity)
          _ = ε := by field_simp
  have hseqWithin : Tendsto xseq atTop (𝓝[C] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hseq, Filter.Eventually.of_forall hxseq⟩
  have hminSeq : ∀ᶠ k in atTop, f x ≤ f (xseq k) :=
    hseqWithin.eventually hmin.2
  let r : ℕ → ℝ := fun k => f (xseq k) - f x - L (xseq k - x)
  let qval : ℕ → ℝ := fun k => (f (xseq k) - f x) / t k
  have hLlim : Tendsto (fun k => L (q k)) atTop (𝓝 (L d)) :=
    (L.continuous.tendsto d).comp hquot
  have hrem : (fun y : Fin n → ℝ => f y - f x - L (y - x)) =o[𝓝 x] fun y => y - x :=
    hf.isLittleO
  have hreslim : Tendsto (fun k => r k / t k) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    let α : ℝ := (ε / 2) / (‖d‖ + 1)
    have hα : 0 < α := by dsimp [α]; positivity
    have hremBound : ∀ᶠ y in 𝓝 x, ‖f y - f x - L (y - x)‖ ≤ α * ‖y - x‖ :=
      (Asymptotics.isLittleO_iff.1 hrem) hα
    have hremSeq : ∀ᶠ k in atTop, ‖r k‖ ≤ α * ‖xseq k - x‖ :=
      hseq.eventually hremBound
    have hbound : ∀ᶠ k in atTop, ‖r k / t k‖ ≤ ε / 2 := by
      filter_upwards [hremSeq, hqbound] with k hr hqk
      have hnorm : ‖xseq k - x‖ = t k * ‖q k‖ := by
        rw [← hqmul k, norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)]
      have htnorm : ‖t k‖ = t k := by
        rw [Real.norm_eq_abs, abs_of_pos (htpos k)]
      calc
        ‖r k / t k‖ = ‖r k‖ / ‖t k‖ := norm_div _ _
        _ = ‖r k‖ / t k := by rw [htnorm]
        _ ≤ (α * ‖xseq k - x‖) / t k :=
          div_le_div_of_nonneg_right hr (le_of_lt (htpos k))
        _ = α * ‖q k‖ := by
          rw [hnorm]
          field_simp [ne_of_gt (htpos k)]
        _ ≤ α * (‖d‖ + 1) := mul_le_mul_of_nonneg_left hqk (le_of_lt hα)
        _ = ε / 2 := by dsimp [α]; field_simp
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
    refine ⟨N, ?_⟩
    intro k hk
    have hb := hN k hk
    have hdist : dist (r k / t k) 0 = ‖r k / t k‖ := by simp
    rw [hdist]
    exact lt_of_le_of_lt hb (by linarith)
  have hdecomp (k : ℕ) : qval k = L (q k) + r k / t k := by
    dsimp [qval, q, r]
    rw [map_smul]
    simp only [smul_eq_mul, div_eq_mul_inv]
    field_simp [ne_of_gt (htpos k)]
    ring
  have hvalue : Tendsto qval atTop (𝓝 (L d)) := by
    have hsum : Tendsto (fun k => L (q k) + r k / t k) atTop (𝓝 (L d + 0)) := hLlim.add hreslim
    have hsum' : Tendsto (fun k => L (q k) + r k / t k) atTop (𝓝 (L d)) := by simpa using hsum
    have heq : qval =ᶠ[atTop] fun k => L (q k) + r k / t k := Filter.Eventually.of_forall hdecomp
    exact Tendsto.congr' heq.symm hsum'
  have hnonneg : ∀ᶠ k in atTop, 0 ≤ qval k := by
    filter_upwards [hminSeq] with k hk
    exact div_nonneg (sub_nonneg.mpr hk) (le_of_lt (htpos k))
  have hnonneg' : ∀ᶠ k in atTop, qval k ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [hnonneg] with k hk
    exact hk
  exact isClosed_Ici.mem_of_tendsto hvalue hnonneg'

private theorem convex_chord_tangent {n : ℕ} {C : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hC : Convex ℝ C) (hx : x ∈ C) (hy : y ∈ C) : TangentCone C x (y - x) := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let xseq : ℕ → Fin n → ℝ := fun k => (1 - t k) • x + t k • y
  have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htle (k : ℕ) : t k ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hxseq (k : ℕ) : xseq k ∈ C := by
    apply hC hx hy
    · linarith [htle k]
    · exact le_of_lt (htpos k)
    · ring
  have hpoint (k : ℕ) : xseq k - x = t k • (y - x) := by
    dsimp [xseq]
    module
  have hquot : Tendsto (fun k => (t k)⁻¹ • (xseq k - x)) atTop (𝓝 (y - x)) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => y - x) atTop (𝓝 (y - x))) using 1
    funext k
    rw [hpoint k, smul_smul, inv_mul_cancel₀ (ne_of_gt (htpos k)), one_smul]
  exact ⟨xseq, t, hxseq, htpos, htlim, hquot⟩

/-- Coordinate representation of the Fréchet gradient on `Fin n → ℝ`. -/
noncomputable def coordinateGradient {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := fun i => fderiv ℝ f x (Pi.single i 1)

private theorem linearMap_apply_eq_sum {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (d : Fin n → ℝ) :
    L d = ∑ i, L (Pi.single i 1) * d i := by
  have hd : d = ∑ i : Fin n, d i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply, Finset.sum_ite_eq', eq_comm]
  calc
    L d = L (∑ i, d i • Pi.single i (1 : ℝ)) := congrArg L hd
    _ = ∑ i, L (d i • Pi.single i (1 : ℝ)) := map_sum L _ _
    _ = ∑ i, L (Pi.single i 1) * d i := by
      simp_rw [map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring

private theorem fderiv_eq_coordinateGradient_sum {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x d : Fin n → ℝ) :
    fderiv ℝ f x d = ∑ i, coordinateGradient f x i * d i := by
  simpa [coordinateGradient] using linearMap_apply_eq_sum (fderiv ℝ f x) d

/-- The coordinate Hessian, with rows representing the argument of the inner linear map. -/
noncomputable def coordinateHessian {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1)

private theorem bilinearMap_apply_eq_quadraticForm {n : ℕ}
    (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (d : Fin n → ℝ) :
    B d d = QuadraticFormValue (fun i j => B (Pi.single j 1) (Pi.single i 1)) d := by
  have hd : d = ∑ j : Fin n, d j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply, Finset.sum_ite_eq', eq_comm]
  have hBd (i : Fin n) :
      (B d) (Pi.single i 1) = ∑ j, B (Pi.single j 1) (Pi.single i 1) * d j := by
    calc
      (B d) (Pi.single i 1) = B (∑ j, d j • Pi.single j (1 : ℝ)) (Pi.single i 1) :=
        congrArg (fun z : Fin n → ℝ => B z (Pi.single i 1)) hd
      _ = (∑ j, d j • B (Pi.single j (1 : ℝ))) (Pi.single i 1) := by
        apply congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
        calc
          B (∑ j, d j • Pi.single j (1 : ℝ)) = ∑ j, B (d j • Pi.single j (1 : ℝ)) :=
            map_sum B (fun j : Fin n => d j • Pi.single j (1 : ℝ)) Finset.univ
          _ = ∑ j, d j • B (Pi.single j (1 : ℝ)) := by simp [map_smul]
      _ = ∑ j, B (Pi.single j 1) (Pi.single i 1) * d j := by
        calc
          (∑ j, d j • B (Pi.single j (1 : ℝ))) (Pi.single i 1) =
              ∑ j, d j * B (Pi.single j (1 : ℝ)) (Pi.single i 1) := by
            simp [map_smul, smul_eq_mul]
          _ = ∑ j, B (Pi.single j 1) (Pi.single i 1) * d j := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
  calc
    B d d = ∑ i, (B d) (Pi.single i 1) * d i := linearMap_apply_eq_sum (B d) d
    _ = ∑ i, d i * ∑ j, B (Pi.single j 1) (Pi.single i 1) * d j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hBd i]
      ring
    _ = QuadraticFormValue (fun i j => B (Pi.single j 1) (Pi.single i 1)) d := rfl


private theorem convexOn_support_differentiableAt {n : ℕ} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hconv : ConvexOn ℝ C f)
    (hx : x ∈ C) (hfx : DifferentiableAt ℝ f x) (y : Fin n → ℝ) (hy : y ∈ C) :
    f x + (∑ i, coordinateGradient f x i * (y i - x i)) ≤ f y := by
  let γ : ℝ →ᴬ[ℝ] (Fin n → ℝ) := ContinuousAffineMap.lineMap x y
  let γa : ℝ →ᵃ[ℝ] (Fin n → ℝ) := γ.toAffineMap
  let φ : ℝ → ℝ := f ∘ γ
  have hsubset : Set.Icc (0 : ℝ) 1 ⊆ γa ⁻¹' C := by
    intro t ht
    change AffineMap.lineMap x y t ∈ C
    rw [AffineMap.lineMap_apply_module]
    exact hconv.1 hx hy (by linarith [ht.2]) ht.1 (by linarith)
  have hφconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine ((hconv.comp_affineMap γa).subset hsubset (convex_Icc 0 1)).congr ?_
    intro t ht
    rfl
  have hγlin : γ.contLinear 1 = y - x := by
    simp [γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
  have hγderiv : HasDerivAt (γ : ℝ → (Fin n → ℝ)) (y - x) 0 := by
    have h := (γ.hasFDerivAt (x := 0)).hasDerivAt
    simpa [hγlin] using h
  have hcomp : HasDerivAt φ (fderiv ℝ f x (y - x)) 0 := by
    simpa [φ] using hfx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγderiv (by
      change x = AffineMap.lineMap (k := ℝ) x y 0
      simp)
  have hslope : fderiv ℝ f x (y - x) ≤ slope φ 0 1 :=
    hφconv.le_slope_of_hasDerivAt (x := 0) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) hcomp
  rw [slope_def_field] at hslope
  simp only [sub_zero, div_one] at hslope
  have hγ0 : γ 0 = x := by
    change AffineMap.lineMap (k := ℝ) x y 0 = x
    simp
  have hγ1 : γ 1 = y := by
    change AffineMap.lineMap (k := ℝ) x y 1 = y
    simp
  have hslope' : fderiv ℝ f x (y - x) ≤ f y - f x := by
    simpa [φ, hγ0, hγ1] using hslope
  have hsum : fderiv ℝ f x (y - x) =
      ∑ i, coordinateGradient f x i * (y i - x i) := by
    simpa using fderiv_eq_coordinateGradient_sum f x (y - x)
  have hfirst : (∑ i, coordinateGradient f x i * (y i - x i)) ≤ f y - f x := by
    rw [← hsum]
    exact hslope'
  linarith

@[book_ref "oc-u2-thm-normal-cone"]
theorem normalConeOptimality {n : ℕ} (U : Set (Fin n → ℝ)) {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hUopen : IsOpen U) (_hUconvex : Convex ℝ U)
    (hCU : C ⊆ U) (hCconvex : Convex ℝ C) (_hne : C.Nonempty)
    (hf : DifferentiableOn ℝ f U) :
    (∀ x ∈ C, LocalMinimizer C f x → -coordinateGradient f x ∈ NormalCone C x) ∧
    (∀ x ∈ C, ConvexOn ℝ C f →
      (GlobalMinimizer C f x ↔ -coordinateGradient f x ∈ NormalCone C x)) := by
  have hlocalNormal : ∀ x ∈ C, LocalMinimizer C f x →
      -coordinateGradient f x ∈ NormalCone C x := by
    intro x hx hmin
    have hfx : DifferentiableAt ℝ f x := (hf x (hCU hx)).differentiableAt (hUopen.mem_nhds (hCU hx))
    change ∀ y ∈ C, (∑ i, (-coordinateGradient f x) i * (y i - x i)) ≤ 0
    intro y hy
    have htan := firstOrderNecessaryOnTangent hmin hfx.hasFDerivAt (y - x)
      (convex_chord_tangent hCconvex hx hy)
    have hsum : 0 ≤ ∑ i, coordinateGradient f x i * (y i - x i) := by
      have hsumEq : fderiv ℝ f x (y - x) =
          ∑ i, coordinateGradient f x i * (y i - x i) := by
        simpa using fderiv_eq_coordinateGradient_sum f x (y - x)
      rw [← hsumEq]
      exact htan
    have hneg : -(∑ i, coordinateGradient f x i * (y i - x i)) ≤ 0 :=
      neg_nonpos.mpr hsum
    have hsumNeg :
        (∑ i, (-coordinateGradient f x) i * (y i - x i)) =
          -(∑ i, coordinateGradient f x i * (y i - x i)) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hsumNeg]
    exact hneg
  constructor
  · exact hlocalNormal
  · intro x hx hconv
    constructor
    · intro hglobal
      have hmin : LocalMinimizer C f x := by
        refine ⟨hx, ?_⟩
        change ∀ᶠ y in 𝓝[C] x, f x ≤ f y
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hglobal.2 y hy
      exact hlocalNormal x hx hmin
    · intro hnormal
      refine ⟨hx, ?_⟩
      intro y hy
      have hfx : DifferentiableAt ℝ f x := (hf x (hCU hx)).differentiableAt (hUopen.mem_nhds (hCU hx))
      have hfirst := convexOn_support_differentiableAt hconv hx hfx y hy
      have hsumNeg :
          (∑ i, (-coordinateGradient f x) i * (y i - x i)) =
            -(∑ i, coordinateGradient f x i * (y i - x i)) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      have hneg : -(∑ i, coordinateGradient f x i * (y i - x i)) ≤ 0 := by
        rw [← hsumNeg]
        exact hnormal y hy
      have hsum : 0 ≤ ∑ i, coordinateGradient f x i * (y i - x i) := by linarith
      linarith

@[book_ref "oc-u2-prop-strong-existence"]
theorem stronglyConvexAttainsUnique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {μ : ℝ} {f : E → ℝ}
    (hstrong : Optimization.ConvexGeometry.IsStronglyConvexFunction (Set.univ : Set E) μ f)
    (hfd : Differentiable ℝ f) {C : Set E}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C) :
    IsCoerciveOn (Set.univ : Set E) f ∧ ∃! x, GlobalMinimizer C f x := by
  rcases hstrong with ⟨hμ, hgconv⟩
  let g : E → ℝ := fun z => f z - μ / 2 * ‖z‖ ^ 2
  have hgconv : ConvexOn ℝ Set.univ g := by simpa [g] using hgconv
  have hfd0 : DifferentiableAt ℝ f 0 := hfd 0
  have hstrongLower : ∀ y, f 0 + fderiv ℝ f 0 y + μ / 2 * ‖y‖ ^ 2 ≤ f y := by
    intro y
    let γ : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap 0 y
    let γa : ℝ →ᵃ[ℝ] E := γ.toAffineMap
    let φ : ℝ → ℝ := g ∘ γ
    have hφconv : ConvexOn ℝ Set.univ φ := by
      have hcomp : ConvexOn ℝ (γa ⁻¹' Set.univ) (g ∘ γa) := hgconv.comp_affineMap γa
      have hsubset : Set.univ ⊆ γa ⁻¹' Set.univ := by intro t ht; simp
      have hconv := hcomp.subset hsubset convex_univ
      refine hconv.congr ?_
      intro t ht
      rfl
    have hγlin : γ.contLinear 1 = y := by
      simp [γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
    have hγderiv : HasDerivAt (γ : ℝ → E) y 0 := by
      have h := (γ.hasFDerivAt (x := 0)).hasDerivAt
      simpa [hγlin] using h
    have hγ0 : γ 0 = 0 := by
      change AffineMap.lineMap (k := ℝ) 0 y 0 = 0
      simp
    have hγ1 : γ 1 = y := by
      change AffineMap.lineMap (k := ℝ) 0 y 1 = y
      simp
    have hnormSq : HasDerivAt (fun t : ℝ => ‖γ t‖ ^ 2) 0 0 := by
      have heq : (fun t : ℝ => ‖γ t‖ ^ 2) = fun t => t ^ 2 * ‖y‖ ^ 2 := by
        funext t
        have hγt : γ t = t • y := by
          change AffineMap.lineMap (k := ℝ) 0 y t = t • y
          rw [AffineMap.lineMap_apply_module]
          simp
        rw [hγt, norm_smul]
        simp [Real.norm_eq_abs, abs_pow, mul_pow]
      rw [heq]
      convert (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖y‖ ^ 2) using 1 <;> norm_num
    have hpen : HasDerivAt (fun t : ℝ => μ / 2 * ‖γ t‖ ^ 2) 0 0 := by
      simpa using hnormSq.const_mul (μ / 2)
    have hcomp : HasDerivAt (fun t : ℝ => f (γ t)) (fderiv ℝ f 0 y) 0 := by
      simpa [Function.comp_def] using hfd0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγderiv (by
        change (0 : E) = AffineMap.lineMap (k := ℝ) 0 y 0
        simp)
    have hφderiv : HasDerivAt φ (fderiv ℝ f 0 y) 0 := by
      have hφeq : φ = (fun t : ℝ => f (γ t)) - (fun t => μ / 2 * ‖γ t‖ ^ 2) := by
        funext t
        rfl
      rw [hφeq]
      simpa using hcomp.sub hpen
    have hslope : fderiv ℝ f 0 y ≤ slope φ 0 1 :=
      hφconv.le_slope_of_hasDerivAt (x := 0) (y := 1) (by norm_num) (by norm_num)
        (by norm_num) hφderiv
    rw [slope_def_field] at hslope
    simp only [sub_zero, div_one] at hslope
    have hslope' : fderiv ℝ f 0 y ≤ g y - g 0 := by
      simpa [φ, hγ0, hγ1] using hslope
    dsimp [g] at hslope'
    simp only [norm_zero, zero_pow, mul_zero, sub_zero] at hslope'
    nlinarith [hslope']
  let L : E →L[ℝ] ℝ := fderiv ℝ f 0
  have hlinear (y : E) : -(‖L‖ * ‖y‖) ≤ L y := by
    have hbound : ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    have hneg : -‖L y‖ ≤ L y := by
      rw [Real.norm_eq_abs]
      by_cases h : 0 ≤ L y
      · rw [abs_of_nonneg h]
        linarith
      · rw [abs_of_neg (lt_of_not_ge h)]
        linarith
    linarith
  have hquadratic (y : E) :
      f 0 - ‖L‖ * ‖y‖ + μ / 2 * ‖y‖ ^ 2 ≤ f y := by
    have h := hstrongLower y
    have hl := hlinear y
    linarith
  have hcoercive : IsCoerciveOn (Set.univ : Set E) f := by
    intro M
    let A : ℝ := ‖L‖
    let B : ℝ := |M - f 0|
    let R : ℝ := 1 + 2 * (A + B) / μ
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := abs_nonneg _
    refine ⟨R, ?_, ?_⟩
    · dsimp [R]
      positivity
    · intro z hz hR
      have hr : R < ‖z‖ := hR
      have hRform : 1 + 2 * (A + B) / μ < ‖z‖ := by simpa [R] using hr
      have hmul := mul_lt_mul_of_pos_left hRform hμ
      have hlarge : A + B < μ / 2 * ‖z‖ := by
        field_simp [ne_of_gt hμ] at hmul
        nlinarith [hmul]
      have hmid : B < μ / 2 * ‖z‖ - A := by linarith
      have hzgt1 : 1 < ‖z‖ := by
        have hterm : 0 ≤ 2 * (A + B) / μ := by positivity
        linarith
      have hBmul : B ≤ ‖z‖ * B := by nlinarith [hzgt1, hB]
      have hprod : ‖z‖ * B < ‖z‖ * (μ / 2 * ‖z‖ - A) :=
        mul_lt_mul_of_pos_left hmid (by linarith [hzgt1])
      have hgap : B < ‖z‖ * (μ / 2 * ‖z‖ - A) := lt_of_le_of_lt hBmul hprod
      have hscalar : M < f 0 - A * ‖z‖ + μ / 2 * ‖z‖ ^ 2 := by
        have hMf : M - f 0 ≤ B := by dsimp [B]; exact le_abs_self _
        nlinarith [hgap, hMf]
      have hq := hquadratic z
      have hq' : f 0 - A * ‖z‖ + μ / 2 * ‖z‖ ^ 2 ≤ f z := by simpa [A] using hq
      exact lt_of_lt_of_le hscalar hq'
  obtain ⟨x₀, hx₀⟩ := hCne
  let S : Set E := {z | z ∈ C ∧ f z ≤ f x₀}
  have hx₀S : x₀ ∈ S := ⟨hx₀, le_rfl⟩
  have hlevelClosed : IsClosed {z : E | f z ≤ f x₀} :=
    isClosed_le hfd.continuous continuous_const
  have hSclosed : IsClosed S := by
    change IsClosed (C ∩ {z : E | f z ≤ f x₀})
    exact hCclosed.inter hlevelClosed
  obtain ⟨R, hRpos, hR⟩ := hcoercive (f x₀)
  have hSsubset : S ⊆ Metric.closedBall (0 : E) R := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by
      by_contra hnot
      have hr : R < ‖z‖ := lt_of_not_ge hnot
      have hlarge := hR z (by simp) hr
      exact (not_lt_of_ge hz.2) hlarge
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hzR
  have hball : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  have hScompact : IsCompact S := hball.of_isClosed_subset hSclosed hSsubset
  have hSne : S.Nonempty := ⟨x₀, hx₀S⟩
  obtain ⟨x, hxS, hminS⟩ := exists_global_minimizer_of_compact hScompact hSne hfd.continuous.continuousOn
  have hminC : GlobalMinimizer C f x := by
    refine ⟨hxS.1, ?_⟩
    intro y hy
    by_cases hyS : y ∈ S
    · exact hminS y hyS
    · have hnot : ¬ f y ≤ f x₀ := by intro h; exact hyS ⟨hy, h⟩
      have hylarge : f x₀ < f y := lt_of_not_ge hnot
      linarith [hxS.2]
  have hstrongC : Optimization.ConvexGeometry.IsStronglyConvexFunction C μ f := by
    refine ⟨hμ, ?_⟩
    exact hgconv.subset (Set.subset_univ C) hCconvex
  refine ⟨hcoercive, x, hminC, ?_⟩
  intro y hy
  exact (Optimization.ConvexGeometry.stronglyConvex_unique_minimizer hstrongC
    hminC.1 hy.1 hminC.2 hy.2).symm

theorem secondDirectionalDerivative_eq_bilinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x d : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Optimization.ConvexGeometry.secondDirectionalDerivative f x d =
      fderiv ℝ (fderiv ℝ f) x d d := by
  have h := fderiv_clm_apply (c := fun z : E => fderiv ℝ f z)
    (u := fun _ : E => d) hf (differentiableAt_const d)
  change fderiv ℝ (fun z : E => fderiv ℝ f z d) x d = _
  have hmap := congrArg (fun L : E →L[ℝ] ℝ => L d) h
  simpa using hmap

noncomputable def secondFrechetDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : E [×2]→L[ℝ] ℝ := iteratedFDeriv ℝ 2 f x

private theorem secondFrechetDerivative_apply_diag {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x d : E} :
    secondFrechetDerivative f x (fun _ : Fin 2 => d) =
      fderiv ℝ (fderiv ℝ f) x d d := by
  simp [secondFrechetDerivative, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_one_apply, Fin.init]

private theorem secondDirectionalDerivative_eq_secondFrechetDerivative {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    (hUopen : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) :
    Optimization.ConvexGeometry.secondDirectionalDerivative f x d =
      secondFrechetDerivative f x (fun _ : Fin 2 => d) := by
  have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hUopen (by norm_num)
  have hdfAt : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfderivC1.differentiableOn (by norm_num) x hx).differentiableAt
      (hUopen.mem_nhds hx)
  calc
    Optimization.ConvexGeometry.secondDirectionalDerivative f x d =
        fderiv ℝ (fderiv ℝ f) x d d := secondDirectionalDerivative_eq_bilinear hdfAt
    _ = secondFrechetDerivative f x (fun _ : Fin 2 => d) :=
      (secondFrechetDerivative_apply_diag (f := f) (x := x) (d := d)).symm

private theorem secondDirectionalDerivative_eq_quadraticForm {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Optimization.ConvexGeometry.secondDirectionalDerivative f x d =
      QuadraticFormValue (coordinateHessian f x) d := by
  rw [secondDirectionalDerivative_eq_bilinear hf]
  exact bilinearMap_apply_eq_quadraticForm (fderiv ℝ (fderiv ℝ f) x) d

private theorem line_first_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} (hUopen : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {γ : ℝ → E} {d : E} {t : ℝ} (hγ : HasDerivAt γ d t) (hγU : γ t ∈ U) :
    HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) d) t := by
  have hfd : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  have hft : DifferentiableAt ℝ f (γ t) :=
    (hfd (γ t) hγU).differentiableAt (hUopen.mem_nhds hγU)
  simpa [Function.comp_def] using hft.hasFDerivAt.comp_hasDerivAt t hγ

private theorem line_gradient_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} (hUopen : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {γ : ℝ → E} {d : E} {t : ℝ} (hγ : HasDerivAt γ d t) (hγU : γ t ∈ U) :
    HasDerivAt (fun s => fderiv ℝ f (γ s) d)
      (Optimization.ConvexGeometry.secondDirectionalDerivative f (γ t) d) t := by
  let qf : E → ℝ := fun z => fderiv ℝ f z d
  let q : ℝ → ℝ := qf ∘ γ
  have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hUopen (by norm_num)
  have hqfC1 : ContDiffOn ℝ 1 qf U := hfderivC1.clm_apply contDiffOn_const
  have hqfOn : DifferentiableOn ℝ qf U := hqfC1.differentiableOn (by norm_num)
  have hqt : DifferentiableAt ℝ qf (γ t) :=
    (hqfOn (γ t) hγU).differentiableAt (hUopen.mem_nhds hγU)
  have h := hqt.hasFDerivAt.comp_hasDerivAt t hγ
  simpa [q, qf, Function.comp_def, Optimization.ConvexGeometry.secondDirectionalDerivative] using h

private theorem line_second_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} (hUopen : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {γ : ℝ → E} {d : E} {t : ℝ} (hγ : ∀ s, HasDerivAt γ d s)
    (hγcont : Continuous γ) (hγU : γ t ∈ U) :
    HasDerivAt (deriv (f ∘ γ))
      (Optimization.ConvexGeometry.secondDirectionalDerivative f (γ t) d) t := by
  let qf : E → ℝ := fun z => fderiv ℝ f z d
  let q : ℝ → ℝ := qf ∘ γ
  have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hUopen (by norm_num)
  have hqfC1 : ContDiffOn ℝ 1 qf U := hfderivC1.clm_apply contDiffOn_const
  have hqfOn : DifferentiableOn ℝ qf U := hqfC1.differentiableOn (by norm_num)
  have hqt : DifferentiableAt ℝ qf (γ t) :=
    (hqfOn (γ t) hγU).differentiableAt (hUopen.mem_nhds hγU)
  have hq : HasDerivAt q
      (Optimization.ConvexGeometry.secondDirectionalDerivative f (γ t) d) t := by
    have h := hqt.hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa [q, qf, Optimization.ConvexGeometry.secondDirectionalDerivative] using h
  have hSopen : IsOpen (γ ⁻¹' U) := hUopen.preimage hγcont
  have heq : deriv (f ∘ γ) =ᶠ[𝓝 t] q := by
    filter_upwards [hSopen.mem_nhds hγU] with s hs
    have hfirst := line_first_derivative hUopen hf (hγ s) hs
    simpa [q, qf, Function.comp_def] using hfirst.deriv
  exact hq.congr_of_eventuallyEq heq

private theorem strictGrowthOfPositiveSecondDerivative {φ ψ κ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hφcont : ContinuousOn φ (Set.Icc a b))
    (hψcont : ContinuousOn ψ (Set.Icc a b))
    (hφderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (ψ t) t)
    (hψderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ (κ t) t)
    (hκpos : ∀ t ∈ Set.Ioo a b, 0 < κ t) (hψa : ψ a = 0) : φ a < φ b := by
  have hψpositive : ∀ s ∈ Set.Ioo a b, 0 < ψ s := by
    intro s hs
    have hcontSub : ContinuousOn ψ (Set.Icc a s) :=
      hψcont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hs.2))
    have hdiffSub : DifferentiableOn ℝ ψ (Set.Ioo a s) := by
      intro z hz
      have hz' : z ∈ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl (le_of_lt hs.2) hz
      exact (hψderiv z hz').differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := RealAnalysis.Differentiation.mean_value_theorem hs.1 hcontSub hdiffSub
    have hc' : c ∈ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl (le_of_lt hs.2) hc
    have hsecond : deriv ψ c = κ c := (hψderiv c hc').deriv
    rw [hsecond] at hmv
    have hden : 0 < s - a := sub_pos.mpr hs.1
    have hquot : 0 < (ψ s - ψ a) / (s - a) := by rw [← hmv]; exact hκpos c hc'
    rw [hψa] at hquot
    have hmul := mul_pos hquot hden
    rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
    simpa using hmul
  have hφdiff : DifferentiableOn ℝ φ (Set.Ioo a b) := by
    intro t ht
    exact (hφderiv t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := RealAnalysis.Differentiation.mean_value_theorem hab hφcont hφdiff
  have hfirst : deriv φ c = ψ c := (hφderiv c hc).deriv
  rw [hfirst] at hmv
  have hquot : 0 < (φ b - φ a) / (b - a) := by rw [← hmv]; exact hψpositive c hc
  have hden : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_pos hquot hden
  rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
  exact (sub_pos).mp hmul

private theorem coordinateHessian_symmetric {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hUopen : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) :
    ∀ i j, coordinateHessian f x i j = coordinateHessian f x j i := by
  have hfa : ContDiffAt ℝ 2 f x := hf.contDiffAt (hUopen.mem_nhds hx)
  have hsymm := hfa.isSymmSndFDerivAt (by norm_num)
  intro i j
  simpa [coordinateHessian] using
    hsymm.eq (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))

private theorem positiveHessianLowerBound {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hn : 0 < n)
    (hUopen : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U)
    (hpd : IsPositiveDefinite (coordinateHessian f x)) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ ∀ z, dist z x < ε →
      z ∈ U ∧ ∀ d, α / 2 * ‖d‖ ^ 2 ≤
        Optimization.ConvexGeometry.secondDirectionalDerivative f z d := by
  have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hUopen (by norm_num)
  have hdfOn : DifferentiableOn ℝ (fderiv ℝ f) U := hfderivC1.differentiableOn (by norm_num)
  have hdfAt : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hdfOn x hx).differentiableAt (hUopen.mem_nhds hx)
  let H0 : (Fin n → ℝ) [×2]→L[ℝ] ℝ := secondFrechetDerivative f x
  let q0 : (Fin n → ℝ) → ℝ := fun v => H0 (fun _ : Fin 2 => v)
  have hqform (v : Fin n → ℝ) : q0 v = QuadraticFormValue (coordinateHessian f x) v := by
    calc
      q0 v = fderiv ℝ (fderiv ℝ f) x v v := by
        simpa [q0, H0] using secondFrechetDerivative_apply_diag (f := f) (x := x) (d := v)
      _ = Optimization.ConvexGeometry.secondDirectionalDerivative f x v :=
        (secondDirectionalDerivative_eq_bilinear hdfAt).symm
      _ = QuadraticFormValue (coordinateHessian f x) v :=
        secondDirectionalDerivative_eq_quadraticForm hdfAt
  rcases hpd with ⟨_, hpdPos⟩
  have hqpos : ∀ v, v ≠ 0 → 0 < q0 v := by
    intro v hv
    rw [hqform v]
    exact hpdPos v hv
  have hq0cont : Continuous q0 := by
    dsimp [q0]
    fun_prop
  let S : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  have hScompact : IsCompact S := isCompact_sphere (0 : Fin n → ℝ) 1
  have hSnonempty : S.Nonempty := by
    let i : Fin n := ⟨0, hn⟩
    refine ⟨Pi.single i (1 : ℝ), ?_⟩
    change dist (Pi.single i 1) 0 = 1
    rw [dist_eq_norm]
    simp [Pi.norm_single]
  obtain ⟨v, hv, hmin⟩ := hScompact.exists_isMinOn hSnonempty hq0cont.continuousOn
  have hvne : v ≠ 0 := by
    intro hv0
    subst v
    simp [S] at hv
  let α : ℝ := q0 v
  have hα : 0 < α := by simpa [α] using hqpos v hvne
  have hαsphere : ∀ u ∈ S, α ≤ q0 u := by
    intro u hu
    simpa [α] using hmin hu
  have hxC2 : ContDiffAt ℝ 2 f x := hf.contDiffAt (hUopen.mem_nhds hx)
  have hHcont : ContinuousAt (fun z : Fin n → ℝ => secondFrechetDerivative f z) x := by
    change ContinuousAt (iteratedFDeriv ℝ 2 f) x
    exact hxC2.continuousAt_iteratedFDeriv (by norm_num)
  have hnormCont : ContinuousAt
      (fun z : Fin n → ℝ => ‖secondFrechetDerivative f z - H0‖) x := by
    have hsub : ContinuousAt (fun z => secondFrechetDerivative f z - H0) x :=
      hHcont.sub continuousAt_const
    exact hsub.norm
  have hnormNear : {z : Fin n → ℝ | ‖secondFrechetDerivative f z - H0‖ < α / 2} ∈ 𝓝 x := by
    have hhalf : 0 < α / 2 := by positivity
    have hpoint : (fun z : Fin n → ℝ => ‖secondFrechetDerivative f z - H0‖) x < α / 2 := by
      simpa [H0] using hhalf
    have hpre := hnormCont.preimage_mem_nhds (Iio_mem_nhds hpoint)
    refine Filter.mem_of_superset hpre ?_
    intro z hz
    simpa [Set.mem_preimage, Set.mem_Iio] using hz
  have hgood : {z : Fin n → ℝ |
      ‖secondFrechetDerivative f z - H0‖ < α / 2 ∧ z ∈ U} ∈ 𝓝 x := by
    convert Filter.inter_mem hnormNear (hUopen.mem_nhds hx) using 1
    ext z
    simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨α, ε, hα, hε, ?_⟩
  intro z hzx
  have hzcondition := hball (Metric.mem_ball.mpr hzx)
  have hclose : ‖secondFrechetDerivative f z - H0‖ < α / 2 := hzcondition.1
  have hzU : z ∈ U := hzcondition.2
  refine ⟨hzU, ?_⟩
  have hdfAtZ : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hdfOn z hzU).differentiableAt (hUopen.mem_nhds hzU)
  have hdiagZ (d : Fin n → ℝ) :
      Optimization.ConvexGeometry.secondDirectionalDerivative f z d =
        secondFrechetDerivative f z (fun _ : Fin 2 => d) := by
    calc
      Optimization.ConvexGeometry.secondDirectionalDerivative f z d =
          fderiv ℝ (fderiv ℝ f) z d d := secondDirectionalDerivative_eq_bilinear hdfAtZ
      _ = secondFrechetDerivative f z (fun _ : Fin 2 => d) :=
        (secondFrechetDerivative_apply_diag (f := f) (x := z) (d := d)).symm
  intro d
  by_cases hd0 : d = 0
  · subst d
    simp [Optimization.ConvexGeometry.secondDirectionalDerivative]
  · let u : Fin n → ℝ := ‖d‖⁻¹ • d
    have hdNorm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have huNorm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdNorm)]
      field_simp [ne_of_gt hdNorm]
    have huS : u ∈ S := by
      change dist u 0 = 1
      rw [dist_eq_norm]
      simpa using huNorm
    let Hz : (Fin n → ℝ) [×2]→L[ℝ] ℝ := secondFrechetDerivative f z
    have hbase : α ≤ q0 u := hαsphere u huS
    have heval : |Hz (fun _ : Fin 2 => u) - H0 (fun _ : Fin 2 => u)| ≤ ‖Hz - H0‖ := by
      have h := ContinuousMultilinearMap.le_opNorm (Hz - H0) (fun _ : Fin 2 => u)
      simpa [Real.norm_eq_abs, huNorm] using h
    have hdiff : Hz (fun _ : Fin 2 => u) - H0 (fun _ : Fin 2 => u) =
        (Hz - H0) (fun _ : Fin 2 => u) := by simp
    have hunitpos : α / 2 < Hz (fun _ : Fin 2 => u) := by
      have habs := abs_le.mp heval
      linarith [hbase, hclose, habs.1, hdiff]
    have hscaled : ‖d‖ • u = d := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hdNorm), one_smul]
    have hinput : (fun _ : Fin 2 => d) = (fun _ : Fin 2 => ‖d‖ • u) := by
      funext i
      exact hscaled.symm
    have hscale : Hz (fun _ : Fin 2 => d) = ‖d‖ ^ 2 * Hz (fun _ : Fin 2 => u) := by
      rw [hinput]
      simp [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    have hquad : α / 2 * ‖d‖ ^ 2 ≤ Hz (fun _ : Fin 2 => d) := by
      calc
        α / 2 * ‖d‖ ^ 2 = ‖d‖ ^ 2 * (α / 2) := by ring
        _ ≤ ‖d‖ ^ 2 * Hz (fun _ : Fin 2 => u) :=
          mul_le_mul_of_nonneg_left (le_of_lt hunitpos) (sq_nonneg ‖d‖)
        _ = Hz (fun _ : Fin 2 => d) := hscale.symm
    rw [hdiagZ d]
    exact hquad

@[book_ref "oc-u2-thm-second-order"]
theorem secondOrderNecessarySufficient {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hUopen : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) :
    (LocalMinimizer U f x →
      coordinateGradient f x = 0 ∧ IsPositiveSemidefinite (coordinateHessian f x)) ∧
    (coordinateGradient f x = 0 ∧ IsPositiveDefinite (coordinateHessian f x) →
      StrictLocalMinimizer U f x) := by
  constructor
  · intro hmin
    have hfx : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by norm_num) x hx).differentiableAt (hUopen.mem_nhds hx)
    have hxinterior : x ∈ interior U := mem_interior_iff_mem_nhds.mpr (hUopen.mem_nhds hx)
    have hfirst : fderiv ℝ f x = 0 := firstOrderNecessary hmin hxinterior hfx.hasFDerivAt
    have hgrad : coordinateGradient f x = 0 := by
      ext i
      simp [coordinateGradient, hfirst]
    have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hUopen (by norm_num)
    have hdfAt : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hfderivC1.differentiableOn (by norm_num) x hx).differentiableAt
        (hUopen.mem_nhds hx)
    have hcurvature : ∀ d, 0 ≤ Optimization.ConvexGeometry.secondDirectionalDerivative f x d := by
      intro d
      by_contra hnonneg
      have hqx : Optimization.ConvexGeometry.secondDirectionalDerivative f x d < 0 := lt_of_not_ge hnonneg
      have hxC2 : ContDiffAt ℝ 2 f x := hf.contDiffAt (hUopen.mem_nhds hx)
      have hHcont : ContinuousAt (fun z : Fin n → ℝ => secondFrechetDerivative f z) x := by
        change ContinuousAt (iteratedFDeriv ℝ 2 f) x
        exact hxC2.continuousAt_iteratedFDeriv (by norm_num)
      let qH : (Fin n → ℝ) → ℝ := fun z => secondFrechetDerivative f z (fun _ : Fin 2 => d)
      have hEval : Continuous (fun B : (Fin n → ℝ) [×2]→L[ℝ] ℝ => B (fun _ : Fin 2 => d)) := by
        fun_prop
      have hqHcont : ContinuousAt qH x := by
        have h := hEval.continuousAt.comp hHcont
        simpa [qH, Function.comp_def] using h
      have hqHx : qH x = Optimization.ConvexGeometry.secondDirectionalDerivative f x d := by
        dsimp [qH]
        exact (secondDirectionalDerivative_eq_secondFrechetDerivative hUopen hf hx).symm
      have hpoint : qH x < Optimization.ConvexGeometry.secondDirectionalDerivative f x d / 2 := by
        rw [hqHx]
        linarith
      have hpre := hqHcont.preimage_mem_nhds (Iio_mem_nhds hpoint)
      have hqNear : {z : Fin n → ℝ | qH z <
          Optimization.ConvexGeometry.secondDirectionalDerivative f x d / 2} ∈ 𝓝 x := by
        refine Filter.mem_of_superset hpre ?_
        intro z hz
        simpa [Set.mem_preimage, Set.mem_Iio] using hz
      have hminNear : {z : Fin n → ℝ | f x ≤ f z} ∈ 𝓝 x := by
        have hlocal := hmin.2.isLocalMin (hUopen.mem_nhds hx)
        change ∀ᶠ z in 𝓝 x, f x ≤ f z at hlocal
        exact hlocal
      have hgood : {z : Fin n → ℝ |
          f x ≤ f z ∧ qH z < Optimization.ConvexGeometry.secondDirectionalDerivative f x d / 2 ∧ z ∈ U} ∈ 𝓝 x := by
        convert Filter.inter_mem hminNear (Filter.inter_mem hqNear (hUopen.mem_nhds hx)) using 1
        ext z
        simp
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
      let t : ℝ := δ / (2 * (‖d‖ + 1))
      have htpos : 0 < t := by dsimp [t]; positivity
      have htnorm : t * ‖d‖ < δ := by
        dsimp [t]
        have hden : 0 < 2 * (‖d‖ + 1) := by positivity
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ hden).2
        nlinarith [hδ, norm_nonneg d]
      let γ : ℝ →ᴬ[ℝ] (Fin n → ℝ) := ContinuousAffineMap.lineMap x (x + d)
      have hγlin : γ.contLinear 1 = d := by
        simp [γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
      have hγderiv : ∀ s, HasDerivAt (γ : ℝ → (Fin n → ℝ)) d s := by
        intro s
        have h := (γ.hasFDerivAt (x := s)).hasDerivAt
        simpa [hγlin] using h
      have hγcont : Continuous (γ : ℝ → (Fin n → ℝ)) := γ.continuous
      have hγ0 : γ 0 = x := by
        change AffineMap.lineMap (k := ℝ) x (x + d) 0 = x
        simp
      have hγformula (s : ℝ) : γ s = x + s • d := by
        change AffineMap.lineMap (k := ℝ) x (x + d) s = x + s • d
        rw [AffineMap.lineMap_apply_module]
        module
      have hpath (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
          f x ≤ f (γ s) ∧ qH (γ s) <
            Optimization.ConvexGeometry.secondDirectionalDerivative f x d / 2 ∧ γ s ∈ U := by
        have hdist : dist (γ s) x < δ := by
          calc
            dist (γ s) x = ‖γ s - x‖ := by rw [dist_eq_norm]
            _ = ‖s • d‖ := by rw [hγformula s]; simp
            _ = s * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            _ ≤ t * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)
            _ < δ := htnorm
        exact hball (Metric.mem_ball.mpr hdist)
      let φ : ℝ → ℝ := f ∘ γ
      let ψ : ℝ → ℝ := fun s => fderiv ℝ f (γ s) d
      let κ : ℝ → ℝ := fun s => Optimization.ConvexGeometry.secondDirectionalDerivative f (γ s) d
      let qf : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ f z d
      have hseg : Set.Icc 0 t ⊆ (γ : ℝ → (Fin n → ℝ)) ⁻¹' U := by
        intro s hs
        exact (hpath s hs).2.2
      have hφcont : ContinuousOn φ (Set.Icc 0 t) := by
        exact hf.continuousOn.comp hγcont.continuousOn hseg
      have hfderivC1' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hUopen (by norm_num)
      have hqfC1 : ContDiffOn ℝ 1 qf U := hfderivC1'.clm_apply contDiffOn_const
      have hψcont : ContinuousOn ψ (Set.Icc 0 t) := by
        have h := hqfC1.continuousOn.comp hγcont.continuousOn hseg
        simpa [ψ, qf, Function.comp_def] using h
      have hφderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (ψ s) s := by
        intro s hs
        have hscc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
        have h := line_first_derivative hUopen hf (hγderiv s) (hpath s hscc).2.2
        simpa [φ, ψ, Function.comp_def] using h
      have hψderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (κ s) s := by
        intro s hs
        have hscc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
        have h := line_gradient_derivative hUopen hf (hγderiv s) (hpath s hscc).2.2
        simpa [ψ, κ] using h
      have hκneg : ∀ s ∈ Set.Ioo 0 t, κ s < 0 := by
        intro s hs
        have hscc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
        have hq := (hpath s hscc).2.1
        have hdiag : κ s = qH (γ s) := by
          dsimp [κ, qH]
          exact secondDirectionalDerivative_eq_secondFrechetDerivative hUopen hf (hpath s hscc).2.2
        rw [hdiag]
        linarith [hqx, hq]
      have hψzero : ψ 0 = 0 := by simp [ψ, hγ0, hfirst]
      let φneg : ℝ → ℝ := -φ
      let ψneg : ℝ → ℝ := -ψ
      let κneg : ℝ → ℝ := -κ
      have hφnegCont : ContinuousOn φneg (Set.Icc 0 t) := by
        change ContinuousOn (fun s => -φ s) (Set.Icc 0 t)
        fun_prop
      have hψnegCont : ContinuousOn ψneg (Set.Icc 0 t) := by
        change ContinuousOn (fun s => -ψ s) (Set.Icc 0 t)
        fun_prop
      have hφnegDeriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φneg (ψneg s) s := by
        intro s hs
        simpa [φneg, ψneg] using (hφderiv s hs).neg
      have hψnegDeriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ψneg (κneg s) s := by
        intro s hs
        simpa [ψneg, κneg] using (hψderiv s hs).neg
      have hκnegpos : ∀ s ∈ Set.Ioo 0 t, 0 < κneg s := by
        intro s hs
        have h := hκneg s hs
        simpa [κneg] using neg_pos.mpr h
      have hψnegzero : ψneg 0 = 0 := by simp [ψneg, hψzero]
      have hgrowth := strictGrowthOfPositiveSecondDerivative (φ := φneg) (ψ := ψneg) (κ := κneg)
        (a := 0) (b := t) htpos hφnegCont hψnegCont hφnegDeriv hψnegDeriv hκnegpos hψnegzero
      have hdown : φ t < φ 0 := by dsimp [φneg] at hgrowth; linarith
      have hlocalEnd : f x ≤ f (γ t) := (hpath t ⟨le_of_lt htpos, le_rfl⟩).1
      have hstrictDown : f (γ t) < f x := by simpa [φ, hγ0] using hdown
      linarith
    have hsymm := coordinateHessian_symmetric hUopen hf hx
    refine ⟨hgrad, ⟨hsymm, ?_⟩⟩
    intro d
    have hqform : Optimization.ConvexGeometry.secondDirectionalDerivative f x d =
        QuadraticFormValue (coordinateHessian f x) d :=
      secondDirectionalDerivative_eq_quadraticForm (d := d) hdfAt
    rw [← hqform]
    exact hcurvature d
  · rintro ⟨hgrad, hpd⟩
    by_cases hzero : n = 0
    · subst n
      refine ⟨hx, 1, by norm_num, ?_⟩
      intro y _hy hdist _hsmall
      have hyx : y = x := by
        funext i
        exact Fin.elim0 i
      subst y
      simp at hdist
    · have hn : 0 < n := Nat.pos_of_ne_zero hzero
      obtain ⟨α, ε, hα, hε, hlower⟩ := positiveHessianLowerBound hn hUopen hf hx hpd
      have hfd0 : fderiv ℝ f x = 0 := by
        ext d
        rw [fderiv_eq_coordinateGradient_sum]
        simp [hgrad]
      refine ⟨hx, ε, hε, ?_⟩
      intro y _hy hdist hsmall
      let d : Fin n → ℝ := y - x
      have hdne : d ≠ 0 := by
        intro hd
        have hyx : y = x := sub_eq_zero.mp (by simpa [d] using hd)
        subst y
        simp at hdist
      let γ : ℝ →ᴬ[ℝ] (Fin n → ℝ) := ContinuousAffineMap.lineMap x y
      have hγlin : γ.contLinear 1 = d := by
        simp [d, γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
      have hγderiv : ∀ s, HasDerivAt (γ : ℝ → (Fin n → ℝ)) d s := by
        intro s
        have h := (γ.hasFDerivAt (x := s)).hasDerivAt
        simpa [hγlin] using h
      have hγcont : Continuous (γ : ℝ → (Fin n → ℝ)) := γ.continuous
      have hγ0 : γ 0 = x := by
        change AffineMap.lineMap (k := ℝ) x y 0 = x
        simp
      have hγ1 : γ 1 = y := by
        change AffineMap.lineMap (k := ℝ) x y 1 = y
        simp
      have hγformula (s : ℝ) : γ s = x + s • d := by
        change AffineMap.lineMap (k := ℝ) x y s = x + s • (y - x)
        rw [AffineMap.lineMap_apply_module]
        module
      have hdnorm : ‖d‖ = dist y x := by
        dsimp [d]
        rw [dist_eq_norm]
      have hγdist (s : ℝ) (hs : s ∈ Set.Icc 0 1) : dist (γ s) x < ε := by
        calc
          dist (γ s) x = ‖γ s - x‖ := by rw [dist_eq_norm]
          _ = ‖s • d‖ := by rw [hγformula s]; simp
          _ = s * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)
          _ = dist y x := by rw [hdnorm]; simp
          _ < ε := hsmall
      have hγU (s : ℝ) (hs : s ∈ Set.Icc 0 1) : γ s ∈ U := (hlower (γ s) (hγdist s hs)).1
      let φ : ℝ → ℝ := f ∘ γ
      let ψ : ℝ → ℝ := fun s => fderiv ℝ f (γ s) d
      let κ : ℝ → ℝ := fun s => Optimization.ConvexGeometry.secondDirectionalDerivative f (γ s) d
      let qf : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ f z d
      have hseg : Set.Icc 0 1 ⊆ (γ : ℝ → (Fin n → ℝ)) ⁻¹' U := by
        intro s hs
        exact hγU s hs
      have hφcont : ContinuousOn φ (Set.Icc 0 1) := hf.continuousOn.comp hγcont.continuousOn hseg
      have hfderivC1' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hUopen (by norm_num)
      have hqfC1 : ContDiffOn ℝ 1 qf U := hfderivC1'.clm_apply contDiffOn_const
      have hψcont : ContinuousOn ψ (Set.Icc 0 1) := by
        have h := hqfC1.continuousOn.comp hγcont.continuousOn hseg
        simpa [ψ, qf, Function.comp_def] using h
      have hφderiv : ∀ s ∈ Set.Ioo 0 1, HasDerivAt φ (ψ s) s := by
        intro s hs
        have hscc : s ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hs
        have h := line_first_derivative hUopen hf (hγderiv s) (hγU s hscc)
        simpa [φ, ψ, Function.comp_def] using h
      have hψderiv : ∀ s ∈ Set.Ioo 0 1, HasDerivAt ψ (κ s) s := by
        intro s hs
        have hscc : s ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hs
        have h := line_gradient_derivative hUopen hf (hγderiv s) (hγU s hscc)
        simpa [ψ, κ] using h
      have hκpos : ∀ s ∈ Set.Ioo 0 1, 0 < κ s := by
        intro s hs
        have hscc : s ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hs
        have hq := (hlower (γ s) (hγdist s hscc)).2 d
        have hdnormpos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
        have hpositive : 0 < α / 2 * ‖d‖ ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hdnormpos)
        have hle : α / 2 * ‖d‖ ^ 2 ≤ κ s := by simpa [κ] using hq
        exact lt_of_lt_of_le hpositive hle
      have hψzero : ψ 0 = 0 := by simp [ψ, hγ0, hfd0]
      have hgrowth := strictGrowthOfPositiveSecondDerivative (φ := φ) (ψ := ψ) (κ := κ)
        (a := 0) (b := 1) (by norm_num) hφcont hψcont hφderiv hψderiv hκpos hψzero
      simpa [φ, hγ0, hγ1] using hgrowth





@[book_ref "oc-u2-ex-quadratic"]
theorem quadraticGlobalCertificate (x : ℝ) :
    3 ≤ 3 + (x - 2) ^ 2 ∧ (3 + (x - 2) ^ 2 = 3 ↔ x = 2) := by
  constructor
  · nlinarith [sq_nonneg (x - 2)]
  · constructor
    · intro h
      nlinarith [sq_nonneg (x - 2)]
    · intro h
      rw [h]
      norm_num

@[book_ref "oc-u2-ex-local-global"]
def cubicObjective (x : ℝ) : ℝ := x ^ 3 - 3 * x

@[book_ref "oc-u2-ex-local-global"]
theorem cubicHasGlobalMinimumOnClosedInterval (x : ℝ)
    (hx : x ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2)) :
    cubicObjective 1 ≤ cubicObjective x := by
  have hfactor : x ^ 3 - 3 * x + 2 = (x - 1) ^ 2 * (x + 2) := by ring
  have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
  have hright : 0 ≤ x + 2 := by linarith [hx.1]
  have hprod : 0 ≤ (x - 1) ^ 2 * (x + 2) := mul_nonneg hsq hright
  dsimp [cubicObjective]
  nlinarith

@[book_ref "oc-u2-ex-boundary"]
theorem boundaryLinearObjectiveIsMinimizedAtWall :
    GlobalMinimizer {x : ℝ | 0 ≤ x} (fun x => x) 0 ∧ deriv (fun x : ℝ => x) 0 = 1 := by
  constructor
  · change 0 ∈ {x : ℝ | 0 ≤ x} ∧ ∀ y ∈ {x : ℝ | 0 ≤ x}, 0 ≤ y
    exact ⟨by norm_num, fun _ hy => hy⟩
  · simp

@[book_ref "oc-u2-exer-tangent"]
def NonnegativeQuadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

@[book_ref "oc-u2-exer-tangent"]
def CoordinateSum (p : ℝ × ℝ) : ℝ := p.1 + p.2

@[book_ref "oc-u2-exer-tangent"]
theorem coordinateSumMinimizedAtQuadrantCorner :
    GlobalMinimizer NonnegativeQuadrant CoordinateSum (0, 0) := by
  change (0, 0) ∈ NonnegativeQuadrant ∧
    ∀ p, p ∈ NonnegativeQuadrant → CoordinateSum (0, 0) ≤ CoordinateSum p
  constructor
  · simp [NonnegativeQuadrant]
  · intro p hp
    dsimp [CoordinateSum]
    simpa using add_nonneg hp.1 hp.2

@[book_ref "oc-u2-ex-disk-curvature"]
def ParabolaEpigraph : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ p.2}

@[book_ref "oc-u2-ex-disk-curvature"]
noncomputable def CurvatureExampleObjective (p : ℝ × ℝ) : ℝ := p.2 - (1 / 2 : ℝ) * p.1 ^ 2

@[book_ref "oc-u2-ex-disk-curvature"]
theorem curvedConstraintHasStrictGlobalMinimum (p : ℝ × ℝ)
    (hp : p ∈ ParabolaEpigraph) (hp0 : p ≠ (0, 0)) :
    0 < CurvatureExampleObjective p := by
  have hconstraint : p.1 ^ 2 ≤ p.2 := hp
  have hcoord : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    have hzero : p.1 = 0 ∧ p.2 = 0 := by simpa using h
    exact hp0 (Prod.ext hzero.1 hzero.2)
  rcases hcoord with hx | hy
  · have hpos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hx
    dsimp [CurvatureExampleObjective]
    nlinarith [hconstraint]
  · have hyge : 0 ≤ p.2 := le_trans (sq_nonneg p.1) hconstraint
    have hypos : 0 < p.2 := lt_of_le_of_ne hyge (Ne.symm hy)
    dsimp [CurvatureExampleObjective]
    nlinarith [sq_nonneg p.1]

@[book_ref "oc-u2-ex-saddles"]
def saddleObjective (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2 ^ 2

@[book_ref "oc-u2-exer-saddle"]
theorem saddleExerciseAxisExpansion (t : ℝ) (ht : t ≠ 0) :
    saddleObjective (t, 0) = t ^ 2 ∧ saddleObjective (0, t) = -t ^ 2 ∧
      0 < saddleObjective (t, 0) ∧ saddleObjective (0, t) < 0 := by
  constructor
  · simp [saddleObjective]
  constructor
  · simp [saddleObjective]
  constructor <;> simp [saddleObjective, sq_pos_of_ne_zero ht]

@[book_ref "oc-u2-ex-saddles"]
theorem saddleValuesOnAxes (t : ℝ) (ht : t ≠ 0) :
    0 < saddleObjective (t, 0) ∧ saddleObjective (0, t) < 0 := by
  constructor <;> simp [saddleObjective, sq_pos_of_ne_zero ht]

@[book_ref "oc-u2-ex-saddles"]
def semidefinitePlusObjective (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 4

@[book_ref "oc-u2-ex-saddles"]
def semidefiniteMinusObjective (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2 ^ 4

@[book_ref "oc-u2-ex-saddles"]
theorem semidefinitePlusHasStrictGlobalMinimumAwayFromOrigin (p : ℝ × ℝ)
    (hp : p ≠ (0, 0)) : 0 < semidefinitePlusObjective p := by
  have hcoord : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    have hzero : p.1 = 0 ∧ p.2 = 0 := by simpa using h
    exact hp (Prod.ext hzero.1 hzero.2)
  rcases hcoord with h | h
  · have hpos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero h
    have hnonneg : 0 ≤ p.2 ^ 4 := by positivity
    simp [semidefinitePlusObjective]
    nlinarith [hpos, hnonneg]
  · have hsq : 0 < p.2 ^ 2 := sq_pos_of_ne_zero h
    have hpos : 0 < (p.2 ^ 2) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hsq)
    have hnonneg : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
    simp [semidefinitePlusObjective]
    nlinarith [hpos, hnonneg]

@[book_ref "oc-u2-ex-saddles"]
theorem semidefiniteMinusHasNegativeValues (t : ℝ) (ht : t ≠ 0) :
    semidefiniteMinusObjective (0, t) < 0 := by
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hpos : 0 < (t ^ 2) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hsq)
  simp [semidefiniteMinusObjective]
  nlinarith [hpos]

@[book_ref "oc-u2-exer-quartic"]
theorem quarticDerivative (x : ℝ) :
    deriv (fun y : ℝ => y ^ 4 - 2 * y ^ 2) x = 4 * x * (x ^ 2 - 1) := by
  change deriv ((fun y : ℝ => y ^ 4) - (fun y => 2 * y ^ 2)) x = _
  rw [deriv_sub (by fun_prop) (by fun_prop), deriv_pow_field 4,
    deriv_const_mul_field 2, deriv_pow_field 2]
  ring

@[book_ref "oc-u2-exer-quartic"]
theorem quarticStationaryPoints (x : ℝ) :
    deriv (fun y : ℝ => y ^ 4 - 2 * y ^ 2) x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [quarticDerivative]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · have hx : x = 0 := by nlinarith [h]
      exact Or.inl hx
    · have hfac : (x - 1) * (x + 1) = 0 := by nlinarith [h]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

@[book_ref "oc-u2-exer-quartic"]
theorem quarticGlobalMinimum (x : ℝ) :
    -1 ≤ x ^ 4 - 2 * x ^ 2 ∧
      (x ^ 4 - 2 * x ^ 2 = -1 ↔ x = 1 ∨ x = -1) := by
  constructor
  · nlinarith [sq_nonneg (x ^ 2 - 1)]
  · constructor
    · intro h
      have hfac : (x - 1) * (x + 1) = 0 := by nlinarith [h]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num

end Optimization.Optimality
