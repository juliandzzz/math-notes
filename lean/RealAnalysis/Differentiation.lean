module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.Differentiation

open Set Filter
open scoped Topology

/-! # Differentiation and Taylor's theorem -/

/-- The derivative at `a` is the limit of secant slopes, with `a` excluded from the filter. -/
@[book_ref "ra-u03-def-derivative"]
def DerivativeLimit (f : ℝ → ℝ) (a d : ℝ) : Prop :=
  Tendsto (slope f a) (𝓝[≠] a) (𝓝 d)

theorem derivativeLimit_iff_hasDerivAt (f : ℝ → ℝ) (a d : ℝ) :
    DerivativeLimit f a d ↔ HasDerivAt f d a := by
  simpa [DerivativeLimit] using (hasDerivAt_iff_tendsto_slope (f := f) (f' := d) (x := a)).symm

/-- The sum, product, chain, and quotient rules for real derivatives. -/
@[book_ref "ra-u03-thm-derivative-rules"]
theorem elementary_derivative_rules {f g : ℝ → ℝ} {a f' g' : ℝ}
    (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) :
    HasDerivAt (fun x => f x + g x) (f' + g') a ∧
    HasDerivAt (fun x => f x * g x) (f' * g a + f a * g') a ∧
    (HasDerivAt g g' (f a) → HasDerivAt (g ∘ f) (g' * f') a) ∧
    (g a ≠ 0 → HasDerivAt (f / g) ((f' * g a - f a * g') / g a ^ 2) a) := by
  refine ⟨hf.add hg, hf.mul hg, ?_, ?_⟩
  · intro hcomp
    simpa [mul_comm] using hcomp.comp a hf
  · intro hga
    exact hf.div hg hga

/-- Differentiability at a point implies continuity there. -/
@[book_ref "ra-u03-prop-diff-cont"]
theorem differentiableAt_implies_continuousAt {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) : ContinuousAt f a := hf.continuousAt

/-- The absolute-value function is continuous but not differentiable at the origin. -/
@[book_ref "ra-u03-ex-absolute"]
theorem absolute_value_continuous_not_differentiable :
    ContinuousAt (abs : ℝ → ℝ) 0 ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨continuous_abs.continuousAt, not_differentiableAt_abs_zero⟩

/-- Rolle's theorem on a closed real interval. -/
@[book_ref "ra-u03-thm-rolle"]
theorem rolle_theorem {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (heq : f a = f b)
    (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, DifferentiableAt ℝ f c ∧ deriv f c = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hab hcont heq (fun x hx =>
    ((hdiff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt)
  exact ⟨c, hc, (hdiff c hc).differentiableAt (isOpen_Ioo.mem_nhds hc), hzero⟩

/-- The mean-value theorem on a closed real interval. -/
@[book_ref "ra-u03-thm-mvt"]
theorem mean_value_theorem {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  exact exists_hasDerivAt_eq_slope f (fun x => deriv f x) hab hcont
    (fun x hx => ((hdiff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt)

/-- Derivative bounds control increments and a nonnegative derivative implies monotonicity. -/
@[book_ref "ra-u03-cor-mvt"]
theorem derivative_bounds_control_increments {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ x ∈ Ioo a b, |deriv f x| ≤ M)
    (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ deriv f x) :
    |f b - f a| ≤ M * (b - a) ∧ MonotoneOn f (Icc a b) := by
  obtain ⟨c, hc, hsec⟩ := exists_deriv_eq_slope f hab hcont hdiff
  have hquot : |(f b - f a) / (b - a)| ≤ M := by simpa [hsec] using hbound c hc
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfactor : f b - f a = ((f b - f a) / (b - a)) * (b - a) := by
    field_simp [ne_of_gt hba]
  have hfirst : |f b - f a| ≤ M * (b - a) := by
    calc
      |f b - f a| = |(f b - f a) / (b - a) * (b - a)| := congrArg abs hfactor
      _ = |(f b - f a) / (b - a)| * (b - a) := by rw [abs_mul, abs_of_pos hba]
      _ ≤ M * (b - a) := mul_le_mul_of_nonneg_right hquot (le_of_lt hba)
  refine ⟨hfirst, ?_⟩
  intro x hx y hy hxy
  by_cases hEq : x = y
  · simp [hEq]
  · have hlt : x < y := lt_of_le_of_ne hxy hEq
    have hcontxy : ContinuousOn f (Icc x y) := hcont.mono (Icc_subset_Icc hx.1 hy.2)
    have hdiffxy : DifferentiableOn ℝ f (Ioo x y) := by
      intro z hz
      have hzab : z ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
      exact ((hdiff z hzab).differentiableAt (isOpen_Ioo.mem_nhds hzab)).differentiableWithinAt
    obtain ⟨z, hz, hzSlope⟩ := exists_deriv_eq_slope f hlt hcontxy hdiffxy
    have hzab : z ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    have hznonneg := hnonneg z hzab
    have hprod : 0 ≤ deriv f z * (y - x) := mul_nonneg hznonneg (sub_nonneg.mpr hxy)
    have hdiffval : f y - f x = deriv f z * (y - x) := by
      rw [hzSlope]
      field_simp [ne_of_gt (sub_pos.mpr hlt)]
    linarith

/-- The exponential is Lipschitz on bounded intervals, but is not globally Lipschitz. -/
@[book_ref "ra-u03-ex-exp"]
theorem exponential_lipschitz_estimate (R : ℝ) :
    (∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      ‖Real.exp y - Real.exp x‖ ≤ Real.exp R * ‖y - x‖) ∧
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      ‖Real.exp y - Real.exp x‖ ≤ C * ‖y - x‖ := by
  have hdiff : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ Real.exp x :=
    fun x _ => (Real.hasDerivAt_exp x).differentiableAt
  have hbound : ∀ x ∈ Icc (-R) R, ‖deriv Real.exp x‖ ≤ Real.exp R := by
    intro x hx
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    exact (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound hx hy
  · rintro ⟨C, hC, hLip⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hnorm : ‖deriv Real.exp (n : ℝ)‖ ≤ C := by
      apply norm_deriv_le_of_lip' hC
      filter_upwards with y
      simpa [norm_sub_rev] using hLip y n
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hnorm
    have hgrowth := Real.add_one_le_exp (n : ℝ)
    have hnexp : (n : ℝ) ≤ Real.exp n := by linarith
    exact (not_le_of_gt hn) (le_trans hnexp hnorm)

/-- The mean-value inequality for a differentiable map on a convex segment in an open domain. -/
@[book_ref "ra-u03-thm-mv-ineq"]
theorem multivariable_mean_value_inequality
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a b : E} {M : ℝ}
    (hopen : IsOpen U) (hdiff : DifferentiableOn ℝ f U)
    (hsegment : segment ℝ a b ⊆ U)
    (hbound : ∀ x ∈ segment ℝ a b, ‖fderiv ℝ f x‖ ≤ M) :
    ‖f b - f a‖ ≤ M * ‖b - a‖ := by
  have hconvex : Convex ℝ (segment ℝ a b) := convex_segment a b
  have hdiffSegment : ∀ x ∈ segment ℝ a b, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hdiff x (hsegment hx)).differentiableAt (hopen.mem_nhds (hsegment hx))
  exact hconvex.norm_image_sub_le_of_norm_fderiv_le hdiffSegment hbound
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

/-- If the derivative vanishes on a connected open set, the map is constant there. -/
@[book_ref "ra-u03-thm-mv-ineq"]
theorem zero_fderiv_on_connected_open_is_constant
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (hopen : IsOpen U) (hconnected : IsConnected U)
    (hdiff : DifferentiableOn ℝ f U) (hzero : ∀ x ∈ U, fderiv ℝ f x = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  exact hopen.is_const_of_fderiv_eq_zero hconnected.isPreconnected hdiff hzero hx hy

/-- Taylor's theorem with a Lagrange remainder, using Mathlib's iterated derivatives. -/
@[book_ref "ra-u03-thm-taylor"]
theorem taylor_lagrange_remainder {f : ℝ → ℝ} {a x : ℝ} {n : ℕ} (hax : a ≠ x)
    (hf : ContDiffOn ℝ n f (uIcc a x))
    (hnext : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a x)) (uIoo a x)) :
    ∃ ξ ∈ uIoo a x,
      f x - taylorWithinEval f n (uIcc a x) a x =
        iteratedDerivWithin (n + 1) f (uIcc a x) ξ * (x - a) ^ (n + 1) / Nat.factorial (n + 1) := by
  exact taylor_mean_remainder_lagrange hax hf hnext

/-- The zero derivative criterion for constancy on a closed interval. -/
@[book_ref "ra-u03-ex-constant"]
theorem derivative_zero_on_interval_implies_constant {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hzero : ∀ x ∈ Ioo a b, deriv f x = 0) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  intro x hx y hy
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hle : x ≤ y
    · have hlt : x < y := lt_of_le_of_ne hle hxy
      have hcontxy : ContinuousOn f (Icc x y) := hcont.mono (Icc_subset_Icc hx.1 hy.2)
      have hdiffxy : DifferentiableOn ℝ f (Ioo x y) := by
        intro z hz
        have hzab : z ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
        exact ((hdiff z hzab).differentiableAt (isOpen_Ioo.mem_nhds hzab)).differentiableWithinAt
      obtain ⟨z, hz, hzSlope⟩ := exists_deriv_eq_slope f hlt hcontxy hdiffxy
      have hz0 := hzero z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
      have hquot : (f y - f x) / (y - x) = 0 := by rw [← hzSlope, hz0]
      have hdiff0 : f y - f x = 0 := by
        have hden : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        field_simp [hden] at hquot
        simpa using hquot
      linarith
    · have hlt : y < x := lt_of_not_ge hle
      have hcontyx : ContinuousOn f (Icc y x) := hcont.mono (Icc_subset_Icc hy.1 hx.2)
      have hdiffyx : DifferentiableOn ℝ f (Ioo y x) := by
        intro z hz
        have hzab : z ∈ Ioo a b := ⟨lt_of_le_of_lt hy.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩
        exact ((hdiff z hzab).differentiableAt (isOpen_Ioo.mem_nhds hzab)).differentiableWithinAt
      obtain ⟨z, hz, hzSlope⟩ := exists_deriv_eq_slope f hlt hcontyx hdiffyx
      have hz0 := hzero z ⟨lt_of_le_of_lt hy.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩
      have hquot : (f x - f y) / (x - y) = 0 := by rw [← hzSlope, hz0]
      have hdiff0 : f x - f y = 0 := by
        have hden : x - y ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        field_simp [hden] at hquot
        simpa using hquot
      linarith

/-- Differentiability gives the secant-slope limit in the quotient definition. -/
@[book_ref "ra-u03-ex-limit"]
theorem derivative_definition_limit {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a) :
    DerivativeLimit f a d := (derivativeLimit_iff_hasDerivAt f a d).2 hf

/-- Fréchet differentiability at a point, expressed by a first-order linear approximation. -/
@[book_ref "ra-u03-def-frechet"]
def FrechetDifferentiableAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) : Prop :=
  ∃ L : E →L[ℝ] F, HasFDerivAt f L a

/-- The `j`th partial derivative of coordinate `i`, defined as the derivative along the `j`th axis. -/
@[book_ref "ra-u03-def-frechet"]
noncomputable def PartialDerivative {n m : ℕ}
    (f : (Fin n → ℝ) → Fin m → ℝ) (a : Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  deriv (fun t : ℝ => f (Function.update a j t) i) (a j)

/-- The Jacobian is the matrix of the coordinate partial derivatives. -/
@[book_ref "ra-u03-def-frechet"]
noncomputable def JacobianMatrix {n m : ℕ}
    (f : (Fin n → ℝ) → Fin m → ℝ) (a : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => PartialDerivative f a i j

/-- The gradient is the row of partial derivatives of a scalar-valued function. -/
@[book_ref "ra-u03-def-frechet"]
noncomputable def Gradient {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun j => deriv (fun t : ℝ => f (Function.update a j t)) (a j)

/-- The textbook's `C¹` condition: an everywhere Fréchet derivative varying continuously. -/
@[book_ref "ra-u03-def-frechet"]
noncomputable def FrechetC1On {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  (∀ x ∈ U, ∃ L : E →L[ℝ] F, HasFDerivAt f L x) ∧ ContinuousOn (fderiv ℝ f) U

/-- Higher `C^k` regularity is represented by the standard iterated Fréchet-derivative predicate. -/
@[book_ref "ra-u03-def-frechet"]
def FrechetCkOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ k f U

theorem frechet_derivative_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E}
    {L₁ L₂ : E →L[ℝ] F} (h₁ : HasFDerivAt f L₁ a) (h₂ : HasFDerivAt f L₂ a) : L₁ = L₂ :=
  h₁.unique h₂

/-- The multivariable chain rule for Fréchet derivatives. -/
@[book_ref "ra-u03-thm-chain-rule"]
theorem multivariable_chain_rule {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {a : E} {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (hf : HasFDerivAt f A a) (hg : HasFDerivAt g B (f a)) :
    HasFDerivAt (g ∘ f) (B.comp A) a := hg.comp a hf

/-- The purported zero directional limit in Exercise 198 is false: on the diagonal it tends to 1. -/
noncomputable def directionalCounterexample (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 ^ 2 * p.2 / (p.1 ^ 4 + p.2 ^ 2)

theorem directionalCounterexample_diagonal_limit :
    Tendsto (fun t : ℝ => directionalCounterexample (t, t) / t) (𝓝[≠] 0) (𝓝 1) := by
  have heq : (fun t : ℝ => directionalCounterexample (t, t) / t) =ᶠ[𝓝[≠] 0]
      (fun t => 1 / (t ^ 2 + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    dsimp [directionalCounterexample]
    simp [ht0]
    field_simp [ht0]
  have hcont : ContinuousAt (fun t : ℝ => 1 / (t ^ 2 + 1)) 0 := by
    have hden : ContinuousAt (fun t : ℝ => t ^ 2 + 1) 0 := by fun_prop
    have hden0 : (fun t : ℝ => t ^ 2 + 1) 0 ≠ 0 := by norm_num
    have hnum : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0 := continuousAt_const
    simpa using hnum.div₀ hden hden0
  have htend : Tendsto (fun t : ℝ => 1 / (t ^ 2 + 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq.symm

noncomputable def directionalValue (v : ℝ × ℝ) : ℝ :=
  if v.2 = 0 then 0 else v.1 ^ 2 / v.2

theorem directionalCounterexample_directional_limit (v : ℝ × ℝ) :
    Tendsto (fun t : ℝ => directionalCounterexample (t * v.1, t * v.2) / t)
      (𝓝[≠] 0) (𝓝 (directionalValue v)) := by
  by_cases hv : v.2 = 0
  · have heq : (fun t : ℝ => directionalCounterexample (t * v.1, t * v.2) / t)
        =ᶠ[𝓝[≠] 0] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp [directionalCounterexample, hv, ht0]
    simpa [directionalValue, hv] using
      (tendsto_congr' heq).2 (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))
  · let q : ℝ → ℝ := fun t => v.1 ^ 2 * v.2 / (t ^ 2 * v.1 ^ 4 + v.2 ^ 2)
    have heq : (fun t : ℝ => directionalCounterexample (t * v.1, t * v.2) / t)
        =ᶠ[𝓝[≠] 0] q := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have hty : t * v.2 ≠ 0 := mul_ne_zero ht0 hv
      have hp : (t * v.1, t * v.2) ≠ (0, 0) := by
        intro hp
        exact hty (by simpa using congrArg Prod.snd hp)
      have hden : (t * v.1) ^ 4 + (t * v.2) ^ 2 ≠ 0 := by positivity
      simp only [directionalCounterexample, hp, ↓reduceIte]
      dsimp [q]
      field_simp [ht0, hden]
    have hden : ContinuousAt (fun t : ℝ => t ^ 2 * v.1 ^ 4 + v.2 ^ 2) 0 := by fun_prop
    have hden0 : (fun t : ℝ => t ^ 2 * v.1 ^ 4 + v.2 ^ 2) 0 ≠ 0 := by
      simpa using pow_ne_zero 2 hv
    have hnum : ContinuousAt (fun _ : ℝ => (v.1 ^ 2 * v.2 : ℝ)) 0 := continuousAt_const
    have hcont : ContinuousAt q 0 := by
      simpa [q] using hnum.div₀ hden hden0
    have hval : q 0 = directionalValue v := by
      simp [q, directionalValue, hv]
      field_simp [hv]
    have hq : Tendsto q (𝓝[≠] 0) (𝓝 (directionalValue v)) := by
      have hq0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
      rw [hval] at hq0
      exact hq0
    exact (tendsto_congr' heq).2 hq

theorem directionalValue_not_additive :
    directionalValue ((1, 0) + (0, 1)) ≠ directionalValue (1, 0) + directionalValue (0, 1) := by
  norm_num [directionalValue]

theorem directionalCounterexample_discontinuous :
    ¬ ContinuousAt directionalCounterexample (0, 0) := by
  intro hcont
  have hcurve : ContinuousAt (fun t : ℝ => (t, t ^ 2)) 0 := by fun_prop
  have hcurve_tendsto : Tendsto (fun t : ℝ => (t, t ^ 2)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
    by simpa using hcurve.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have heq : (fun t : ℝ => directionalCounterexample (t, t ^ 2))
      =ᶠ[𝓝[≠] 0] (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hp : (t, t ^ 2) ≠ (0, 0) := by
      intro hp
      exact ht0 (by simpa using congrArg Prod.fst hp)
    simp [directionalCounterexample, hp]
    field_simp [ht0]
    norm_num
  have hcontinuousLimit :
      Tendsto (fun t : ℝ => directionalCounterexample (t, t ^ 2)) (𝓝[≠] 0) (𝓝 0) :=
    by simpa [Function.comp_def, directionalCounterexample] using hcont.tendsto.comp hcurve_tendsto
  have hcurveLimit :
      Tendsto (fun t : ℝ => directionalCounterexample (t, t ^ 2)) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  have hfalse := tendsto_nhds_unique hcurveLimit hcontinuousLimit
  norm_num at hfalse

theorem directionalCounterexample_not_frechet_differentiable :
    ¬ FrechetDifferentiableAt directionalCounterexample (0, 0) := by
  rintro ⟨L, hL⟩
  exact directionalCounterexample_discontinuous hL.continuousAt

@[book_ref "ra-u03-ex-multivar-diff"]
theorem directional_derivatives_without_frechet_differentiability :
    (∀ v : ℝ × ℝ, Tendsto (fun t : ℝ => directionalCounterexample (t * v.1, t * v.2) / t)
      (𝓝[≠] 0) (𝓝 (directionalValue v))) ∧
    directionalValue ((1, 0) + (0, 1)) ≠ directionalValue (1, 0) + directionalValue (0, 1) ∧
    ¬ ContinuousAt directionalCounterexample (0, 0) ∧
    ¬ FrechetDifferentiableAt directionalCounterexample (0, 0) := by
  exact ⟨directionalCounterexample_directional_limit, directionalValue_not_additive,
    directionalCounterexample_discontinuous, directionalCounterexample_not_frechet_differentiable⟩

noncomputable def upperCircleBranch (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

noncomputable def lowerCircleBranch (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

private theorem unit_circle_radicand_pos {x : ℝ} (hx : x ∈ Ioo (-1) 1) : 0 < 1 - x ^ 2 := by
  have hleft : 0 < 1 + x := by linarith [hx.1]
  have hright : 0 < 1 - x := sub_pos.mpr hx.2
  have hprod := mul_pos hleft hright
  nlinarith

private theorem upper_circle_branch_contDiff :
    ContDiffOn ℝ 1 upperCircleBranch (Ioo (-1) 1) := by
  intro x hx
  have hinner : ContDiffAt ℝ 1 (fun t : ℝ => 1 - t ^ 2) x := by fun_prop
  have hpos := unit_circle_radicand_pos hx
  have hsmooth : ContDiffAt ℝ 1 (fun t : ℝ => Real.sqrt (1 - t ^ 2)) x :=
    hinner.sqrt (ne_of_gt hpos)
  change ContDiffWithinAt ℝ 1 (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Ioo (-1) 1) x
  exact hsmooth.contDiffWithinAt

private theorem lower_circle_branch_contDiff :
    ContDiffOn ℝ 1 lowerCircleBranch (Ioo (-1) 1) := by
  intro y hy
  have hinner : ContDiffAt ℝ 1 (fun t : ℝ => 1 - t ^ 2) y := by fun_prop
  have hpos := unit_circle_radicand_pos hy
  have hsmooth : ContDiffAt ℝ 1 (fun t : ℝ => Real.sqrt (1 - t ^ 2)) y :=
    hinner.sqrt (ne_of_gt hpos)
  change ContDiffWithinAt ℝ 1 (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Ioo (-1) 1) y
  exact hsmooth.contDiffWithinAt

private theorem upper_circle_branch_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt upperCircleBranch (-x / upperCircleBranch x) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hone : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    convert hone.sub hpow using 1
    ring
  have hpos := unit_circle_radicand_pos hx
  have hsqrt := hinner.sqrt (ne_of_gt hpos)
  change HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
    (-x / Real.sqrt (1 - x ^ 2)) x
  convert hsqrt using 1
  field_simp [ne_of_gt (Real.sqrt_pos.2 hpos)]

private theorem lower_circle_branch_hasDerivAt {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt lowerCircleBranch (-y / lowerCircleBranch y) y := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y)
  have hone : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y := hasDerivAt_const y 1
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * y) y := by
    convert hone.sub hpow using 1
    ring
  have hpos := unit_circle_radicand_pos hy
  have hsqrt := hinner.sqrt (ne_of_gt hpos)
  change HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
    (-y / Real.sqrt (1 - y ^ 2)) y
  convert hsqrt using 1
  field_simp [ne_of_gt (Real.sqrt_pos.2 hpos)]

private theorem upper_circle_branch_on_circle {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    x ^ 2 + (upperCircleBranch x) ^ 2 = 1 := by
  rw [upperCircleBranch, Real.sq_sqrt (le_of_lt (unit_circle_radicand_pos hx))]
  ring

private theorem lower_circle_branch_on_circle {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    (lowerCircleBranch y) ^ 2 + y ^ 2 = 1 := by
  rw [lowerCircleBranch, Real.sq_sqrt (le_of_lt (unit_circle_radicand_pos hy))]
  ring

private theorem upper_circle_branch_unique {x y : ℝ} (hx : x ∈ Ioo (-1) 1)
    (hy : 0 < y) (heq : x ^ 2 + y ^ 2 = 1) : y = upperCircleBranch x := by
  have hpos := unit_circle_radicand_pos hx
  have hsq : y ^ 2 = (upperCircleBranch x) ^ 2 := by
    rw [upperCircleBranch, Real.sq_sqrt hpos.le]
    linarith
  have hroot : 0 < upperCircleBranch x := by
    rw [upperCircleBranch]
    exact Real.sqrt_pos.2 hpos
  nlinarith

private theorem lower_circle_branch_unique {x y : ℝ} (hy : y ∈ Ioo (-1) 1)
    (hx : 0 < x) (heq : x ^ 2 + y ^ 2 = 1) : x = lowerCircleBranch y := by
  have hpos := unit_circle_radicand_pos hy
  have hsq : x ^ 2 = (lowerCircleBranch y) ^ 2 := by
    rw [lowerCircleBranch, Real.sq_sqrt hpos.le]
    linarith
  have hroot : 0 < lowerCircleBranch y := by
    rw [lowerCircleBranch]
    exact Real.sqrt_pos.2 hpos
  nlinarith

@[book_ref "ra-u03-ex-ift-circle"]
theorem implicit_solution_on_unit_circle :
    ContDiffOn ℝ 1 upperCircleBranch (Ioo (-1) 1) ∧
    ContDiffOn ℝ 1 lowerCircleBranch (Ioo (-1) 1) ∧
    (∀ x ∈ Ioo (-1) 1, x ^ 2 + (upperCircleBranch x) ^ 2 = 1) ∧
    (∀ y ∈ Ioo (-1) 1, (lowerCircleBranch y) ^ 2 + y ^ 2 = 1) ∧
    (∀ x ∈ Ioo (-1) 1, ∀ y, 0 < y → x ^ 2 + y ^ 2 = 1 → y = upperCircleBranch x) ∧
    (∀ y ∈ Ioo (-1) 1, ∀ x, 0 < x → x ^ 2 + y ^ 2 = 1 → x = lowerCircleBranch y) ∧
    HasDerivAt upperCircleBranch 0 0 ∧ HasDerivAt lowerCircleBranch 0 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  refine ⟨upper_circle_branch_contDiff, lower_circle_branch_contDiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => upper_circle_branch_on_circle hx
  · exact fun y hy => lower_circle_branch_on_circle hy
  · intro x hx y hy heq
    exact upper_circle_branch_unique hx hy heq
  · intro y hy x hx heq
    exact lower_circle_branch_unique hy hx heq
  · have h := upper_circle_branch_hasDerivAt hzero
    simpa [upperCircleBranch] using h
  · have h := lower_circle_branch_hasDerivAt hzero
    simpa [lowerCircleBranch] using h


set_option synthInstance.maxHeartbeats 100000 in
private theorem continuousLinearMap_inverse_perturbation_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {A₀ A : E →L[ℝ] E} (hA₀ : IsUnit A₀) :
    (‖A - A₀‖ < 1 / (2 * ‖Ring.inverse A₀‖) → IsUnit A) ∧
    (‖A - A₀‖ < 1 / ‖Ring.inverse A₀‖ → IsUnit A) ∧
    (‖A - A₀‖ ≤ 1 / (2 * ‖Ring.inverse A₀‖) →
      IsUnit A ∧
        ‖Ring.inverse A‖ ≤ 2 * ‖Ring.inverse A₀‖ ∧
        ‖Ring.inverse A - Ring.inverse A₀‖ ≤ 2 * ‖Ring.inverse A₀‖ ^ 2 * ‖A - A₀‖) := by
  let u₀ : (E →L[ℝ] E)ˣ := hA₀.unit
  have hu₀ : (u₀ : E →L[ℝ] E) = A₀ := hA₀.unit_spec
  have h₀inv : Ring.inverse A₀ = ((u₀⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by
    rw [← hu₀]
    simpa using (Ring.inverse_unit u₀)
  have hNpos : 0 < ‖Ring.inverse A₀‖ := by
    rw [h₀inv]
    exact Units.norm_pos u₀⁻¹
  have hmul₀ : A₀ * Ring.inverse A₀ = 1 := by
    calc
      A₀ * Ring.inverse A₀ = (u₀ : E →L[ℝ] E) * ((u₀⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by rw [h₀inv, ← hu₀]
      _ = 1 := by simp
  let B : E →L[ℝ] E := Ring.inverse A₀ * (A₀ - A)
  have hBnorm : ‖B‖ ≤ ‖Ring.inverse A₀‖ * ‖A - A₀‖ := by
    dsimp [B]
    calc
      ‖Ring.inverse A₀ * (A₀ - A)‖ ≤ ‖Ring.inverse A₀‖ * ‖A₀ - A‖ := norm_mul_le _ _
      _ = ‖Ring.inverse A₀‖ * ‖A - A₀‖ := by congr 1; rw [← norm_neg, neg_sub]
  have hfactor : A = A₀ * (1 - B) := by
    calc
      A = A₀ - (A₀ - A) := by abel
      _ = A₀ - (A₀ * Ring.inverse A₀) * (A₀ - A) := by rw [hmul₀, one_mul]
      _ = A₀ * (1 - B) := by dsimp [B]; noncomm_ring
  have hunit_of_lt : ‖A - A₀‖ < 1 / ‖Ring.inverse A₀‖ → IsUnit A := by
    intro hdist
    have hBlt : ‖B‖ < 1 := by
      calc
        ‖B‖ ≤ ‖Ring.inverse A₀‖ * ‖A - A₀‖ := hBnorm
        _ < ‖Ring.inverse A₀‖ * (1 / ‖Ring.inverse A₀‖) := mul_lt_mul_of_pos_left hdist hNpos
        _ = 1 := by field_simp
    refine ⟨u₀ * Units.oneSub B hBlt, ?_⟩
    calc
      ↑(u₀ * Units.oneSub B hBlt) = A₀ * (1 - B) := by simp [h₀inv, hu₀]
      _ = A := hfactor.symm
  refine ⟨?_, hunit_of_lt, ?_⟩
  · intro hdist
    have hhalf : 1 / (2 * ‖Ring.inverse A₀‖) < 1 / ‖Ring.inverse A₀‖ := by
      field_simp
      nlinarith [hNpos]
    exact hunit_of_lt (hdist.trans hhalf)
  · intro hdist
    have hBhalf : ‖B‖ ≤ 1 / 2 := by
      calc
        ‖B‖ ≤ ‖Ring.inverse A₀‖ * ‖A - A₀‖ := hBnorm
        _ ≤ ‖Ring.inverse A₀‖ * (1 / (2 * ‖Ring.inverse A₀‖)) := mul_le_mul_of_nonneg_left hdist hNpos.le
        _ = 1 / 2 := by field_simp
    have hBlt : ‖B‖ < 1 := lt_of_le_of_lt hBhalf (by norm_num)
    let uB : (E →L[ℝ] E)ˣ := Units.oneSub B hBlt
    let uA : (E →L[ℝ] E)ˣ := u₀ * uB
    have huA : (uA : E →L[ℝ] E) = A := by
      calc
        (uA : E →L[ℝ] E) = A₀ * (1 - B) := by simp [uA, u₀, uB, hA₀.unit_spec]
        _ = A := hfactor.symm
    have hAunit : IsUnit A := ⟨uA, huA⟩
    have hAinvEq : Ring.inverse A = ((uA⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by
      rw [← huA]
      simpa using (Ring.inverse_unit uA)
    have hBseries : ((uB⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = ∑' k : ℕ, B ^ k := by rfl
    have hden : (1 - ‖B‖)⁻¹ ≤ 2 := by
      have hhalf' : (1 / 2 : ℝ) ≤ 1 - ‖B‖ := by linarith
      have hdenpos : 0 < 1 - ‖B‖ := by linarith [norm_nonneg B]
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hdenpos).2
      nlinarith
    have huBinvNorm : ‖((uB⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ ≤ 2 := by
      rw [hBseries]
      calc
        ‖∑' k : ℕ, B ^ k‖ ≤ ‖(1 : E →L[ℝ] E)‖ - 1 + (1 - ‖B‖)⁻¹ :=
          tsum_geometric_le_of_norm_lt_one B hBlt
        _ ≤ 2 := by rw [norm_one]; linarith
    have hAinvNorm : ‖Ring.inverse A‖ ≤ 2 * ‖Ring.inverse A₀‖ := by
      calc
        ‖Ring.inverse A‖ = ‖((uB⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
            ((u₀⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ := by
          rw [hAinvEq]
          simp [uA, u₀, uB, mul_inv_rev]
        _ ≤ ‖((uB⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ *
            ‖((u₀⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ := norm_mul_le _ _
        _ ≤ 2 * ‖Ring.inverse A₀‖ := by
          rw [← h₀inv]
          exact mul_le_mul_of_nonneg_right huBinvNorm (norm_nonneg _)
    have hmulA : Ring.inverse A * A = 1 := by
      calc
        Ring.inverse A * A = ((uA⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * (uA : E →L[ℝ] E) := by rw [hAinvEq, ← huA]
        _ = 1 := by simp
    have hdiffId : Ring.inverse A - Ring.inverse A₀ = Ring.inverse A * (A₀ - A) * Ring.inverse A₀ := by
      symm
      calc
        Ring.inverse A * (A₀ - A) * Ring.inverse A₀ = (Ring.inverse A * A₀ - Ring.inverse A * A) * Ring.inverse A₀ := by rw [mul_sub]
        _ = Ring.inverse A * (A₀ * Ring.inverse A₀) - (Ring.inverse A * A) * Ring.inverse A₀ := by noncomm_ring
        _ = Ring.inverse A - Ring.inverse A₀ := by rw [hmul₀, hmulA]; simp
    have hsubnorm : ‖A₀ - A‖ = ‖A - A₀‖ := by rw [← norm_neg, neg_sub]
    have hAinvDiffNorm : ‖Ring.inverse A - Ring.inverse A₀‖ ≤ 2 * ‖Ring.inverse A₀‖ ^ 2 * ‖A - A₀‖ := by
      rw [hdiffId]
      calc
        ‖Ring.inverse A * (A₀ - A) * Ring.inverse A₀‖ ≤ ‖Ring.inverse A * (A₀ - A)‖ * ‖Ring.inverse A₀‖ := norm_mul_le _ _
        _ ≤ (‖Ring.inverse A‖ * ‖A₀ - A‖) * ‖Ring.inverse A₀‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (2 * ‖Ring.inverse A₀‖) * ‖A - A₀‖ * ‖Ring.inverse A₀‖ := by rw [hsubnorm]; gcongr
        _ = 2 * ‖Ring.inverse A₀‖ ^ 2 * ‖A - A₀‖ := by ring
    exact ⟨hAunit, hAinvNorm, hAinvDiffNorm⟩

set_option synthInstance.maxHeartbeats 100000
/-- Openness and quantitative continuity of inversion, with matrices represented by
continuous linear maps on Euclidean space and the Euclidean induced operator norm. -/
@[book_ref "ra-u03-lem-gl-open"]
theorem invertible_matrices_open_and_inverse_continuous {n : ℕ} [NeZero n] :
    (∀ A₀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsUnit A₀ →
      (‖A - A₀‖ < 1 / (2 * ‖Ring.inverse A₀‖) → IsUnit A) ∧
      (‖A - A₀‖ < 1 / ‖Ring.inverse A₀‖ → IsUnit A) ∧
      (‖A - A₀‖ ≤ 1 / (2 * ‖Ring.inverse A₀‖) →
        IsUnit A ∧
          ‖Ring.inverse A‖ ≤ 2 * ‖Ring.inverse A₀‖ ∧
          ‖Ring.inverse A - Ring.inverse A₀‖ ≤ 2 * ‖Ring.inverse A₀‖ ^ 2 * ‖A - A₀‖)) ∧
    IsOpen {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) | IsUnit A} ∧
    ContinuousOn (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => Ring.inverse A)
      {A | IsUnit A} := by
  refine ⟨?_, Units.isOpen, ?_⟩
  · intro A₀ A hA₀
    exact continuousLinearMap_inverse_perturbation_bounds hA₀
  · refine Units.isOpen.continuousOn_iff.mpr ?_
    intro A hA
    have hfun :
        (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => Ring.inverse B) = Ring.inverse := by
      funext B
      rfl
    rw [hfun, ← hA.unit_spec]
    exact NormedRing.inverse_continuousAt hA.unit

private noncomputable def continuousLinearEquivOfIsUnit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (hL : IsUnit L) : E ≃L[ℝ] E := by
  let hbij := (ContinuousLinearMap.isUnit_iff_bijective).mp hL
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

private theorem continuousLinearEquivOfIsUnit_coe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (hL : IsUnit L) :
    (continuousLinearEquivOfIsUnit L hL : E →L[ℝ] E) = L := by
  ext x
  rfl

@[book_ref "ra-u03-thm-ift"]
theorem inverse_function_theorem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} {f : E → E} {a : E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (ha : a ∈ U) {A : E ≃L[ℝ] E}
    (hA : HasFDerivAt f (A : E →L[ℝ] E) a) :
    ∃ V W : Set E, ∃ g : E → E,
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ V ⊆ U ∧ f a ∈ W ∧
      (∀ x ∈ V, f x ∈ W) ∧
      (∀ ⦃x y⦄, x ∈ V → y ∈ V → f x = f y → x = y) ∧
      (∀ y ∈ W, ∃ x ∈ V, f x = y) ∧
      (∀ x ∈ V, g (f x) = x) ∧
      (∀ y ∈ W, g y ∈ V ∧ f (g y) = y) ∧
      ContDiffOn ℝ 1 g W ∧
      (∀ y ∈ W, ∃ A' : E ≃L[ℝ] E,
        (A' : E →L[ℝ] E) = fderiv ℝ f (g y) ∧
        fderiv ℝ g y = (A'.symm : E →L[ℝ] E)) := by
  have hC1a : ContDiffAt ℝ 1 f a := hf.contDiffAt (hU.mem_nhds ha)
  have hAunit : IsUnit (fderiv ℝ f a) := by
    rw [hA.fderiv]
    exact (ContinuousLinearMap.isUnit_iff_bijective).2 A.bijective
  have hderivContOn : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hderivContAt : ContinuousAt (fderiv ℝ f) a :=
    hderivContOn.continuousAt (hU.mem_nhds ha)
  have hgood : {x : E | IsUnit (fderiv ℝ f x)} ∈ 𝓝 a :=
    hderivContAt.preimage_mem_nhds (IsOpen.mem_nhds Units.isOpen hAunit)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let e : OpenPartialHomeomorph E E :=
    hC1a.toOpenPartialHomeomorph f hA (by norm_num)
  have hae : a ∈ e.source :=
    hC1a.mem_toOpenPartialHomeomorph_source hA (by norm_num)
  have heq : (e : E → E) = f := hC1a.toOpenPartialHomeomorph_coe hA (by norm_num)
  let V : Set E := e.source ∩ Metric.ball a r ∩ U
  let W : Set E := e '' V
  let g : E → E := e.symm
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (e.open_source.inter Metric.isOpen_ball).inter hU
  have hVsubSource : V ⊆ e.source := by
    intro x hx
    exact hx.1.1
  have hVsubU : V ⊆ U := by
    intro x hx
    exact hx.2
  have haV : a ∈ V := by
    exact ⟨⟨hae, Metric.mem_ball_self hr⟩, ha⟩
  have hVunit : ∀ x ∈ V, IsUnit (fderiv ℝ f x) := by
    intro x hx
    exact hball hx.1.2
  have hWopen : IsOpen W :=
    e.isOpen_image_of_subset_source hVopen hVsubSource
  have hfaW : f a ∈ W := by
    exact ⟨a, haV, congrFun heq a⟩
  have hWtarget : ∀ y ∈ W, y ∈ e.target := by
    intro y hy
    rcases hy with ⟨x, hx, hxy⟩
    rw [← hxy]
    exact e.map_source (hVsubSource hx)
  have hMaps : ∀ x ∈ V, f x ∈ W := by
    intro x hx
    exact ⟨x, hx, congrFun heq x⟩
  have hInj : ∀ ⦃x y⦄, x ∈ V → y ∈ V → f x = f y → x = y := by
    intro x y hx hy hxy
    apply e.injOn (hVsubSource hx) (hVsubSource hy)
    simpa only [heq] using hxy
  have hSurj : ∀ y ∈ W, ∃ x ∈ V, f x = y := by
    intro y hy
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, by simpa only [heq] using hxy⟩
  have hGleft : ∀ x ∈ V, g (f x) = x := by
    intro x hx
    simpa only [g, heq] using e.left_inv (hVsubSource hx)
  have hGright : ∀ y ∈ W, g y ∈ V ∧ f (g y) = y := by
    intro y hy
    rcases hy with ⟨x, hx, hxy⟩
    have hsymm : e.symm y = x := by
      rw [← hxy]
      exact e.left_inv (hVsubSource hx)
    refine ⟨?_, ?_⟩
    · simpa [g, hsymm] using hx
    · change f (e.symm y) = y
      rw [← heq, hsymm, hxy]
  have hlocal : ∀ y ∈ W, ∃ A' : E ≃L[ℝ] E,
      (A' : E →L[ℝ] E) = fderiv ℝ f (g y) ∧
      ContDiffAt ℝ 1 g y ∧
      fderiv ℝ g y = (A'.symm : E →L[ℝ] E) := by
    intro y hy
    rcases hy with ⟨x, hx, hxy⟩
    have hsymm : e.symm y = x := by
      rw [← hxy]
      exact e.left_inv (hVsubSource hx)
    have hyTarget : y ∈ e.target := by
      rw [← hxy]
      exact e.map_source (hVsubSource hx)
    have hxV : e.symm y ∈ V := by
      rw [hsymm]
      exact hx
    have hxU : e.symm y ∈ U := hVsubU hxV
    have hC1x : ContDiffAt ℝ 1 f (e.symm y) :=
      hf.contDiffAt (hU.mem_nhds hxU)
    have hfx : HasFDerivAt f (fderiv ℝ f (e.symm y)) (e.symm y) :=
      (hC1x.differentiableAt (by norm_num)).hasFDerivAt
    have hUnitx : IsUnit (fderiv ℝ f (e.symm y)) := hVunit _ hxV
    let A' : E ≃L[ℝ] E := continuousLinearEquivOfIsUnit _ hUnitx
    have hA'coe : (A' : E →L[ℝ] E) = fderiv ℝ f (e.symm y) :=
      continuousLinearEquivOfIsUnit_coe _ hUnitx
    have hfxe : HasFDerivAt e (A' : E →L[ℝ] E) (e.symm y) := by
      simpa only [heq, hA'coe] using hfx
    have hC1xe : ContDiffAt ℝ 1 e (e.symm y) := by
      simpa only [heq] using hC1x
    have hC1g : ContDiffAt ℝ 1 g y :=
      e.contDiffAt_symm hyTarget hfxe hC1xe
    have hfg : HasFDerivAt e.symm (A'.symm : E →L[ℝ] E) y :=
      e.hasFDerivAt_symm hyTarget hfxe
    refine ⟨A', ?_, hC1g, ?_⟩
    · simpa [g, hsymm] using hA'coe
    · simpa [g] using hfg.fderiv
  refine ⟨V, W, g, hVopen, hWopen, haV, hVsubU, hfaW, hMaps, hInj, hSurj,
    hGleft, hGright, ?_, ?_⟩
  · intro y hy
    rcases hlocal y hy with ⟨A', hA', hC1g, hfg⟩
    exact hC1g.contDiffWithinAt
  · intro y hy
    rcases hlocal y hy with ⟨A', hA', hC1g, hfg⟩
    exact ⟨A', hA', hfg⟩

private theorem continuousLinearMap_prod_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E × F →L[ℝ] G) (x : E) (y : F) :
    L (x, y) = (L.comp (ContinuousLinearMap.inl ℝ E F)) x +
      (L.comp (ContinuousLinearMap.inr ℝ E F)) y := by
  have hxy : (x, y) = (x, 0) + (0, y) := by ext <;> simp
  rw [hxy, map_add]
  simp [ContinuousLinearMap.comp_apply]

private theorem continuousLinearEquiv_of_prod_fst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : (E × F) ≃L[ℝ] (E × F)) (D : (E × F) →L[ℝ] F)
    (hA : ∀ p, A.toLinearEquiv.toEquiv p = (p.1, D p)) :
    ∃ B : F ≃L[ℝ] F, (B : F →L[ℝ] F) = D.comp (ContinuousLinearMap.inr ℝ E F) := by
  let D₂ : F →L[ℝ] F := D.comp (ContinuousLinearMap.inr ℝ E F)
  have hD₂inj : Function.Injective D₂ := by
    intro x y hxy
    have hx : A.toLinearEquiv.toEquiv (0, x) = (0, D₂ x) := by simpa [D₂] using hA (0, x)
    have hy : A.toLinearEquiv.toEquiv (0, y) = (0, D₂ y) := by simpa [D₂] using hA (0, y)
    have h : A.toLinearEquiv.toEquiv (0, x) = A.toLinearEquiv.toEquiv (0, y) := by rw [hx, hy, hxy]
    exact congrArg Prod.snd (A.toLinearEquiv.toEquiv.injective h)
  have hD₂surj : Function.Surjective D₂ := by
    intro y
    let p : E × F := A.toLinearEquiv.toEquiv.symm (0, y)
    have hp : A.toLinearEquiv.toEquiv p = (0, y) := by simp [p]
    have hp₁ : p.1 = 0 := by
      have h := congrArg Prod.fst hp
      rw [hA p] at h
      exact h
    have hp₂ : D p = y := by
      have h := congrArg Prod.snd hp
      rw [hA p] at h
      exact h
    refine ⟨p.2, ?_⟩
    have hpEq : (0, p.2) = p := by ext <;> simp [hp₁]
    calc
      D₂ p.2 = D (0, p.2) := by simp [D₂]
      _ = D p := congrArg D hpEq
      _ = y := hp₂
  have hbij : Function.Bijective D₂ := ⟨hD₂inj, hD₂surj⟩
  refine ⟨ContinuousLinearEquiv.ofBijective D₂
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), ?_⟩
  rfl


/-- The implicit function theorem, derived from the inverse function theorem. -/
@[book_ref "ra-u03-thm-implicit"]
theorem implicit_function_theorem
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (E × F)} {G : E × F → F} {a : E} {b : F}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hab : (a, b) ∈ U) (hGb : G (a, b) = 0)
    {B : F ≃L[ℝ] F}
    (hB : (B : F →L[ℝ] F) = (fderiv ℝ G (a, b)).comp (ContinuousLinearMap.inr ℝ E F)) :
    ∃ U₀ : Set E, ∃ V₀ : Set F, ∃ g : E → F,
      IsOpen U₀ ∧ IsOpen V₀ ∧ a ∈ U₀ ∧ b ∈ V₀ ∧
      (∀ x ∈ U₀, g x ∈ V₀) ∧ (∀ x ∈ U₀, ∀ y ∈ V₀, (x, y) ∈ U) ∧
      ContDiffOn ℝ 1 g U₀ ∧ g a = b ∧
      (∀ x ∈ U₀, ∀ y ∈ V₀, G (x, y) = 0 ↔ y = g x) ∧
      (∀ x ∈ U₀, ∃ Bₓ : F ≃L[ℝ] F,
        (Bₓ : F →L[ℝ] F) = (fderiv ℝ G (x, g x)).comp (ContinuousLinearMap.inr ℝ E F) ∧
        fderiv ℝ g x = -Bₓ.symm.toContinuousLinearMap.comp
          ((fderiv ℝ G (x, g x)).comp (ContinuousLinearMap.inl ℝ E F))) := by
  let Φ : E × F → E × F := fun p => (p.1, G p)
  let D : (E × F) →L[ℝ] F := fderiv ℝ G (a, b)
  let L : (E × F) →L[ℝ] (E × F) := (ContinuousLinearMap.fst ℝ E F).prod D
  have hGAt : ContDiffAt ℝ 1 G (a, b) := hG.contDiffAt (hU.mem_nhds hab)
  have hGder : HasFDerivAt G D (a, b) :=
    (hGAt.differentiableAt (by norm_num)).hasFDerivAt
  have hΦC1 : ContDiffOn ℝ 1 Φ U := by
    change ContDiffOn ℝ 1 (fun p : E × F => (p.1, G p)) U
    exact contDiffOn_fst.prodMk hG
  have hLbij : Function.Bijective L := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hp₁ : p.1 = q.1 := by
        have h := congrArg Prod.fst hpq
        simpa [L] using h
      have hpD : D p = D q := by
        have h := congrArg Prod.snd hpq
        simpa [L] using h
      have hp₂ : (D.comp (ContinuousLinearMap.inr ℝ E F)) p.2 =
          (D.comp (ContinuousLinearMap.inr ℝ E F)) q.2 := by
        rw [continuousLinearMap_prod_apply D p.1 p.2,
          continuousLinearMap_prod_apply D q.1 q.2] at hpD
        rw [hp₁] at hpD
        exact add_left_cancel hpD
      have hpB : (B : F →L[ℝ] F) p.2 = (B : F →L[ℝ] F) q.2 := by
        calc
          (B : F →L[ℝ] F) p.2 = (D.comp (ContinuousLinearMap.inr ℝ E F)) p.2 := by rw [hB]
          _ = (D.comp (ContinuousLinearMap.inr ℝ E F)) q.2 := hp₂
          _ = (B : F →L[ℝ] F) q.2 := by rw [hB]
      exact Prod.ext hp₁ (B.injective hpB)
    · intro q
      refine ⟨(q.1, B.symm (q.2 - (D.comp (ContinuousLinearMap.inl ℝ E F)) q.1)), ?_⟩
      change (q.1, D (q.1, B.symm (q.2 - (D.comp (ContinuousLinearMap.inl ℝ E F)) q.1))) = q
      apply Prod.ext
      · rfl
      · rw [continuousLinearMap_prod_apply D q.1 (B.symm (q.2 - (D.comp (ContinuousLinearMap.inl ℝ E F)) q.1))]
        rw [← hB]
        simp
  let A : (E × F) ≃L[ℝ] (E × F) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLbij.1) (LinearMap.range_eq_top.mpr hLbij.2)
  have hACoe : (A : (E × F) →L[ℝ] (E × F)) = L := rfl
  have hfst : HasFDerivAt (fun p : E × F => p.1)
      (ContinuousLinearMap.fst ℝ E F) (a, b) := hasFDerivAt_fst
  have hΦder : HasFDerivAt Φ (A : (E × F) →L[ℝ] (E × F)) (a, b) := by
    change HasFDerivAt (fun p : E × F => (p.1, G p)) (A : (E × F) →L[ℝ] (E × F)) (a, b)
    rw [hACoe]
    change HasFDerivAt (fun p : E × F => (p.1, G p))
      ((ContinuousLinearMap.fst ℝ E F).prod D) (a, b)
    exact hfst.prodMk hGder
  obtain ⟨V, W, Ψ, hVopen, hWopen, hpV, hVsubU, hpW, hMaps, hInj, hSurj,
      hLeft, hRight, hΨC1, hΨderiv⟩ := inverse_function_theorem hU hΦC1 hab hΦder
  have hΦab : Φ (a, b) = (a, 0) := by simp [Φ, hGb]
  have hWbase : (a, 0) ∈ W := by simpa [hΦab] using hMaps (a, b) hpV
  have hΨbase : Ψ (a, 0) = (a, b) := by simpa [hΦab] using hLeft (a, b) hpV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hpV)
  let V₀ : Set F := Metric.ball b (r / 2)
  have hrhalf : 0 < r / 2 := by linarith
  have hV₀open : IsOpen V₀ := Metric.isOpen_ball
  have hbV₀ : b ∈ V₀ := by exact Metric.mem_ball_self hrhalf
  have hΨcont : ContinuousAt Ψ (a, 0) := hΨC1.continuousOn.continuousAt
    (hWopen.mem_nhds hWbase)
  have hlineCont : ContinuousAt (fun x : E => (x, (0 : F))) a := by fun_prop
  have hΨsnd : ContinuousAt (fun p : E × F => (Ψ p).2) (a, 0) :=
    ContinuousAt.comp (g := fun p : E × F => p.2) continuous_snd.continuousAt hΨcont
  have hbranchCont : ContinuousAt (fun x : E => (Ψ (x, 0)).2) a := by
    exact ContinuousAt.comp (g := fun p : E × F => (Ψ p).2) hΨsnd hlineCont
  have hlineW : (fun x : E => (x, (0 : F))) ⁻¹' W ∈ 𝓝 a :=
    hlineCont.preimage_mem_nhds (hWopen.mem_nhds hWbase)
  have hbrancha : (Ψ (a, 0)).2 ∈ V₀ := by rw [hΨbase]; exact hbV₀
  have hbranchV₀ : {x : E | (Ψ (x, 0)).2 ∈ V₀} ∈ 𝓝 a :=
    hbranchCont.preimage_mem_nhds (hV₀open.mem_nhds hbrancha)
  have hsmall : Metric.ball a (r / 2) ∈ 𝓝 a := Metric.ball_mem_nhds a hrhalf
  have hgood : {x : E | (x, (0 : F)) ∈ W ∧ x ∈ Metric.ball a (r / 2) ∧
      (Ψ (x, 0)).2 ∈ V₀} ∈ 𝓝 a := by
    filter_upwards [hlineW, hsmall, hbranchV₀] with x hxW hxsmall hxV₀
    exact ⟨hxW, hxsmall, hxV₀⟩
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp hgood
  let U₀ : Set E := Metric.ball a s
  let g : E → F := fun x => (Ψ (x, 0)).2
  have haU₀ : a ∈ U₀ := by exact Metric.mem_ball_self hs
  have hU₀open : IsOpen U₀ := Metric.isOpen_ball
  have hU₀good (x : E) (hx : x ∈ U₀) :
      (x, (0 : F)) ∈ W ∧ x ∈ Metric.ball a (r / 2) ∧ g x ∈ V₀ := by
    have h := hsball hx
    simpa [U₀, g] using h
  have hbDist : dist b b < r / 2 := by simpa using hrhalf
  have hProdV : ∀ x ∈ U₀, ∀ y ∈ V₀, (x, y) ∈ V := by
    intro x hx y hy
    have hxsmall : dist x a < r / 2 := (hU₀good x hx).2.1
    have hysmall : dist y b < r / 2 := by simpa [V₀] using hy
    have hdist : dist (x, y) (a, b) < r := by
      have hxlt : dist x a < r := lt_trans hxsmall (by linarith)
      have hylt : dist y b < r := lt_trans hysmall (by linarith)
      calc
        dist (x, y) (a, b) = max (dist x a) (dist y b) := by rw [Prod.dist_eq]
        _ < r := max_lt_iff.mpr ⟨hxlt, hylt⟩
    exact hrV hdist
  have hlineC1 : ContDiff ℝ 1 (fun x : E => (x, (0 : F))) := by fun_prop
  have hlineMaps : MapsTo (fun x : E => (x, (0 : F))) U₀ W := by
    intro x hx
    exact (hU₀good x hx).1
  have hΨcomp : ContDiffOn ℝ 1 (fun x : E => Ψ (x, 0)) U₀ :=
    hΨC1.comp hlineC1.contDiffOn hlineMaps
  have hgC1 : ContDiffOn ℝ 1 g U₀ := by simpa [g] using hΨcomp.snd
  have hgV₀ (x : E) (hx : x ∈ U₀) : g x ∈ V₀ := (hU₀good x hx).2.2
  have hbranchZero (x : E) (hx : x ∈ U₀) : G (x, g x) = 0 := by
    have h := hRight (x, 0) (hU₀good x hx).1
    have hzero := congrArg Prod.snd h.2
    have hfstx : (Ψ (x, 0)).1 = x := by
      have h := congrArg Prod.fst h.2
      simpa [Φ] using h
    have hp : Ψ (x, 0) = (x, g x) := by exact Prod.ext hfstx rfl
    simpa [Φ, hp] using hzero
  have hiff (x : E) (hx : x ∈ U₀) (y : F) (hy : y ∈ V₀) :
      G (x, y) = 0 ↔ y = g x := by
    constructor
    · intro hzero
      have hpV := hProdV x hx y hy
      have hΦxy : Φ (x, y) = (x, 0) := by simp [Φ, hzero]
      have h := hLeft (x, y) hpV
      rw [hΦxy] at h
      exact (congrArg Prod.snd h).symm
    · intro hyx
      have h := hRight (x, 0) (hU₀good x hx).1
      have hzero := congrArg Prod.snd h.2
      have hfstx : (Ψ (x, 0)).1 = x := by
        have h := congrArg Prod.fst h.2
        simpa [Φ] using h
      have hp : Ψ (x, 0) = (x, g x) := by exact Prod.ext hfstx rfl
      have hgzero : G (x, g x) = 0 := by simpa [Φ, hp] using hzero
      simpa [hyx] using hgzero
  have hga : g a = b := by simpa [g] using congrArg Prod.snd hΨbase
  have hformula (x : E) (hx : x ∈ U₀) : ∃ Bₓ : F ≃L[ℝ] F,
      (Bₓ : F →L[ℝ] F) = (fderiv ℝ G (x, g x)).comp (ContinuousLinearMap.inr ℝ E F) ∧
      fderiv ℝ g x = -Bₓ.symm.toContinuousLinearMap.comp
        ((fderiv ℝ G (x, g x)).comp (ContinuousLinearMap.inl ℝ E F)) := by
    let p : E × F := (x, g x)
    let Dₓ : (E × F) →L[ℝ] F := fderiv ℝ G p
    have hpV : p ∈ V := by simpa [p] using hProdV x hx (g x) (hgV₀ x hx)
    have hpU : p ∈ U := hVsubU hpV
    have hGAtx : ContDiffAt ℝ 1 G p := hG.contDiffAt (hU.mem_nhds hpU)
    have hGderx : HasFDerivAt G Dₓ p :=
      (hGAtx.differentiableAt (by norm_num)).hasFDerivAt
    have hfstx : HasFDerivAt (fun z : E × F => z.1)
        (ContinuousLinearMap.fst ℝ E F) p := hasFDerivAt_fst
    have hΦderx : HasFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ E F).prod Dₓ) p := by
      change HasFDerivAt (fun z : E × F => (z.1, G z))
        ((ContinuousLinearMap.fst ℝ E F).prod Dₓ) p
      exact hfstx.prodMk hGderx
    have hΦfderx : fderiv ℝ Φ p = (ContinuousLinearMap.fst ℝ E F).prod Dₓ := hΦderx.fderiv
    obtain ⟨Aₓ, hAₓ, _hΨderiv⟩ := hΨderiv (Φ p) (hMaps p hpV)
    have hAₓ : Aₓ.toContinuousLinearMap = (ContinuousLinearMap.fst ℝ E F).prod Dₓ := by
      calc
        Aₓ.toContinuousLinearMap = fderiv ℝ Φ (Ψ (Φ p)) := hAₓ
        _ = fderiv ℝ Φ p := by rw [hLeft p hpV]
        _ = (ContinuousLinearMap.fst ℝ E F).prod Dₓ := hΦfderx
    have hAₓfn : ∀ q, Aₓ.toLinearEquiv.toEquiv q = (q.1, Dₓ q) := by
      intro q
      have h := congrArg (fun T : (E × F) →L[ℝ] (E × F) => T q) hAₓ
      simpa using h
    obtain ⟨Bₓ, hBₓ⟩ := continuousLinearEquiv_of_prod_fst Aₓ Dₓ hAₓfn
    have hGAt : ContDiffAt ℝ 1 G p := hGAtx
    have hgAt : ContDiffAt ℝ 1 g x := hgC1.contDiffAt (hU₀open.mem_nhds hx)
    have hGder : HasFDerivAt G Dₓ p := hGderx
    have hgder : HasFDerivAt g (fderiv ℝ g x) x :=
      (hgAt.differentiableAt (by norm_num)).hasFDerivAt
    have hpathder : HasFDerivAt (fun z : E => (z, g z))
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ g x)) x :=
      (hasFDerivAt_id x).prodMk hgder
    have hcompder : HasFDerivAt (fun z : E => G (z, g z))
        (Dₓ.comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ g x))) x :=
      hGder.comp x hpathder
    have hcompEq : (fun z : E => G (z, g z)) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [hU₀open.mem_nhds hx] with z hz
      exact (hiff z hz (g z) (hgV₀ z hz)).mpr rfl
    have hcompConst : HasFDerivAt (fun _ : E => (0 : F)) (0 : E →L[ℝ] F) x :=
      hasFDerivAt_const _ _
    have hcompZero : HasFDerivAt (fun z : E => G (z, g z)) (0 : E →L[ℝ] F) x :=
      hcompConst.congr_of_eventuallyEq hcompEq
    have hzero (v : E) : Dₓ (v, (fderiv ℝ g x) v) = 0 := by
      have h := congrArg (fun T : E →L[ℝ] F => T v) (hcompder.unique hcompZero)
      simpa using h
    have hblock : (Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) +
        (Dₓ.comp (ContinuousLinearMap.inr ℝ E F)).comp (fderiv ℝ g x) = 0 := by
      ext v
      simpa [ContinuousLinearMap.comp_apply] using
        (continuousLinearMap_prod_apply Dₓ v ((fderiv ℝ g x) v)).symm.trans (hzero v)
    have hpoint : ∀ v : E,
        (Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) v + (Bₓ : F →L[ℝ] F) ((fderiv ℝ g x) v) = 0 := by
      intro v
      have h := congrArg (fun T : E →L[ℝ] F => T v) hblock
      calc
        (Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) v + (Bₓ : F →L[ℝ] F) ((fderiv ℝ g x) v) =
            (Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) v + (Dₓ.comp (ContinuousLinearMap.inr ℝ E F)) ((fderiv ℝ g x) v) := by rw [hBₓ]
        _ = 0 := by simpa [ContinuousLinearMap.comp_apply] using h
    refine ⟨Bₓ, hBₓ, ?_⟩
    ext v
    calc
      (fderiv ℝ g x) v = Bₓ.symm (Bₓ ((fderiv ℝ g x) v)) := by simp
      _ = Bₓ.symm (-(Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) v) := by
        have hneg : Bₓ ((fderiv ℝ g x) v) = -(Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) v := by
          simpa using eq_neg_of_add_eq_zero_right (hpoint v)
        rw [hneg]
      _ = -(Bₓ.symm ((Dₓ.comp (ContinuousLinearMap.inl ℝ E F)) v)) := by simp
  refine ⟨U₀, V₀, g, hU₀open, hV₀open, haU₀, hbV₀, hgV₀, ?_, hgC1, hga, hiff, hformula⟩
  intro x hx y hy
  exact hVsubU (hProdV x hx y hy)

/-- The derivative in coordinate `j` of the coordinate `i` partial of a scalar function. -/
noncomputable def MixedPartialDerivative {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  deriv (fun t : ℝ => Gradient f (Function.update a j t) i) (a j)

/-- Schwarz symmetry under existence of the first and mixed partials on a neighborhood, with only the two mixed partials required to be continuous at the base point. -/
@[book_ref "ra-u03-thm-schwarz"]
theorem schwarz_mixed_partial_symmetry {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a : Fin n → ℝ} {i j : Fin n} {r : ℝ} (hr : 0 < r)
    (hpartial : ∀ x, x ∈ Metric.ball a r → ∀ k : Fin n,
      HasDerivAt (fun t : ℝ => f (Function.update x k t)) (Gradient f x k) (x k))
    (hmixed_ij : ∀ x, x ∈ Metric.ball a r →
      HasDerivAt (fun t : ℝ => Gradient f (Function.update x j t) i)
        (MixedPartialDerivative f x i j) (x j))
    (hmixed_ji : ∀ x, x ∈ Metric.ball a r →
      HasDerivAt (fun t : ℝ => Gradient f (Function.update x i t) j)
        (MixedPartialDerivative f x j i) (x i))
    (hcont_ij : ContinuousAt (fun x => MixedPartialDerivative f x i j) a)
    (hcont_ji : ContinuousAt (fun x => MixedPartialDerivative f x j i) a) :
    MixedPartialDerivative f a i j = MixedPartialDerivative f a j i := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  · have hUpdSame (x : Fin n → ℝ) (k : Fin n) : Function.update x k (x k) = x := by
      funext q
      by_cases hq : q = k
      · subst q
        simp [Function.update_apply]
      · simp [Function.update_apply, hq]
    have hUpdUpdateSame (x : Fin n → ℝ) (k : Fin n) (s t : ℝ) :
        Function.update (Function.update x k s) k t = Function.update x k t := by
      funext q
      by_cases hq : q = k
      · subst q
        simp [Function.update_apply]
      · simp [Function.update_apply, hq]
    have hUpdComm (x : Fin n → ℝ) (s t : ℝ) :
        Function.update (Function.update x i s) j t =
          Function.update (Function.update x j t) i s := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [Function.update_apply, hij, Ne.symm hij]
      · by_cases hkj : k = j
        · subst k
          simp [Function.update_apply, hki, hij, Ne.symm hij]
        · simp [Function.update_apply, hki, hkj]
    let corner : ℝ → ℝ → (Fin n → ℝ) := fun s t =>
      Function.update (Function.update a i s) j t
    have hCornerLine (s t : ℝ) :
        Function.update (Function.update a j t) i s = corner s t := by
      dsimp [corner]
      exact (hUpdComm a s t).symm
    have hCornerI (t : ℝ) : corner (a i) t = Function.update a j t := by
      dsimp [corner]
      rw [hUpdSame a i]
    have hForallEps : ∀ ε : ℝ, 0 < ε →
        dist (MixedPartialDerivative f a i j) (MixedPartialDerivative f a j i) < 2 * ε := by
      intro ε hε
      obtain ⟨δ₁, hδ₁, hclose₁⟩ := (Metric.continuousAt_iff.mp hcont_ij) ε hε
      obtain ⟨δ₂, hδ₂, hclose₂⟩ := (Metric.continuousAt_iff.mp hcont_ji) ε hε
      let h : ℝ := min (r / 2) (min (δ₁ / 2) (δ₂ / 2))
      have hh : 0 < h := by
        dsimp [h]
        exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hlt_r : h < r := by
        apply lt_of_le_of_lt (min_le_left _ _)
        linarith
      have hlt_δ₁ : h < δ₁ := by
        apply lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith
      have hlt_δ₂ : h < δ₂ := by
        apply lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      have hRectBall (R : ℝ) (hR : h < R) (s t : ℝ)
          (hs : s ∈ Icc (a i) (a i + h)) (ht : t ∈ Icc (a j) (a j + h)) :
          corner s t ∈ Metric.ball a R := by
        have hRpos : 0 < R := lt_trans hh hR
        change dist (corner s t) a < R
        rw [dist_pi_lt_iff hRpos]
        intro k
        by_cases hki : k = i
        · subst k
          have hs0 : 0 ≤ s - a i := sub_nonneg.mpr hs.1
          have hsN : ‖s - a i‖ ≤ h := by
            rw [Real.norm_eq_abs, abs_of_nonneg hs0]
            linarith [hs.2]
          have hsi : dist s (a i) < R := by
            rw [dist_eq_norm]
            exact lt_of_le_of_lt hsN hR
          simpa [corner, Function.update_apply, hij, Ne.symm hij] using hsi
        · by_cases hkj : k = j
          · subst k
            have ht0 : 0 ≤ t - a j := sub_nonneg.mpr ht.1
            have htN : ‖t - a j‖ ≤ h := by
              rw [Real.norm_eq_abs, abs_of_nonneg ht0]
              linarith [ht.2]
            have htj : dist t (a j) < R := by
              rw [dist_eq_norm]
              exact lt_of_le_of_lt htN hR
            simpa [corner, Function.update_apply, hij, Ne.symm hij] using htj
          · simp [corner, Function.update_apply, hki, hkj, hRpos]
      have hLineDerivative (k : Fin n) (b : Fin n → ℝ) (s : ℝ)
          (hball : Function.update b k s ∈ Metric.ball a r) :
          HasDerivAt (fun t : ℝ => f (Function.update b k t))
            (Gradient f (Function.update b k s) k) s := by
        have hp := hpartial (Function.update b k s) hball k
        have hfun : (fun t : ℝ => f (Function.update b k t)) =
            (fun t : ℝ => f (Function.update (Function.update b k s) k t)) := by
          funext t
          rw [hUpdUpdateSame]
        rw [← hfun] at hp
        have hcoord : (Function.update b k s) k = s := by simp
        simpa [hcoord] using hp
      have hMixedLineDerivative (b : Fin n → ℝ) (s : ℝ)
          (hball : Function.update b j s ∈ Metric.ball a r) :
          HasDerivAt (fun t : ℝ => Gradient f (Function.update b j t) i)
            (MixedPartialDerivative f (Function.update b j s) i j) s := by
        have hp := hmixed_ij (Function.update b j s) hball
        have hfun : (fun t : ℝ => Gradient f (Function.update b j t) i) =
            (fun t : ℝ => Gradient f (Function.update (Function.update b j s) j t) i) := by
          funext t
          rw [hUpdUpdateSame]
        rw [← hfun] at hp
        have hcoord : (Function.update b j s) j = s := by simp
        simpa [hcoord] using hp
      have hMixedLineDerivativeRev (b : Fin n → ℝ) (s : ℝ)
          (hball : Function.update b i s ∈ Metric.ball a r) :
          HasDerivAt (fun t : ℝ => Gradient f (Function.update b i t) j)
            (MixedPartialDerivative f (Function.update b i s) j i) s := by
        have hp := hmixed_ji (Function.update b i s) hball
        have hfun : (fun t : ℝ => Gradient f (Function.update b i t) j) =
            (fun t : ℝ => Gradient f (Function.update (Function.update b i s) i t) j) := by
          funext t
          rw [hUpdUpdateSame]
        rw [← hfun] at hp
        have hcoord : (Function.update b i s) i = s := by simp
        simpa [hcoord] using hp
      have hLineContinuous (k : Fin n) (b : Fin n → ℝ) (x y : ℝ)
          (hball : ∀ s, s ∈ Icc x y → Function.update b k s ∈ Metric.ball a r) :
          ContinuousOn (fun t : ℝ => f (Function.update b k t)) (Icc x y) := by
        intro s hs
        exact (hLineDerivative k b s (hball s hs)).continuousAt.continuousWithinAt
      have hMixedLineContinuous (b : Fin n → ℝ) (x y : ℝ)
          (hball : ∀ s, s ∈ Icc x y → Function.update b j s ∈ Metric.ball a r) :
          ContinuousOn (fun t : ℝ => Gradient f (Function.update b j t) i) (Icc x y) := by
        intro s hs
        exact (hMixedLineDerivative b s (hball s hs)).continuousAt.continuousWithinAt
      have hMixedLineContinuousRev (b : Fin n → ℝ) (x y : ℝ)
          (hball : ∀ s, s ∈ Icc x y → Function.update b i s ∈ Metric.ball a r) :
          ContinuousOn (fun t : ℝ => Gradient f (Function.update b i t) j) (Icc x y) := by
        intro s hs
        exact (hMixedLineDerivativeRev b s (hball s hs)).continuousAt.continuousWithinAt
      have hiLt : a i < a i + h := by linarith
      have hjLt : a j < a j + h := by linarith
      have hiLo : a i ∈ Icc (a i) (a i + h) := ⟨le_rfl, by linarith⟩
      have hiHi : a i + h ∈ Icc (a i) (a i + h) := ⟨by linarith, le_rfl⟩
      have hjLo : a j ∈ Icc (a j) (a j + h) := ⟨le_rfl, by linarith⟩
      have hjHi : a j + h ∈ Icc (a j) (a j + h) := ⟨by linarith, le_rfl⟩
      have hballURight (s : ℝ) (hs : s ∈ Icc (a i) (a i + h)) :
          Function.update (Function.update a j (a j + h)) i s ∈ Metric.ball a r := by
        rw [hCornerLine s (a j + h)]
        exact hRectBall r hlt_r s (a j + h) hs hjHi
      have hballUBase (s : ℝ) (hs : s ∈ Icc (a i) (a i + h)) :
          Function.update (Function.update a j (a j)) i s ∈ Metric.ball a r := by
        rw [hCornerLine s (a j)]
        exact hRectBall r hlt_r s (a j) hs hjLo
      let u : ℝ → ℝ :=
        (fun s : ℝ => f (Function.update (Function.update a j (a j + h)) i s)) -
          (fun s : ℝ => f (Function.update (Function.update a j (a j)) i s))
      let u' : ℝ → ℝ :=
        (fun s : ℝ => Gradient f (Function.update (Function.update a j (a j + h)) i s) i) -
          (fun s : ℝ => Gradient f (Function.update (Function.update a j (a j)) i s) i)
      let Δ : ℝ := f (corner (a i + h) (a j + h)) - f (corner (a i + h) (a j)) -
        f (corner (a i) (a j + h)) + f (corner (a i) (a j))
      have hΔu : u (a i + h) - u (a i) = Δ := by
        simp only [u, Δ, Pi.sub_apply]
        rw [hCornerLine (a i + h) (a j + h), hCornerLine (a i + h) (a j),
          hCornerLine (a i) (a j + h), hCornerLine (a i) (a j)]
        ring
      have huCont : ContinuousOn u (Icc (a i) (a i + h)) := by
        dsimp [u]
        exact (hLineContinuous i (Function.update a j (a j + h)) (a i) (a i + h)
          hballURight).sub (hLineContinuous i (Function.update a j (a j)) (a i) (a i + h)
          hballUBase)
      have huDeriv (s : ℝ) (hs : s ∈ Ioo (a i) (a i + h)) : HasDerivAt u (u' s) s := by
        have hscc : s ∈ Icc (a i) (a i + h) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        have h1 := hLineDerivative i (Function.update a j (a j + h)) s (hballURight s hscc)
        have h0 := hLineDerivative i (Function.update a j (a j)) s (hballUBase s hscc)
        simpa [u, u'] using h1.sub h0
      obtain ⟨ξ, hξ, hξslope⟩ := exists_hasDerivAt_eq_slope u u' hiLt huCont huDeriv
      have hξcc : ξ ∈ Icc (a i) (a i + h) := ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
      have hΔuSlope : u' ξ = Δ / h := by
        calc
          u' ξ = (u (a i + h) - u (a i)) / ((a i + h) - a i) := hξslope
          _ = Δ / h := by rw [hΔu]; congr 1 <;> ring
      let v : ℝ → ℝ := fun t => Gradient f (Function.update (Function.update a i ξ) j t) i
      let v' : ℝ → ℝ := fun t =>
        MixedPartialDerivative f (Function.update (Function.update a i ξ) j t) i j
      have hballV (t : ℝ) (ht : t ∈ Icc (a j) (a j + h)) :
          Function.update (Function.update a i ξ) j t ∈ Metric.ball a r := by
        exact hRectBall r hlt_r ξ t hξcc ht
      have hvCont : ContinuousOn v (Icc (a j) (a j + h)) := by
        dsimp [v]
        exact hMixedLineContinuous (Function.update a i ξ) (a j) (a j + h) hballV
      have hvDeriv (t : ℝ) (ht : t ∈ Ioo (a j) (a j + h)) : HasDerivAt v (v' t) t := by
        have htcc : t ∈ Icc (a j) (a j + h) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        simpa [v, v'] using hMixedLineDerivative (Function.update a i ξ) t (hballV t htcc)
      obtain ⟨η, hη, hηslope⟩ := exists_hasDerivAt_eq_slope v v' hjLt hvCont hvDeriv
      have hηcc : η ∈ Icc (a j) (a j + h) := ⟨le_of_lt hη.1, le_of_lt hη.2⟩
      have hbridge : u' ξ = v (a j + h) - v (a j) := by
        dsimp [u', v]
        rw [hCornerLine ξ (a j + h), hCornerLine ξ (a j)]
      have hratio_ij : MixedPartialDerivative f (corner ξ η) i j = Δ / h ^ 2 := by
        have hnum : v (a j + h) - v (a j) = Δ / h := by
          calc
            v (a j + h) - v (a j) = u' ξ := hbridge.symm
            _ = Δ / h := hΔuSlope
        have hslope : v' η = (v (a j + h) - v (a j)) / h := by
          calc
            v' η = (v (a j + h) - v (a j)) / ((a j + h) - a j) := hηslope
            _ = (v (a j + h) - v (a j)) / h := by congr 1 <;> ring
        rw [hnum] at hslope
        change v' η = Δ / h ^ 2
        calc
          v' η = (Δ / h) / h := hslope
          _ = Δ / h ^ 2 := by field_simp [ne_of_gt hh]
      have hballWRight (t : ℝ) (ht : t ∈ Icc (a j) (a j + h)) :
          corner (a i + h) t ∈ Metric.ball a r := hRectBall r hlt_r (a i + h) t hiHi ht
      have hballWBase (t : ℝ) (ht : t ∈ Icc (a j) (a j + h)) :
          Function.update a j t ∈ Metric.ball a r := by
        rw [← hCornerI t]
        exact hRectBall r hlt_r (a i) t hiLo ht
      let w : ℝ → ℝ :=
        (fun t : ℝ => f (corner (a i + h) t)) - (fun t : ℝ => f (Function.update a j t))
      let w' : ℝ → ℝ :=
        (fun t : ℝ => Gradient f (corner (a i + h) t) j) -
          (fun t : ℝ => Gradient f (Function.update a j t) j)
      have hΔw : w (a j + h) - w (a j) = Δ := by
        simp only [w, Δ, Pi.sub_apply]
        rw [← hCornerI (a j + h), ← hCornerI (a j)]
        ring
      have hwCont : ContinuousOn w (Icc (a j) (a j + h)) := by
        dsimp [w]
        exact (hLineContinuous j (Function.update a i (a i + h)) (a j) (a j + h)
          hballWRight).sub (hLineContinuous j a (a j) (a j + h) hballWBase)
      have hwDeriv (t : ℝ) (ht : t ∈ Ioo (a j) (a j + h)) : HasDerivAt w (w' t) t := by
        have htcc : t ∈ Icc (a j) (a j + h) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have h1 := hLineDerivative j (Function.update a i (a i + h)) t (hballWRight t htcc)
        have h0 := hLineDerivative j a t (hballWBase t htcc)
        simpa [w, w'] using h1.sub h0
      obtain ⟨ζ, hζ, hζslope⟩ := exists_hasDerivAt_eq_slope w w' hjLt hwCont hwDeriv
      have hζcc : ζ ∈ Icc (a j) (a j + h) := ⟨le_of_lt hζ.1, le_of_lt hζ.2⟩
      have hΔwSlope : w' ζ = Δ / h := by
        calc
          w' ζ = (w (a j + h) - w (a j)) / ((a j + h) - a j) := hζslope
          _ = Δ / h := by rw [hΔw]; congr 1 <;> ring
      let z : ℝ → ℝ := fun s => Gradient f (Function.update (Function.update a j ζ) i s) j
      let z' : ℝ → ℝ := fun s =>
        MixedPartialDerivative f (Function.update (Function.update a j ζ) i s) j i
      have hballZ (s : ℝ) (hs : s ∈ Icc (a i) (a i + h)) :
          Function.update (Function.update a j ζ) i s ∈ Metric.ball a r := by
        rw [hCornerLine s ζ]
        exact hRectBall r hlt_r s ζ hs hζcc
      have hzCont : ContinuousOn z (Icc (a i) (a i + h)) := by
        dsimp [z]
        exact hMixedLineContinuousRev (Function.update a j ζ) (a i) (a i + h) hballZ
      have hzDeriv (s : ℝ) (hs : s ∈ Ioo (a i) (a i + h)) : HasDerivAt z (z' s) s := by
        have hscc : s ∈ Icc (a i) (a i + h) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        simpa [z, z'] using hMixedLineDerivativeRev (Function.update a j ζ) s (hballZ s hscc)
      obtain ⟨σ, hσ, hσslope⟩ := exists_hasDerivAt_eq_slope z z' hiLt hzCont hzDeriv
      have hσcc : σ ∈ Icc (a i) (a i + h) := ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩
      have hbridgeRev : w' ζ = z (a i + h) - z (a i) := by
        dsimp [w', z]
        rw [hCornerLine (a i + h) ζ, hCornerLine (a i) ζ, hCornerI ζ]
      have hratio_ji : MixedPartialDerivative f (corner σ ζ) j i = Δ / h ^ 2 := by
        have hnum : z (a i + h) - z (a i) = Δ / h := by
          calc
            z (a i + h) - z (a i) = w' ζ := hbridgeRev.symm
            _ = Δ / h := hΔwSlope
        have hslope : z' σ = (z (a i + h) - z (a i)) / h := by
          calc
            z' σ = (z (a i + h) - z (a i)) / ((a i + h) - a i) := hσslope
            _ = (z (a i + h) - z (a i)) / h := by congr 1 <;> ring
        rw [hnum] at hslope
        rw [← hCornerLine σ ζ]
        change z' σ = Δ / h ^ 2
        calc
          z' σ = (Δ / h) / h := hslope
          _ = Δ / h ^ 2 := by field_simp [ne_of_gt hh]
      have hq1dist : dist (corner ξ η) a < δ₁ := by
        exact Metric.mem_ball.mp (hRectBall δ₁ hlt_δ₁ ξ η hξcc hηcc)
      have hq2dist : dist (corner σ ζ) a < δ₂ := by
        have hmem : Function.update (Function.update a j ζ) i σ ∈ Metric.ball a δ₂ := by
          rw [hCornerLine σ ζ]
          exact hRectBall δ₂ hlt_δ₂ σ ζ hσcc hζcc
        rw [← hCornerLine σ ζ]
        exact Metric.mem_ball.mp hmem
      have hnear1 : dist (Δ / h ^ 2) (MixedPartialDerivative f a i j) < ε := by
        have hc := hclose₁ hq1dist
        simpa [hratio_ij] using hc
      have hnear2 : dist (Δ / h ^ 2) (MixedPartialDerivative f a j i) < ε := by
        have hc := hclose₂ hq2dist
        simpa [hratio_ji] using hc
      calc
        dist (MixedPartialDerivative f a i j) (MixedPartialDerivative f a j i)
            ≤ dist (MixedPartialDerivative f a i j) (Δ / h ^ 2) +
                dist (Δ / h ^ 2) (MixedPartialDerivative f a j i) := dist_triangle _ _ _
        _ = dist (Δ / h ^ 2) (MixedPartialDerivative f a i j) +
              dist (Δ / h ^ 2) (MixedPartialDerivative f a j i) := by rw [dist_comm]
        _ < ε + ε := add_lt_add hnear1 hnear2
        _ = 2 * ε := by ring
    have hdist0 : dist (MixedPartialDerivative f a i j) (MixedPartialDerivative f a j i) = 0 := by
      apply le_antisymm
      · by_contra hnot
        have hpos : 0 < dist (MixedPartialDerivative f a i j) (MixedPartialDerivative f a j i) :=
          lt_of_not_ge hnot
        have hbound := hForallEps _ (by positivity : 0 < dist (MixedPartialDerivative f a i j)
          (MixedPartialDerivative f a j i) / 3)
        nlinarith
      · exact dist_nonneg
    exact dist_eq_zero.mp hdist0

private theorem gradient_eq_fderiv_single {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f L x)
    (i : Fin n) : Gradient f x i = L (Pi.single i (1 : ℝ)) := by
  classical
  have hline : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) :=
    hasDerivAt_update x i (x i)
  have hcomp : HasDerivAt (f ∘ Function.update x i) (L (Pi.single i (1 : ℝ))) (x i) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := x i) hf hline (by simp)
  simpa [Gradient, Function.comp_def] using hcomp.deriv

/-- The classical C² case of Schwarz's theorem, obtained from symmetry of the second Fréchet derivative. -/
theorem schwarz_mixed_partial_of_contDiffOn {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {a : Fin n → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (ha : a ∈ U) (i j : Fin n) :
    MixedPartialDerivative f a i j = MixedPartialDerivative f a j i := by
  classical
  have hfa : ContDiffAt ℝ 2 f a := hf.contDiffAt (hU.mem_nhds ha)
  have hsymm : IsSymmSndFDerivAt ℝ f a := hfa.isSymmSndFDerivAt (by norm_num)
  have hdfC1 : ContDiffAt ℝ 1 (fderiv ℝ f) a :=
    hfa.fderiv_right (m := 1) (by norm_num)
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) a) a :=
    (hdfC1.differentiableAt (by norm_num)).hasFDerivAt
  have hMap (k : Fin n) :
      HasDerivAt (fun t : ℝ => fderiv ℝ f (Function.update a k t))
        (fderiv ℝ (fderiv ℝ f) a (Pi.single k (1 : ℝ))) (a k) := by
    have hpath := hasDerivAt_update a k (a k)
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (x := a k) hdf hpath (by simp)
    simpa [Function.comp_def] using hcomp
  have hMapEval (k l : Fin n) :
      HasDerivAt (fun t : ℝ => fderiv ℝ f (Function.update a k t) (Pi.single l (1 : ℝ)))
        ((fderiv ℝ (fderiv ℝ f) a (Pi.single k (1 : ℝ))) (Pi.single l (1 : ℝ))) (a k) := by
    simpa using (hMap k).clm_apply (hasDerivAt_const (a k) (Pi.single l (1 : ℝ)))
  have hGradientEventually (k l : Fin n) :
      (fun t : ℝ => Gradient f (Function.update a k t) l) =ᶠ[𝓝 (a k)]
        (fun t : ℝ => fderiv ℝ f (Function.update a k t) (Pi.single l (1 : ℝ))) := by
    have hpath : ContinuousAt (Function.update a k) (a k) :=
      (hasDerivAt_update a k (a k)).continuousAt
    have haU : U ∈ 𝓝 (Function.update a k (a k)) := by simpa using hU.mem_nhds ha
    have hUevent : ∀ᶠ t in 𝓝 (a k), Function.update a k t ∈ U := hpath.eventually haU
    filter_upwards [hUevent] with t ht
    exact gradient_eq_fderiv_single
      ((hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt l
  have hMixedEval (k l : Fin n) :
      MixedPartialDerivative f a l k =
        (fderiv ℝ (fderiv ℝ f) a (Pi.single k (1 : ℝ))) (Pi.single l (1 : ℝ)) := by
    have hderiv := (hMapEval k l).congr_of_eventuallyEq (hGradientEventually k l)
    simpa [MixedPartialDerivative] using hderiv.deriv
  calc
    MixedPartialDerivative f a i j =
        (fderiv ℝ (fderiv ℝ f) a (Pi.single j (1 : ℝ))) (Pi.single i (1 : ℝ)) := hMixedEval j i
    _ = (fderiv ℝ (fderiv ℝ f) a (Pi.single i (1 : ℝ))) (Pi.single j (1 : ℝ)) :=
      hsymm.eq (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
    _ = MixedPartialDerivative f a j i := (hMixedEval i j).symm

/-- The continuous linear functional encoded by a row of coordinate partials. -/
private noncomputable def partialRowCLM {n : ℕ} (d : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, d j • ContinuousLinearMap.proj j

private theorem partialRowCLM_apply {n : ℕ} (d v : Fin n → ℝ) :
    partialRowCLM d v = ∑ j : Fin n, d j * v j := by
  simp [partialRowCLM]

/-- Continuous partial derivatives at a point give the Fréchet derivative there. -/
private theorem hasFDerivAt_of_continuous_partials_scalar {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hpartial : ∀ x, x ∈ Metric.ball a r → ∀ j : Fin n,
      HasDerivAt (fun t : ℝ => f (Function.update x j t)) (Gradient f x j) (x j))
    (hcont : ContinuousAt (fun x => Gradient f x) a) :
    HasFDerivAt f (partialRowCLM (Gradient f a)) a := by
  classical
  rw [hasFDerivAt_iff_tendsto]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η : ℝ := ε / (2 * ((n : ℝ) + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨δ₀, hδ₀, hclose⟩ := (Metric.continuousAt_iff.mp hcont) η hη
  let δ : ℝ := min r δ₀
  have hδ : 0 < δ := lt_min hr hδ₀
  have hcoef : (n : ℝ) * η < ε := by
    dsimp [η]
    have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) = ((n : ℝ) * ε) / (2 * ((n : ℝ) + 1)) := by ring
      _ < ε := (div_lt_iff₀ hden).2 (by nlinarith)
  filter_upwards [Metric.ball_mem_nhds a hδ] with y hy
  have hya : ‖y - a‖ < δ := by
    simpa [dist_eq_norm] using hy
  have hcoord (j : Fin n) : ‖y j - a j‖ ≤ ‖y - a‖ := by
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (y - a))).mp (le_rfl : ‖y - a‖ ≤ ‖y - a‖) j
    simpa using h
  have hUpdUpd (b : Fin n → ℝ) (j : Fin n) (s t : ℝ) :
      Function.update (Function.update b j s) j t = Function.update b j t := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [Function.update_apply]
    · simp [Function.update_apply, hk]
  let corner : Finset (Fin n) → (Fin n → ℝ) := fun S k => if k ∈ S then y k else a k
  have hcorner_insert (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
      corner (insert j S) = Function.update (corner S) j (y j) := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp [corner, Function.update_apply]
    · simp [corner, Function.update_apply, hkj]
  have hcorner_base (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
      Function.update (corner S) j (a j) = corner S := by
    have hjS : corner S j = a j := by simp [corner, hj]
    funext k
    by_cases hkj : k = j
    · subst k
      simp [Function.update_apply, hjS]
    · simp [Function.update_apply, hkj]
  have hcorner_dist (S : Finset (Fin n)) (k : Fin n) :
      dist (corner S k) (a k) ≤ ‖y - a‖ := by
    by_cases hk : k ∈ S
    · simpa [corner, hk, dist_eq_norm] using hcoord k
    · simp [corner, hk]
  have hstep_point (S : Finset (Fin n)) (j : Fin n)
      (t : ℝ) (ht : t ∈ Icc (min (a j) (y j)) (max (a j) (y j))) :
      dist (Function.update (corner S) j t) a < δ := by
    have htdist : dist t (a j) ≤ dist (y j) (a j) := by
      have ht' := ht
      rcases le_total (a j) (y j) with h | h
      · rw [min_eq_left h, max_eq_right h] at ht'
        have hta : a j ≤ t := ht'.1
        have hty : t ≤ y j := ht'.2
        simp only [dist_eq_norm, Real.norm_eq_abs]
        rw [abs_of_nonneg (sub_nonneg.mpr hta), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hty]
      · rw [min_eq_right h, max_eq_left h] at ht'
        have hyt : y j ≤ t := ht'.1
        have hta : t ≤ a j := ht'.2
        simp only [dist_eq_norm, Real.norm_eq_abs]
        rw [abs_of_nonpos (sub_nonpos.mpr hta), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hyt]
    have htdist' : dist t (a j) ≤ ‖y - a‖ := le_trans htdist (by simpa [dist_eq_norm] using hcoord j)
    rw [dist_pi_lt_iff hδ]
    intro k
    by_cases hkj : k = j
    · subst k
      have htstrict : dist t (a j) < δ := lt_of_le_of_lt htdist' hya
      simpa [Function.update_apply] using htstrict
    · have hkdist : dist (corner S k) (a k) ≤ ‖y - a‖ := hcorner_dist S k
      have hstrict : dist (corner S k) (a k) < δ := lt_of_le_of_lt hkdist hya
      simpa [Function.update_apply, hkj] using hstrict
  have herror : ∀ S : Finset (Fin n),
      ‖f (corner S) - f a - partialRowCLM (Gradient f a) (corner S - a)‖ ≤
        (S.card : ℝ) * η * ‖y - a‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simp [corner]
    | @insert j S hj ih =>
        let q : ℝ → ℝ := (fun t => f (Function.update (corner S) j t)) -
          (fun t => Gradient f a j * (t - a j))
        have hqderiv (t : ℝ) (ht : t ∈ Icc (min (a j) (y j)) (max (a j) (y j))) :
            HasDerivAt q (Gradient f (Function.update (corner S) j t) j - Gradient f a j) t := by
          let z : Fin n → ℝ := Function.update (corner S) j t
          have hzd : dist z a < δ := hstep_point S j t ht
          have hz : z ∈ Metric.ball a r := by
            apply Metric.mem_ball.mpr
            exact lt_of_lt_of_le hzd (min_le_left r δ₀)
          have hline : HasDerivAt (fun s : ℝ => f (Function.update (corner S) j s))
              (Gradient f z j) t := by
            have hp := hpartial z hz j
            have hfun : (fun s : ℝ => f (Function.update z j s)) =
                (fun s : ℝ => f (Function.update (corner S) j s)) := by
              funext s
              exact congrArg f (hUpdUpd (corner S) j t s)
            rw [hfun] at hp
            have hcoord : z j = t := by simp [z, Function.update_apply]
            simpa [hcoord] using hp
          have hlinear : HasDerivAt (fun s : ℝ => Gradient f a j * (s - a j))
              (Gradient f a j) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).sub_const (a j)).const_mul (Gradient f a j)
          simpa [q, z] using hline.sub hlinear
        have hqbound (t : ℝ) (ht : t ∈ Icc (min (a j) (y j)) (max (a j) (y j))) :
            ‖Gradient f (Function.update (corner S) j t) j - Gradient f a j‖ ≤ η := by
          let z : Fin n → ℝ := Function.update (corner S) j t
          have hzd : dist z a < δ := hstep_point S j t ht
          have hclose' := hclose (lt_of_lt_of_le hzd (min_le_right r δ₀))
          have hnorm : ‖Gradient f z - Gradient f a‖ < η := by
            simpa [dist_eq_norm] using hclose'
          have hcomponent :=
            (pi_norm_le_iff_of_nonneg (norm_nonneg (Gradient f z - Gradient f a))).mp
              (le_rfl : ‖Gradient f z - Gradient f a‖ ≤ ‖Gradient f z - Gradient f a‖) j
          exact le_of_lt (lt_of_le_of_lt (by simpa using hcomponent) hnorm)
        have hfirst : a j ∈ Icc (min (a j) (y j)) (max (a j) (y j)) :=
          ⟨min_le_left _ _, le_max_left _ _⟩
        have hsecond : y j ∈ Icc (min (a j) (y j)) (max (a j) (y j)) :=
          ⟨min_le_right _ _, le_max_right _ _⟩
        have hinc := (convex_Icc (min (a j) (y j)) (max (a j) (y j))).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht => (hqderiv t ht).hasDerivWithinAt) hqbound hfirst hsecond
        have hqdiff : q (y j) - q (a j) =
            f (corner (insert j S)) - f (corner S) - Gradient f a j * (y j - a j) := by
          simp [q, hcorner_insert S j hj, hcorner_base S j hj]
          ring
        have hcoordle : ‖y j - a j‖ ≤ ‖y - a‖ := hcoord j
        have hstep : ‖f (corner (insert j S)) - f (corner S) -
            Gradient f a j * (y j - a j)‖ ≤ η * ‖y - a‖ := by
          calc
            _ = ‖q (y j) - q (a j)‖ := by rw [hqdiff]
            _ ≤ η * ‖y j - a j‖ := hinc
            _ ≤ η * ‖y - a‖ := mul_le_mul_of_nonneg_left hcoordle (le_of_lt hη)
        have hvec : corner (insert j S) - a = (corner S - a) + Pi.single j (y j - a j) := by
          funext k
          by_cases hkj : k = j
          · subst k
            have hjval : corner S j = a j := by simp [corner, hj]
            simp [hcorner_insert S j hj, Function.update_apply, hjval]
          · simp [hcorner_insert S j hj, Function.update_apply, hkj]
        have hlinear : partialRowCLM (Gradient f a) (corner (insert j S) - a) =
            partialRowCLM (Gradient f a) (corner S - a) + Gradient f a j * (y j - a j) := by
          rw [hvec, map_add]
          simp [partialRowCLM_apply, Pi.single_apply]
        have hres : f (corner (insert j S)) - f a -
            partialRowCLM (Gradient f a) (corner (insert j S) - a) =
            (f (corner S) - f a - partialRowCLM (Gradient f a) (corner S - a)) +
              (f (corner (insert j S)) - f (corner S) - Gradient f a j * (y j - a j)) := by
          rw [hlinear]
          ring
        calc
          ‖f (corner (insert j S)) - f a - partialRowCLM (Gradient f a) (corner (insert j S) - a)‖
              = ‖(f (corner S) - f a - partialRowCLM (Gradient f a) (corner S - a)) +
                  (f (corner (insert j S)) - f (corner S) - Gradient f a j * (y j - a j))‖ := by rw [hres]
          _ ≤ ‖f (corner S) - f a - partialRowCLM (Gradient f a) (corner S - a)‖ +
                ‖f (corner (insert j S)) - f (corner S) - Gradient f a j * (y j - a j)‖ := norm_add_le _ _
          _ ≤ (S.card : ℝ) * η * ‖y - a‖ + η * ‖y - a‖ := add_le_add ih hstep
          _ = ((insert j S).card : ℝ) * η * ‖y - a‖ := by simp [Finset.card_insert_of_notMem hj]; ring
  have hcorner_univ : corner Finset.univ = y := by
    funext j
    simp [corner]
  have hrem : ‖f y - f a - partialRowCLM (Gradient f a) (y - a)‖ ≤
      (n : ℝ) * η * ‖y - a‖ := by
    simpa [hcorner_univ] using herror Finset.univ
  by_cases hya : y = a
  · simp [hya]
    exact hε
  · have hnorm_ne : ‖y - a‖ ≠ 0 := by
      intro hzero
      exact hya (sub_eq_zero.mp (norm_eq_zero.mp hzero))
    have hratio : ‖y - a‖⁻¹ * ‖f y - f a - partialRowCLM (Gradient f a) (y - a)‖ ≤ (n : ℝ) * η := by
      calc
        _ ≤ ‖y - a‖⁻¹ * ((n : ℝ) * η * ‖y - a‖) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = (n : ℝ) * η := by rw [show ‖y - a‖⁻¹ * ((n : ℝ) * η * ‖y - a‖) = (n : ℝ) * η * (‖y - a‖⁻¹ * ‖y - a‖) by ring, inv_mul_cancel₀ hnorm_ne, mul_one]
    have hratio' : ‖y - a‖⁻¹ * ‖f y - f a - partialRowCLM (Gradient f a) (y - a)‖ < ε := lt_of_le_of_lt hratio hcoef
    have hratio0 : 0 ≤ ‖y - a‖⁻¹ * ‖f y - f a - partialRowCLM (Gradient f a) (y - a)‖ :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hratio0] using hratio'


/-- The continuous linear map represented by a finite Jacobian matrix. -/
private noncomputable def jacobianCLM {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => partialRowCLM (fun j => A i j)

private theorem jacobianCLM_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin m) :
    jacobianCLM A v i = ∑ j : Fin n, A i j * v j := by
  simp [jacobianCLM, partialRowCLM_apply]

private theorem partialDerivative_eq_fderiv_single {n m : ℕ}
    {f : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)} (hf : HasFDerivAt f L x)
    (i : Fin m) (j : Fin n) :
    PartialDerivative f x i j = (L (Pi.single j (1 : ℝ))) i := by
  let fi : (Fin n → ℝ) → ℝ := fun z => f z i
  have hproj : HasFDerivAt (fun y : Fin m → ℝ => y i)
      (ContinuousLinearMap.proj i) (f x) := hasFDerivAt_apply (𝕜 := ℝ) i (f x)
  have hfi : HasFDerivAt fi ((ContinuousLinearMap.proj i).comp L) x := by
    simpa [fi, Function.comp_def] using hproj.comp x hf
  have hgrad := gradient_eq_fderiv_single hfi j
  simpa [PartialDerivative, Gradient, fi, ContinuousLinearMap.comp_apply] using hgrad

private theorem hasFDerivAt_of_coordinate_partials {n m : ℕ}
    (f : (Fin n → ℝ) → Fin m → ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hpartial : ∀ x, x ∈ Metric.ball a r → ∀ i : Fin m, ∀ j : Fin n,
      HasDerivAt (fun t : ℝ => f (Function.update x j t) i)
        (PartialDerivative f x i j) (x j))
    (hcont : ∀ i : Fin m, ∀ j : Fin n,
      ContinuousAt (fun x => PartialDerivative f x i j) a) :
    HasFDerivAt f (jacobianCLM (JacobianMatrix f a)) a := by
  classical
  have hpi : HasFDerivAt (fun x i => f x i)
      (ContinuousLinearMap.pi fun i => partialRowCLM (fun j => PartialDerivative f a i j)) a := by
    apply (hasFDerivAt_pi).2
    intro i
    let fi : (Fin n → ℝ) → ℝ := fun x => f x i
    have hpartial_i : ∀ x, x ∈ Metric.ball a r → ∀ j : Fin n,
        HasDerivAt (fun t : ℝ => fi (Function.update x j t)) (Gradient fi x j) (x j) := by
      intro x hx j
      simpa [fi, Gradient, PartialDerivative] using hpartial x hx i j
    have hcont_i : ContinuousAt (fun x => Gradient fi x) a := by
      apply continuousAt_pi.mpr
      intro j
      simpa [fi, Gradient, PartialDerivative] using hcont i j
    have hfi := hasFDerivAt_of_continuous_partials_scalar fi a hr hpartial_i hcont_i
    convert hfi using 1
    · ext x y <;> rfl
  simpa [jacobianCLM, JacobianMatrix] using hpi

/-- The pointwise and global coordinate criteria for Fréchet `C¹` maps on finite-dimensional real spaces. -/
@[book_ref "ra-u03-prop-c1-diff"]
theorem frechetC1_coordinate_criterion {n m : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hU : IsOpen U) :
    (∀ a, a ∈ U → ∀ r, 0 < r → Metric.ball a r ⊆ U →
      (∀ x, x ∈ Metric.ball a r → ∀ i : Fin m, ∀ j : Fin n,
        HasDerivAt (fun t : ℝ => f (Function.update x j t) i)
          (PartialDerivative f x i j) (x j)) →
      (∀ i : Fin m, ∀ j : Fin n, ContinuousAt (fun x => PartialDerivative f x i j) a) →
      ∃ L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ), HasFDerivAt f L a) ∧
    (FrechetC1On U f ↔
      ((∀ x ∈ U, ∀ i : Fin m, ∀ j : Fin n,
          HasDerivAt (fun t : ℝ => f (Function.update x j t) i)
            (PartialDerivative f x i j) (x j)) ∧
        (∀ i : Fin m, ∀ j : Fin n, ContinuousOn (fun x => PartialDerivative f x i j) U))) := by
  constructor
  · intro a ha r hr hball hpartial hcont
    exact ⟨jacobianCLM (JacobianMatrix f a), hasFDerivAt_of_coordinate_partials f a hr hpartial hcont⟩
  · change
      (((∀ x ∈ U, ∃ L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ), HasFDerivAt f L x) ∧
          ContinuousOn (fderiv ℝ f) U) ↔
        ((∀ x ∈ U, ∀ i : Fin m, ∀ j : Fin n,
            HasDerivAt (fun t : ℝ => f (Function.update x j t) i)
              (PartialDerivative f x i j) (x j)) ∧
          ∀ i : Fin m, ∀ j : Fin n, ContinuousOn (fun x => PartialDerivative f x i j) U))
    constructor
    · rintro ⟨hexists, hderivCont⟩
      constructor
      · intro x hx i j
        obtain ⟨L, hL⟩ := hexists x hx
        let fi : (Fin n → ℝ) → ℝ := fun z => f z i
        have hproj : HasFDerivAt (fun y : Fin m → ℝ => y i)
            (ContinuousLinearMap.proj i) (f x) := hasFDerivAt_apply (𝕜 := ℝ) i (f x)
        have hfi : HasFDerivAt fi ((ContinuousLinearMap.proj i).comp L) x := by
          simpa [fi, Function.comp_def] using hproj.comp x hL
        have hgrad := gradient_eq_fderiv_single hfi j
        have hpath := hasDerivAt_update x j (x j)
        have hcomp : HasDerivAt (fi ∘ Function.update x j)
            (((ContinuousLinearMap.proj i).comp L) (Pi.single j (1 : ℝ))) (x j) :=
          HasFDerivAt.comp_hasDerivAt_of_eq (x := x j) hfi hpath (by simp)
        have hcoord : HasDerivAt (fun t : ℝ => f (Function.update x j t) i)
            (Gradient fi x j) (x j) := by
          rw [hgrad]
          simpa [fi, Function.comp_def] using hcomp
        simpa [PartialDerivative, Gradient, fi] using hcoord
      · intro i j
        have hEval : ContinuousOn (fun x => fderiv ℝ f x (Pi.single j (1 : ℝ))) U :=
          (continuousOn_clm_apply.mp hderivCont) (Pi.single j (1 : ℝ))
        have hEvali : ContinuousOn (fun x => (fderiv ℝ f x (Pi.single j (1 : ℝ))) i) U :=
          (continuousOn_pi.mp hEval) i
        have heq (x : Fin n → ℝ) (hx : x ∈ U) :
            PartialDerivative f x i j = (fderiv ℝ f x (Pi.single j (1 : ℝ))) i := by
          obtain ⟨L, hL⟩ := hexists x hx
          have hentry := partialDerivative_eq_fderiv_single hL i j
          calc
            PartialDerivative f x i j = (L (Pi.single j (1 : ℝ))) i := hentry
            _ = (fderiv ℝ f x (Pi.single j (1 : ℝ))) i := by rw [hL.fderiv]
        exact hEvali.congr heq
    · rintro ⟨hpartial, hpartialCont⟩
      have hentry (i : Fin m) (j : Fin n) :
          ContinuousOn (fun x => JacobianMatrix f x i j) U := by
        simpa [JacobianMatrix] using hpartialCont i j
      have hmatrix : ContinuousOn (fun x => JacobianMatrix f x) U := by
        apply continuousOn_pi.mpr
        intro i
        apply continuousOn_pi.mpr
        intro j
        exact hentry i j
      have hderivAt (x : Fin n → ℝ) (hx : x ∈ U) :
          HasFDerivAt f (jacobianCLM (JacobianMatrix f x)) x := by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
        have hlocal : ∀ z, z ∈ Metric.ball x r → ∀ i : Fin m, ∀ j : Fin n,
            HasDerivAt (fun t : ℝ => f (Function.update z j t) i)
              (PartialDerivative f z i j) (z j) := by
          intro z hz i j
          exact hpartial z (hball hz) i j
        have hcontAt (i : Fin m) (j : Fin n) :
            ContinuousAt (fun z => PartialDerivative f z i j) x :=
          (hpartialCont i j).continuousAt (hU.mem_nhds hx)
        exact hasFDerivAt_of_coordinate_partials f x hr hlocal hcontAt
      have hderivExists : ∀ x ∈ U, ∃ L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ), HasFDerivAt f L x := by
        intro x hx
        exact ⟨jacobianCLM (JacobianMatrix f x), hderivAt x hx⟩
      have hclmCont : ContinuousOn (fun x => jacobianCLM (JacobianMatrix f x)) U := by
        apply continuousOn_clm_apply.mpr
        intro v
        apply continuousOn_pi.mpr
        intro i
        have hsum : ContinuousOn (fun x => ∑ j : Fin n, JacobianMatrix f x i j * v j) U := by
          apply continuousOn_finsetSum (Finset.univ : Finset (Fin n))
          intro j hj
          exact (hentry i j).mul continuousOn_const
        simpa [jacobianCLM, partialRowCLM_apply] using hsum
      have hfderivCont : ContinuousOn (fderiv ℝ f) U :=
        hclmCont.congr (fun x hx => (hderivAt x hx).fderiv)
      exact ⟨hderivExists, hfderivCont⟩
end RealAnalysis.Differentiation
