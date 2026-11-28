module

public import Mathlib
public import JordanPick.JordanCurve
public import JordanPick.PicksTheorem.Winding
public meta import WebMeta



@[expose] public section

namespace ComplexHarmonicAnalysis.CauchyTheoryAndResidues

open Bornology Complex Metric MeasureTheory Set
open AffineMap
open scoped Real Topology

/-- For every integer exponent other than `-1`, the unit-circle integral of `z^n` vanishes. -/
@[book_ref "cha-c02-ex-first-integrals"]
theorem unit_circle_zpow_integral_zero (n : ℤ) (hn : n ≠ -1) :
    (∮ z in C((0 : ℂ), (1 : ℝ)), z ^ n) = 0 := by
  simpa using circleIntegral.integral_sub_zpow_of_ne hn (0 : ℂ) (0 : ℂ) 1

/-- The unit-circle integral of `1 / z` is `2πi`. -/
@[book_ref "cha-c02-ex-first-integrals"]
theorem unit_circle_inverse_integral :
    (∮ z in C((0 : ℂ), (1 : ℝ)), (z : ℂ)⁻¹) = 2 * π * I := by
  simpa using circleIntegral.integral_sub_inv_of_mem_ball
    (c := (0 : ℂ)) (w := 0) (R := 1) (mem_ball_self (by norm_num : (0 : ℝ) < 1))

/-- Complex conjugation has the same unit-circle integral as `1 / z`. -/
@[book_ref "cha-c02-ex-first-integrals"]
theorem unit_circle_conjugate_integral :
    (∮ z in C((0 : ℂ), (1 : ℝ)), star z) = 2 * π * I := by
  calc
    (∮ z in C((0 : ℂ), (1 : ℝ)), star z) =
        (∮ z in C((0 : ℂ), (1 : ℝ)), (z : ℂ)⁻¹) := by
      apply circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1)
      intro z hz
      have hnorm : ‖z‖ = 1 := by
        simpa using (mem_sphere_iff_norm.1 hz)
      simpa using (Complex.inv_eq_conj hnorm).symm
    _ = 2 * π * I := unit_circle_inverse_integral

/-- Cauchy's integral formula for a function holomorphic on a neighborhood of a closed disk. -/
@[book_ref "cha-c02-thm-cauchy-formula"]
theorem cauchy_integral_formula
    (U : Set ℂ) (a w : ℂ) (R : ℝ) (f : ℂ → ℂ)
    (hU : IsOpen U) (hclosed : closedBall a R ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hw : w ∈ ball a R) :
    (∮ z in C(a, R), f z / (z - w)) = 2 * π * I * f w := by
  have hcont : ContinuousOn f (closedBall a R) := by
    intro z hz
    exact (hf.differentiableAt (hU.mem_nhds (hclosed hz))).continuousAt.continuousWithinAt
  apply circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty hw hcont
  intro z hz
  exact hf.differentiableAt (hU.mem_nhds (hclosed (ball_subset_closedBall hz.1)))

/-- Cauchy's derivative estimates at the center of a disk. -/
@[book_ref "cha-c02-thm-power-series"]
theorem cauchy_estimates_at_center
    (U : Set ℂ) (a : ℂ) (R M : ℝ) (f : ℂ → ℂ)
    (hU : IsOpen U) (hclosed : closedBall a R ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hR : 0 < R)
    (hM : ∀ z ∈ sphere a R, ‖f z‖ ≤ M) :
    ∀ n : ℕ, ‖iteratedDeriv n f a‖ ≤ n.factorial * M / R ^ n := by
  have hdiff : DifferentiableOn ℂ f (closure (ball a R)) := by
    intro z hz
    exact (hf.differentiableAt
      (hU.mem_nhds (hclosed (closure_ball_subset_closedBall hz)))).differentiableWithinAt
  have hdc : DiffContOnCl ℂ f (ball a R) := by
    exact hdiff.diffContOnCl
  intro n
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdc hM

/-- Liouville's theorem: a bounded entire function is constant. -/
@[book_ref "cha-c02-cor-liouville"]
theorem liouville_theorem {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hb : IsBounded (range f)) :
    ∃ c : ℂ, f = fun _ => c :=
  hf.exists_eq_const_of_bounded hb

open scoped Interval

/-- A globally `C¹` extension of a parameterized piece on a nondegenerate real interval.
This subtype representation keeps the endpoint equations dependent on the curve. -/
abbrev C1Segment (x y : ℂ) (startTime finishTime : ℝ) :=
  {curve : ℝ → ℂ // ContDiff ℝ 1 curve ∧ curve startTime = x ∧ curve finishTime = y}

/-- Reparameterize a `C1Segment` onto the standard unit interval. -/
def C1Segment.toPath {x y : ℂ} {a b : ℝ} (s : C1Segment x y a b) : Path x y := by
  refine ⟨⟨fun t => s.val (lineMap a b (t : ℝ)), ?_⟩, ?_, ?_⟩
  · have hcurve : Continuous s.val := s.property.1.continuous
    fun_prop
  · simpa using s.property.2.1
  · simpa using s.property.2.2

/-- The globally smooth affine segment from `x` to `y`, parameterized on `[0, 1]`. -/
noncomputable def C1Segment.line (x y : ℂ) : C1Segment x y 0 1 := by
  refine ⟨lineMap x y, ⟨?_, ?_, ?_⟩⟩
  · fun_prop
  · simp [AffineMap.lineMap_apply_zero]
  · simp [AffineMap.lineMap_apply_one]

/-- A nonempty finite concatenation of `C¹` pieces. The endpoint indices force adjacent pieces
to join, and the inductive representation is equivalent to a list of joined segments. -/
inductive PiecewiseC1Contour : ℂ → ℂ → Type where
  | segment {x y : ℂ} {a b : ℝ} (hab : a < b) (s : C1Segment x y a b) : PiecewiseC1Contour x y
  | append {x y z : ℂ} (before : PiecewiseC1Contour x y) {a b : ℝ} (hab : a < b)
      (last : C1Segment y z a b) :
      PiecewiseC1Contour x z

/-- The continuous path obtained by concatenating the contour's normalized segments. -/
noncomputable def PiecewiseC1Contour.toPath {x y : ℂ} (γ : PiecewiseC1Contour x y) : Path x y :=
  match γ with
  | .segment _ s => s.toPath
  | .append before _ last => before.toPath.trans last.toPath

/-- Closedness is equality of the contour's endpoints. -/
def PiecewiseC1Contour.IsClosed {x y : ℂ} (_γ : PiecewiseC1Contour x y) : Prop := x = y

/-- Simplicity means that the concatenated path is injective apart from the identified endpoints. -/
noncomputable def PiecewiseC1Contour.IsSimple {x y : ℂ} (γ : PiecewiseC1Contour x y) : Prop :=
  ∀ s t : Set.Icc (0 : ℝ) 1, γ.toPath s = γ.toPath t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

/-- The image of one smooth piece. -/
def C1Segment.image {x y : ℂ} {a b : ℝ} (s : C1Segment x y a b) : Set ℂ :=
  s.val '' Set.Icc a b

/-- The image of a finite piecewise-`C¹` contour. -/
def PiecewiseC1Contour.image {x y : ℂ} (γ : PiecewiseC1Contour x y) : Set ℂ :=
  match γ with
  | .segment _ s => s.image
  | .append before _ last => before.image ∪ last.image

/-- Every finite piecewise-`C¹` contour has a nonempty image. -/
theorem PiecewiseC1Contour.nonempty_image {x y : ℂ} (γ : PiecewiseC1Contour x y) :
    γ.image.Nonempty := by
  induction γ with
  | segment hab s =>
      refine ⟨x, ?_⟩
      change x ∈ s.val '' Set.Icc _ _
      exact ⟨_, ⟨le_rfl, hab.le⟩, s.property.2.1⟩
  | append before hab last ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, Or.inl hw⟩

/-- The image of a smooth segment is compact. -/
theorem C1Segment.isCompact_image {x y : ℂ} {a b : ℝ} (s : C1Segment x y a b) :
    IsCompact s.image := by
  dsimp [C1Segment.image]
  exact isCompact_Icc.image_of_continuousOn s.property.1.continuous.continuousOn

/-- The image of a finite piecewise-`C¹` contour is compact. -/
theorem PiecewiseC1Contour.isCompact_image {x y : ℂ} (γ : PiecewiseC1Contour x y) :
    IsCompact γ.image := by
  induction γ with
  | segment hab s => exact s.isCompact_image
  | append before hab last ih => exact ih.union last.isCompact_image

/-- A point off a compact contour image has positive distance from that image. -/
theorem PiecewiseC1Contour.exists_pos_norm_sub_of_not_mem_image {x p : ℂ}
    (γ : PiecewiseC1Contour x x) (hp : p ∉ γ.image) :
    ∃ δ > 0, ∀ z ∈ γ.image, δ ≤ ‖z - p‖ := by
  have hclosed : _root_.IsClosed γ.image := γ.isCompact_image.isClosed
  have hp' : p ∈ γ.imageᶜ := by simpa using hp
  have hopen : IsOpen γ.imageᶜ := hclosed.isOpen_compl
  rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds hp') with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  by_contra hnot
  have hzball : z ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_not_ge hnot
  have hnotz : z ∉ γ.image := by simpa using hball hzball
  exact hnotz hz

/-- The norm is bounded on the image of every finite piecewise-`C¹` contour. -/
theorem PiecewiseC1Contour.exists_nonneg_norm_bound {x y : ℂ}
    (γ : PiecewiseC1Contour x y) :
    ∃ M ≥ 0, ∀ z ∈ γ.image, ‖z‖ ≤ M := by
  have hbdd : BddAbove ((fun z : ℂ => ‖z‖) '' γ.image) :=
    γ.isCompact_image.bddAbove_image continuous_norm.continuousOn
  let M : ℝ := max (sSup ((fun z : ℂ => ‖z‖) '' γ.image)) 0
  refine ⟨M, le_max_right _ _, ?_⟩
  intro z hz
  dsimp [M]
  exact (le_csSup hbdd ⟨z, hz, rfl⟩).trans (le_max_left _ _)

/-- The complex line integral along a single `C1Segment`. -/
noncomputable def C1Segment.integral {x y : ℂ} {a b : ℝ}
    (s : C1Segment x y a b) (f : ℂ → ℂ) : ℂ :=
  ∫ t in a..b, f (s.val t) * deriv s.val t

/-- Subtraction of continuous integrands commutes with integration along a segment. -/
theorem C1Segment.integral_sub {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (f g : ℂ → ℂ) (U : Set ℂ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (himage : s.image ⊆ U) :
    s.integral (fun z => f z - g z) = s.integral f - s.integral g := by
  have hcurve : ContinuousOn s.val (Set.Icc a b) := s.property.1.continuous.continuousOn
  have hderiv : ContinuousOn (deriv s.val) (Set.Icc a b) :=
    s.property.1.continuous_deriv_one.continuousOn
  have hmaps : ∀ t ∈ Set.Icc a b, s.val t ∈ U := by
    intro t ht
    exact himage ⟨t, ht, rfl⟩
  have hfcont : ContinuousOn (fun t : ℝ => f (s.val t)) (Set.Icc a b) := hf.comp hcurve hmaps
  have hgcont : ContinuousOn (fun t : ℝ => g (s.val t)) (Set.Icc a b) := hg.comp hcurve hmaps
  have hfint : IntervalIntegrable (fun t : ℝ => f (s.val t) * deriv s.val t) volume a b :=
    (hfcont.mul hderiv).intervalIntegrable_of_Icc hab.le
  have hgint : IntervalIntegrable (fun t : ℝ => g (s.val t) * deriv s.val t) volume a b :=
    (hgcont.mul hderiv).intervalIntegrable_of_Icc hab.le
  dsimp [C1Segment.integral]
  rw [show (fun t : ℝ => (f (s.val t) - g (s.val t)) * deriv s.val t) =
      (fun t => f (s.val t) * deriv s.val t - g (s.val t) * deriv s.val t) by
        funext t
        ring, intervalIntegral.integral_sub hfint hgint]

/-- Addition of continuous integrands commutes with integration along a segment. -/
theorem C1Segment.integral_add {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (f g : ℂ → ℂ) (U : Set ℂ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (himage : s.image ⊆ U) :
    s.integral (fun z => f z + g z) = s.integral f + s.integral g := by
  have hcurve : ContinuousOn s.val (Set.Icc a b) := s.property.1.continuous.continuousOn
  have hderiv : ContinuousOn (deriv s.val) (Set.Icc a b) :=
    s.property.1.continuous_deriv_one.continuousOn
  have hmaps : ∀ t ∈ Set.Icc a b, s.val t ∈ U := by
    intro t ht
    exact himage ⟨t, ht, rfl⟩
  have hfcont : ContinuousOn (fun t : ℝ => f (s.val t)) (Set.Icc a b) := hf.comp hcurve hmaps
  have hgcont : ContinuousOn (fun t : ℝ => g (s.val t)) (Set.Icc a b) := hg.comp hcurve hmaps
  have hfint : IntervalIntegrable (fun t : ℝ => f (s.val t) * deriv s.val t) volume a b :=
    (hfcont.mul hderiv).intervalIntegrable_of_Icc hab.le
  have hgint : IntervalIntegrable (fun t : ℝ => g (s.val t) * deriv s.val t) volume a b :=
    (hgcont.mul hderiv).intervalIntegrable_of_Icc hab.le
  dsimp [C1Segment.integral]
  rw [show (fun t : ℝ => (f (s.val t) + g (s.val t)) * deriv s.val t) =
      (fun t => f (s.val t) * deriv s.val t + g (s.val t) * deriv s.val t) by
        funext t
        ring, intervalIntegral.integral_add hfint hgint]

/-- Constant multiplication commutes with integration along a segment. -/
theorem C1Segment.integral_const_mul {x y : ℂ} {a b : ℝ}
    (s : C1Segment x y a b) (c : ℂ) (f : ℂ → ℂ) :
    s.integral (fun z => c * f z) = c * s.integral f := by
  dsimp [C1Segment.integral]
  rw [show (fun t : ℝ => (c * f (s.val t)) * deriv s.val t) =
      (fun t => c * (f (s.val t) * deriv s.val t)) by funext t; ring,
    intervalIntegral.integral_const_mul]

/-- The length of a single `C1Segment`. -/
noncomputable def C1Segment.length {x y : ℂ} {a b : ℝ}
    (s : C1Segment x y a b) : ℝ :=
  ∫ t in a..b, ‖deriv s.val t‖

/-- A smooth segment has nonnegative length. -/
theorem C1Segment.length_nonneg {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) : 0 ≤ s.length := by
  unfold C1Segment.length
  exact intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => norm_nonneg _)

/-- ML bound on a single smooth piece. -/
theorem C1Segment.norm_integral_le {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (f : ℂ → ℂ) (U : Set ℂ) (hf : ContinuousOn f U)
    (himage : s.image ⊆ U) (M : ℝ) (hM : ∀ z ∈ s.image, ‖f z‖ ≤ M) :
    ‖s.integral f‖ ≤ M * s.length := by
  have hderiv : Continuous (deriv s.val) := s.property.1.continuous_deriv_one
  have hcurve : Continuous s.val := s.property.1.continuous
  have hcurveOn : ContinuousOn s.val (Set.Icc a b) := hcurve.continuousOn
  have hmaps : ∀ t ∈ Set.Icc a b, s.val t ∈ U := by
    intro t ht
    exact himage ⟨t, ht, rfl⟩
  have hfun : ContinuousOn (fun t : ℝ => f (s.val t)) (Set.Icc a b) :=
    hf.comp hcurveOn hmaps
  have hderivOn : ContinuousOn (deriv s.val) (Set.Icc a b) := hderiv.continuousOn
  have hintegrand : IntervalIntegrable (fun t => f (s.val t) * deriv s.val t) volume a b :=
    (hfun.mul hderivOn).intervalIntegrable_of_Icc hab.le
  have hmajorant : IntervalIntegrable (fun t : ℝ => M * ‖deriv s.val t‖) volume a b :=
    (continuous_const.mul hderiv.norm).continuousOn.intervalIntegrable_of_Icc hab.le
  have hpoint : ∀ t ∈ Set.Icc a b,
      ‖f (s.val t) * deriv s.val t‖ ≤ M * ‖deriv s.val t‖ := by
    intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ (⟨t, ht, rfl⟩)) (norm_nonneg _)
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioc a b →
      ‖f (s.val t) * deriv s.val t‖ ≤ M * ‖deriv s.val t‖ := by
    filter_upwards with t ht
    exact hpoint t (Ioc_subset_Icc_self ht)
  calc
    ‖s.integral f‖ = ‖∫ t in a..b, f (s.val t) * deriv s.val t‖ := rfl
    _ ≤ ∫ t in a..b, M * ‖deriv s.val t‖ :=
      intervalIntegral.norm_integral_le_of_norm_le hab.le hAE hmajorant
    _ = M * s.length := by
      rw [intervalIntegral.integral_const_mul]
      rfl

/-- Fundamental theorem of calculus along one `C¹` piece. -/
theorem C1Segment.integral_eq_sub {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (f F : ℂ → ℂ) (U : Set ℂ) (hf : ContinuousOn f U)
    (himage : s.image ⊆ U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    s.integral f = F y - F x := by
  have hγcont : ContinuousOn s.val (Set.Icc a b) := s.property.1.continuous.continuousOn
  have hγderiv : ContinuousOn (deriv s.val) (Set.Icc a b) :=
    s.property.1.continuous_deriv_one.continuousOn
  have hmaps : ∀ t ∈ Set.Icc a b, s.val t ∈ U := by
    intro t ht
    exact himage ⟨t, ht, rfl⟩
  have hfun : ContinuousOn (fun t : ℝ => f (s.val t)) (Set.Icc a b) :=
    hf.comp hγcont hmaps
  have hint : IntervalIntegrable (fun t => f (s.val t) * deriv s.val t) volume a b :=
    (hfun.mul hγderiv).intervalIntegrable_of_Icc hab.le
  have hchain : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => F (s.val t)) (f (s.val t) * deriv s.val t) t := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have hz : s.val t ∈ U := hmaps t ht
    have hF' : HasDerivAt F (f (s.val t)) (s.val t) := hF _ hz
    have hγ' : HasDerivAt s.val (deriv s.val t) t :=
      (s.property.1.differentiable_one t).hasDerivAt
    convert (hF'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ' using 1 <;>
      simp [Function.comp_def, mul_comm]
  dsimp [C1Segment.integral]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hchain hint]
  simp [s.property.2.1, s.property.2.2]

/-- FTC along a piece whose image lies in a set where the primitive derivative is given within. -/
theorem C1Segment.integral_eq_sub_of_hasDerivWithinAt {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (f F : ℂ → ℂ) (T : Set ℂ)
    (hf : ContinuousOn f T) (himage : s.image ⊆ T)
    (hF : ∀ z ∈ T, HasDerivWithinAt F (f z) T z) :
    s.integral f = F y - F x := by
  have hγcont : ContinuousOn s.val (Set.Icc a b) := s.property.1.continuous.continuousOn
  have hγderiv : ContinuousOn (deriv s.val) (Set.Icc a b) :=
    s.property.1.continuous_deriv_one.continuousOn
  have hmaps : ∀ t ∈ Set.Icc a b, s.val t ∈ T := by
    intro t ht
    exact himage ⟨t, ht, rfl⟩
  have hfun : ContinuousOn (fun t : ℝ => f (s.val t)) (Set.Icc a b) :=
    hf.comp hγcont hmaps
  have hint : IntervalIntegrable (fun t => f (s.val t) * deriv s.val t) volume a b :=
    (hfun.mul hγderiv).intervalIntegrable_of_Icc hab.le
  have hFcont : ContinuousOn F T := fun z hz => (hF z hz).continuousWithinAt
  have hcompCont : ContinuousOn (fun t : ℝ => F (s.val t)) (Set.Icc a b) :=
    hFcont.comp hγcont hmaps
  have hchain : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun t => F (s.val t)) (f (s.val t) * deriv s.val t) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hz : s.val t ∈ T := hmaps t htIcc
    have hnear : ∀ᶠ u in 𝓝 t, s.val u ∈ T := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hmaps u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hγ' : HasDerivAt s.val (deriv s.val t) t :=
      (s.property.1.differentiable_one t).hasDerivAt
    exact HasDerivWithinAt.comp_hasDerivAt
      (hh₂ := hF (s.val t) hz) (hh := hγ') (ht := hnear)
  dsimp [C1Segment.integral]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcompCont hchain hint]
  simp [s.property.2.1, s.property.2.2]

/-- Complex line integral along a finite piecewise-`C¹` contour. -/
@[book_ref "cha-c02-def-contour-integral"]
noncomputable def contourIntegral {x y : ℂ} (f : ℂ → ℂ) : PiecewiseC1Contour x y → ℂ
  | .segment _ s => s.integral f
  | .append before _ last => contourIntegral f before + last.integral f

/-- Segment integrals depend only on the integrand's values on the segment image. -/
theorem C1Segment.integral_congr_on_image {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (f g : ℂ → ℂ)
    (hfg : ∀ z ∈ s.image, f z = g z) : s.integral f = s.integral g := by
  unfold C1Segment.integral
  refine intervalIntegral.integral_congr ?_
  intro t ht
  have htIcc : t ∈ Set.Icc a b := by
    rw [uIcc_of_le hab.le] at ht
    exact ht
  change f (s.val t) * deriv s.val t = g (s.val t) * deriv s.val t
  rw [hfg (s.val t) ⟨t, htIcc, rfl⟩]

/-- A contour integral depends only on the integrand's values on its image. -/
theorem contourIntegral_congr_on_image {x y : ℂ} (γ : PiecewiseC1Contour x y)
    (f g : ℂ → ℂ) (hfg : ∀ z ∈ γ.image, f z = g z) :
    contourIntegral f γ = contourIntegral g γ := by
  induction γ with
  | segment hab s => exact C1Segment.integral_congr_on_image hab s f g hfg
  | append before hab last ih =>
      have hbefore : ∀ z ∈ before.image, f z = g z := fun z hz => hfg z (Or.inl hz)
      have hlast : ∀ z ∈ last.image, f z = g z := fun z hz => hfg z (Or.inr hz)
      change contourIntegral f before + last.integral f =
        contourIntegral g before + last.integral g
      rw [ih hbefore, C1Segment.integral_congr_on_image hab last f g hlast]

/-- Subtraction of functions continuous on a contour image commutes with contour integration. -/
theorem contourIntegral_sub_of_continuousOn {x y : ℂ} (f g : ℂ → ℂ)
    (γ : PiecewiseC1Contour x y) (U : Set ℂ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (himage : γ.image ⊆ U) :
    contourIntegral (fun z => f z - g z) γ = contourIntegral f γ - contourIntegral g γ := by
  induction γ with
  | segment hab s => exact C1Segment.integral_sub hab s f g U hf hg himage
  | append before hab last ih =>
      have hbefore : before.image ⊆ U := fun z hz => himage (Or.inl hz)
      have hlast : last.image ⊆ U := fun z hz => himage (Or.inr hz)
      change contourIntegral (fun z => f z - g z) before +
          last.integral (fun z => f z - g z) =
        (contourIntegral f before + last.integral f) -
          (contourIntegral g before + last.integral g)
      rw [ih hbefore, C1Segment.integral_sub hab last f g U hf hg hlast]
      ring

/-- Length of a finite piecewise-`C¹` contour. -/
@[book_ref "cha-c02-def-contour-integral"]
noncomputable def contourLength {x y : ℂ} : PiecewiseC1Contour x y → ℝ
  | .segment _ s => s.length
  | .append before _ last => contourLength before + last.length

/-- Addition of continuous integrands commutes with contour integration. -/
theorem contourIntegral_add_of_continuousOn {x y : ℂ} (f g : ℂ → ℂ)
    (γ : PiecewiseC1Contour x y) (U : Set ℂ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (himage : γ.image ⊆ U) :
    contourIntegral (fun z => f z + g z) γ = contourIntegral f γ + contourIntegral g γ := by
  induction γ with
  | segment hab s => exact C1Segment.integral_add hab s f g U hf hg himage
  | append before hab last ih =>
      have hbefore : before.image ⊆ U := fun z hz => himage (Or.inl hz)
      have hlast : last.image ⊆ U := fun z hz => himage (Or.inr hz)
      change contourIntegral (fun z => f z + g z) before +
          last.integral (fun z => f z + g z) =
        (contourIntegral f before + last.integral f) +
          (contourIntegral g before + last.integral g)
      rw [ih hbefore, C1Segment.integral_add hab last f g U hf hg hlast]
      ring

/-- Constant multiplication commutes with contour integration. -/
theorem contourIntegral_const_mul {x y : ℂ} (c : ℂ) (f : ℂ → ℂ)
    (γ : PiecewiseC1Contour x y) :
    contourIntegral (fun z => c * f z) γ = c * contourIntegral f γ := by
  induction γ with
  | segment hab s => exact C1Segment.integral_const_mul s c f
  | append before hab last ih =>
      change contourIntegral (fun z => c * f z) before +
          last.integral (fun z => c * f z) =
        c * (contourIntegral f before + last.integral f)
      rw [ih, C1Segment.integral_const_mul]
      ring
/-- A zero integrand has zero contour integral. -/
theorem contourIntegral_zero {x y : ℂ} (γ : PiecewiseC1Contour x y) :
    contourIntegral (fun _ => (0 : ℂ)) γ = 0 := by
  induction γ with
  | segment hab s => simp [contourIntegral, C1Segment.integral]
  | append before hab last ih => simp [contourIntegral, ih, C1Segment.integral]

/-- Finite sums of continuous contour integrands integrate termwise. -/
theorem contourIntegral_finset_sum_of_continuousOn {ι : Type*} [DecidableEq ι] {x y : ℂ}
    (T : Finset ι) (F : ι → ℂ → ℂ) (γ : PiecewiseC1Contour x y) (U : Set ℂ)
    (hF : ∀ i ∈ T, ContinuousOn (F i) U) (himage : γ.image ⊆ U) :
    contourIntegral (fun z => ∑ i ∈ T, F i z) γ =
      ∑ i ∈ T, contourIntegral (F i) γ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [contourIntegral_zero]
  | @insert i T hi ih =>
      have hFtail : ∀ j ∈ T, ContinuousOn (F j) U := by
        intro j hj
        exact hF j (Finset.mem_insert_of_mem hj)
      have hsumcont : ContinuousOn (fun z => ∑ j ∈ T, F j z) U :=
        continuousOn_finsetSum T hFtail
      have hFi : ContinuousOn (F i) U := hF i (Finset.mem_insert_self i T)
      have hsplit : (fun z => ∑ j ∈ insert i T, F j z) =
          fun z => F i z + ∑ j ∈ T, F j z := by
        funext z
        simp [hi]
      rw [hsplit, contourIntegral_add_of_continuousOn (F i)
        (fun z => ∑ j ∈ T, F j z) γ U hFi hsumcont himage, ih hFtail]
      simp [hi]

/-- A finite piecewise-`C¹` contour has nonnegative length. -/
theorem contourLength_nonneg {x y : ℂ} (γ : PiecewiseC1Contour x y) : 0 ≤ contourLength γ := by
  induction γ with
  | segment hab s => exact C1Segment.length_nonneg hab s
  | append before hab last ih => exact add_nonneg ih (C1Segment.length_nonneg hab last)

/-- The complex integral definition of the index of a closed contour around a point off its image.
The winding lemma below the textbook definition asserts that this value is an integer. -/
@[book_ref "cha-c02-def-winding"]
noncomputable def windingNumber {x : ℂ} (γ : PiecewiseC1Contour x x) (a : ℂ)
    (_ha : a ∉ γ.image) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * contourIntegral (fun z => (z - a)⁻¹) γ

/-- On one nonvanishing C¹ piece, exponentiating the logarithmic-derivative integral gives the
endpoint ratio. -/
theorem C1Segment.exp_integral_inv_sub {x y p : ℂ} {a b : ℝ}
    (hab : a < b) (s : C1Segment x y a b)
    (hp : ∀ t ∈ Icc a b, s.val t ≠ p) :
    Complex.exp (s.integral (fun z => (z - p)⁻¹)) = (y - p) / (x - p) := by
  let clamp : ℝ → ℝ := fun t => max a (min b t)
  have hclamp : Continuous clamp := by fun_prop
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc a b := by
    constructor
    · exact le_max_left _ _
    · exact (max_le_iff).2 ⟨hab.le, min_le_left _ _⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc a b) : clamp t = t := by
    simp [clamp, max_eq_right ht.1, min_eq_right ht.2]
  let g : ℝ → ℂ := fun t => (s.val (clamp t) - p)⁻¹ * deriv s.val (clamp t)
  have hcurve : Continuous s.val := s.property.1.continuous
  have hderiv : Continuous (deriv s.val) := s.property.1.continuous_deriv_one
  have hnum : Continuous (fun t : ℝ => deriv s.val (clamp t)) := hderiv.comp hclamp
  have hden : Continuous (fun t : ℝ => s.val (clamp t) - p) :=
    (hcurve.comp hclamp).sub continuous_const
  have hden_ne (t : ℝ) : s.val (clamp t) - p ≠ 0 :=
    sub_ne_zero.mpr (hp (clamp t) (hclamp_mem t))
  have hg : Continuous g := by
    dsimp [g]
    exact (Continuous.inv₀ hden hden_ne).mul hnum
  let J : ℝ → ℂ := fun t => ∫ u in a..t, g u
  let Q : ℝ → ℂ := fun t => (s.val t - p) * Complex.exp (-J t)
  letI realSpace : NormedSpace ℝ ℂ := NormedAlgebra.toNormedSpace ℂ
  have hJ' (t : ℝ) : HasDerivAt J (g t) t := by
    dsimp [J]
    exact (hg.integral_hasStrictDerivAt a t).hasDerivAt
  have hJcont : Continuous J :=
    continuous_iff_continuousAt.mpr fun t => (hJ' t).continuousAt
  have hQcont : Continuous Q := by
    dsimp [Q]
    exact (hcurve.sub continuous_const).mul (Complex.continuous_exp.comp hJcont.neg)
  have hJ_eq (t : ℝ) (ht : t ∈ Icc a b) :
      g t = (s.val t - p)⁻¹ * deriv s.val t := by
    simp [g, hclamp_eq ht]
  have hQ' (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Q 0 t := by
    have hγ : HasDerivAt (fun u : ℝ => s.val u - p) (deriv s.val t) t :=
      (s.property.1.differentiable_one t).hasDerivAt.sub_const p
    have hI := hJ' t
    have hE : HasDerivAt (fun u : ℝ => Complex.exp (-J u))
        (Complex.exp (-J t) * (-g t)) t := by
      convert (((Complex.hasDerivAt_exp (-J t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hI.neg) using 1 <;>
        simp [Function.comp_def, mul_comm]
    have hprod : HasDerivAt Q
        (deriv s.val t * Complex.exp (-J t) +
          (s.val t - p) * (Complex.exp (-J t) * (-g t))) t := by
      convert hγ.mul hE using 1
    have hdenom : s.val t - p ≠ 0 := sub_ne_zero.mpr (hp t ht)
    have hcancel : deriv s.val t * Complex.exp (-J t) +
        (s.val t - p) * (Complex.exp (-J t) * (-g t)) = 0 := by
      rw [hJ_eq t ht]
      field_simp [hdenom]
      ring
    rwa [hcancel] at hprod
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hQcont.continuousOn
    (fun t ht => hQ' t (Ioo_subset_Icc_self ht))
    (by simp : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume a b)
  have hQeq : Q b = Q a := by
    have hdiff : Q b - Q a = 0 := by simpa using hFTC.symm
    exact sub_eq_zero.mp hdiff
  have hJa : J a = 0 := by simp [J]
  have hendpoint : (y - p) * Complex.exp (-J b) = x - p := by
    simpa [Q, hJa, s.property.2.1, s.property.2.2] using hQeq
  have hscaled : y - p = (x - p) * Complex.exp (J b) := by
    rw [Complex.exp_neg] at hendpoint
    field_simp [Complex.exp_ne_zero] at hendpoint
    simpa [mul_comm] using hendpoint
  have hx : x - p ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa [s.property.2.1] using hp a (left_mem_Icc.mpr hab.le)
  have hratio : Complex.exp (J b) = (y - p) / (x - p) := by
    calc
      Complex.exp (J b) = (x - p) * Complex.exp (J b) / (x - p) := by field_simp [hx]
      _ = (y - p) / (x - p) := by rw [hscaled]
  have hJb : J b = s.integral (fun z => (z - p)⁻¹) := by
    dsimp [J, C1Segment.integral]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    have ht' : t ∈ Icc a b := by
      rw [uIcc_of_le hab.le] at ht
      exact ht
    simp [g, hclamp_eq ht']
  rw [← hJb]
  exact hratio

theorem C1Segment.start_mem_image {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) : x ∈ s.image := by
  exact ⟨a, ⟨le_rfl, hab.le⟩, s.property.2.1⟩

theorem C1Segment.finish_mem_image {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) : y ∈ s.image := by
  exact ⟨b, ⟨hab.le, le_rfl⟩, s.property.2.2⟩

theorem PiecewiseC1Contour.source_mem_image {x y : ℂ} (γ : PiecewiseC1Contour x y) :
    x ∈ γ.image := by
  induction γ with
  | segment hab s => exact C1Segment.start_mem_image hab s
  | append before hab last ih => exact Or.inl ih

theorem PiecewiseC1Contour.target_mem_image {x y : ℂ} (γ : PiecewiseC1Contour x y) :
    y ∈ γ.image := by
  induction γ with
  | segment hab s => exact C1Segment.finish_mem_image hab s
  | append before hab last ih => exact Or.inr (C1Segment.finish_mem_image hab last)

/-- Exponentiating the logarithmic-derivative integral along a piecewise-C¹ chain gives the
endpoint ratio. -/
theorem PiecewiseC1Contour.exp_integral_inv_sub {x y p : ℂ}
    (γ : PiecewiseC1Contour x y) (hp : p ∉ γ.image) :
    Complex.exp (contourIntegral (fun z => (z - p)⁻¹) γ) = (y - p) / (x - p) := by
  induction γ with
  | segment hab s =>
      apply C1Segment.exp_integral_inv_sub hab s
      intro t ht htp
      exact hp ⟨t, ht, htp⟩
  | append before hab last ih =>
      rename_i y₀ z₀ a b
      have hbefore : p ∉ before.image := fun h => hp (Or.inl h)
      have hlast : p ∉ last.image := fun h => hp (Or.inr h)
      have hx : x - p ≠ 0 := sub_ne_zero.mpr (by
        intro hxp
        apply hbefore
        simpa [hxp] using PiecewiseC1Contour.source_mem_image before)
      have hy : y₀ - p ≠ 0 := sub_ne_zero.mpr (by
        intro hyp
        apply hlast
        simpa [hyp] using C1Segment.start_mem_image hab last)
      have hlast_point : ∀ t ∈ Icc a b, last.val t ≠ p := by
        intro t ht htp
        apply hlast
        exact ⟨t, ht, htp⟩
      have hlastExp := C1Segment.exp_integral_inv_sub hab last hlast_point
      change Complex.exp (contourIntegral (fun z => (z - p)⁻¹) before +
        last.integral (fun z => (z - p)⁻¹)) = (z₀ - p) / (x - p)
      rw [Complex.exp_add, ih hbefore, hlastExp]
      field_simp [hx, hy]

/-- The contour-integral winding value is integer-valued. -/
theorem windingNumber_is_integer {x : ℂ} (γ : PiecewiseC1Contour x x) (p : ℂ)
    (hp : p ∉ γ.image) : ∃ n : ℤ, windingNumber γ p hp = (n : ℂ) := by
  have hx : x - p ≠ 0 := sub_ne_zero.mpr (by
    intro hxp
    apply hp
    simpa [hxp] using PiecewiseC1Contour.source_mem_image γ)
  have hexp : Complex.exp (contourIntegral (fun z => (z - p)⁻¹) γ) = 1 := by
    simpa [div_self hx] using PiecewiseC1Contour.exp_integral_inv_sub γ hp
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  unfold windingNumber
  rw [hn]
  field_simp [Complex.two_pi_I_ne_zero]

/-- ML estimate for a piecewise-`C¹` contour. -/
@[book_ref "cha-c02-lem-ml-ftc"]
theorem contourIntegral_norm_le {x y : ℂ} (f : ℂ → ℂ) (γ : PiecewiseC1Contour x y)
    (U : Set ℂ) (hf : ContinuousOn f U) (himage : γ.image ⊆ U)
    (M : ℝ) (hM : ∀ z ∈ γ.image, ‖f z‖ ≤ M) :
    ‖contourIntegral f γ‖ ≤ M * contourLength γ := by
  induction γ with
  | segment hab s =>
      exact C1Segment.norm_integral_le hab s f U hf himage M hM
  | append before hab last ih =>
      have hbefore : before.image ⊆ U := fun z hz => himage (Or.inl hz)
      have hlast : last.image ⊆ U := fun z hz => himage (Or.inr hz)
      have hMbefore : ∀ z ∈ before.image, ‖f z‖ ≤ M := fun z hz => hM z (Or.inl hz)
      have hMlast : ∀ z ∈ last.image, ‖f z‖ ≤ M := fun z hz => hM z (Or.inr hz)
      calc
        ‖contourIntegral f (.append before hab last)‖ =
            ‖contourIntegral f before + last.integral f‖ := rfl
        _ ≤ ‖contourIntegral f before‖ + ‖last.integral f‖ := norm_add_le _ _
        _ ≤ M * contourLength before + M * last.length :=
          add_le_add (ih hbefore hMbefore)
            (C1Segment.norm_integral_le hab last f U hf hlast M hMlast)
        _ = M * contourLength (.append before hab last) := by rw [contourLength, mul_add]

/-- The logarithmic-derivative kernels for nearby points differ by an ML-controlled amount. -/
theorem contourIntegral_inv_sub_difference_norm_le {x : ℂ} (γ : PiecewiseC1Contour x x)
    {p q : ℂ} (hp : p ∉ γ.image) (hq : q ∉ γ.image) {δ : ℝ} (hδ : 0 < δ)
    (hδp : ∀ z ∈ γ.image, δ ≤ ‖z - p‖) (hqp : ‖q - p‖ < δ / 2) :
    ‖contourIntegral (fun z => (z - q)⁻¹ - (z - p)⁻¹) γ‖ ≤
      (2 * ‖q - p‖ / δ ^ 2) * contourLength γ := by
  let U : Set ℂ := {z | z ≠ q ∧ z ≠ p}
  have himage : γ.image ⊆ U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · intro h
      exact hq (by simpa [h] using hz)
    · intro h
      exact hp (by simpa [h] using hz)
  have hfq : ContinuousOn (fun z : ℂ => (z - q)⁻¹) U := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr hz.1
  have hfp : ContinuousOn (fun z : ℂ => (z - p)⁻¹) U := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr hz.2
  have hdiffcont : ContinuousOn (fun z : ℂ => (z - q)⁻¹ - (z - p)⁻¹) U := hfq.sub hfp
  have hbound : ∀ z ∈ γ.image,
      ‖(z - q)⁻¹ - (z - p)⁻¹‖ ≤ 2 * ‖q - p‖ / δ ^ 2 := by
    intro z hz
    have hpz : z - p ≠ 0 := sub_ne_zero.mpr (by
      intro h
      exact hp (by simpa [h] using hz))
    have hqz : z - q ≠ 0 := sub_ne_zero.mpr (by
      intro h
      exact hq (by simpa [h] using hz))
    have htriangle : ‖z - p‖ ≤ ‖z - q‖ + ‖q - p‖ := by
      simpa [dist_eq_norm] using dist_triangle z q p
    have hδq : δ / 2 ≤ ‖z - q‖ := by linarith [hδp z hz, htriangle]
    have hkernel : (z - q)⁻¹ - (z - p)⁻¹ =
        (q - p) * ((z - q)⁻¹ * (z - p)⁻¹) := by
      field_simp [hpz, hqz] <;> ring
    have hqinv : ‖z - q‖⁻¹ ≤ (δ / 2)⁻¹ :=
      (inv_le_inv₀ (norm_pos_iff.mpr hqz) (by positivity)).2 hδq
    have hpinv : ‖z - p‖⁻¹ ≤ δ⁻¹ :=
      (inv_le_inv₀ (norm_pos_iff.mpr hpz) hδ).2 (hδp z hz)
    calc
      ‖(z - q)⁻¹ - (z - p)⁻¹‖ =
          ‖q - p‖ * ‖z - q‖⁻¹ * ‖z - p‖⁻¹ := by
        rw [hkernel, norm_mul, norm_mul, norm_inv, norm_inv]
        ring
      _ ≤ ‖q - p‖ * (δ / 2)⁻¹ * ‖z - p‖⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqinv (norm_nonneg _))
          (inv_nonneg.2 (norm_nonneg _))
      _ ≤ ‖q - p‖ * (δ / 2)⁻¹ * δ⁻¹ :=
        mul_le_mul_of_nonneg_left hpinv
          (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (by positivity)))
      _ = 2 * ‖q - p‖ / δ ^ 2 := by
        field_simp [ne_of_gt hδ]
  exact contourIntegral_norm_le _ γ U hdiffcont himage _ hbound

/-- The winding number is locally constant away from the contour image. -/
theorem windingNumber_locally_constant {x : ℂ} (γ : PiecewiseC1Contour x x)
  (p : ℂ) (hp : p ∉ γ.image) :
    ∃ ε > 0, ∀ q, dist q p < ε →
      ∃ hq : q ∉ γ.image, windingNumber γ q hq = windingNumber γ p hp := by
  obtain ⟨δ, hδ, hδp⟩ := γ.exists_pos_norm_sub_of_not_mem_image hp
  let K : ℂ := (2 * π * I : ℂ)⁻¹
  let C : ℝ := ‖K‖ * (2 / δ ^ 2) * contourLength γ
  let ε : ℝ := min (δ / 2) (1 / (C + 1))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (norm_nonneg _) (div_nonneg (by norm_num) (sq_nonneg δ)))
      (contourLength_nonneg γ)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  refine ⟨ε, hε, ?_⟩
  intro q hqp
  have hnormqp : ‖q - p‖ < ε := by simpa [dist_eq_norm] using hqp
  have hsmallδ : ‖q - p‖ < δ / 2 := lt_of_lt_of_le hnormqp (min_le_left _ _)
  have hq : q ∉ γ.image := by
    intro hq'
    have hdist := hδp q hq'
    linarith
  refine ⟨hq, ?_⟩
  have hsmallC : ‖q - p‖ < 1 / (C + 1) := lt_of_lt_of_le hnormqp (min_le_right _ _)
  let U : Set ℂ := {z | z ≠ q ∧ z ≠ p}
  have himage : γ.image ⊆ U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · intro h
      exact hq (by simpa [h] using hz)
    · intro h
      exact hp (by simpa [h] using hz)
  have hqcont : ContinuousOn (fun z : ℂ => (z - q)⁻¹) U := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr hz.1
  have hpcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹) U := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr hz.2
  have hsub := contourIntegral_sub_of_continuousOn
    (fun z : ℂ => (z - q)⁻¹) (fun z => (z - p)⁻¹) γ U hqcont hpcont himage
  have hwind : windingNumber γ q hq - windingNumber γ p hp =
      K * contourIntegral (fun z : ℂ => (z - q)⁻¹ - (z - p)⁻¹) γ := by
    simp only [windingNumber, K]
    rw [hsub]
    ring
  have hnorm : ‖windingNumber γ q hq - windingNumber γ p hp‖ ≤ C * ‖q - p‖ := by
    rw [hwind, norm_mul]
    calc
      ‖K‖ * ‖contourIntegral (fun z : ℂ => (z - q)⁻¹ - (z - p)⁻¹) γ‖ ≤
          ‖K‖ * ((2 * ‖q - p‖ / δ ^ 2) * contourLength γ) := by
            exact mul_le_mul_of_nonneg_left
              (contourIntegral_inv_sub_difference_norm_le γ hp hq hδ hδp hsmallδ)
              (norm_nonneg _)
      _ = C * ‖q - p‖ := by dsimp [C, K]; ring
  have hCden : 0 < C + 1 := by linarith
  have hnormlt : ‖windingNumber γ q hq - windingNumber γ p hp‖ < 1 := by
    apply lt_of_le_of_lt hnorm
    calc
      C * ‖q - p‖ ≤ C * (1 / (C + 1)) :=
        mul_le_mul_of_nonneg_left hsmallC.le hC
      _ = C / (C + 1) := by ring
      _ < 1 := (div_lt_one hCden).2 (by linarith)
  obtain ⟨nq, hnq⟩ := windingNumber_is_integer γ q hq
  obtain ⟨np, hnp⟩ := windingNumber_is_integer γ p hp
  have hInt : ‖((nq - np : ℤ) : ℂ)‖ < 1 := by
    simpa [hnq, hnp, Int.cast_sub] using hnormlt
  have hReal : |((nq - np : ℤ) : ℝ)| < 1 := by
    rw [Complex.norm_intCast] at hInt
    exact hInt
  have hEq : nq = np := by
    have hzero : nq - np = 0 := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hReal
      exact hReal
    exact sub_eq_zero.mp hzero
  rw [hnq, hnp, hEq]

/-- A locally constant winding number is constant on every connected subset of the complement. -/
theorem windingNumber_eq_of_connected {x : ℂ} (γ : PiecewiseC1Contour x x) {S : Set ℂ}
    (hS : IsConnected S) (hScomp : S ⊆ γ.imageᶜ) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) :
    windingNumber γ p (hScomp hp) = windingNumber γ q (hScomp hq) := by
  let Wp : ℂ := windingNumber γ p (hScomp hp)
  let A : Set ℂ := {z | ∃ hz : z ∉ γ.image, windingNumber γ z hz = Wp}
  let B : Set ℂ := {z | ∃ hz : z ∉ γ.image, windingNumber γ z hz ≠ Wp}
  have hAopen : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    rcases hz with ⟨hzimg, hzEq⟩
    obtain ⟨ε, hε, hlocal⟩ := windingNumber_locally_constant γ z hzimg
    refine ⟨ε, hε, ?_⟩
    intro y hy
    obtain ⟨hyimg, hyEq⟩ := hlocal y hy
    exact ⟨hyimg, hyEq.trans hzEq⟩
  have hBopen : IsOpen B := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    rcases hz with ⟨hzimg, hzNe⟩
    obtain ⟨ε, hε, hlocal⟩ := windingNumber_locally_constant γ z hzimg
    refine ⟨ε, hε, ?_⟩
    intro y hy
    obtain ⟨hyimg, hyEq⟩ := hlocal y hy
    refine ⟨hyimg, ?_⟩
    intro hyWp
    exact hzNe (hyEq.symm.trans hyWp)
  have hdisjoint : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨hzimg, hzEq⟩ := hzA
    obtain ⟨hzimg', hzNe⟩ := hzB
    exact hzNe (by simpa using hzEq)
  have hcover : S ⊆ A ∪ B := by
    intro z hzS
    have hzimg : z ∉ γ.image := by simpa using hScomp hzS
    by_cases hzEq : windingNumber γ z hzimg = Wp
    · exact Or.inl ⟨hzimg, hzEq⟩
    · exact Or.inr ⟨hzimg, hzEq⟩
  have hSA : (S ∩ A).Nonempty := by
    refine ⟨p, hp, ?_⟩
    exact ⟨hScomp hp, rfl⟩
  have hsubset : S ⊆ A :=
    hS.isPreconnected.subset_left_of_subset_union hAopen hBopen hdisjoint hcover hSA
  obtain ⟨hqimg, hqEq⟩ := hsubset hq
  simpa [Wp] using hqEq.symm

/-- The winding number vanishes when the point is sufficiently far from the contour image. -/
theorem windingNumber_eq_zero_of_norm_gt {x : ℂ} (γ : PiecewiseC1Contour x x)
    {p : ℂ} (hp : p ∉ γ.image) {M : ℝ}
    (hM : ∀ z ∈ γ.image, ‖z‖ ≤ M)
    (hfar : M + ‖(2 * π * I : ℂ)⁻¹‖ * contourLength γ < ‖p‖) :
    windingNumber γ p hp = 0 := by
  let K : ℂ := (2 * π * I : ℂ)⁻¹
  let A : ℝ := ‖K‖ * contourLength γ
  let δ : ℝ := ‖p‖ - M
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (norm_nonneg _) (contourLength_nonneg γ)
  have hAδ : A < δ := by
    dsimp [A, δ, K]
    linarith
  have hδ : 0 < δ := by linarith
  let U : Set ℂ := {z | z ≠ p}
  have himage : γ.image ⊆ U := by
    intro z hz hzp
    apply hp
    simpa [hzp] using hz
  have hcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹) U := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr hz
  have hδz : ∀ z ∈ γ.image, δ ≤ ‖z - p‖ := by
    intro z hz
    have htriangle : ‖p‖ ≤ ‖z - p‖ + ‖z‖ := by
      calc
        ‖p‖ = ‖(p - z) + z‖ := by congr 1; ring
        _ ≤ ‖p - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - p‖ + ‖z‖ := by rw [norm_sub_rev]
    dsimp [δ]
    linarith [htriangle, hM z hz]
  have hbound : ∀ z ∈ γ.image, ‖(z - p)⁻¹‖ ≤ δ⁻¹ := by
    intro z hz
    have hδz' := hδz z hz
    have hnormpos : 0 < ‖z - p‖ := hδ.trans_le hδz'
    rw [norm_inv]
    exact (inv_le_inv₀ hnormpos hδ).2 hδz'
  have hInt := contourIntegral_norm_le
    (fun z : ℂ => (z - p)⁻¹) γ U hcont himage δ⁻¹ hbound
  have hnorm : ‖windingNumber γ p hp‖ ≤ A / δ := by
    change ‖K * contourIntegral (fun z : ℂ => (z - p)⁻¹) γ‖ ≤ A / δ
    rw [norm_mul]
    calc
      ‖K‖ * ‖contourIntegral (fun z : ℂ => (z - p)⁻¹) γ‖ ≤
          ‖K‖ * (δ⁻¹ * contourLength γ) :=
        mul_le_mul_of_nonneg_left hInt (norm_nonneg _)
      _ = A / δ := by dsimp [A]; ring
  have hnormlt : ‖windingNumber γ p hp‖ < 1 :=
    lt_of_le_of_lt hnorm ((div_lt_one hδ).2 hAδ)
  obtain ⟨n, hn⟩ := windingNumber_is_integer γ p hp
  have hIntComplex : ‖(n : ℂ)‖ < 1 := by simpa only [hn] using hnormlt
  have hIntReal : |(n : ℝ)| < 1 := by
    rw [Complex.norm_intCast] at hIntComplex
    exact hIntComplex
  have hnzero : n = 0 := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hIntReal
    exact hIntReal
  rw [hn, hnzero]
  norm_num

/-- The winding number vanishes throughout every unbounded connected subset of the complement. -/
theorem windingNumber_eq_zero_of_unbounded_connected {x : ℂ} (γ : PiecewiseC1Contour x x)
    {S : Set ℂ} (hS : IsConnected S) (hScomp : S ⊆ γ.imageᶜ)
    (hSunbounded : ¬ IsBounded S) :
    ∀ p (hp : p ∈ S), windingNumber γ p (hScomp hp) = 0 := by
  obtain ⟨M, _hM0, hM⟩ := γ.exists_nonneg_norm_bound
  let K : ℂ := (2 * π * I : ℂ)⁻¹
  let radius : ℝ := M + ‖K‖ * contourLength γ + 1
  have hnot_subset : ¬ S ⊆ Metric.closedBall (0 : ℂ) radius := by
    intro hsub
    apply hSunbounded
    exact (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨radius, hsub⟩
  obtain ⟨q, hqS, hqout⟩ := Set.not_subset.mp hnot_subset
  have hqnorm : radius < ‖q‖ := by
    have hqnorm' : ¬ ‖q‖ ≤ radius := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hqout
    exact lt_of_not_ge hqnorm'
  have hfar : M + ‖(2 * π * I : ℂ)⁻¹‖ * contourLength γ < ‖q‖ := by
    dsimp [radius, K] at hqnorm ⊢
    linarith
  have hqzero : windingNumber γ q (hScomp hqS) = 0 :=
    windingNumber_eq_zero_of_norm_gt γ (hScomp hqS) hM hfar
  intro p hp
  exact (windingNumber_eq_of_connected γ hS hScomp hp hqS).trans hqzero

/-- Winding integrality, connected-set constancy, and vanishing on unbounded components. -/
@[book_ref "cha-c02-lem-winding"]
theorem windingNumber_properties {x : ℂ} (γ : PiecewiseC1Contour x x) :
    (∀ p (hp : p ∉ γ.image), ∃ n : ℤ, windingNumber γ p hp = (n : ℂ)) ∧
    (∀ S (_hS : IsConnected S) (hScomp : S ⊆ γ.imageᶜ),
      ∀ p (hp : p ∈ S) q (hq : q ∈ S),
        windingNumber γ p (hScomp hp) = windingNumber γ q (hScomp hq)) ∧
    (∀ S (_hS : IsConnected S) (hScomp : S ⊆ γ.imageᶜ) (_hSunbounded : ¬ IsBounded S),
      ∀ p (hp : p ∈ S), windingNumber γ p (hScomp hp) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact windingNumber_is_integer γ p hp
  · intro S hS hScomp p hp q hq
    exact windingNumber_eq_of_connected γ hS hScomp hp hq
  · intro S hS hScomp hSunbounded p hp
    exact windingNumber_eq_zero_of_unbounded_connected γ hS hScomp hSunbounded p hp

/-- Fundamental theorem of calculus for a piecewise-`C¹` contour. -/
@[book_ref "cha-c02-lem-ml-ftc"]
theorem contourIntegral_eq_sub {x y : ℂ} (f F : ℂ → ℂ) (γ : PiecewiseC1Contour x y)
    (U : Set ℂ) (hf : ContinuousOn f U) (himage : γ.image ⊆ U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    contourIntegral f γ = F y - F x := by
  induction γ with
  | segment hab s =>
      exact C1Segment.integral_eq_sub hab s f F U hf himage hF
  | append before hab last ih =>
      rename_i y0 z0 a b
      have hbefore : before.image ⊆ U := fun z hz => himage (Or.inl hz)
      have hlast : last.image ⊆ U := fun z hz => himage (Or.inr hz)
      calc
        contourIntegral f (.append before hab last) =
            contourIntegral f before + last.integral f := rfl
        _ = (F y0 - F x) + (F z0 - F y0) := by
          rw [ih hbefore, C1Segment.integral_eq_sub hab last f F U hf hlast hF]
        _ = F z0 - F x := by ring

/-- A primitive integrates to zero around every closed piecewise-`C¹` contour. -/
@[book_ref "cha-c02-lem-ml-ftc"]
theorem contourIntegral_eq_zero_of_closed {x : ℂ} (f F : ℂ → ℂ)
    (γ : PiecewiseC1Contour x x) (U : Set ℂ) (hf : ContinuousOn f U)
    (himage : γ.image ⊆ U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    contourIntegral f γ = 0 := by
  rw [contourIntegral_eq_sub f F γ U hf himage hF, sub_self]

/-- The simple-pole integral is the winding number times `2πi`. -/
theorem contourIntegral_inv_sub_eq_two_pi_i_mul_winding {x a : ℂ}
    (γ : PiecewiseC1Contour x x) (ha : a ∉ γ.image) :
    contourIntegral (fun z => (z - a)⁻¹) γ = (2 * π * I : ℂ) * windingNumber γ a ha := by
  unfold windingNumber
  field_simp [Complex.two_pi_I_ne_zero]

/-- Every non-simple integer power integrates to zero around a closed contour avoiding its pole. -/
theorem contourIntegral_zpow_eq_zero_of_closed {x a : ℂ} (γ : PiecewiseC1Contour x x)
    (ha : a ∉ γ.image) (n : ℤ) (hn : n ≠ -1) :
    contourIntegral (fun z => (z - a) ^ n) γ = 0 := by
  have hna : n + 1 ≠ 0 := by omega
  have hnaC : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast hna
  let U : Set ℂ := {z | z ≠ a}
  let F : ℂ → ℂ := fun z => (n + 1 : ℂ)⁻¹ * (z - a) ^ (n + 1)
  have hcont : ContinuousOn (fun z : ℂ => (z - a) ^ n) U := by
    intro z hz
    have hsub : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have hpow := (hasDerivAt_zpow n (z - a) (Or.inl (sub_ne_zero.mpr hz))).comp z hsub
    exact hpow.continuousAt.continuousWithinAt
  have himage : γ.image ⊆ U := by
    intro z hz
    change z ≠ a
    intro hza
    apply ha
    simpa [hza] using hz
  have hderiv : ∀ z ∈ U, HasDerivAt F ((z - a) ^ n) z := by
    intro z hz
    have hsub : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have hpow := (hasDerivAt_zpow (n + 1) (z - a) (Or.inl (sub_ne_zero.mpr hz))).comp z hsub
    have hconst := hpow.const_mul ((n + 1 : ℂ)⁻¹)
    change HasDerivAt (fun w : ℂ => (n + 1 : ℂ)⁻¹ * (w - a) ^ (n + 1))
      ((z - a) ^ n) z
    convert hconst using 1
    · ext w
      rfl
    · rw [show (n + 1 : ℤ) - 1 = n by omega, mul_assoc]
      field_simp [hnaC]
      simp only [Int.cast_add, Int.cast_one]
  exact contourIntegral_eq_zero_of_closed (fun z => (z - a) ^ n) F γ U hcont himage hderiv

/-- A finite Laurent principal-part sum has contour integral equal to its residue term. -/
theorem contourIntegral_finite_laurent_sum {x a : ℂ} (γ : PiecewiseC1Contour x x)
    (ha : a ∉ γ.image) (T : Finset ℤ) (c : ℤ → ℂ) :
    contourIntegral (fun z => ∑ n ∈ T, c n * (z - a) ^ n) γ =
      if (-1 : ℤ) ∈ T then
        c (-1) * ((2 * π * I : ℂ) * windingNumber γ a ha)
      else 0 := by
  let U : Set ℂ := {z | z ≠ a}
  have himage : γ.image ⊆ U := by
    intro z hz
    change z ≠ a
    intro hza
    apply ha
    simpa [hza] using hz
  have hF : ∀ n ∈ T, ContinuousOn (fun z => c n * (z - a) ^ n) U := by
    intro n hn z hz
    have hsub : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have hpow := (hasDerivAt_zpow n (z - a) (Or.inl (sub_ne_zero.mpr hz))).comp z hsub
    exact (continuousAt_const.mul hpow.continuousAt).continuousWithinAt
  have hterm (n : ℤ) :
      contourIntegral (fun z => c n * (z - a) ^ n) γ =
        if n = -1 then
          c n * ((2 * π * I : ℂ) * windingNumber γ a ha)
        else 0 := by
    by_cases hn : n = -1
    · subst n
      rw [contourIntegral_const_mul]
      have hzpow : (fun z : ℂ => (z - a) ^ (-1 : ℤ)) =
          fun z => (z - a)⁻¹ := by
        funext z
        simp
      rw [hzpow, contourIntegral_inv_sub_eq_two_pi_i_mul_winding γ ha]
      simp
    · rw [contourIntegral_const_mul, contourIntegral_zpow_eq_zero_of_closed γ ha n hn]
      simp [hn]
  rw [contourIntegral_finset_sum_of_continuousOn T
    (fun n z => c n * (z - a) ^ n) γ U hF himage]
  calc
    (∑ n ∈ T, contourIntegral (fun z => c n * (z - a) ^ n) γ) =
        ∑ n ∈ T, if n = -1 then
          c n * ((2 * π * I : ℂ) * windingNumber γ a ha) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n
    _ = if (-1 : ℤ) ∈ T then
        c (-1) * ((2 * π * I : ℂ) * windingNumber γ a ha) else 0 := by
      by_cases hm : (-1 : ℤ) ∈ T <;> simp [hm]

/-- A finite sum of principal-part terms at multiple poles integrates termwise by winding. -/
theorem contourIntegral_finite_multi_laurent_sum {x : ℂ}
    (γ : PiecewiseC1Contour x x) (T : Finset (ℂ × ℤ)) (c : ℂ × ℤ → ℂ)
    (ha : ∀ q, q.1 ∉ γ.image) :
    contourIntegral (fun z => ∑ q ∈ T, c q * (z - q.1) ^ q.2) γ =
      ∑ q ∈ T, if q.2 = -1 then
        c q * ((2 * π * I : ℂ) * windingNumber γ q.1 (ha q)) else 0 := by
  classical
  let U : Set ℂ := {z | ∀ q ∈ T, z ≠ q.1}
  have himage : γ.image ⊆ U := by
    intro z hz
    change ∀ q ∈ T, z ≠ q.1
    intro q hq h
    exact ha q (by simpa [h] using hz)
  have hF : ∀ q ∈ T, ContinuousOn (fun z => c q * (z - q.1) ^ q.2) U := by
    intro q hq z hz
    have hsub : HasDerivAt (fun w : ℂ => w - q.1) 1 z :=
      (hasDerivAt_id z).sub_const q.1
    have hpow := (hasDerivAt_zpow q.2 (z - q.1)
      (Or.inl (sub_ne_zero.mpr (hz q hq)))).comp z hsub
    exact (continuousAt_const.mul hpow.continuousAt).continuousWithinAt
  have hterm (q : ℂ × ℤ) :
      contourIntegral (fun z => c q * (z - q.1) ^ q.2) γ =
        if q.2 = -1 then
          c q * ((2 * π * I : ℂ) * windingNumber γ q.1 (ha q))
        else 0 := by
    by_cases hn : q.2 = -1
    · rw [contourIntegral_const_mul]
      have hzpow : (fun z : ℂ => (z - q.1) ^ q.2) =
          fun z => (z - q.1)⁻¹ := by
        funext z
        rw [hn]
        simp
      rw [hzpow, contourIntegral_inv_sub_eq_two_pi_i_mul_winding γ (ha q)]
      simp [hn]
    · rw [contourIntegral_const_mul, contourIntegral_zpow_eq_zero_of_closed γ
        (ha q) q.2 hn]
      simp [hn]
  rw [contourIntegral_finset_sum_of_continuousOn T
    (fun q z => c q * (z - q.1) ^ q.2) γ U hF himage]
  apply Finset.sum_congr rfl
  intro q hq
  exact hterm q

/-- If subtracting finite Laurent principal parts leaves a zero-integral remainder, its contour
integral is the corresponding sum of residue coefficients weighted by winding numbers. -/
theorem contourIntegral_eq_finite_residues_of_decomposition {x : ℂ}
    (γ : PiecewiseC1Contour x x) (T : Finset (ℂ × ℤ)) (c : ℂ × ℤ → ℂ)
    (ha : ∀ q, q.1 ∉ γ.image) (f h : ℂ → ℂ)
    (hh : ContinuousOn h {z | ∀ q ∈ T, z ≠ q.1})
    (hzero : contourIntegral h γ = 0)
    (hdecomp : ∀ z ∈ γ.image, f z = h z + ∑ q ∈ T, c q * (z - q.1) ^ q.2) :
    contourIntegral f γ =
      ∑ q ∈ T, if q.2 = -1 then
        c q * ((2 * π * I : ℂ) * windingNumber γ q.1 (ha q)) else 0 := by
  let U : Set ℂ := {z | ∀ q ∈ T, z ≠ q.1}
  have himage : γ.image ⊆ U := by
    intro z hz
    change ∀ q ∈ T, z ≠ q.1
    intro q hq h
    exact ha q (by simpa [h] using hz)
  have hF : ∀ q ∈ T, ContinuousOn (fun z => c q * (z - q.1) ^ q.2) U := by
    intro q hq z hz
    have hsub : HasDerivAt (fun w : ℂ => w - q.1) 1 z :=
      (hasDerivAt_id z).sub_const q.1
    have hpow := (hasDerivAt_zpow q.2 (z - q.1)
      (Or.inl (sub_ne_zero.mpr (hz q hq)))).comp z hsub
    exact (continuousAt_const.mul hpow.continuousAt).continuousWithinAt
  have hPcont : ContinuousOn (fun z => ∑ q ∈ T, c q * (z - q.1) ^ q.2) U :=
    continuousOn_finsetSum T hF
  have hsum := contourIntegral_finite_multi_laurent_sum γ T c ha
  calc
    contourIntegral f γ =
        contourIntegral (fun z => h z + ∑ q ∈ T, c q * (z - q.1) ^ q.2) γ := by
      exact contourIntegral_congr_on_image γ f _ hdecomp
    _ = contourIntegral h γ +
        contourIntegral (fun z => ∑ q ∈ T, c q * (z - q.1) ^ q.2) γ :=
      contourIntegral_add_of_continuousOn h _ γ U hh hPcont himage
    _ = ∑ q ∈ T, if q.2 = -1 then
        c q * ((2 * π * I : ℂ) * windingNumber γ q.1 (ha q)) else 0 := by
      rw [hzero, hsum]
      simp

/-- The positively oriented triangular contour with vertices `a`, `b`, `c`. -/
noncomputable def triangleBoundary (a b c : ℂ) : PiecewiseC1Contour a a :=
  .append
    (.append (.segment (by norm_num : (0 : ℝ) < 1) (C1Segment.line a b))
      (by norm_num : (0 : ℝ) < 1) (C1Segment.line b c))
    (by norm_num : (0 : ℝ) < 1) (C1Segment.line c a)

/-- Goursat's triangle lemma. The orientation premise says the ordered vertices are
counterclockwise, and the filled triangle is contained in the open holomorphy domain. -/
@[book_ref "cha-c02-lem-goursat"]
theorem goursat_triangle {a b c : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hT : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ U) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U)
    (_hpositive : 0 < (b - a).re * (c - a).im - (b - a).im * (c - a).re) :
    contourIntegral f (triangleBoundary a b c) = 0 := by
  let T : Set ℂ := convexHull ℝ ({a, b, c} : Set ℂ)
  have hconv : Convex ℝ T := convex_convexHull ℝ ({a, b, c} : Set ℂ)
  have ha : a ∈ T := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ T := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ T := subset_convexHull ℝ _ (by simp)
  have hfT : DifferentiableOn ℂ f T := hf.mono hT
  have hfcont : ContinuousOn f U := by
    intro z hz
    exact (hf.differentiableAt (hU.mem_nhds hz)).continuousAt.continuousWithinAt
  have hfTcont : ContinuousOn f T := hfcont.mono hT
  obtain ⟨F, hF⟩ := hconv.exists_forall_hasDerivWithinAt hfT
  have hAB : (C1Segment.line a b).image ⊆ T := by
    rintro z ⟨t, ht, rfl⟩
    exact (hconv.segment_subset ha hb) (lineMap_mem_segment ℝ a b ht)
  have hBC : (C1Segment.line b c).image ⊆ T := by
    rintro z ⟨t, ht, rfl⟩
    exact (hconv.segment_subset hb hc) (lineMap_mem_segment ℝ b c ht)
  have hCA : (C1Segment.line c a).image ⊆ T := by
    rintro z ⟨t, ht, rfl⟩
    exact (hconv.segment_subset hc ha) (lineMap_mem_segment ℝ c a ht)
  have hABint : (C1Segment.line a b).integral f = F b - F a :=
    C1Segment.integral_eq_sub_of_hasDerivWithinAt (by norm_num) (C1Segment.line a b)
      f F T hfTcont hAB hF
  have hBCint : (C1Segment.line b c).integral f = F c - F b :=
    C1Segment.integral_eq_sub_of_hasDerivWithinAt (by norm_num) (C1Segment.line b c)
      f F T hfTcont hBC hF
  have hCAint : (C1Segment.line c a).integral f = F a - F c :=
    C1Segment.integral_eq_sub_of_hasDerivWithinAt (by norm_num) (C1Segment.line c a)
      f F T hfTcont hCA hF
  change ((C1Segment.line a b).integral f + (C1Segment.line b c).integral f) +
      (C1Segment.line c a).integral f = 0
  rw [hABint, hBCint, hCAint]
  ring

/-- Goursat's triangle lemma with one continuous, potentially exceptional point. Continuity at
that point makes the punctured holomorphic function removable. -/
@[book_ref "cha-c02-cor-goursat-point"]
theorem goursat_triangle_with_exception {a b c z₀ : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hT : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ U) (hz₀ : z₀ ∈ U)
    (f : ℂ → ℂ) (hfcont : ContinuousOn f U)
    (hfdiff : DifferentiableOn ℂ f (U \ {z₀}))
    (hpositive : 0 < (b - a).re * (c - a).im - (b - a).im * (c - a).re) :
    contourIntegral f (triangleBoundary a b c) = 0 := by
  have hUmem : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hcat : ContinuousAt f z₀ := (hfcont z₀ hz₀).continuousAt hUmem
  have hfdiffU : DifferentiableOn ℂ f U :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hUmem).mp ⟨hfdiff, hcat⟩
  exact goursat_triangle hU hT f hfdiffU hpositive

/-- The straight-segment integral from `a` to `z`, represented on the standard interval. -/
noncomputable def straightSegmentIntegral (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  (C1Segment.line a z).integral f

/-- Primitives and Cauchy's theorem on a convex open set, allowing one continuous removable point. -/
@[book_ref "cha-c02-thm-cauchy-disk"]
theorem cauchy_theorem_on_convex_open_set {D : Set ℂ} (hDconv : Convex ℝ D)
    (hDopen : IsOpen D) (a z₀ : ℂ) (ha : a ∈ D) (hz₀ : z₀ ∈ D) (f : ℂ → ℂ)
    (hfcont : ContinuousOn f D) (hfdiff : DifferentiableOn ℂ f (D \ {z₀})) :
    (∀ z ∈ D, HasDerivAt (straightSegmentIntegral f a) (f z) z) ∧
    (∀ {x : ℂ}, ∀ γ : PiecewiseC1Contour x x, γ.image ⊆ D →
      contourIntegral f γ = 0) := by
  have hDmem : D ∈ 𝓝 z₀ := hDopen.mem_nhds hz₀
  have hfAt : ContinuousAt f z₀ := (hfcont z₀ hz₀).continuousAt hDmem
  have hfD : DifferentiableOn ℂ f D :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hDmem).mp ⟨hfdiff, hfAt⟩
  obtain ⟨G, hG⟩ := hDconv.exists_forall_hasDerivWithinAt hfD
  have hGAt : ∀ z ∈ D, HasDerivAt G (f z) z := by
    intro z hz
    exact (hG z hz).hasDerivAt (hDopen.mem_nhds hz)
  have hF_eq : ∀ z ∈ D, straightSegmentIntegral f a z = G z - G a := by
    intro z hz
    have hline : (C1Segment.line a z).image ⊆ D := by
      rintro w ⟨t, ht, rfl⟩
      exact (hDconv.segment_subset ha hz) (lineMap_mem_segment ℝ a z ht)
    exact C1Segment.integral_eq_sub (by norm_num : (0 : ℝ) < 1)
      (C1Segment.line a z) f G D hfcont hline hGAt
  have hFderiv : ∀ z ∈ D, HasDerivAt (straightSegmentIntegral f a) (f z) z := by
    intro z hz
    have hEq : (fun w => straightSegmentIntegral f a w) =ᶠ[𝓝 z]
        (fun w => G w - G a) := by
      filter_upwards [hDopen.mem_nhds hz] with w hw
      exact hF_eq w hw
    exact (hGAt z hz).sub_const (G a) |>.congr_of_eventuallyEq hEq
  refine ⟨hFderiv, ?_⟩
  intro x γ hγ
  exact contourIntegral_eq_zero_of_closed f (straightSegmentIntegral f a) γ D hfcont hγ hFderiv

/-- The open annulus with center `a` and radii `r₁`, `r₂`. -/
def openAnnulus (a : ℂ) (r₁ r₂ : ℝ) : Set ℂ :=
  (fun z : ℂ => ‖z - a‖) ⁻¹' Set.Ioo r₁ r₂

theorem isOpen_openAnnulus (a : ℂ) (r₁ r₂ : ℝ) : IsOpen (openAnnulus a r₁ r₂) := by
  have hcont : Continuous (fun z : ℂ => ‖z - a‖) := by fun_prop
  exact isOpen_Ioo.preimage hcont

/-- Equality of circle integrals across a closed annulus on which `f` is holomorphic. -/
theorem circleIntegral_eq_of_holomorphic_annulus {a : ℂ} {r₁ r₂ r R : ℝ}
    (hr₁ : r₁ < r) (hR : R < r₂) (h0 : 0 < r) (hle : r ≤ R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂)) :
    (∮ z in C(a, R), f z) = ∮ z in C(a, r), f z := by
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  have hclosed : closedBall a R \ ball a r ⊆ openAnnulus a r₁ r₂ := by
    intro z hz
    have hinner : r ≤ dist z a := le_of_not_gt hz.2
    have houter : dist z a ≤ R := hz.1
    change r₁ < ‖z - a‖ ∧ ‖z - a‖ < r₂
    rw [← dist_eq_norm]
    exact ⟨lt_of_lt_of_le hr₁ hinner, lt_of_le_of_lt houter hR⟩
  have hcont : ContinuousOn f (closedBall a R \ ball a r) := by
    intro z hz
    exact (hf.differentiableAt (hAopen.mem_nhds (hclosed hz))).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ ball a R \ closedBall a r, DifferentiableAt ℂ f z := by
    intro z hz
    have hinner : r < dist z a := by
      by_contra hn
      have hle : dist z a ≤ r := le_of_not_gt hn
      apply hz.2
      simpa [Metric.mem_closedBall] using hle
    have houter : dist z a < R := hz.1
    have hzA : z ∈ openAnnulus a r₁ r₂ := by
      change r₁ < ‖z - a‖ ∧ ‖z - a‖ < r₂
      rw [← dist_eq_norm]
      exact ⟨lt_of_lt_of_le hr₁ hinner.le, lt_trans houter hR⟩
    exact hf.differentiableAt (hAopen.mem_nhds hzA)
  have hdiff' : ∀ z ∈ (ball a R \ closedBall a r) \ ∅, DifferentiableAt ℂ f z := by
    intro z hz
    exact hdiff z hz.1
  exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (c := a) (r := r) (R := R) h0 hle countable_empty hcont hdiff'

/-- Circle integrals are independent of radius within a holomorphic annulus. -/
theorem circleIntegral_radius_independent {a : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (_hr₁₂ : r₁ < r₂) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    {ρ σ : ℝ} (hρ : ρ ∈ Set.Ioo r₁ r₂) (hσ : σ ∈ Set.Ioo r₁ r₂) :
    (∮ z in C(a, ρ), f z) = ∮ z in C(a, σ), f z := by
  rcases le_total ρ σ with hρσ | hσρ
  · symm
    exact circleIntegral_eq_of_holomorphic_annulus hρ.1 hσ.2
      (lt_of_le_of_lt hr₁ hρ.1) hρσ hf
  · exact circleIntegral_eq_of_holomorphic_annulus hσ.1 hρ.2
      (lt_of_le_of_lt hr₁ hσ.1) hσρ hf

/-- The exponential image of a straight segment in logarithmic coordinates. -/
noncomputable def C1Segment.expLine (a w z : ℂ) :
    C1Segment (a + Complex.exp w) (a + Complex.exp z) 0 1 := by
  refine ⟨fun t : ℝ => a + Complex.exp (AffineMap.lineMap w z t), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · simp [AffineMap.lineMap_apply_zero]
  · simp [AffineMap.lineMap_apply_one]

/-- Derivative of an exponential image segment. -/
theorem C1Segment.expLine_deriv (a w z : ℂ) (t : ℝ) :
    deriv (C1Segment.expLine a w z).val t =
      Complex.exp (AffineMap.lineMap w z t) * (z - w) := by
  have hline : HasDerivAt (fun t : ℝ => AffineMap.lineMap w z t) (z - w) t :=
    AffineMap.hasDerivAt_lineMap
  have hcurve : HasDerivAt
      (fun t : ℝ => a + Complex.exp (AffineMap.lineMap w z t))
      (Complex.exp (AffineMap.lineMap w z t) * (z - w)) t := by
    simpa using ((Complex.hasDerivAt_exp (AffineMap.lineMap w z t)).comp t hline).const_add a
  simpa [C1Segment.expLine] using hcurve.deriv

/-- Change of contour integrand along an exponential image segment. -/
theorem C1Segment.expLine_integral (a w z : ℂ) (f : ℂ → ℂ) :
    (C1Segment.expLine a w z).integral f =
      (C1Segment.line w z).integral (fun u => f (a + Complex.exp u) * Complex.exp u) := by
  dsimp only [C1Segment.integral]
  refine intervalIntegral.integral_congr_uIoo ?_
  intro t ht
  change f (a + Complex.exp (AffineMap.lineMap w z t)) *
      deriv (fun u : ℝ => a + Complex.exp (AffineMap.lineMap w z u)) t =
    (f (a + Complex.exp (AffineMap.lineMap w z t)) * Complex.exp (AffineMap.lineMap w z t)) *
      deriv (AffineMap.lineMap w z) t
  have hline : HasDerivAt (fun u : ℝ => AffineMap.lineMap w z u) (z - w) t :=
    AffineMap.hasDerivAt_lineMap
  have hcurve : deriv (fun u : ℝ => a + Complex.exp (AffineMap.lineMap w z u)) t =
      Complex.exp (AffineMap.lineMap w z t) * (z - w) := by
    simpa using ((Complex.hasDerivAt_exp (AffineMap.lineMap w z t)).comp t hline).const_add a |>.deriv
  rw [hcurve, hline.deriv]
  ring


/-- Logarithmic polar coordinate for a positive radius. -/
noncomputable def polarLogPoint (ρ θ : ℝ) : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * Complex.I

/-- Exponentiating a logarithmic polar coordinate recovers the polar point. -/
theorem polarLogPoint_exp {ρ θ : ℝ} (hρ : 0 < ρ) :
    Complex.exp (polarLogPoint ρ θ) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [polarLogPoint, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]

/-- A closed polar rectangle with positive radial and ordered coordinate intervals. -/
structure PolarBox (a : ℂ) where
  innerRadius : ℝ
  outerRadius : ℝ
  angleStart : ℝ
  angleFinish : ℝ
  innerRadius_pos : 0 < innerRadius
  radii_order : innerRadius ≤ outerRadius
  angles_order : angleStart ≤ angleFinish

/-- The image of the closed polar coordinate rectangle. -/
def PolarBox.closedRegion {a : ℂ} (Q : PolarBox a) : Set ℂ :=
  {z | ∃ ρ ∈ Set.Icc Q.innerRadius Q.outerRadius,
      ∃ θ ∈ Set.Icc Q.angleStart Q.angleFinish,
        z = a + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- The rectangular boundary in logarithmic coordinates. -/
noncomputable def PolarBox.logBoundary {a : ℂ} (Q : PolarBox a) :
    PiecewiseC1Contour (polarLogPoint Q.innerRadius Q.angleStart)
      (polarLogPoint Q.innerRadius Q.angleStart) :=
  .append
    (.append
      (.append
        (.segment (by norm_num) (C1Segment.line
          (polarLogPoint Q.innerRadius Q.angleStart) (polarLogPoint Q.outerRadius Q.angleStart)))
        (by norm_num) (C1Segment.line
          (polarLogPoint Q.outerRadius Q.angleStart) (polarLogPoint Q.outerRadius Q.angleFinish)))
      (by norm_num) (C1Segment.line
        (polarLogPoint Q.outerRadius Q.angleFinish) (polarLogPoint Q.innerRadius Q.angleFinish)))
    (by norm_num) (C1Segment.line
      (polarLogPoint Q.innerRadius Q.angleFinish) (polarLogPoint Q.innerRadius Q.angleStart))

/-- The positively oriented polar-box boundary as an exponential image contour. -/
noncomputable def PolarBox.boundary {a : ℂ} (Q : PolarBox a) :
    PiecewiseC1Contour
      (a + Complex.exp (polarLogPoint Q.innerRadius Q.angleStart))
      (a + Complex.exp (polarLogPoint Q.innerRadius Q.angleStart)) :=
  .append
    (.append
      (.append
        (.segment (by norm_num) (C1Segment.expLine a
          (polarLogPoint Q.innerRadius Q.angleStart) (polarLogPoint Q.outerRadius Q.angleStart)))
        (by norm_num) (C1Segment.expLine a
          (polarLogPoint Q.outerRadius Q.angleStart) (polarLogPoint Q.outerRadius Q.angleFinish)))
      (by norm_num) (C1Segment.expLine a
        (polarLogPoint Q.outerRadius Q.angleFinish) (polarLogPoint Q.innerRadius Q.angleFinish)))
    (by norm_num) (C1Segment.expLine a
      (polarLogPoint Q.innerRadius Q.angleFinish) (polarLogPoint Q.innerRadius Q.angleStart))

/-- Exponential maps the polar-box contour integral to its logarithmic rectangle integral. -/
theorem PolarBox.boundary_integral_eq_logBoundary {a : ℂ} (Q : PolarBox a) (f : ℂ → ℂ) :
    contourIntegral f Q.boundary =
      contourIntegral (fun w => f (a + Complex.exp w) * Complex.exp w) Q.logBoundary := by
  simp only [PolarBox.boundary, PolarBox.logBoundary, contourIntegral,
    C1Segment.expLine_integral]
/-- Horizontal strip in logarithmic coordinates. -/
def logStrip (lo hi : ℝ) : Set ℂ := {w | lo < w.re ∧ w.re < hi}

theorem isOpen_logStrip (lo hi : ℝ) : IsOpen (logStrip lo hi) := by
  change IsOpen (Complex.re ⁻¹' Set.Ioo lo hi)
  exact isOpen_Ioo.preimage Complex.continuous_re

theorem convex_logStrip (lo hi : ℝ) : Convex ℝ (logStrip lo hi) := by
  have hI : Convex ℝ (Set.Ioo lo hi) := convex_Ioo lo hi
  convert hI.linear_preimage Complex.reCLM.toLinearMap using 1 <;> ext w <;> simp [logStrip]

private theorem line_image_subset_of_convex {D : Set ℂ} (hD : Convex ℝ D)
    {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : (C1Segment.line x y).image ⊆ D := by
  rintro z ⟨t, ht, rfl⟩
  exact hD.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)

/-- Cauchy's theorem on the logarithmic strip proves vanishing around any closed polar box.
This is the polar-box clause used together with radius independence below. -/
theorem polarBox_boundary_integral_zero {a : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    (Q : PolarBox a) (hQ : Q.closedRegion ⊆ openAnnulus a r₁ r₂) :
    contourIntegral f Q.boundary = 0 := by
  have hinnerPoint : a + (Q.innerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I) ∈
      openAnnulus a r₁ r₂ := hQ (by
    exact ⟨Q.innerRadius, ⟨le_rfl, Q.radii_order⟩, Q.angleStart, ⟨le_rfl, Q.angles_order⟩, rfl⟩)
  have houterPoint : a + (Q.outerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I) ∈
      openAnnulus a r₁ r₂ := hQ (by
    exact ⟨Q.outerRadius, ⟨Q.radii_order, le_rfl⟩, Q.angleStart, ⟨le_rfl, Q.angles_order⟩, rfl⟩)
  have hinnerNorm : ‖(Q.innerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I)‖ = Q.innerRadius := by
    rw [norm_mul]
    have hunit : ‖Complex.exp ((Q.angleStart : ℂ) * Complex.I)‖ = 1 := by
      simp
    have hreal : ‖(Q.innerRadius : ℂ)‖ = |Q.innerRadius| := RCLike.norm_ofReal Q.innerRadius
    rw [hunit, hreal, abs_of_pos Q.innerRadius_pos]
    simp
  have houterPos : 0 < Q.outerRadius := lt_of_lt_of_le Q.innerRadius_pos Q.radii_order
  have houterNorm : ‖(Q.outerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I)‖ = Q.outerRadius := by
    rw [norm_mul]
    have hunit : ‖Complex.exp ((Q.angleStart : ℂ) * Complex.I)‖ = 1 := by
      simp
    have hreal : ‖(Q.outerRadius : ℂ)‖ = |Q.outerRadius| := RCLike.norm_ofReal Q.outerRadius
    rw [hunit, hreal, abs_of_pos houterPos]
    simp
  have hinnerRadius : r₁ < Q.innerRadius := by
    change r₁ < ‖(a + (Q.innerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I)) - a‖ ∧
      ‖(a + (Q.innerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I)) - a‖ < r₂ at hinnerPoint
    rw [add_sub_cancel_left, hinnerNorm] at hinnerPoint
    exact hinnerPoint.1
  have houterRadius : Q.outerRadius < r₂ := by
    change r₁ < ‖(a + (Q.outerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I)) - a‖ ∧
      ‖(a + (Q.outerRadius : ℂ) * Complex.exp ((Q.angleStart : ℂ) * Complex.I)) - a‖ < r₂ at houterPoint
    rw [add_sub_cancel_left, houterNorm] at houterPoint
    exact houterPoint.2
  let ρlo : ℝ := (r₁ + Q.innerRadius) / 2
  let ρhi : ℝ := (Q.outerRadius + r₂) / 2
  have hρloPos : 0 < ρlo := by dsimp [ρlo]; linarith
  have hρhiPos : 0 < ρhi := by dsimp [ρhi]; linarith
  have hρloInner : ρlo < Q.innerRadius := by dsimp [ρlo]; linarith
  have hρouterHi : Q.outerRadius < ρhi := by dsimp [ρhi]; linarith
  have hρlo : r₁ < ρlo := by dsimp [ρlo]; linarith
  have hρhi : ρhi < r₂ := by dsimp [ρhi]; linarith
  have hlogInner : Real.log ρlo < Real.log Q.innerRadius :=
    Real.log_lt_log hρloPos hρloInner
  have hlogOuter : Real.log Q.outerRadius < Real.log ρhi :=
    Real.log_lt_log (lt_of_lt_of_le Q.innerRadius_pos Q.radii_order) hρouterHi
  have hlogOuterLower : Real.log ρlo < Real.log Q.outerRadius :=
    lt_of_lt_of_le hlogInner (Real.log_le_log Q.innerRadius_pos Q.radii_order)
  have hlogInnerUpper : Real.log Q.innerRadius < Real.log ρhi :=
    lt_of_le_of_lt (Real.log_le_log Q.innerRadius_pos Q.radii_order) hlogOuter
  let D : Set ℂ := logStrip (Real.log ρlo) (Real.log ρhi)
  have hDopen : IsOpen D := by
    dsimp [D]
    exact isOpen_logStrip _ _
  have hDconv : Convex ℝ D := by
    dsimp [D]
    exact convex_logStrip _ _
  have hcorner11 : polarLogPoint Q.innerRadius Q.angleStart ∈ D := by
    simp [D, logStrip, polarLogPoint, hlogInner, hlogInnerUpper]
  have hcorner21 : polarLogPoint Q.outerRadius Q.angleStart ∈ D := by
    simp [D, logStrip, polarLogPoint, hlogOuterLower, hlogOuter]
  have hcorner22 : polarLogPoint Q.outerRadius Q.angleFinish ∈ D := by
    simp [D, logStrip, polarLogPoint, hlogOuterLower, hlogOuter]
  have hcorner12 : polarLogPoint Q.innerRadius Q.angleFinish ∈ D := by
    simp [D, logStrip, polarLogPoint, hlogInner, hlogInnerUpper]
  have hmap : ∀ w ∈ D, a + Complex.exp w ∈ openAnnulus a r₁ r₂ := by
    intro w hw
    change r₁ < ‖(a + Complex.exp w) - a‖ ∧ ‖(a + Complex.exp w) - a‖ < r₂
    rw [add_sub_cancel_left, Complex.norm_exp]
    constructor
    · calc
        r₁ < ρlo := hρlo
        _ = Real.exp (Real.log ρlo) := (Real.exp_log hρloPos).symm
        _ < Real.exp w.re := Real.exp_lt_exp.mpr hw.1
    · calc
        Real.exp w.re < Real.exp (Real.log ρhi) := Real.exp_lt_exp.mpr hw.2
        _ = ρhi := Real.exp_log hρhiPos
        _ < r₂ := hρhi
  let g : ℂ → ℂ := fun w => f (a + Complex.exp w) * Complex.exp w
  have hgd : DifferentiableOn ℂ g D := by
    dsimp [g]
    exact (hf.comp (by fun_prop) hmap).mul (by fun_prop)
  have hgc : ContinuousOn g D := by
    intro w hw
    exact (hgd.differentiableAt (hDopen.mem_nhds hw)).continuousAt.continuousWithinAt
  have hgd' : DifferentiableOn ℂ g (D \ {polarLogPoint Q.innerRadius Q.angleStart}) := by
    intro w hw
    exact (hgd.differentiableAt (hDopen.mem_nhds hw.1)).differentiableWithinAt
  have hrect : Q.logBoundary.image ⊆ D := by
    simp only [PolarBox.logBoundary, PiecewiseC1Contour.image, Set.union_subset_iff]
    exact ⟨⟨⟨line_image_subset_of_convex hDconv hcorner11 hcorner21,
      line_image_subset_of_convex hDconv hcorner21 hcorner22⟩,
      line_image_subset_of_convex hDconv hcorner22 hcorner12⟩,
      line_image_subset_of_convex hDconv hcorner12 hcorner11⟩
  have hzero : contourIntegral g Q.logBoundary = 0 := by
    exact (cauchy_theorem_on_convex_open_set hDconv hDopen
      (polarLogPoint Q.innerRadius Q.angleStart) (polarLogPoint Q.innerRadius Q.angleStart)
      hcorner11 hcorner11 g hgc hgd').2 Q.logBoundary hrect
  calc
    contourIntegral f Q.boundary = contourIntegral g Q.logBoundary := by
      simpa [g] using Q.boundary_integral_eq_logBoundary f
    _ = 0 := hzero


/-- The annulus contour conclusions: polar-box boundary vanishing and circle-radius independence. -/
@[book_ref "cha-c02-lem-annulus"]
theorem annulus_contour_integrals {a : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂)) :
    (∀ Q : PolarBox a, Q.closedRegion ⊆ openAnnulus a r₁ r₂ →
      contourIntegral f Q.boundary = 0) ∧
    (∀ {ρ σ : ℝ}, ρ ∈ Set.Ioo r₁ r₂ → σ ∈ Set.Ioo r₁ r₂ →
      (∮ z in C(a, ρ), f z) = ∮ z in C(a, σ), f z) := by
  constructor
  · intro Q hQ
    exact polarBox_boundary_integral_zero hr₁ hf Q hQ
  · intro ρ σ hρ hσ
    exact circleIntegral_radius_independent hr₁ hr₁₂ hf hρ hσ

/-- The divided difference `dslope` is symmetric in its two endpoints. -/
theorem dslope_comm (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with hab | hab
  · rw [hab]
  · rw [dslope_of_ne f hab.symm, dslope_of_ne f hab, slope_comm]

/-- Differentiating the first endpoint of a divided difference gives the fixed-base second
divided difference. This is the parameter derivative used by the Cauchy transform below. -/
theorem deriv_dslope_left {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {w z : ℂ} (hw : w ∈ U) (hz : z ∈ U) :
    deriv (fun x : ℂ => dslope f x z) w = dslope (dslope f w) w z := by
  by_cases hwz : w = z
  · subst z
    have hfun : (fun x : ℂ => dslope f x w) = dslope f w := by
      funext x
      exact dslope_comm f x w
    rw [hfun, dslope_same]
  · have hfw : DifferentiableAt ℂ f w := hf.differentiableAt (hU.mem_nhds hw)
    let q : ℂ → ℂ := (fun x : ℂ => f z - f x) / fun x => z - x
    have hlocal : (fun x : ℂ => dslope f x z) =ᶠ[𝓝 w] q := by
      filter_upwards [isOpen_ne.mem_nhds hwz] with x hx
      have hxz : z ≠ x := hx.symm
      rw [dslope_of_ne f hxz, slope_def_field]
      simp [q]
    have hnum : HasDerivAt (fun x : ℂ => f z - f x) (-deriv f w) w := by
      exact hfw.hasDerivAt.const_sub (f z)
    have hden : HasDerivAt (fun x : ℂ => z - x) (-1) w := by
      exact (hasDerivAt_id w).const_sub z
    have hquot : HasDerivAt q
        (((-deriv f w) * (z - w) - (f z - f w) * (-1)) / (z - w) ^ 2) w := by
      simpa [q] using hnum.div hden (sub_ne_zero.mpr (Ne.symm hwz))
    have hcoeff :
        ((-deriv f w) * (z - w) - (f z - f w) * (-1)) / (z - w) ^ 2 =
          dslope (dslope f w) w z := by
      rw [dslope_of_ne (dslope f w) (Ne.symm hwz), slope_def_field,
        dslope_of_ne f (Ne.symm hwz), dslope_same]
      rw [slope_def_field]
      field_simp [sub_ne_zero.mpr (Ne.symm hwz)]
      <;> ring
    rw [← hcoeff]
    exact (hquot.congr_of_eventuallyEq hlocal).deriv

/-- The fixed-endpoint divided-difference section has the derivative given by `deriv_dslope_left`. -/
theorem hasDerivAt_dslope_left {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {w z : ℂ} (hw : w ∈ U) (hz : z ∈ U) :
    HasDerivAt (fun x : ℂ => dslope f x z) (dslope (dslope f w) w z) w := by
  have hg : DifferentiableOn ℂ (dslope f z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hz)).2 hf
  have hfun : (fun x : ℂ => dslope f x z) = dslope f z := by
    funext x
    exact dslope_comm f x z
  have hderiv : deriv (dslope f z) w = dslope (dslope f w) w z := by
    rw [← hfun]
    exact deriv_dslope_left hU hf hw hz
  have hfunEv : (fun x : ℂ => dslope f x z) =ᶠ[𝓝 w] dslope f z :=
    Filter.Eventually.of_forall (fun x => congrFun hfun x)
  exact ((hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt.congr_of_eventuallyEq hfunEv).congr_deriv hderiv

/-- A divided difference is uniformly bounded when one endpoint ranges over a compact set and
the other over a sufficiently small closed disk in the domain. -/
theorem exists_dslope_norm_bound_on_compact {U K : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hK : IsCompact K) (hKU : K ⊆ U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) {R : ℝ} (hR : 0 < R)
    (hRball : closedBall w₀ R ⊆ U) :
    ∃ C ≥ 0, ∀ w ∈ K, ∀ z ∈ closedBall w₀ (R / 4), ‖dslope f w z‖ ≤ C := by
  let D : Set ℂ := closedBall w₀ (R / 2)
  let B : Set ℂ := ball w₀ (R / 2)
  have hhalf : R / 2 ≤ R := div_le_self hR.le (by norm_num)
  have hDsub : D ⊆ U := by
    dsimp [D]
    exact (closedBall_subset_closedBall hhalf).trans hRball
  have hBsub : B ⊆ U := (ball_subset_closedBall).trans hDsub
  have hfcontU : ContinuousOn f U := by
    intro z hz
    exact (hf.differentiableAt (hU.mem_nhds hz)).continuousAt.continuousWithinAt
  have hderivContU : ContinuousOn (deriv f) U :=
    (hf.contDiffOn (n := ⊤) hU).continuousOn_deriv_of_isOpen hU (by norm_num)
  have hfcontD : ContinuousOn f D := hfcontU.mono hDsub
  have hderivContD : ContinuousOn (deriv f) D := hderivContU.mono hDsub
  have hKcont : ContinuousOn f K := hfcontU.mono hKU
  obtain ⟨Mderiv, hMderiv⟩ : ∃ Mderiv, ∀ y ∈ (deriv f) '' D, ‖y‖ ≤ Mderiv :=
    IsBounded.exists_norm_le
      ((isCompact_closedBall w₀ (R / 2)).image_of_continuousOn hderivContD).isBounded
  obtain ⟨MD, hMD⟩ : ∃ MD, ∀ y ∈ f '' D, ‖y‖ ≤ MD :=
    IsBounded.exists_norm_le
      ((isCompact_closedBall w₀ (R / 2)).image_of_continuousOn hfcontD).isBounded
  obtain ⟨MK, hMK⟩ : ∃ MK, ∀ y ∈ f '' K, ‖y‖ ≤ MK :=
    IsBounded.exists_norm_le (hK.image_of_continuousOn hKcont).isBounded
  let M := max Mderiv 0
  let N := max (max MD MK) 0
  let C := max M (2 * N / (R / 4))
  have hMnonneg : 0 ≤ M := le_max_right _ _
  have hNnonneg : 0 ≤ N := le_max_right _ _
  have hMderivBound : ∀ y ∈ D, ‖deriv f y‖ ≤ M := by
    intro y hy
    have hy' : deriv f y ∈ (deriv f) '' D := ⟨y, hy, rfl⟩
    exact (hMderiv _ hy').trans (le_max_left _ _)
  have hMDerivWithin : ∀ y ∈ B, ‖derivWithin f B y‖ ≤ M := by
    intro y hy
    rw [derivWithin_of_isOpen isOpen_ball hy]
    apply hMderivBound y
    simpa [D] using ball_subset_closedBall hy
  have hfB : DifferentiableOn ℂ f B := hf.mono hBsub
  have hconvB : Convex ℝ B := convex_ball w₀ (R / 2)
  have hMvalD : ∀ z ∈ D, ‖f z‖ ≤ N := by
    intro z hz
    have hz' : f z ∈ f '' D := ⟨z, hz, rfl⟩
    exact (hMD _ hz').trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMvalK : ∀ z ∈ K, ‖f z‖ ≤ N := by
    intro z hz
    have hz' : f z ∈ f '' K := ⟨z, hz, rfl⟩
    exact (hMK _ hz').trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hR4 : 0 < R / 4 := by linarith
  have hbound : ∀ w ∈ K, ∀ z ∈ closedBall w₀ (R / 4), ‖dslope f w z‖ ≤ C := by
    intro w hw z hz
    have hzD : z ∈ D := by
      dsimp [D]
      exact closedBall_subset_closedBall (by linarith) hz
    have hzB : z ∈ B := by
      dsimp [B]
      rw [Metric.mem_ball, dist_eq_norm]
      have hzNorm : ‖z - w₀‖ ≤ R / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      linarith
    by_cases hwNear : ‖w - w₀‖ < R / 2
    · have hwB : w ∈ B := by
        dsimp [B]
        rw [Metric.mem_ball, dist_eq_norm]
        exact hwNear
      by_cases hwz : w = z
      · subst z
        rw [dslope_same]
        exact (hMderivBound w (by
          dsimp [D]
          exact ball_subset_closedBall hwB)).trans (le_max_left _ _)
      · have hLip : ‖f z - f w‖ ≤ M * ‖z - w‖ :=
          Convex.norm_image_sub_le_of_norm_derivWithin_le hfB hMDerivWithin hconvB hwB hzB
        rw [dslope_of_ne f (Ne.symm hwz), slope_def_field]
        calc
          ‖(f z - f w) / (z - w)‖ = ‖f z - f w‖ / ‖z - w‖ := norm_div _ _
          _ ≤ (M * ‖z - w‖) / ‖z - w‖ := div_le_div_of_nonneg_right hLip (norm_nonneg _)
          _ = M := by
            field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hwz))]
          _ ≤ C := le_max_left _ _
    · have hwFar : R / 2 ≤ ‖w - w₀‖ := by
        by_contra h
        exact hwNear (lt_of_not_ge h)
      have hzNorm : ‖z - w₀‖ ≤ R / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have htri : ‖w - w₀‖ ≤ ‖w - z‖ + ‖z - w₀‖ := by
        calc
          ‖w - w₀‖ = ‖(w - z) + (z - w₀)‖ := by congr 1 <;> abel
          _ ≤ ‖w - z‖ + ‖z - w₀‖ := norm_add_le _ _
      have hsep : R / 4 ≤ ‖z - w‖ := by
        have : R / 2 ≤ ‖w - z‖ + R / 4 := by linarith [hwFar, htri, hzNorm]
        have hrev : ‖w - z‖ = ‖z - w‖ := norm_sub_rev _ _
        rw [hrev] at this
        linarith
      have hwz : w ≠ z := by
        intro heq
        subst z
        simp at hsep
        linarith
      have hnum : ‖f z - f w‖ ≤ 2 * N := by
        calc
          ‖f z - f w‖ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
          _ ≤ N + N := add_le_add (hMvalD z hzD) (hMvalK w hw)
          _ = 2 * N := by ring
      rw [dslope_of_ne f (Ne.symm hwz), slope_def_field]
      calc
        ‖(f z - f w) / (z - w)‖ = ‖f z - f w‖ / ‖z - w‖ := norm_div _ _
        _ ≤ (2 * N) / ‖z - w‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ (2 * N) / (R / 4) := div_le_div_of_nonneg_left (by positivity) hR4 hsep
        _ ≤ C := le_max_right _ _
  exact ⟨C, le_max_of_le_right (div_nonneg (mul_nonneg (by norm_num) hNnonneg) hR4.le), hbound⟩

/-- The parameter derivative of the divided-difference kernel is uniformly bounded near an interior
point when the other endpoint ranges over a compact subset of the domain. -/
theorem exists_deriv_dslope_norm_bound_on_compact {U K : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hK : IsCompact K) (hKU : K ⊆ U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) {R : ℝ} (hR : 0 < R)
    (hRball : closedBall w₀ R ⊆ U) :
    ∃ C ≥ 0, ∀ w ∈ ball w₀ (R / 8), ∀ z ∈ K,
      ‖deriv (fun x : ℂ => dslope f x z) w‖ ≤ C := by
  obtain ⟨M, hMnonneg, hM⟩ :=
    exists_dslope_norm_bound_on_compact hU hf hK hKU hw₀ hR hRball
  have hR8 : 0 < R / 8 := by linarith
  have hR4 : R / 4 ≤ R := by linarith
  have hsmall : ∀ w ∈ ball w₀ (R / 8), closedBall w (R / 8) ⊆ closedBall w₀ (R / 4) := by
    intro w hw z hz
    rw [Metric.mem_closedBall]
    have hzw : dist z w ≤ R / 8 := Metric.mem_closedBall.mp hz
    have hw0 : dist w w₀ < R / 8 := Metric.mem_ball.mp hw
    calc
      dist z w₀ ≤ dist z w + dist w w₀ := dist_triangle z w w₀
      _ ≤ R / 8 + R / 8 := add_le_add hzw hw0.le
      _ = R / 4 := by ring
  let C := M / (R / 8)
  have hCnonneg : 0 ≤ C := div_nonneg hMnonneg hR8.le
  refine ⟨C, hCnonneg, ?_⟩
  intro w hw z hz
  have hg : DifferentiableOn ℂ (dslope f z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds (hKU hz))).2 hf
  have hballU : closedBall w (R / 8) ⊆ U := by
    exact (hsmall w hw).trans ((closedBall_subset_closedBall hR4).trans hRball)
  have hclU : closure (ball w (R / 8)) ⊆ U :=
    closure_ball_subset_closedBall.trans hballU
  have hgdiff : DifferentiableOn ℂ (dslope f z) (closure (ball w (R / 8))) := hg.mono hclU
  have hgdc : DiffContOnCl ℂ (dslope f z) (ball w (R / 8)) := hgdiff.diffContOnCl
  have hsphere : ∀ y ∈ sphere w (R / 8), ‖dslope f z y‖ ≤ M := by
    intro y hy
    exact hM z hz y ((hsmall w hw) (sphere_subset_closedBall hy))
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR8 hgdc hsphere
  have hfun : (fun x : ℂ => dslope f x z) = dslope f z := by
    funext x
    exact dslope_comm f x z
  rw [hfun]
  exact hderiv.trans (by dsimp [C]; rfl)

/-- Differentiate a segment integral when its parameter-dependent integrand and derivative are
continuous on the segment image and the derivative has a common local bound. -/
theorem C1Segment.integral_param_hasDerivAt {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) {G G' : ℂ → ℂ → ℂ} {w₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hGcont : ∀ w ∈ ball w₀ r, ContinuousOn (G w) s.image)
    (hG'cont : ContinuousOn (G' w₀) s.image)
    (hGderiv : ∀ z ∈ s.image, ∀ w ∈ ball w₀ r,
      HasDerivAt (fun w => G w z) (G' w z) w)
    (hGbound : ∀ z ∈ s.image, ∀ w ∈ ball w₀ r, ‖G' w z‖ ≤ C) :
    HasDerivAt (fun w => s.integral (G w))
      (∫ t in a..b, G' w₀ (s.val t) * deriv s.val t) w₀ := by
  let F : ℂ → ℝ → ℂ := fun w t => G w (s.val t) * deriv s.val t
  let F' : ℂ → ℝ → ℂ := fun w t => G' w (s.val t) * deriv s.val t
  let bound : ℝ → ℝ := fun t => C * ‖deriv s.val t‖
  have hrmem : ball w₀ r ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hr
  have hγcont : ContinuousOn s.val (Set.Icc a b) := s.property.1.continuous.continuousOn
  have hγderiv : ContinuousOn (deriv s.val) (Set.Icc a b) :=
    s.property.1.continuous_deriv_one.continuousOn
  have himage : ∀ t ∈ Set.Icc a b, s.val t ∈ s.image := fun t ht => ⟨t, ht, rfl⟩
  have hFcont (w : ℂ) (hw : w ∈ ball w₀ r) : ContinuousOn (F w) (Set.Icc a b) := by
    change ContinuousOn (fun t : ℝ => G w (s.val t) * deriv s.val t) (Set.Icc a b)
    exact ((hGcont w hw).comp hγcont (fun t ht => himage t ht)).mul hγderiv
  have hFint : IntervalIntegrable (F w₀) volume a b := by
    exact (hFcont w₀ (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc hab.le
  have hF'cont : ContinuousOn (F' w₀) (Set.Icc a b) := by
    change ContinuousOn (fun t : ℝ => G' w₀ (s.val t) * deriv s.val t) (Set.Icc a b)
    exact (hG'cont.comp hγcont (fun t ht => himage t ht)).mul hγderiv
  have hIccSub : (Ι a b) ⊆ Set.Icc a b := uIcc_of_le hab.le ▸ uIoc_subset_uIcc
  have hFmeas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ι a b)) := by
    filter_upwards [hrmem] with w hw
    exact (hFcont w hw).aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_uIoc hIccSub
  have hF'meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ι a b)) := by
    exact hF'cont.aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_uIoc hIccSub
  have hboundCont : ContinuousOn bound (Set.Icc a b) := by
    dsimp [bound]
    fun_prop
  have hboundInt : IntervalIntegrable bound volume a b :=
    hboundCont.intervalIntegrable_of_Icc hab.le
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ w ∈ ball w₀ r, ‖F' w t‖ ≤ bound t := by
    filter_upwards with t
    intro ht w hw
    have htIcc : t ∈ Set.Icc a b := hIccSub ht
    have hcoeff := hGbound (s.val t) (himage t htIcc) w hw
    change ‖G' w (s.val t) * deriv s.val t‖ ≤ C * ‖deriv s.val t‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ w ∈ ball w₀ r,
      HasDerivAt (fun w => F w t) (F' w t) w := by
    filter_upwards with t
    intro ht w hw
    have htIcc : t ∈ Set.Icc a b := hIccSub ht
    simpa [F, F'] using
      (hGderiv (s.val t) (himage t htIcc) w hw).mul_const (deriv s.val t)
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hrmem hFmeas hFint hF'meas hbound hboundInt hdiff
  have hEq : (fun w => s.integral (G w)) = (fun w => ∫ t in a..b, F w t ∂volume) := by
    funext w
    rfl
  exact hparam.2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun w => congrFun hEq w))

/-- Differentiation under a `C¹` segment integral for the regularized Cauchy kernel. -/
theorem C1Segment.integral_dslope_hasDerivAt {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) (U : Set ℂ) (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (himage : s.image ⊆ U) {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    HasDerivAt (fun w => s.integral (fun z => dslope f w z))
      (∫ t in a..b, dslope (dslope f w₀) w₀ (s.val t) * deriv s.val t) w₀ := by
  rcases nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hw₀) with ⟨R, hR, hRball⟩
  have hR8 : 0 < R / 8 := by linarith
  have hR8le : R / 8 ≤ R := by linarith
  let V : Set ℂ := ball w₀ (R / 8)
  have hVsub : V ⊆ U := by
    dsimp [V]
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall hR8le)).trans hRball
  obtain ⟨C, hCnonneg, hC⟩ :=
    exists_deriv_dslope_norm_bound_on_compact hU hf s.isCompact_image himage hw₀ hR hRball
  let G : ℂ → ℂ → ℂ := fun w z => dslope f w z
  let G' : ℂ → ℂ → ℂ := fun w z => dslope (dslope f w) w z
  have hfcontU : ContinuousOn f U := by
    intro z hz
    exact (hf.differentiableAt (hU.mem_nhds hz)).continuousAt.continuousWithinAt
  have hdslopeCont (w : ℂ) (hw : w ∈ V) : ContinuousOn (dslope f w) U := by
    apply (continuousOn_dslope (hU.mem_nhds (hVsub hw))).2
    have hwU : w ∈ U := hVsub hw
    exact ⟨hfcontU, hf.differentiableAt (hU.mem_nhds hwU)⟩
  have hGcont (w : ℂ) (hw : w ∈ V) : ContinuousOn (G w) s.image := by
    change ContinuousOn (dslope f w) s.image
    exact (hdslopeCont w hw).mono himage
  let g : ℂ → ℂ := dslope f w₀
  have hg : DifferentiableOn ℂ g U := by
    dsimp [g]
    exact (Complex.differentiableOn_dslope (hU.mem_nhds hw₀)).2 hf
  let q : ℂ → ℂ := dslope g w₀
  have hq : DifferentiableOn ℂ q U := by
    dsimp [q]
    exact (Complex.differentiableOn_dslope (hU.mem_nhds hw₀)).2 hg
  have hqcont : ContinuousOn q U := by
    intro z hz
    exact (hq.differentiableAt (hU.mem_nhds hz)).continuousAt.continuousWithinAt
  have hG'cont : ContinuousOn (G' w₀) s.image := hqcont.mono himage
  have hGderiv : ∀ z ∈ s.image, ∀ w ∈ V,
      HasDerivAt (fun w => G w z) (G' w z) w := by
    intro z hz w hw
    exact hasDerivAt_dslope_left hU hf (hVsub hw) (himage hz)
  have hGbound : ∀ z ∈ s.image, ∀ w ∈ V, ‖G' w z‖ ≤ C := by
    intro z hz w hw
    change ‖dslope (dslope f w) w z‖ ≤ C
    rw [← deriv_dslope_left hU hf (hVsub hw) (himage hz)]
    exact hC w hw z hz
  simpa [G, G'] using
    C1Segment.integral_param_hasDerivAt hab s hR8 hGcont hG'cont hGderiv hGbound

/-- Differentiation under a segment integral for the ordinary Cauchy kernel away from the segment. -/
theorem C1Segment.integral_cauchyKernel_hasDerivAt {x y : ℂ} {a b : ℝ} (hab : a < b)
    (s : C1Segment x y a b) {f : ℂ → ℂ} (hf : ContinuousOn f s.image)
    {w₀ : ℂ} (hw₀ : w₀ ∉ s.image) :
    HasDerivAt (fun w => s.integral (fun z => f z * (z - w)⁻¹))
      (∫ t in a..b, f (s.val t) * ((s.val t - w₀)⁻¹) ^ 2 * deriv s.val t) w₀ := by
  have hopen : IsOpen (s.imageᶜ) := s.isCompact_image.isClosed.isOpen_compl
  have hw₀comp : w₀ ∈ s.imageᶜ := by simpa using hw₀
  rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds hw₀comp) with ⟨δ, hδ, hball⟩
  have hδ2 : 0 < δ / 2 := by linarith
  let V : Set ℂ := ball w₀ (δ / 2)
  let G : ℂ → ℂ → ℂ := fun w z => f z * (z - w)⁻¹
  let G' : ℂ → ℂ → ℂ := fun w z => f z * ((z - w)⁻¹) ^ 2
  have hsep : ∀ z ∈ s.image, ∀ w ∈ V, δ / 2 ≤ ‖z - w‖ := by
    intro z hz w hw
    have hdist : δ ≤ dist z w₀ := by
      apply le_of_not_gt
      intro hlt
      have hzball : z ∈ ball w₀ δ := Metric.mem_ball.mpr hlt
      exact (hball hzball) hz
    have hwball : dist w w₀ < δ / 2 := Metric.mem_ball.mp hw
    have htriangle : ‖z - w₀‖ ≤ ‖z - w‖ + ‖w - w₀‖ := by
      have := dist_triangle z w w₀
      simpa only [dist_eq_norm] using this
    have hdist' : δ ≤ ‖z - w₀‖ := by simpa only [dist_eq_norm] using hdist
    have hwball' : ‖w - w₀‖ < δ / 2 := by simpa only [dist_eq_norm] using hwball
    linarith
  have hne (z : ℂ) (hz : z ∈ s.image) (w : ℂ) (hw : w ∈ V) : z - w ≠ 0 := by
    have hlower := hsep z hz w hw
    apply sub_ne_zero.mpr
    intro hEq
    subst z
    simp at hlower
    linarith [hδ2]
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ∀ y ∈ f '' s.image, ‖y‖ ≤ M₀ :=
    IsBounded.exists_norm_le (s.isCompact_image.image_of_continuousOn hf).isBounded
  let M := max M₀ 0
  have hMnonneg : 0 ≤ M := le_max_right _ _
  have hMbound : ∀ z ∈ s.image, ‖f z‖ ≤ M := by
    intro z hz
    have hz' : f z ∈ f '' s.image := ⟨z, hz, rfl⟩
    exact (hM₀ _ hz').trans (le_max_left _ _)
  let C := M / (δ / 2) ^ 2
  have hGcont (w : ℂ) (hw : w ∈ V) : ContinuousOn (G w) s.image := by
    change ContinuousOn (fun z => f z * (z - w)⁻¹) s.image
    exact hf.mul ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => hne z hz w hw))
  have hG'cont : ContinuousOn (G' w₀) s.image := by
    change ContinuousOn (fun z => f z * ((z - w₀)⁻¹) ^ 2) s.image
    exact hf.mul (((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => hne z hz w₀ (Metric.mem_ball_self hδ2))).pow 2)
  have hGderiv : ∀ z ∈ s.image, ∀ w ∈ V,
      HasDerivAt (fun w => G w z) (G' w z) w := by
    intro z hz w hw
    have hlin : HasDerivAt (fun w : ℂ => z - w) (-1) w :=
      (hasDerivAt_id w).const_sub z
    have hinv : HasDerivAt (fun w : ℂ => (z - w)⁻¹) ((z - w)⁻¹ ^ 2) w := by
      simpa [Function.comp_def, inv_pow] using
        HasDerivAt.comp w (hasDerivAt_inv (hne z hz w hw)) hlin
    simpa [G, G'] using hinv.const_mul (f z)
  have hGbound : ∀ z ∈ s.image, ∀ w ∈ V, ‖G' w z‖ ≤ C := by
    intro z hz w hw
    have hsepzw := hsep z hz w hw
    have hsquare : (δ / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := by nlinarith [sq_nonneg ‖z - w‖]
    have hnorm : ‖f z * ((z - w)⁻¹) ^ 2‖ = ‖f z‖ / ‖z - w‖ ^ 2 := by
      simp [norm_pow, norm_inv, div_eq_mul_inv]
    change ‖f z * ((z - w)⁻¹) ^ 2‖ ≤ C
    rw [hnorm]
    dsimp [C]
    exact (div_le_div_of_nonneg_right (hMbound z hz) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left hMnonneg (sq_pos_of_pos hδ2) hsquare)
  simpa [G, G'] using
    C1Segment.integral_param_hasDerivAt hab s hδ2 hGcont hG'cont hGderiv hGbound

/-- The ordinary Cauchy transform of a continuous function on a contour is holomorphic off the
contour image. -/
theorem contourIntegral_cauchyKernel_differentiableOn {x y : ℂ} (γ : PiecewiseC1Contour x y)
    (V : Set ℂ) (hVopen : IsOpen V) (hV : V ⊆ γ.imageᶜ) {f : ℂ → ℂ}
    (hf : ContinuousOn f γ.image) :
    DifferentiableOn ℂ (fun w => contourIntegral (fun z => f z * (z - w)⁻¹) γ) V := by
  induction γ with
  | segment hab s =>
      intro w hw
      have hwNot : w ∉ s.image := by
        simpa [PiecewiseC1Contour.image] using hV hw
      have hfSeg : ContinuousOn f s.image := by
        apply hf.mono
        simp [PiecewiseC1Contour.image]
      exact (C1Segment.integral_cauchyKernel_hasDerivAt hab s hfSeg hwNot).differentiableAt.differentiableWithinAt
  | append before hab last ih =>
      have hVbefore : V ⊆ before.imageᶜ := by
        intro w hw hmem
        exact hV hw (Or.inl hmem)
      have hVlast : V ⊆ last.imageᶜ := by
        intro w hw hmem
        exact hV hw (Or.inr hmem)
      have hfBefore : ContinuousOn f before.image := hf.mono (by intro z hz; exact Or.inl hz)
      have hfLast : ContinuousOn f last.image := hf.mono (by intro z hz; exact Or.inr hz)
      have hlastDiff : DifferentiableOn ℂ
          (fun w => last.integral (fun z => f z * (z - w)⁻¹)) V := by
        intro w hw
        exact (C1Segment.integral_cauchyKernel_hasDerivAt hab last hfLast (hVlast hw)).differentiableAt.differentiableWithinAt
      change DifferentiableOn ℂ
        (fun w => contourIntegral (fun z => f z * (z - w)⁻¹) before +
          last.integral (fun z => f z * (z - w)⁻¹)) V
      intro w hw
      exact (ih hVbefore hfBefore w hw).add (hlastDiff w hw)

/-- On a zero-index complement point, the regularized and ordinary Cauchy transforms agree. -/
theorem contourIntegral_dslope_eq_cauchyKernel_of_zero_winding {x : ℂ}
    (γ : PiecewiseC1Contour x x) (U : Set ℂ) (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (himage : γ.image ⊆ U) {w : ℂ} (hw : w ∈ U)
    (hwNot : w ∉ γ.image) (hwIndex : windingNumber γ w hwNot = 0) :
    contourIntegral (fun z => dslope f w z) γ =
      contourIntegral (fun z => f z * (z - w)⁻¹) γ := by
  have hfcontU : ContinuousOn f U := by
    intro z hz
    exact (hf.differentiableAt (hU.mem_nhds hz)).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f γ.image := hfcontU.mono himage
  have hinv : ContinuousOn (fun z : ℂ => (z - w)⁻¹) γ.image := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    apply sub_ne_zero.mpr
    intro hEq
    have hzEq : z = w := by simpa using hEq
    rw [hzEq] at hz
    exact hwNot hz
  let g : ℂ → ℂ := fun z => f z * (z - w)⁻¹
  let k : ℂ → ℂ := fun z => f w * (z - w)⁻¹
  have hgcont : ContinuousOn g γ.image := by
    exact hfcont.mul hinv
  have hkcont : ContinuousOn k γ.image := by
    exact continuousOn_const.mul hinv
  have hdecomp : ∀ z ∈ γ.image, dslope f w z = g z - k z := by
    intro z hz
    have hzw : z ≠ w := by
      intro hEq
      have hzEq : z = w := by simpa using hEq
      rw [hzEq] at hz
      exact hwNot hz
    rw [dslope_of_ne f hzw, slope_def_field]
    dsimp [g, k]
    field_simp [sub_ne_zero.mpr hzw]
    <;> ring
  have hkernelZero : contourIntegral (fun z : ℂ => (z - w)⁻¹) γ = 0 := by
    rw [contourIntegral_inv_sub_eq_two_pi_i_mul_winding γ hwNot, hwIndex]
    simp
  calc
    contourIntegral (fun z => dslope f w z) γ = contourIntegral (fun z => g z - k z) γ :=
      contourIntegral_congr_on_image γ _ _ hdecomp
    _ = contourIntegral g γ - contourIntegral k γ :=
      contourIntegral_sub_of_continuousOn g k γ γ.image hgcont hkcont Subset.rfl
    _ = contourIntegral (fun z => f z * (z - w)⁻¹) γ := by
      rw [contourIntegral_const_mul, hkernelZero]
      simp [g, k]

/-- The complement of the contour on which the winding number vanishes. -/
noncomputable def zeroWindingSet {x : ℂ} (γ : PiecewiseC1Contour x x) : Set ℂ :=
  {w | ∃ hw : w ∉ γ.image, windingNumber γ w hw = 0}

/-- The zero-winding set is open by local constancy of the winding number. -/
theorem isOpen_zeroWindingSet {x : ℂ} (γ : PiecewiseC1Contour x x) :
    IsOpen (zeroWindingSet γ) := by
  apply Metric.isOpen_iff.mpr
  intro w hw
  rcases hw with ⟨hwNot, hwZero⟩
  obtain ⟨ε, hε, hlocal⟩ := windingNumber_locally_constant γ w hwNot
  refine ⟨ε, hε, ?_⟩
  intro z hzw
  obtain ⟨hzNot, hzEq⟩ := hlocal z hzw
  exact ⟨hzNot, hzEq.trans hwZero⟩
/-- The ordinary Cauchy transform of a continuous function on a compact contour tends to zero at infinity. -/
theorem contourIntegral_cauchyKernel_tendsto_zero {x : ℂ} (γ : PiecewiseC1Contour x x)
    {f : ℂ → ℂ} (hf : ContinuousOn f γ.image) :
    Filter.Tendsto (fun w => contourIntegral (fun z => f z * (z - w)⁻¹) γ)
      (Filter.cocompact ℂ) (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ∀ y ∈ f '' γ.image, ‖y‖ ≤ M₀ :=
    IsBounded.exists_norm_le (γ.isCompact_image.image_of_continuousOn hf).isBounded
  obtain ⟨B, hB0, hB⟩ := γ.exists_nonneg_norm_bound
  let M := max M₀ 0
  have hMnonneg : 0 ≤ M := le_max_right _ _
  have hMbound : ∀ z ∈ γ.image, ‖f z‖ ≤ M := by
    intro z hz
    have hz' : f z ∈ f '' γ.image := ⟨z, hz, rfl⟩
    exact (hM₀ _ hz').trans (le_max_left _ _)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let A := M * contourLength γ
  have hAnonneg : 0 ≤ A := mul_nonneg hMnonneg (contourLength_nonneg γ)
  let R := B + A / ε + 1
  have hRpos : 0 < R := by positivity
  have hRgtB : B < R := by
    dsimp [R]
    have : 0 ≤ A / ε := div_nonneg hAnonneg hε.le
    linarith
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop R] with w hw
  have hwNot : w ∉ γ.image := by
    intro hmem
    have hnorm := hB w hmem
    exact (not_lt_of_ge hnorm) (lt_of_lt_of_le hRgtB hw)
  have hdenLower : ∀ z ∈ γ.image, ‖w‖ - B ≤ ‖z - w‖ := by
    intro z hz
    have htriangle : ‖w‖ ≤ ‖z - w‖ + ‖z‖ := by
      calc
        ‖w‖ = ‖(w - z) + z‖ := by congr 1 <;> abel
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - w‖ + ‖z‖ := by rw [norm_sub_rev]
    linarith [htriangle, hB z hz]
  have hdenpos' : 0 < ‖w‖ - B := by
    exact sub_pos.mpr (lt_of_lt_of_le hRgtB hw)
  have hne (z : ℂ) (hz : z ∈ γ.image) : z - w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hEq
    have hzw : z = w := by simpa using hEq
    have hlower := hdenLower z hz
    rw [hzw] at hlower
    simp at hlower
    linarith [hdenpos']
  have hkernelCont : ContinuousOn (fun z : ℂ => f z * (z - w)⁻¹) γ.image := by
    exact hf.mul ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => hne z hz))
  have hkernelBound : ∀ z ∈ γ.image, ‖f z * (z - w)⁻¹‖ ≤ M / (‖w‖ - B) := by
    intro z hz
    have hnorm : ‖f z * (z - w)⁻¹‖ = ‖f z‖ / ‖z - w‖ := by
      simp [norm_inv, div_eq_mul_inv]
    rw [hnorm]
    exact (div_le_div_of_nonneg_right (hMbound z hz) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hMnonneg hdenpos' (hdenLower z hz))
  have hML : ‖contourIntegral (fun z => f z * (z - w)⁻¹) γ‖ ≤ A / (‖w‖ - B) := by
    have hInt := contourIntegral_norm_le (fun z => f z * (z - w)⁻¹) γ γ.image
      hkernelCont Subset.rfl (M / (‖w‖ - B)) hkernelBound
    calc
      ‖contourIntegral (fun z => f z * (z - w)⁻¹) γ‖ ≤
          (M / (‖w‖ - B)) * contourLength γ := hInt
      _ = A / (‖w‖ - B) := by dsimp [A]; ring
  have hAdiv : A / (‖w‖ - B) < ε := by
    apply (div_lt_iff₀ hdenpos').2
    have hRlower : A / ε + 1 ≤ ‖w‖ - B := by
      have hnormLower : B + A / ε + 1 ≤ ‖w‖ := by
        change B + A / ε + 1 ≤ ‖w‖
        exact hw
      linarith [hnormLower]
    have hmul : ε * (A / ε + 1) = A + ε := by
      field_simp [ne_of_gt hε]
    nlinarith
  rw [dist_eq_norm]
  simpa using lt_of_le_of_lt hML hAdiv

/-- Integrating the regularized Cauchy kernel over a finite piecewise-`C¹` contour gives a
holomorphic function of its evaluation parameter throughout the domain containing the contour. -/
theorem contourIntegral_dslope_differentiableOn {x y : ℂ} (γ : PiecewiseC1Contour x y)
    (U : Set ℂ) (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (himage : γ.image ⊆ U) :
    DifferentiableOn ℂ (fun w => contourIntegral (fun z => dslope f w z) γ) U := by
  induction γ with
  | segment hab s =>
      intro w hw
      exact (C1Segment.integral_dslope_hasDerivAt hab s U hU hf himage hw).differentiableAt.differentiableWithinAt
  | append before hab last ih =>
      have hbefore : before.image ⊆ U := fun _ hq => himage (Or.inl hq)
      have hlast : last.image ⊆ U := fun _ hq => himage (Or.inr hq)
      have hlastDiff : DifferentiableOn ℂ
          (fun w => last.integral (fun q => dslope f w q)) U := by
        intro w hw
        exact (C1Segment.integral_dslope_hasDerivAt hab last U hU hf hlast hw).differentiableAt.differentiableWithinAt
      change DifferentiableOn ℂ
        (fun w => contourIntegral (fun q => dslope f w q) before +
          last.integral (fun q => dslope f w q)) U
      intro w hw
      exact (ih hbefore w hw).add (hlastDiff w hw)

/-- Cauchy's formula on a genuine annulus, obtained by applying radius independence to the
removable divided difference at the evaluation point. -/
theorem annulus_cauchy_formula {a : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    {z : ℂ} (hz : z ∈ openAnnulus a r₁ r₂) {ρ σ : ℝ}
    (hρ : ρ ∈ Set.Ioo r₁ r₂) (hσ : σ ∈ Set.Ioo r₁ r₂)
    (hzρ : ‖z - a‖ < ρ) (hσz : σ < ‖z - a‖) :
    f z = (2 * π * I : ℂ)⁻¹ *
      ((∮ w in C(a, ρ), (w - z)⁻¹ * f w) - ∮ w in C(a, σ), (w - z)⁻¹ * f w) := by
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  have hzρ0 : 0 < ρ := lt_of_le_of_lt hr₁ hρ.1
  have hσ0 : 0 < σ := lt_of_le_of_lt hr₁ hσ.1
  let g : ℂ → ℂ := dslope f z
  let k : ℂ → ℂ := fun w => (w - z)⁻¹
  have hg : DifferentiableOn ℂ g (openAnnulus a r₁ r₂) :=
    (Complex.differentiableOn_dslope (hAopen.mem_nhds hz)).2 hf
  have hgradii : (∮ w in C(a, ρ), g w) = ∮ w in C(a, σ), g w :=
    circleIntegral_radius_independent hr₁ hr₁₂ hg hρ hσ
  have hsphereρ : sphere a ρ ⊆ openAnnulus a r₁ r₂ := by
    intro w hw
    have hdist : dist w a = ρ := by simpa only [Metric.mem_sphere] using hw
    change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂
    rw [← dist_eq_norm, hdist]
    exact ⟨hρ.1, hρ.2⟩
  have hsphereσ : sphere a σ ⊆ openAnnulus a r₁ r₂ := by
    intro w hw
    have hdist : dist w a = σ := by simpa only [Metric.mem_sphere] using hw
    change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂
    rw [← dist_eq_norm, hdist]
    exact ⟨hσ.1, hσ.2⟩
  have hfρ : ContinuousOn f (sphere a ρ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphereρ hw))).continuousAt.continuousWithinAt
  have hfσ : ContinuousOn f (sphere a σ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphereσ hw))).continuousAt.continuousWithinAt
  have hgρ : ContinuousOn g (sphere a ρ) := by
    intro w hw
    exact (hg.differentiableAt (hAopen.mem_nhds (hsphereρ hw))).continuousAt.continuousWithinAt
  have hgσ : ContinuousOn g (sphere a σ) := by
    intro w hw
    exact (hg.differentiableAt (hAopen.mem_nhds (hsphereσ hw))).continuousAt.continuousWithinAt
  have hzρball : z ∈ ball a ρ := by
    rw [mem_ball_iff_norm]
    exact hzρ
  have hzσoutside : ∀ w ∈ closedBall a σ, w ≠ z := by
    intro w hw hwz
    subst w
    have hdist : dist z a ≤ σ := by simpa [Metric.mem_closedBall] using hw
    apply (not_lt_of_ge (by simpa [dist_eq_norm] using hdist))
    exact hσz
  have hkρ : ContinuousOn k (sphere a ρ) := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro w hw
    have hdist : dist w a = ρ := by simpa only [Metric.mem_sphere] using hw
    intro heq
    have hwz : w = z := sub_eq_zero.mp heq
    have : ‖z - a‖ = ρ := by
      rw [hwz] at hdist
      simpa [dist_eq_norm] using hdist
    exact (ne_of_lt hzρ) this
  have hkσ : ContinuousOn k (sphere a σ) := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro w hw
    exact sub_ne_zero.mpr (hzσoutside w (sphere_subset_closedBall hw))
  have hkρf : CircleIntegrable (fun w => k w * f w) a ρ :=
    (hkρ.mul hfρ).circleIntegrable hzρ0.le
  have hkρconst : CircleIntegrable (fun w => f z * k w) a ρ :=
    (continuousOn_const.mul hkρ).circleIntegrable hzρ0.le
  have hkσf : CircleIntegrable (fun w => k w * f w) a σ :=
    (hkσ.mul hfσ).circleIntegrable hσ0.le
  have hkσconst : CircleIntegrable (fun w => f z * k w) a σ :=
    (continuousOn_const.mul hkσ).circleIntegrable hσ0.le
  have hgρ_formula : (∮ w in C(a, ρ), g w) =
      (∮ w in C(a, ρ), k w * f w) - f z * (∮ w in C(a, ρ), k w) := by
    calc
      (∮ w in C(a, ρ), g w) =
          ∮ w in C(a, ρ), k w * (f w - f z) := by
        apply circleIntegral.integral_congr hzρ0.le
        intro w hw
        have hdist : dist w a = ρ := by simpa only [Metric.mem_sphere] using hw
        have hwz : w ≠ z := by
          intro heq
          have : ‖z - a‖ = ρ := by
            rw [heq] at hdist
            simpa [dist_eq_norm] using hdist
          exact (ne_of_lt hzρ) this
        rw [show g w = dslope f z w by rfl, dslope_of_ne f hwz, slope_def_field]
        simp [k, div_eq_mul_inv, mul_comm]
      _ = (∮ w in C(a, ρ), k w * f w) - ∮ w in C(a, ρ), f z * k w := by
        rw [← circleIntegral.integral_sub hkρf hkρconst]
        apply circleIntegral.integral_congr hzρ0.le
        intro w hw
        ring
      _ = (∮ w in C(a, ρ), k w * f w) - f z * (∮ w in C(a, ρ), k w) := by
        rw [circleIntegral.integral_const_mul]
  have hgσ_formula : (∮ w in C(a, σ), g w) =
      (∮ w in C(a, σ), k w * f w) - f z * (∮ w in C(a, σ), k w) := by
    calc
      (∮ w in C(a, σ), g w) =
          ∮ w in C(a, σ), k w * (f w - f z) := by
        apply circleIntegral.integral_congr hσ0.le
        intro w hw
        have hdist : dist w a = σ := by simpa only [Metric.mem_sphere] using hw
        have hwz : w ≠ z := by
          intro heq
          have : ‖z - a‖ = σ := by
            rw [heq] at hdist
            simpa [dist_eq_norm] using hdist
          exact (ne_of_lt hσz) this.symm
        rw [show g w = dslope f z w by rfl, dslope_of_ne f hwz, slope_def_field]
        simp [k, div_eq_mul_inv, mul_comm]
      _ = (∮ w in C(a, σ), k w * f w) - ∮ w in C(a, σ), f z * k w := by
        rw [← circleIntegral.integral_sub hkσf hkσconst]
        apply circleIntegral.integral_congr hσ0.le
        intro w hw
        ring
      _ = (∮ w in C(a, σ), k w * f w) - f z * (∮ w in C(a, σ), k w) := by
        rw [circleIntegral.integral_const_mul]
  have hkρint : (∮ w in C(a, ρ), k w) = 2 * π * I := by
    simpa [k] using circleIntegral.integral_sub_inv_of_mem_ball hzρball
  have hkσint : (∮ w in C(a, σ), k w) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hσ0.le
      Set.countable_empty
    · apply (continuousOn_id.sub continuousOn_const).inv₀
      intro w hw
      exact sub_ne_zero.mpr (hzσoutside w hw)
    · intro w hw
      have hwz : w ≠ z := hzσoutside w (ball_subset_closedBall hw.1)
      exact (differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr hwz)
  rw [hgρ_formula, hkρint, hgσ_formula, hkσint] at hgradii
  have hsub : (∮ w in C(a, ρ), k w * f w) -
      (∮ w in C(a, σ), k w * f w) = (2 * π * I : ℂ) * f z := by
    have := hgradii
    linear_combination this
  rw [hsub]
  field_simp

/-- The normalized circle-integral coefficient of a Laurent series. -/
noncomputable def laurentCoefficient (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (n : ℤ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), (w - a) ^ (-(n + 1)) * f w

/-- The residue at `a` computed from a chosen Laurent circle around `a`. -/
noncomputable def residue (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : ℂ :=
  laurentCoefficient f a ρ (-1)

/-- The finite negative-power Laurent part through order `m` at `a`. -/
noncomputable def laurentPrincipalPart (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (m : ℕ) : ℂ → ℂ :=
  fun z => ∑ n ∈ Finset.range m,
    laurentCoefficient f a ρ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1))

/-- A finite Laurent principal part integrates to `2πi` times its residue coefficient and index. -/
theorem contourIntegral_laurentPrincipalPart {x a : ℂ} (γ : PiecewiseC1Contour x x)
    (ha : a ∉ γ.image) (f : ℂ → ℂ) (ρ : ℝ) (m : ℕ) (hm : 0 < m) :
    contourIntegral (laurentPrincipalPart f a ρ m) γ =
      laurentCoefficient f a ρ (-1) *
        ((2 * π * I : ℂ) * windingNumber γ a ha) := by
  classical
  let U : Set ℂ := {z | z ≠ a}
  have himage : γ.image ⊆ U := by
    intro z hz
    change z ≠ a
    intro hza
    apply ha
    simpa [hza] using hz
  have hF : ∀ n ∈ Finset.range m, ContinuousOn
      (fun z => laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
        (z - a) ^ (-((n : ℤ) + 1))) U := by
    intro n hn z hz
    have hsub : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have hpow := (hasDerivAt_zpow (-((n : ℤ) + 1)) (z - a)
      (Or.inl (sub_ne_zero.mpr hz))).comp z hsub
    exact (continuousAt_const.mul hpow.continuousAt).continuousWithinAt
  have hterm (n : ℕ) :
      contourIntegral (fun z => laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
        (z - a) ^ (-((n : ℤ) + 1))) γ =
        if n = 0 then
          laurentCoefficient f a ρ (-1) *
            ((2 * π * I : ℂ) * windingNumber γ a ha)
        else 0 := by
    by_cases hn : n = 0
    · subst n
      rw [contourIntegral_const_mul]
      change laurentCoefficient f a ρ (-1) *
        contourIntegral (fun z => (z - a) ^ (-1 : ℤ)) γ =
          if True then laurentCoefficient f a ρ (-1) *
            ((2 * π * I : ℂ) * windingNumber γ a ha) else 0
      have hzpow : (fun z : ℂ => (z - a) ^ (-1 : ℤ)) =
          fun z => (z - a)⁻¹ := by
        funext z
        simp
      rw [hzpow, contourIntegral_inv_sub_eq_two_pi_i_mul_winding γ ha]
      simp
    · have hpowne : -((n : ℤ) + 1) ≠ -1 := by omega
      rw [contourIntegral_const_mul, contourIntegral_zpow_eq_zero_of_closed γ ha
        (-((n : ℤ) + 1)) hpowne]
      simp [hn]
  change contourIntegral (fun z => ∑ n ∈ Finset.range m,
    laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
      (z - a) ^ (-((n : ℤ) + 1))) γ = _
  rw [contourIntegral_finset_sum_of_continuousOn (Finset.range m)
    (fun n z => laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
      (z - a) ^ (-((n : ℤ) + 1))) γ U hF himage]
  calc
    (∑ n ∈ Finset.range m, contourIntegral
        (fun z => laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
          (z - a) ^ (-((n : ℤ) + 1))) γ) =
        ∑ n ∈ Finset.range m, if n = 0 then
          laurentCoefficient f a ρ (-1) *
            ((2 * π * I : ℂ) * windingNumber γ a ha) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n
    _ = laurentCoefficient f a ρ (-1) *
        ((2 * π * I : ℂ) * windingNumber γ a ha) := by
      simp [hm]

/-- A finite principal part at `b` is analytic at every distinct point `a`. -/
theorem laurentPrincipalPart_analyticAt_of_ne {f : ℂ → ℂ} {a b : ℂ} {ρ : ℝ}
    (m : ℕ) (hab : a ≠ b) : AnalyticAt ℂ (laurentPrincipalPart f b ρ m) a := by
  classical
  let F : ℕ → ℂ → ℂ := fun n z =>
    laurentCoefficient f b ρ (-((n : ℤ) + 1)) * (z - b) ^ (-((n : ℤ) + 1))
  have hsum : (∑ n ∈ Finset.range m, F n) = laurentPrincipalPart f b ρ m := by
    funext z
    simp [F, laurentPrincipalPart]
  rw [← hsum]
  apply Finset.analyticAt_sum
  intro n hn
  have hcoord : AnalyticAt ℂ (fun z : ℂ => z - b) a := by fun_prop
  have hpow : AnalyticAt ℂ (fun z : ℂ => (z - b) ^ (-((n : ℤ) + 1))) a :=
    hcoord.zpow (n := -((n : ℤ) + 1)) (sub_ne_zero.mpr hab)
  convert analyticAt_const.mul hpow using 1

/-- Laurent coefficients do not depend on the circle chosen inside the annulus. -/
theorem laurentCoefficient_radius_independent {a : ℂ} {r₁ r₂ ρ σ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    (hρ : ρ ∈ Set.Ioo r₁ r₂) (hσ : σ ∈ Set.Ioo r₁ r₂) (n : ℤ) :
    laurentCoefficient f a ρ n = laurentCoefficient f a σ n := by
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  unfold laurentCoefficient
  congr 1
  apply circleIntegral_radius_independent hr₁ hr₁₂ ?_ hρ hσ
  intro w hw
  change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂ at hw
  have hwa : w ≠ a := by
    intro hwa
    subst w
    exact (not_lt_of_ge hr₁) (by simpa using hw.1)
  have hpow : DifferentiableAt ℂ (fun x : ℂ => (x - a) ^ (-(n + 1))) w :=
    (differentiableAt_id.sub_const a).zpow (Or.inl (sub_ne_zero.mpr hwa))
  exact (hpow.mul (hf.differentiableAt (hAopen.mem_nhds hw))).differentiableWithinAt

/-- The residue equals the normalized contour integral and is independent of the small circle. -/
@[book_ref "cha-c02-def-residue"]
theorem residue_characterization {a : ℂ} {R ρ : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a 0 R)) (hρ : ρ ∈ Set.Ioo 0 R) :
    (∀ σ ∈ Set.Ioo 0 R, residue f a ρ = residue f a σ) ∧
    residue f a ρ = (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), f w := by
  refine ⟨?_, ?_⟩
  · intro σ hσ
    exact laurentCoefficient_radius_independent (by norm_num) hR hf hρ hσ (-1)
  · simp [residue, laurentCoefficient]

/-- Extract the residue from an analytic extension after multiplying by a power. -/
theorem residue_eq_iteratedDeriv_of_poleOrder {a : ℂ} {R ρ : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a 0 R)) (hρ : ρ ∈ Set.Ioo 0 R)
    (m : ℕ) (hm : 1 ≤ m) (hg : AnalyticAt ℂ g a)
    (hfg : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z) :
    residue f a ρ = iteratedDeriv (m - 1) g a / ((m - 1).factorial : ℂ) := by
  obtain ⟨r, hr, hgan⟩ := hg.exists_ball_analyticOnNhd
  rcases Metric.mem_nhdsWithin_iff.mp hfg with ⟨ε, hε, hball⟩
  let σ : ℝ := min R (min r ε) / 2
  have hminpos : 0 < min R (min r ε) := by positivity
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσmin : σ < min R (min r ε) := by dsimp [σ]; linarith
  have hσR : σ < R := hσmin.trans_le (min_le_left _ _)
  have hσr : σ < r := hσmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσε : σ < ε := hσmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hσin : σ ∈ Set.Ioo 0 R := ⟨hσpos, hσR⟩
  have hclosedBall : closedBall a σ ⊆ ball a r := by
    intro z hz
    have hdist : dist z a ≤ σ := by simpa [Metric.mem_closedBall] using hz
    exact Metric.mem_ball.mpr (hdist.trans_lt hσr)
  have hgσ : DifferentiableOn ℂ g (closedBall a σ) := hgan.differentiableOn.mono hclosedBall
  have hSphere : sphere a σ ⊆ openAnnulus a 0 R := by
    intro z hz
    have hdist : dist z a = σ := by simpa only [Metric.mem_sphere] using hz
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < R
    rw [← dist_eq_norm, hdist]
    exact ⟨hσpos, hσR⟩
  have hpoint (z : ℂ) (hz : z ∈ sphere a σ) : f z = (1 / (z - a) ^ m) • g z := by
    have hzann := hSphere hz
    have hdist : dist z a = σ := by simpa only [Metric.mem_sphere] using hz
    have hza : z - a ≠ 0 := norm_pos_iff.mp hzann.1
    have hza' : z ≠ a := sub_ne_zero.mp hza
    have hballz : z ∈ ball a ε := by
      apply Metric.mem_ball.mpr
      rw [hdist]
      exact hσε
    have hfgz : g z = (z - a) ^ m * f z := hball ⟨hballz, hza'⟩
    have hpow : (z - a) ^ m ≠ 0 := pow_ne_zero _ hza
    rw [smul_eq_mul]
    calc
      f z = ((z - a) ^ m)⁻¹ * ((z - a) ^ m * f z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
      _ = (1 / (z - a) ^ m) * g z := by
        rw [← hfgz]
        simp [one_div]
  have hCircle : (∮ z in C(a, σ), f z) =
      (∮ z in C(a, σ), (1 / (z - a) ^ m) • g z) := by
    apply circleIntegral.integral_congr hσpos.le
    intro z hz
    exact hpoint z hz
  have hCauchy : (∮ z in C(a, σ), (1 / (z - a) ^ m) • g z) =
      (2 * π * I / (m - 1).factorial) • iteratedDeriv (m - 1) g a := by
    simpa only [Nat.sub_add_cancel hm] using
      (DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
        (R := σ) (c := a) (f := g) hσpos (m - 1) hgσ)
  have hcharσ := (residue_characterization hR hf hσin).2
  have hσformula : residue f a σ =
      iteratedDeriv (m - 1) g a / ((m - 1).factorial : ℂ) := by
    calc
      residue f a σ = (2 * π * I : ℂ)⁻¹ * (∮ z in C(a, σ), f z) := hcharσ
      _ = (2 * π * I : ℂ)⁻¹ * (∮ z in C(a, σ), (1 / (z - a) ^ m) • g z) := by rw [hCircle]
      _ = (2 * π * I : ℂ)⁻¹ * ((2 * π * I / (m - 1).factorial) • iteratedDeriv (m - 1) g a) := by rw [hCauchy]
      _ = iteratedDeriv (m - 1) g a / ((m - 1).factorial : ℂ) := by
        rw [smul_eq_mul]
        field_simp [Complex.two_pi_I_ne_zero]
  exact ((residue_characterization hR hf hρ).1 σ hσin).trans hσformula

/-- Simple-pole limit and higher-order derivative formulas for residues. -/
@[book_ref "cha-c02-thm-residue-extraction"]
theorem residue_extraction_formulas {a : ℂ} {R ρ : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a 0 R)) (hρ : ρ ∈ Set.Ioo 0 R) :
    (∀ g : ℂ → ℂ, AnalyticAt ℂ g a →
      (∀ᶠ z in 𝓝[≠] a, g z = (z - a) * f z) →
      residue f a ρ = g a ∧
        Filter.Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 (g a))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ g : ℂ → ℂ, AnalyticAt ℂ g a →
      (∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z) →
      residue f a ρ = iteratedDeriv (m - 1) g a / ((m - 1).factorial : ℂ)) := by
  refine ⟨?_, ?_⟩
  · intro g hg hfg
    have hfg' : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ 1 * f z := by
      filter_upwards [hfg] with z hz
      simpa using hz
    have hres := residue_eq_iteratedDeriv_of_poleOrder hR hf hρ 1 (by norm_num) hg hfg'
    have hcont : Filter.Tendsto g (𝓝[≠] a) (𝓝 (g a)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlimit : Filter.Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 (g a)) :=
      Filter.Tendsto.congr' hfg hcont
    exact ⟨by simpa using hres, hlimit⟩
  · intro m hm g hg hfg
    exact residue_eq_iteratedDeriv_of_poleOrder hR hf hρ m hm hg hfg

/-- A nonnegative Laurent coefficient is the corresponding Cauchy power-series coefficient. -/
theorem cauchyPowerSeries_term_eq_laurentCoefficient {a : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    cauchyPowerSeries f a ρ n (fun _ => z - a) =
      laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n := by
  unfold laurentCoefficient
  rw [cauchyPowerSeries_apply]
  simp only [smul_eq_mul]
  calc
    (2 * π * I : ℂ)⁻¹ *
        ∮ w in C(a, ρ), ((z - a) / (w - a)) ^ n * ((w - a)⁻¹ * f w) =
    (2 * π * I : ℂ)⁻¹ *
        ∮ w in C(a, ρ), (z - a) ^ n * ((w - a) ^ (-((n : ℤ) + 1)) * f w) := by
      congr 1
      apply circleIntegral.integral_congr hρ
      intro w hw
      have hpow : (w - a)⁻¹ ^ n * (w - a)⁻¹ = (w - a) ^ (-((n : ℤ) + 1)) := by
        rw [← pow_succ, ← zpow_natCast, inv_zpow, ← zpow_neg, Int.natCast_succ,
          neg_add]
      calc
        ((z - a) / (w - a)) ^ n * ((w - a)⁻¹ * f w) =
            (z - a) ^ n * ((w - a)⁻¹ ^ n * ((w - a)⁻¹ * f w)) := by
          simp [div_eq_mul_inv, mul_pow, mul_assoc]
        _ = (z - a) ^ n * (((w - a)⁻¹ ^ n * (w - a)⁻¹) * f w) := by ring
        _ = (z - a) ^ n * ((w - a) ^ (-((n : ℤ) + 1)) * f w) := by rw [hpow]
    _ = (2 * π * I : ℂ)⁻¹ *
        ((z - a) ^ n * (∮ w in C(a, ρ), (w - a) ^ (-((n : ℤ) + 1)) * f w)) := by
      rw [circleIntegral.integral_const_mul]
    _ = (2 * π * I : ℂ)⁻¹ *
        (∮ w in C(a, ρ), (w - a) ^ (-((n : ℤ) + 1)) * f w) * (z - a) ^ n := by ring

/-- Cauchy estimates for nonnegative Laurent coefficients. -/
theorem laurentCoefficient_nonneg_norm_le {a : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (f : ℂ → ℂ) (hf : ∀ w ∈ sphere a ρ, ‖f w‖ ≤ M) (n : ℕ) :
    ‖laurentCoefficient f a ρ (n : ℤ)‖ ≤ (ρ ^ n)⁻¹ * M := by
  unfold laurentCoefficient
  have hbound : ∀ w ∈ sphere a ρ,
      ‖(w - a) ^ (-((n : ℤ) + 1)) * f w‖ ≤ (ρ ^ (n + 1))⁻¹ * M := by
    intro w hw
    have hdist : dist w a = ρ := by
      simpa only [Metric.mem_sphere] using hw
    have hnorm : ‖w - a‖ = ρ := by
      rw [← dist_eq_norm, hdist]
    have hpower : ‖(w - a) ^ (-((n : ℤ) + 1))‖ = (ρ ^ (n + 1))⁻¹ := by
      rw [norm_zpow, hnorm]
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [norm_mul, hpower]
    exact mul_le_mul_of_nonneg_left (hf w hw) (inv_nonneg.2 (pow_nonneg hρ.le _))
  calc
    ‖(2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), (w - a) ^ (-((n : ℤ) + 1)) * f w‖ =
        ‖(2 * π * I : ℂ)⁻¹ • ∮ w in C(a, ρ), (w - a) ^ (-((n : ℤ) + 1)) * f w‖ := by
      rw [smul_eq_mul]
    _ ≤ ρ * ((ρ ^ (n + 1))⁻¹ * M) :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le hbound
    _ = (ρ ^ n)⁻¹ * M := by
      rw [pow_succ]
      field_simp [ne_of_gt hρ]

/-- The nonnegative Laurent part is the Cauchy power series on any outer circle. -/
theorem laurent_positive_part_hasSum {a : ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    (hρ : ρ ∈ Set.Ioo r₁ r₂) {z : ℂ} (hz : z ∈ openAnnulus a r₁ r₂)
    (hzρ : ‖z - a‖ < ρ) :
    HasSum (fun n : ℕ => laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n)
      ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), (w - z)⁻¹ * f w) := by
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr₁ hρ.1
  have hsphere : sphere a ρ ⊆ openAnnulus a r₁ r₂ := by
    intro w hw
    have hnorm : ‖w - a‖ = ρ := by simpa using hw
    change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂
    rw [hnorm]
    exact ⟨hρ.1, hρ.2⟩
  have hfcont : ContinuousOn f (sphere a ρ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphere hw))).continuousAt.continuousWithinAt
  have hfcircle : CircleIntegrable f a ρ := hfcont.circleIntegrable hρ0.le
  have hseries := hasSum_cauchyPowerSeries_integral hfcircle hzρ
  have hterms := hseries.congr_fun (fun n =>
    (cauchyPowerSeries_term_eq_laurentCoefficient (a := a) hρ0.le f z n).symm)
  simpa [add_sub_cancel_left, smul_eq_mul] using hterms

/-- A negative Laurent coefficient is the normalized integral of a nonnegative power. -/
theorem laurentCoefficient_neg_nat (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (n : ℕ) :
    laurentCoefficient f a ρ (-((n : ℤ) + 1)) =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), (w - a) ^ n * f w := by
  simp [laurentCoefficient, Int.neg_add, add_assoc]

/-- Cauchy estimates for the negative Laurent coefficients. -/
theorem laurentCoefficient_neg_norm_le {a : ℂ} {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (f : ℂ → ℂ) (hf : ∀ w ∈ sphere a ρ, ‖f w‖ ≤ M) (n : ℕ) :
    ‖laurentCoefficient f a ρ (-((n : ℤ) + 1))‖ ≤ ρ ^ (n + 1) * M := by
  rw [laurentCoefficient_neg_nat]
  have hbound : ∀ w ∈ sphere a ρ, ‖(w - a) ^ n * f w‖ ≤ ρ ^ n * M := by
    intro w hw
    have hnorm : ‖w - a‖ = ρ := by simpa using hw
    rw [norm_mul, norm_pow, hnorm]
    exact mul_le_mul_of_nonneg_left (hf w hw) (pow_nonneg hρ n)
  calc
    ‖(2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), (w - a) ^ n * f w‖ =
        ‖(2 * π * I : ℂ)⁻¹ • ∮ w in C(a, ρ), (w - a) ^ n * f w‖ := by rw [smul_eq_mul]
    _ ≤ ρ * (ρ ^ n * M) :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ hbound
    _ = ρ ^ (n + 1) * M := by rw [pow_succ]; ring

/-- Boundedness near the puncture forces every negative Laurent coefficient to vanish. -/
theorem laurentCoefficient_neg_eq_zero_of_bounded {a : ℂ} {R ρ₀ r M : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ₀ : ρ₀ ∈ Set.Ioo 0 R) (hr : 0 < r)
    (hbound : ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M) (n : ℕ) :
    laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) = 0 := by
  let c := laurentCoefficient f a ρ₀ (-((n : ℤ) + 1))
  change c = 0
  by_cases hc : c = 0
  · exact hc
  · exfalso
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let B := max M 0
    have hBnonneg : 0 ≤ B := le_max_right M 0
    have hboundB : ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ B := by
      intro z hz
      exact (hbound z hz).trans (le_max_left M 0)
    let d := min r (min R (min 1 (‖c‖ / (B + 1))))
    have hdpos : 0 < d := by
      dsimp [d]
      positivity
    let σ := d / 2
    have hσpos : 0 < σ := by
      dsimp [σ]
      positivity
    have hd_r : d ≤ r := by
      dsimp [d]
      exact min_le_left _ _
    have hd_R : d ≤ R := by
      dsimp [d]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hd_one : d ≤ 1 := by
      dsimp [d]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd_ratio : d ≤ ‖c‖ / (B + 1) := by
      dsimp [d]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hσr : σ < r := by
      dsimp [σ]
      linarith
    have hσR : σ < R := by
      dsimp [σ]
      linarith
    have hσle1 : σ ≤ 1 := by
      dsimp [σ]
      linarith
    have hσratio : σ < ‖c‖ / (B + 1) := by
      dsimp [σ]
      linarith
    have hσin : σ ∈ Set.Ioo 0 R := ⟨hσpos, hσR⟩
    have hSphere : ∀ z ∈ sphere a σ, z ∈ openAnnulus a 0 r := by
      intro z hz
      have hdist : dist z a = σ := by simpa only [Metric.mem_sphere] using hz
      change 0 < ‖z - a‖ ∧ ‖z - a‖ < r
      rw [← dist_eq_norm, hdist]
      exact ⟨hσpos, hσr⟩
    have hcoeff : c = laurentCoefficient f a σ (-((n : ℤ) + 1)) := by
      dsimp [c]
      exact laurentCoefficient_radius_independent (by norm_num) hR hf hρ₀ hσin _
    have hcoeffBound :
        ‖laurentCoefficient f a σ (-((n : ℤ) + 1))‖ ≤ σ ^ (n + 1) * B :=
      laurentCoefficient_neg_norm_le hσpos.le f (fun z hz => hboundB z (hSphere z hz)) n
    have hpow : σ ^ (n + 1) ≤ σ := by
      rw [pow_succ]
      calc
        σ ^ n * σ ≤ 1 * σ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hσpos.le hσle1) hσpos.le
        _ = σ := one_mul _
    have hden : 0 < B + 1 := by linarith
    have hσB : σ * B < ‖c‖ := by
      have hprod : σ * (B + 1) < ‖c‖ := (lt_div_iff₀ hden).mp hσratio
      have hBM : B ≤ B + 1 := by linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hBM hσpos.le) hprod
    have hsmall : σ ^ (n + 1) * B < ‖c‖ := by
      calc
        σ ^ (n + 1) * B ≤ σ * B := mul_le_mul_of_nonneg_right hpow hBnonneg
        _ < ‖c‖ := hσB
    have hcBound : ‖c‖ ≤ σ ^ (n + 1) * B := by
      rw [hcoeff]
      exact hcoeffBound
    exact (not_lt_of_ge hcBound) hsmall

/-- Multiplication by a power shifts Laurent coefficients by the opposite exponent. -/
theorem laurentCoefficient_mul_sub_pow {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (f : ℂ → ℂ) (m : ℕ) (n : ℤ) :
    laurentCoefficient (fun z => (z - a) ^ m * f z) a ρ n =
      laurentCoefficient f a ρ (n - (m : ℤ)) := by
  unfold laurentCoefficient
  congr 1
  apply circleIntegral.integral_congr hρ.le
  intro w hw
  have hdist : dist w a = ρ := by simpa only [Metric.mem_sphere] using hw
  have hwa : w - a ≠ 0 := by
    intro hwa
    have hzero : dist w a = 0 := by rw [dist_eq_norm]; simp [hwa]
    linarith
  have hpow :
      (w - a) ^ (-(n + 1)) * (w - a) ^ m = (w - a) ^ (-((n - (m : ℤ)) + 1)) := by
    calc
      (w - a) ^ (-(n + 1)) * (w - a) ^ m =
          (w - a) ^ (-(n + 1) + (m : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ hwa]
      _ = (w - a) ^ (-((n - (m : ℤ)) + 1)) := by
        congr 1
        omega
  calc
    (w - a) ^ (-(n + 1)) * ((w - a) ^ m * f w) =
        ((w - a) ^ (-(n + 1)) * (w - a) ^ m) * f w := by ring
    _ = (w - a) ^ (-((n - (m : ℤ)) + 1)) * f w := by rw [hpow]

/-- The negative Laurent part converges to the inner Cauchy integral. -/
theorem laurent_negative_part_hasSum {f : ℂ → ℂ} {a z : ℂ} {σ : ℝ}
    (hf : ContinuousOn f (sphere a σ)) (hσ : 0 < σ) (hz : σ < ‖z - a‖) :
    HasSum (fun n : ℕ =>
      laurentCoefficient f a σ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)))
      ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), (z - w)⁻¹ * f w) := by
  have hza : z - a ≠ 0 := by
    intro h
    have hn : ‖z - a‖ = 0 := by simp [h]
    linarith
  let D : ℝ := ‖z - a‖
  have hD : 0 < D := by
    dsimp [D]
    exact norm_pos_iff.mpr hza
  let q : ℝ := σ / D
  have hq0 : 0 < q := div_pos hσ hD
  have hq1 : q < 1 := by
    dsimp [q, D]
    exact (div_lt_one hD).2 hz
  have hcompact : IsCompact (sphere a σ) := isCompact_sphere a σ
  have hbdd : BddAbove ((fun w : ℂ => ‖f w‖) '' sphere a σ) :=
    hcompact.bddAbove_image hf.norm
  let M : ℝ := max (sSup ((fun w : ℂ => ‖f w‖) '' sphere a σ)) 0
  have hM : ∀ w ∈ sphere a σ, ‖f w‖ ≤ M := by
    intro w hw
    dsimp [M]
    exact (le_csSup hbdd ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  let u : ℕ → ℝ := fun n => (M / D) * q ^ n
  have hu : Summable u := by
    simpa [u] using (Summable.mul_left (M / D)
      (summable_geometric_of_lt_one (le_of_lt hq0) hq1))
  let F : ℕ → ℂ → ℂ := fun n w =>
    (z - a) ^ (-((n : ℤ) + 1)) * ((w - a) ^ n * f w)
  let G : ℂ → ℂ := fun w => (z - w)⁻¹ * f w
  let P : ℕ → ℂ → ℂ := fun k w => ∑ n ∈ Finset.range k, F n w
  have hpown (n : ℕ) :
      (z - a)⁻¹ ^ n * (z - a)⁻¹ = (z - a) ^ (-((n : ℤ) + 1)) := by
    rw [← pow_succ, ← zpow_natCast, inv_zpow, ← zpow_neg, Int.natCast_succ, neg_add]
  have hFformula (n : ℕ) (w : ℂ) :
      F n w = (z - a)⁻¹ * (((w - a) / (z - a)) ^ n * f w) := by
    dsimp [F]
    rw [← hpown, div_eq_mul_inv, mul_pow]
    ring
  have hterm (n : ℕ) :
      laurentCoefficient f a σ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)) =
        (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), F n w := by
    rw [laurentCoefficient_neg_nat]
    dsimp [F]
    rw [circleIntegral.integral_const_mul]
    ring
  have hpointwise : ∀ w ∈ sphere a σ, HasSum (fun n : ℕ => F n w) (G w) := by
    intro w hw
    have hwNorm : ‖w - a‖ = σ := by simpa using hw
    have hzw : z ≠ w := by
      intro h
      rw [← h] at hwNorm
      linarith
    have hr : ‖(w - a) / (z - a)‖ < 1 := by
      rw [norm_div, hwNorm]
      dsimp [D] at hD
      exact (div_lt_one hD).2 hz
    have hident : 1 - (w - a) / (z - a) = (z - w) / (z - a) := by
      field_simp [hza]
      ring
    have htarget :
        (z - a)⁻¹ * (1 - (w - a) / (z - a))⁻¹ * f w = G w := by
      dsimp [G]
      rw [hident]
      field_simp [hza, sub_ne_zero.mpr hzw]
    have hgeo := (hasSum_geometric_of_norm_lt_one hr).mul_left ((z - a)⁻¹)
    have hgeo := hgeo.mul_right (f w)
    rw [← htarget]
    exact hgeo.congr_fun (fun n => by rw [hFformula]; ring)
  have hFbound (n : ℕ) (w : ℂ) (hw : w ∈ sphere a σ) : ‖F n w‖ ≤ u n := by
    have hwNorm : ‖w - a‖ = σ := by simpa using hw
    rw [hFformula n w]
    simp only [norm_mul, norm_inv, norm_pow, norm_div]
    rw [hwNorm]
    dsimp [u, q, D]
    calc
      ‖z - a‖⁻¹ * ((σ / ‖z - a‖) ^ n * ‖f w‖) ≤
          ‖z - a‖⁻¹ * ((σ / ‖z - a‖) ^ n * M) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hM w hw)
            (pow_nonneg (div_nonneg (le_of_lt hσ) (le_of_lt hD)) n))
          (by positivity)
      _ = (M / ‖z - a‖) * (σ / ‖z - a‖) ^ n := by ring
  have hFcont (n : ℕ) : ContinuousOn (F n) (sphere a σ) := by
    dsimp [F]
    exact continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).pow n).mul hf)
  have hUniform : HasSumUniformlyOn F (fun w => ∑' n, F n w) (sphere a σ) :=
    HasSumUniformlyOn.of_norm_le_summable hu (fun n w hw => hFbound n w hw)
  have hUniformT : TendstoUniformlyOn (fun k w => P k w) (fun w => ∑' n, F n w)
      Filter.atTop (sphere a σ) := by
    simpa [P] using hUniform.tendstoUniformlyOn_finsetRange
  have hPcont (k : ℕ) : ContinuousOn (P k) (sphere a σ) := by
    dsimp [P]
    exact continuousOn_finsetSum (Finset.range k) (fun n hn => hFcont n)
  have hIntegral :
      (∮ w in C(a, σ), ∑' n, F n w) = ∮ w in C(a, σ), G w := by
    apply circleIntegral.integral_congr hσ.le
    intro w hw
    exact (hpointwise w hw).tsum_eq
  have hlim : Filter.Tendsto (fun k : ℕ => ∮ w in C(a, σ), P k w) Filter.atTop
      (𝓝 (∮ w in C(a, σ), G w)) := by
    have hlim0 := TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn
      (c := a) (R := σ) (l := Filter.atTop) hσ.le
      (Filter.Eventually.of_forall hPcont) hUniformT
    simpa only [hIntegral] using hlim0
  have hsumInt (k : ℕ) :
      (∮ w in C(a, σ), P k w) = ∑ n ∈ Finset.range k, ∮ w in C(a, σ), F n w := by
    dsimp [P]
    exact circleIntegral.integral_fun_sum (fun n hn => (hFcont n).circleIntegrable hσ.le)
  have hpartial (k : ℕ) :
      (∑ n ∈ Finset.range k,
        laurentCoefficient f a σ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1))) =
        (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), P k w := by
    calc
      _ = ∑ n ∈ Finset.range k, ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), F n w) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact hterm n
      _ = (2 * π * I : ℂ)⁻¹ * ∑ n ∈ Finset.range k, ∮ w in C(a, σ), F n w := by
        rw [Finset.mul_sum]
      _ = (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), P k w := by
        rw [hsumInt]
  have htermBound (n : ℕ) :
      ‖laurentCoefficient f a σ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1))‖ ≤
        (‖(2 * π * I : ℂ)⁻¹‖ * (2 * π * σ)) * u n := by
    rw [hterm n, norm_mul]
    have hb := circleIntegral.norm_integral_le_of_norm_le_const hσ.le (fun w hw => hFbound n w hw)
    calc
      ‖(2 * π * I : ℂ)⁻¹‖ * ‖∮ w in C(a, σ), F n w‖ ≤
          ‖(2 * π * I : ℂ)⁻¹‖ * (2 * π * σ * u n) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (‖(2 * π * I : ℂ)⁻¹‖ * (2 * π * σ)) * u n := by ring
  have htermSummable : Summable (fun n : ℕ =>
      ‖laurentCoefficient f a σ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1))‖) :=
    (Summable.mul_left (‖(2 * π * I : ℂ)⁻¹‖ * (2 * π * σ)) hu).of_nonneg_of_le
      (fun n => norm_nonneg _) htermBound
  apply (hasSum_iff_tendsto_nat_of_summable_norm htermSummable).2
  have hlimNorm : Filter.Tendsto (fun k : ℕ =>
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), P k w) Filter.atTop
      (𝓝 ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), G w)) :=
    tendsto_const_nhds.mul hlim
  simpa only [hpartial] using hlimNorm

/-- Pointwise Laurent expansion on a holomorphic annulus, with coefficients represented at any
fixed admissible radius. -/
theorem laurent_pointwise_expansion {a : ℂ} {r₁ r₂ ρ₀ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    (hρ₀ : ρ₀ ∈ Set.Ioo r₁ r₂) :
    ∀ z ∈ openAnnulus a r₁ r₂,
      f z = (∑' n : ℕ, laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n) +
        ∑' n : ℕ, laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) *
          (z - a) ^ (-((n : ℤ) + 1)) := by
  intro z hz
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  rcases exists_between hz.1 with ⟨σ, hσ₁, hσ₂⟩
  rcases exists_between hz.2 with ⟨ρ, hρ₁, hρ₂⟩
  have hσ : σ ∈ Set.Ioo r₁ r₂ := ⟨hσ₁, lt_trans hσ₂ hz.2⟩
  have hρ : ρ ∈ Set.Ioo r₁ r₂ := ⟨lt_trans hz.1 hρ₁, hρ₂⟩
  have hσ0 : 0 < σ := lt_of_le_of_lt hr₁ hσ₁
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr₁ hρ.1
  have hsphereσ : sphere a σ ⊆ openAnnulus a r₁ r₂ := by
    intro w hw
    have hdist : dist w a = σ := by simpa only [Metric.mem_sphere] using hw
    change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂
    rw [← dist_eq_norm, hdist]
    exact ⟨hσ.1, hσ.2⟩
  have hfσ : ContinuousOn f (sphere a σ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphereσ hw))).continuousAt.continuousWithinAt
  have houter := laurent_positive_part_hasSum hr₁ hr₁₂ hf hρ hz hρ₁
  have hinner := laurent_negative_part_hasSum hfσ hσ0 hσ₂
  have houter₀ : HasSum
      (fun n : ℕ => laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n)
      ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ), (w - z)⁻¹ * f w) :=
    houter.congr_fun (fun n => by
    rw [laurentCoefficient_radius_independent hr₁ hr₁₂ hf hρ₀ hρ (n : ℤ)])
  have hinner₀ : HasSum
      (fun n : ℕ => laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) *
        (z - a) ^ (-((n : ℤ) + 1)))
      ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, σ), (z - w)⁻¹ * f w) :=
    hinner.congr_fun (fun n => by
    rw [laurentCoefficient_radius_independent hr₁ hr₁₂ hf hρ₀ hσ (-((n : ℤ) + 1))])
  have hkernel : (∮ w in C(a, σ), (z - w)⁻¹ * f w) =
      - ∮ w in C(a, σ), (w - z)⁻¹ * f w := by
    calc
      (∮ w in C(a, σ), (z - w)⁻¹ * f w) =
          ∮ w in C(a, σ), -((w - z)⁻¹ * f w) := by
        apply circleIntegral.integral_congr hσ0.le
        intro w hw
        have hzw : z - w = -(w - z) := by ring
        change (z - w)⁻¹ * f w = -((w - z)⁻¹ * f w)
        rw [hzw, inv_neg, neg_mul]
      _ = - ∮ w in C(a, σ), (w - z)⁻¹ * f w := by
        simp [circleIntegral]
  have hdecomp : f z =
      (2 * π * I : ℂ)⁻¹ * (∮ w in C(a, ρ), (w - z)⁻¹ * f w) +
        (2 * π * I : ℂ)⁻¹ * (∮ w in C(a, σ), (z - w)⁻¹ * f w) := by
    calc
      f z = (2 * π * I : ℂ)⁻¹ *
          ((∮ w in C(a, ρ), (w - z)⁻¹ * f w) -
            ∮ w in C(a, σ), (w - z)⁻¹ * f w) :=
        annulus_cauchy_formula hr₁ hr₁₂ hf hz hρ hσ hρ₁ hσ₂
      _ = (2 * π * I : ℂ)⁻¹ * (∮ w in C(a, ρ), (w - z)⁻¹ * f w) +
          (2 * π * I : ℂ)⁻¹ * (∮ w in C(a, σ), (z - w)⁻¹ * f w) := by
        rw [hkernel]
        rw [mul_sub, mul_neg, sub_eq_add_neg]
  rw [houter₀.tsum_eq, hinner₀.tsum_eq]
  exact hdecomp

/-- The nonnegative Laurent subseries converges uniformly on a closed subannulus. -/
theorem laurent_positive_part_uniformly_on {a : ℂ} {r₁ r₂ ρ ρ₀ s₁ s₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    (hρ : ρ ∈ Set.Ioo r₁ r₂) (hρ₀ : ρ₀ ∈ Set.Ioo r₁ r₂)
    (hs₁ : r₁ < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < r₂) (hs₂ρ : s₂ < ρ) :
    HasSumUniformlyOn
      (fun n : ℕ => fun z => laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n)
      (fun z => ∑' n : ℕ, laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n)
      {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂} := by
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  have hρpos : 0 < ρ := lt_of_le_of_lt hr₁ hρ.1
  have hs₁pos : 0 < s₁ := lt_of_le_of_lt hr₁ hs₁
  have hs₂pos : 0 < s₂ := hs₁pos.trans_le hs₁₂
  have hsphere : sphere a ρ ⊆ openAnnulus a r₁ r₂ := by
    intro w hw
    have hdist : dist w a = ρ := by
      simpa only [Metric.mem_sphere] using hw
    change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂
    rw [← dist_eq_norm, hdist]
    exact ⟨hρ.1, hρ.2⟩
  have hfρ : ContinuousOn f (sphere a ρ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphere hw))).continuousAt.continuousWithinAt
  have hbdd : BddAbove ((fun w : ℂ => ‖f w‖) '' sphere a ρ) :=
    (isCompact_sphere a ρ).bddAbove_image hfρ.norm
  let M : ℝ := max (sSup ((fun w : ℂ => ‖f w‖) '' sphere a ρ)) 0
  have hM : ∀ w ∈ sphere a ρ, ‖f w‖ ≤ M := by
    intro w hw
    dsimp [M]
    exact (le_csSup hbdd ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  let q : ℝ := s₂ / ρ
  have hq0 : 0 ≤ q := div_nonneg hs₂pos.le hρpos.le
  have hq1 : q < 1 := (div_lt_one hρpos).2 hs₂ρ
  let u : ℕ → ℝ := fun n => M * q ^ n
  have hu : Summable u := by
    simpa [u] using (Summable.mul_left M (summable_geometric_of_lt_one hq0 hq1))
  have hcoeff (n : ℕ) :
      laurentCoefficient f a ρ₀ (n : ℤ) = laurentCoefficient f a ρ (n : ℤ) :=
    laurentCoefficient_radius_independent hr₁ hr₁₂ hf hρ₀ hρ (n : ℤ)
  have hbound (n : ℕ) (z : ℂ)
      (hz : z ∈ {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂}) :
      ‖laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n‖ ≤ u n := by
    change s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂ at hz
    rw [hcoeff n]
    dsimp [u, q]
    calc
      ‖laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n‖ =
          ‖laurentCoefficient f a ρ (n : ℤ)‖ * ‖z - a‖ ^ n := by
        rw [norm_mul, norm_pow]
      _ ≤ ‖laurentCoefficient f a ρ (n : ℤ)‖ * s₂ ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hz.2 n) (norm_nonneg _)
      _ ≤ ((ρ ^ n)⁻¹ * M) * s₂ ^ n :=
        mul_le_mul_of_nonneg_right
          (laurentCoefficient_nonneg_norm_le hρpos f hM n) (pow_nonneg hs₂pos.le n)
      _ = M * (s₂ / ρ) ^ n := by
        rw [div_pow]
        field_simp [ne_of_gt hρpos]
  exact HasSumUniformlyOn.of_norm_le_summable hu (fun n z hz => hbound n z hz)

/-- The negative Laurent subseries converges uniformly on a closed subannulus. -/
theorem laurent_negative_part_uniformly_on {a : ℂ} {r₁ r₂ ρ ρ₀ s₁ s₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂))
    (hρ : ρ ∈ Set.Ioo r₁ r₂) (hρ₀ : ρ₀ ∈ Set.Ioo r₁ r₂)
    (hs₁ : r₁ < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < r₂) (hρs₁ : ρ < s₁) :
    HasSumUniformlyOn
      (fun n : ℕ => fun z =>
        laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)))
      (fun z => ∑' n : ℕ,
        laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)))
      {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂} := by
  have hAopen : IsOpen (openAnnulus a r₁ r₂) := isOpen_openAnnulus a r₁ r₂
  have hρpos : 0 < ρ := lt_of_le_of_lt hr₁ hρ.1
  have hs₁pos : 0 < s₁ := lt_of_le_of_lt hr₁ hs₁
  have hsphere : sphere a ρ ⊆ openAnnulus a r₁ r₂ := by
    intro w hw
    have hdist : dist w a = ρ := by
      simpa only [Metric.mem_sphere] using hw
    change r₁ < ‖w - a‖ ∧ ‖w - a‖ < r₂
    rw [← dist_eq_norm, hdist]
    exact ⟨hρ.1, hρ.2⟩
  have hfρ : ContinuousOn f (sphere a ρ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphere hw))).continuousAt.continuousWithinAt
  have hbdd : BddAbove ((fun w : ℂ => ‖f w‖) '' sphere a ρ) :=
    (isCompact_sphere a ρ).bddAbove_image hfρ.norm
  let M : ℝ := max (sSup ((fun w : ℂ => ‖f w‖) '' sphere a ρ)) 0
  have hM : ∀ w ∈ sphere a ρ, ‖f w‖ ≤ M := by
    intro w hw
    dsimp [M]
    exact (le_csSup hbdd ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  let q : ℝ := ρ / s₁
  have hq0 : 0 ≤ q := div_nonneg hρpos.le hs₁pos.le
  have hq1 : q < 1 := (div_lt_one hs₁pos).2 hρs₁
  let u : ℕ → ℝ := fun n => M * q ^ (n + 1)
  have hu : Summable u := by
    simpa [u, q, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      (Summable.mul_left (M * q) (summable_geometric_of_lt_one hq0 hq1))
  have hcoeff (n : ℕ) :
      laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) =
        laurentCoefficient f a ρ (-((n : ℤ) + 1)) :=
    laurentCoefficient_radius_independent hr₁ hr₁₂ hf hρ₀ hρ (-((n : ℤ) + 1))
  have hpower (z : ℂ) (hz : z ∈ {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂})
      (n : ℕ) : ‖(z - a) ^ (-((n : ℤ) + 1))‖ ≤ (s₁ ^ (n + 1))⁻¹ := by
    change s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂ at hz
    have hnormpos : 0 < ‖z - a‖ := hs₁pos.trans_le hz.1
    have hexponent : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by norm_num
    rw [norm_zpow, hexponent, zpow_neg, zpow_natCast]
    apply (inv_le_inv₀ (pow_pos hnormpos _) (pow_pos hs₁pos _)).2
    exact pow_le_pow_left₀ hs₁pos.le hz.1 _
  have hbound (n : ℕ) (z : ℂ)
      (hz : z ∈ {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂}) :
      ‖laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) *
        (z - a) ^ (-((n : ℤ) + 1))‖ ≤ u n := by
    rw [hcoeff n]
    dsimp [u, q]
    calc
      ‖laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
          (z - a) ^ (-((n : ℤ) + 1))‖ =
          ‖laurentCoefficient f a ρ (-((n : ℤ) + 1))‖ *
            ‖(z - a) ^ (-((n : ℤ) + 1))‖ := by rw [norm_mul]
      _ ≤ ‖laurentCoefficient f a ρ (-((n : ℤ) + 1))‖ * (s₁ ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (hpower z hz n) (norm_nonneg _)
      _ ≤ (ρ ^ (n + 1) * M) * (s₁ ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right
          (laurentCoefficient_neg_norm_le hρpos.le f hM n)
          (inv_nonneg.2 (pow_nonneg hs₁pos.le _))
      _ = M * (ρ / s₁) ^ (n + 1) := by
        rw [div_pow]
        field_simp [ne_of_gt hs₁pos]
  exact HasSumUniformlyOn.of_norm_le_summable hu (fun n z hz => hbound n z hz)

/-- Laurent expansion on an annulus, including the coefficient formula and uniform convergence. -/
@[book_ref "cha-c02-thm-laurent"]
theorem laurent_series_expansion {a : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ < r₂) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a r₁ r₂)) :
    ∀ ρ₀ ∈ Set.Ioo r₁ r₂,
      (∀ n : ℤ, laurentCoefficient f a ρ₀ n =
        (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, ρ₀), (w - a) ^ (-(n + 1)) * f w) ∧
      (∀ ρ₁ ∈ Set.Ioo r₁ r₂, ∀ n : ℤ,
        laurentCoefficient f a ρ₀ n = laurentCoefficient f a ρ₁ n) ∧
      (∀ z ∈ openAnnulus a r₁ r₂,
        f z = (∑' n : ℕ, laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n) +
          ∑' n : ℕ, laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) *
            (z - a) ^ (-((n : ℤ) + 1))) ∧
      (∀ s₁ s₂, r₁ < s₁ → s₁ ≤ s₂ → s₂ < r₂ →
        HasSumUniformlyOn
          (fun n : ℕ => fun z => laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n)
          (fun z => ∑' n : ℕ, laurentCoefficient f a ρ₀ (n : ℤ) * (z - a) ^ n)
          {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂} ∧
        HasSumUniformlyOn
          (fun n : ℕ => fun z =>
            laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)))
          (fun z => ∑' n : ℕ,
            laurentCoefficient f a ρ₀ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)))
          {z : ℂ | s₁ ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s₂}) := by
  intro ρ₀ hρ₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    rfl
  · intro ρ₁ hρ₁ n
    exact laurentCoefficient_radius_independent hr₁ hr₁₂ hf hρ₀ hρ₁ n
  · exact laurent_pointwise_expansion hr₁ hr₁₂ hf hρ₀
  · intro s₁ s₂ hs₁ hs₁₂ hs₂
    rcases exists_between hs₁ with ⟨ρin, hρin₁, hρin₂⟩
    rcases exists_between hs₂ with ⟨ρout, hρout₁, hρout₂⟩
    have hρin : ρin ∈ Set.Ioo r₁ r₂ :=
      ⟨hρin₁, lt_trans hρin₂ (lt_of_le_of_lt hs₁₂ hs₂)⟩
    have hρout : ρout ∈ Set.Ioo r₁ r₂ :=
      ⟨lt_trans (lt_of_lt_of_le hs₁ hs₁₂) hρout₁, hρout₂⟩
    exact ⟨
      laurent_positive_part_uniformly_on hr₁ hr₁₂ hf hρout hρ₀ hs₁ hs₁₂ hs₂ hρout₁,
      laurent_negative_part_uniformly_on hr₁ hr₁₂ hf hρin hρ₀ hs₁ hs₁₂ hs₂ hρin₂
    ⟩

/-- If every negative Laurent coefficient vanishes, the puncture has an analytic extension. -/
theorem analytic_extension_of_zero_negative_laurent_coefficients {a : ℂ} {R ρ : ℝ}
    (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a 0 R)) (hρ : ρ ∈ Set.Ioo 0 R)
    (hneg : ∀ n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = laurentCoefficient f a ρ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, g z = f z := by
  have hAopen : IsOpen (openAnnulus a 0 R) := isOpen_openAnnulus a 0 R
  have hsphere : sphere a ρ ⊆ openAnnulus a 0 R := by
    intro w hw
    have hdist : dist w a = ρ := by simpa only [Metric.mem_sphere] using hw
    change 0 < ‖w - a‖ ∧ ‖w - a‖ < R
    rw [← dist_eq_norm, hdist]
    exact ⟨hρ.1, hρ.2⟩
  have hfcont : ContinuousOn f (sphere a ρ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphere hw))).continuousAt.continuousWithinAt
  have hfcircle : CircleIntegrable f a ρ := hfcont.circleIntegrable hρ.1.le
  let ρn : NNReal := ⟨ρ, le_of_lt hρ.1⟩
  have hρnCast : (ρn : ℝ) = ρ := rfl
  have hρn : 0 < ρn := by exact_mod_cast hρ.1
  have hfcircleN : CircleIntegrable f a (ρn : ℝ) := by
    rw [hρnCast]
    exact hfcircle
  let g : ℂ → ℂ := fun z =>
    (2 * π * I : ℂ)⁻¹ • ∮ w in C(a, ρn), (w - z)⁻¹ • f w
  have hFseries : HasFPowerSeriesOnBall g (cauchyPowerSeries f a ρn) a ρn := by
    dsimp [g]
    exact hasFPowerSeriesOn_cauchy_integral hfcircleN hρn
  have hg : AnalyticAt ℂ g a := by
    apply hFseries.analyticAt_of_mem
    have hρnE : (0 : ENNReal) < ρn := ENNReal.coe_pos.2 hρn
    simpa [Metric.eball] using hρnE
  have hEq (z : ℂ) (hz : z ∈ openAnnulus a 0 R) (hzρ : ‖z - a‖ < ρ) : f z = g z := by
    have hLaurent :=
      (laurent_series_expansion (a := a) (r₁ := 0) (r₂ := R) (by norm_num) hR hf ρ hρ).2.2.1 z hz
    have hposEq :
        (∑' n : ℕ, laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n) = g z := by
      have hpos := laurent_positive_part_hasSum (a := a) (r₁ := 0) (r₂ := R) (ρ := ρ)
        (by norm_num) hR hf hρ hz hzρ
      simpa [g, ρn, hρnCast, smul_eq_mul] using hpos.tsum_eq
    have hnegSum :
        (∑' n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
          (z - a) ^ (-((n : ℤ) + 1))) = 0 := by
      have hterms :
          (fun n : ℕ => laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
            (z - a) ^ (-((n : ℤ) + 1))) = fun _ => (0 : ℂ) := by
        funext n
        rw [hneg n]
        simp
      rw [hterms]
      simp
    calc
      f z =
          (∑' n : ℕ, laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n) +
            (∑' n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
              (z - a) ^ (-((n : ℤ) + 1))) := hLaurent
      _ = g z := by rw [hnegSum, add_zero, hposEq]
  refine ⟨g, hg, ?_, ?_⟩
  · simp [g, laurentCoefficient, ρn, hρnCast, smul_eq_mul]
  change {z | g z = f z} ∈ 𝓝[≠] a
  rw [Metric.mem_nhdsWithin_iff]
  refine ⟨ρ, hρ.1, ?_⟩
  intro z hz
  rcases hz with ⟨hzball, hzneq⟩
  have hzneq' : z ≠ a := by simpa using hzneq
  have hzρ : ‖z - a‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hzball
  have hzann : z ∈ openAnnulus a 0 R := by
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < R
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hzneq'), hzρ.trans hρ.2⟩
  exact (hEq z hzann hzρ).symm

/-- An analytic extension makes the original punctured function bounded near the center. -/
theorem analytic_extension_implies_bounded_near {a : ℂ} {g f : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a) (hfg : ∀ᶠ z in 𝓝[≠] a, g z = f z) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M := by
  have hboundg : ∀ᶠ z in 𝓝 a, ‖g z‖ ≤ ‖g a‖ + 1 := by
    filter_upwards [hg.continuousAt.eventually
      (Metric.ball_mem_nhds (g a) (by norm_num : (0 : ℝ) < 1))] with z hz
    have hdist : ‖g z - g a‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖g z‖ = ‖g a + (g z - g a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g a‖ + ‖g z - g a‖ := norm_add_le _ _
      _ ≤ ‖g a‖ + 1 := by linarith
  have hboundgP : ∀ᶠ z in 𝓝[≠] a, ‖g z‖ ≤ ‖g a‖ + 1 :=
    hboundg.filter_mono nhdsWithin_le_nhds
  have hboundfP : ∀ᶠ z in 𝓝[≠] a, ‖f z‖ ≤ ‖g a‖ + 1 := by
    filter_upwards [hfg, hboundgP] with z heq hb
    rw [← heq]
    exact hb
  rcases Metric.mem_nhdsWithin_iff.mp hboundfP with ⟨r, hr, hball⟩
  refine ⟨r, hr, ‖g a‖ + 1, ?_⟩
  intro z hz
  change 0 < ‖z - a‖ ∧ ‖z - a‖ < r at hz
  have hzball : z ∈ ball a r := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    exact hz.2
  have hzneq : z ≠ a := by
    intro hza
    subst z
    simpa using hz.1
  exact hball ⟨hzball, by simpa using hzneq⟩

/-- The removable case is equivalent to boundedness on a punctured neighborhood. -/
theorem laurent_negative_coefficients_zero_iff_bounded_near {a : ℂ} {R ρ : ℝ}
    (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a 0 R)) (hρ : ρ ∈ Set.Ioo 0 R) :
    (∀ n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) = 0) ↔
      ∃ r > 0, ∃ M : ℝ, ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M := by
  constructor
  · intro hneg
    obtain ⟨g, hg, _, hfg⟩ := analytic_extension_of_zero_negative_laurent_coefficients hR hf hρ hneg
    exact analytic_extension_implies_bounded_near hg hfg
  · rintro ⟨r, hr, M, hbound⟩ n
    exact laurentCoefficient_neg_eq_zero_of_bounded hR hf hρ hr hbound n

/-- A finite principal part becomes removable after multiplication by its clearing power. -/
theorem analytic_extension_of_finite_negative_part {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) (m : ℕ)
    (hvanish : ∀ k : ℕ, m ≤ k →
      laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧
      ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z := by
  let q : ℂ → ℂ := fun z => (z - a) ^ m * f z
  have hqdiff : DifferentiableOn ℂ q (openAnnulus a 0 R) := by
    dsimp [q]
    exact ((differentiableOn_id.sub_const a).pow m).mul hf
  have hqneg : ∀ n : ℕ, laurentCoefficient q a ρ (-((n : ℤ) + 1)) = 0 := by
    intro n
    have hindex : -((n : ℤ) + 1) - (m : ℤ) = -(((n + m : ℕ) : ℤ) + 1) := by omega
    rw [show q = (fun z => (z - a) ^ m * f z) by rfl,
      laurentCoefficient_mul_sub_pow hρ.1 f m (-((n : ℤ) + 1)), hindex]
    exact hvanish (n + m) (by omega)
  obtain ⟨g, hg, hgval, hnear⟩ :=
    analytic_extension_of_zero_negative_laurent_coefficients hR hqdiff hρ hqneg
  have hvalue : g a = laurentCoefficient f a ρ (-(m : ℤ)) := by
    calc
      g a = laurentCoefficient q a ρ 0 := hgval
      _ = laurentCoefficient f a ρ (0 - (m : ℤ)) := by
        rw [show q = (fun z => (z - a) ^ m * f z) by rfl]
        exact laurentCoefficient_mul_sub_pow hρ.1 f m 0
      _ = laurentCoefficient f a ρ (-(m : ℤ)) := by congr 1 <;> omega
  refine ⟨g, hg, hvalue, ?_⟩
  filter_upwards [hnear] with z hz
  simpa [q] using hz

/-- Subtracting the finite negative Laurent part leaves a function with an analytic extension. -/
theorem analytic_extension_after_principal_part_subtraction {a : ℂ} {R ρ : ℝ}
    (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openAnnulus a 0 R)) (hρ : ρ ∈ Set.Ioo 0 R)
    (m : ℕ) (hvanish : ∀ k : ℕ, m ≤ k →
      laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      g a = laurentCoefficient f a ρ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, g z = f z - laurentPrincipalPart f a ρ m z := by
  have hAopen : IsOpen (openAnnulus a 0 R) := isOpen_openAnnulus a 0 R
  have hsphere : sphere a ρ ⊆ openAnnulus a 0 R := by
    intro w hw
    have hdist : dist w a = ρ := by simpa only [Metric.mem_sphere] using hw
    change 0 < ‖w - a‖ ∧ ‖w - a‖ < R
    rw [← dist_eq_norm, hdist]
    exact ⟨hρ.1, hρ.2⟩
  have hfcont : ContinuousOn f (sphere a ρ) := by
    intro w hw
    exact (hf.differentiableAt (hAopen.mem_nhds (hsphere hw))).continuousAt.continuousWithinAt
  have hfcircle : CircleIntegrable f a ρ := hfcont.circleIntegrable hρ.1.le
  let ρn : NNReal := ⟨ρ, le_of_lt hρ.1⟩
  have hρnCast : (ρn : ℝ) = ρ := rfl
  have hρn : 0 < ρn := by exact_mod_cast hρ.1
  have hfcircleN : CircleIntegrable f a (ρn : ℝ) := by
    rw [hρnCast]
    exact hfcircle
  let g : ℂ → ℂ := fun z =>
    (2 * π * I : ℂ)⁻¹ • ∮ w in C(a, ρn), (w - z)⁻¹ • f w
  have hFseries : HasFPowerSeriesOnBall g (cauchyPowerSeries f a ρn) a ρn := by
    dsimp [g]
    exact hasFPowerSeriesOn_cauchy_integral hfcircleN hρn
  have hg : AnalyticAt ℂ g a := by
    apply hFseries.analyticAt_of_mem
    have hρnE : (0 : ENNReal) < ρn := ENNReal.coe_pos.2 hρn
    simpa [Metric.eball] using hρnE
  have hEq (z : ℂ) (hz : z ∈ openAnnulus a 0 R) (hzρ : ‖z - a‖ < ρ) :
      g z = f z - laurentPrincipalPart f a ρ m z := by
    have hLaurent :=
      laurent_pointwise_expansion (a := a) (r₁ := 0) (r₂ := R) (ρ₀ := ρ)
        (by norm_num) hR hf hρ z hz
    have hposEq :
        (∑' n : ℕ, laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n) = g z := by
      have hpos := laurent_positive_part_hasSum (a := a) (r₁ := 0) (r₂ := R)
        (ρ := ρ) (by norm_num) hR hf hρ hz hzρ
      simpa [g, ρn, hρnCast, smul_eq_mul] using hpos.tsum_eq
    have hnegSum :
        (∑' n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
          (z - a) ^ (-((n : ℤ) + 1))) = laurentPrincipalPart f a ρ m z := by
      rw [tsum_eq_sum (f := fun n : ℕ =>
        laurentCoefficient f a ρ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1)))
        (s := Finset.range m)]
      · rfl
      · intro n hn
        have hmn : m ≤ n := by
          simpa only [Finset.mem_range, not_lt] using hn
        rw [hvanish n hmn]
        simp
    have hposIdentity :
        (∑' n : ℕ, laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n) =
          f z - (∑' n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
            (z - a) ^ (-((n : ℤ) + 1))) := by
      rw [hLaurent]
      ring
    calc
      g z = ∑' n : ℕ, laurentCoefficient f a ρ (n : ℤ) * (z - a) ^ n := hposEq.symm
      _ = f z - (∑' n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) *
          (z - a) ^ (-((n : ℤ) + 1))) := hposIdentity
      _ = f z - laurentPrincipalPart f a ρ m z := by rw [hnegSum]
  refine ⟨g, hg, ?_, ?_⟩
  · simp [g, laurentCoefficient, ρn, hρnCast, smul_eq_mul]
  · change {z | g z = f z - laurentPrincipalPart f a ρ m z} ∈ 𝓝[≠] a
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨ρ, hρ.1, ?_⟩
    intro z hz
    have hzneq : z ≠ a := by simpa using hz.2
    have hzρ : ‖z - a‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have hzann : z ∈ openAnnulus a 0 R := by
      change 0 < ‖z - a‖ ∧ ‖z - a‖ < R
      exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hzneq), hzρ.trans hρ.2⟩
    exact hEq z hzann hzρ

/-- A nonzero leading principal-part coefficient forces the modulus to tend to infinity. -/
theorem norm_tendsto_atTop_of_finite_principal_part {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) (m : ℕ) (hm : 0 < m)
    (hleading : laurentCoefficient f a ρ (-(m : ℤ)) ≠ 0)
    (hvanish : ∀ k : ℕ, m ≤ k →
      laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0) :
    Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop := by
  obtain ⟨g, hg, hval, hnear⟩ :=
    analytic_extension_of_finite_negative_part hR hf hρ m hvanish
  have hga : g a ≠ 0 := by rw [hval]; exact hleading
  have hgc : Filter.Tendsto (fun z => ‖g z‖) (𝓝[≠] a) (𝓝 ‖g a‖) :=
    (hg.continuousAt.tendsto.norm).mono_left nhdsWithin_le_nhds
  have hsub : Filter.Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝 (0 : ℂ)) := by
    change Filter.Tendsto (fun z : ℂ => z - a) (𝓝[{z : ℂ | z ≠ a}] a) (𝓝 (0 : ℂ))
    have hcont : ContinuousAt (fun z : ℂ => z - a) a :=
      (continuousAt_id (x := a)).sub_const a
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | z ≠ a}))
  have hdenom : Filter.Tendsto (fun z => ‖z - a‖ ^ m) (𝓝[≠] a) (𝓝 (0 : ℝ)) := by
    simpa [hm.ne'] using hsub.norm.pow m
  rw [Filter.tendsto_atTop]
  intro b
  let B : ℝ := max b 0 + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hbB : b < B := by dsimp [B]; linarith [le_max_left b 0]
  let ε : ℝ := (‖g a‖ / 2) / B
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hnum : ∀ᶠ z in 𝓝[≠] a, ‖g a‖ / 2 < ‖g z‖ := by
    have hgt : Set.Ioi (‖g a‖ / 2) ∈ 𝓝 ‖g a‖ :=
      Ioi_mem_nhds (by have := norm_pos_iff.mpr hga; linarith)
    simpa [Set.mem_Ioi] using hgc.eventually hgt
  have hsmall : ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ ^ m < ε := by
    have hlt : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
    simpa [Set.mem_Iio] using hdenom.eventually hlt
  filter_upwards [hnear, hnum, hsmall, self_mem_nhdsWithin] with z hEq hnumz hsmallz hne
  have hzneq : z ≠ a := by simpa using hne
  have hdistpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzneq)
  have hpowpos : 0 < ‖z - a‖ ^ m := pow_pos hdistpos _
  have hprod : ‖z - a‖ ^ m * B < ‖g a‖ / 2 := by
    exact (lt_div_iff₀ hBpos).mp (by simpa [ε] using hsmallz)
  have hmul : ‖g z‖ = ‖z - a‖ ^ m * ‖f z‖ := by
    calc
      ‖g z‖ = ‖(z - a) ^ m * f z‖ := by rw [hEq]
      _ = ‖z - a‖ ^ m * ‖f z‖ := by rw [norm_mul, norm_pow]
  have hBlt : B < ‖f z‖ := by
    exact lt_of_mul_lt_mul_left (by
      calc
        ‖z - a‖ ^ m * B < ‖g a‖ / 2 := hprod
        _ < ‖g z‖ := hnumz
        _ = ‖z - a‖ ^ m * ‖f z‖ := hmul) hpowpos.le
  exact le_of_lt (lt_trans hbB hBlt)

/-- If the modulus tends to infinity, then the Laurent principal part has finite nonzero order. -/
theorem finite_principal_part_of_norm_tendsto_atTop {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R)
    (ht : Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop) :
    ∃ m : ℕ, 0 < m ∧ laurentCoefficient f a ρ (-(m : ℤ)) ≠ 0 ∧
      ∀ k : ℕ, m ≤ k → laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0 := by
  have hlarge : ∀ᶠ z in 𝓝[≠] a, 1 < ‖f z‖ := ht.eventually_gt_atTop 1
  rcases Metric.mem_nhdsWithin_iff.mp hlarge with ⟨ε, hε, hball⟩
  let σ : ℝ := min R ε / 2
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσR : σ < R := by dsimp [σ]; have := min_le_left R ε; linarith
  have hσε : σ < ε := by dsimp [σ]; have := min_le_right R ε; linarith
  have hσsmall : ∀ z ∈ openAnnulus a 0 σ, 1 < ‖f z‖ := by
    intro z hz
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < σ at hz
    have hzball : z ∈ ball a ε := by
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact hz.2.trans hσε
    have hzneq : z ≠ a := by
      intro hza
      subst z
      simpa using hz.1
    exact hball ⟨hzball, by simpa using hzneq⟩
  have hfσ : DifferentiableOn ℂ f (openAnnulus a 0 σ) := by
    apply hf.mono
    intro z hz
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < σ at hz
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < R
    exact ⟨hz.1, hz.2.trans hσR⟩
  have hfne (z : ℂ) (hz : z ∈ openAnnulus a 0 σ) : f z ≠ 0 := by
    have hnorm : 0 < ‖f z‖ := (by norm_num : (0 : ℝ) < 1).trans (hσsmall z hz)
    exact norm_pos_iff.mp hnorm
  let u : ℂ → ℂ := fun z => (f z)⁻¹
  have huDiff : DifferentiableOn ℂ u (openAnnulus a 0 σ) := by
    dsimp [u]
    exact hfσ.inv hfne
  have huBound : ∀ z ∈ openAnnulus a 0 σ, ‖u z‖ ≤ 1 := by
    intro z hz
    have hbig := hσsmall z hz
    have hnorm : 0 < ‖f z‖ := (by norm_num : (0 : ℝ) < 1).trans hbig
    calc
      ‖u z‖ = ‖f z‖⁻¹ := by simp [u]
      _ ≤ 1 := (inv_le_one₀ hnorm).2 (le_of_lt hbig)
  let τ : ℝ := σ / 2
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hτσ : τ < σ := by dsimp [τ]; linarith
  have hτin : τ ∈ Set.Ioo 0 σ := ⟨hτpos, hτσ⟩
  have huNeg : ∀ n : ℕ, laurentCoefficient u a τ (-((n : ℤ) + 1)) = 0 := by
    intro n
    exact laurentCoefficient_neg_eq_zero_of_bounded hσpos huDiff hτin hσpos huBound n
  obtain ⟨g, hg, hgval, hgu⟩ :=
    analytic_extension_of_zero_negative_laurent_coefficients hσpos huDiff hτin huNeg
  have huNormT : Filter.Tendsto (fun z => ‖u z‖) (𝓝[≠] a) (𝓝 (0 : ℝ)) := by
    have hInvNorm : Filter.Tendsto (fun z : ℂ => (‖f z‖)⁻¹) (𝓝[≠] a) (𝓝 (0 : ℝ)) := by
      change Filter.Tendsto ((fun r : ℝ => r⁻¹) ∘ (fun z : ℂ => ‖f z‖))
        (𝓝[≠] a) (𝓝 (0 : ℝ))
      exact tendsto_inv_atTop_zero.comp ht
    simpa [u, norm_inv] using hInvNorm
  have hgNormT : Filter.Tendsto (fun z => ‖g z‖) (𝓝[≠] a) (𝓝 ‖g a‖) :=
    (hg.continuousAt.tendsto.norm).mono_left nhdsWithin_le_nhds
  have hguNorm : ∀ᶠ z in 𝓝[≠] a, ‖g z‖ = ‖u z‖ := by
    filter_upwards [hgu] with z hz
    rw [hz]
  have hguNormRev : ∀ᶠ z in 𝓝[≠] a, ‖u z‖ = ‖g z‖ :=
    hguNorm.mono (fun _ h => h.symm)
  have hgNormZero : Filter.Tendsto (fun z => ‖g z‖) (𝓝[≠] a) (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.congr' hguNormRev huNormT
  have hgaNorm : ‖g a‖ = 0 := tendsto_nhds_unique hgNormT hgNormZero
  have hga : g a = 0 := norm_eq_zero.mp hgaNorm
  have hglocallyNonzero : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by
    intro hzero
    have hzeroP : ∀ᶠ z in 𝓝[≠] a, g z = 0 := hzero.filter_mono nhdsWithin_le_nhds
    rcases (hzeroP.and (hgu.and hlarge)).exists with ⟨z, hz0, hzu, hzbig⟩
    have hfz : f z ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖f z‖)
    have huzero : u z = 0 := hzu.symm.trans hz0
    exact (inv_ne_zero hfz) (by simpa [u] using huzero)
  rcases (hg.exists_eventuallyEq_pow_smul_nonzero_iff).2 hglocallyNonzero with
    ⟨m, q, hq, hq0, hfactor⟩
  have hmpos : 0 < m := by
    by_contra hm
    have hmzero : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    have hfactorA : g a = q a := by simpa using hfactor.self_of_nhds
    have hqazero : q a = 0 := by simpa [hga] using hfactorA.symm
    exact hq0 hqazero
  have hfactorP : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * q z := by
    filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [smul_eq_mul] using hz
  let p : ℂ → ℂ := fun z => (z - a) ^ m * f z
  have hpDiff : DifferentiableOn ℂ p (openAnnulus a 0 R) := by
    dsimp [p]
    exact ((differentiableOn_id.sub_const a).pow m).mul hf
  have hqNormT : Filter.Tendsto (fun z => ‖q z‖) (𝓝 a) (𝓝 ‖q a‖) :=
    hq.continuousAt.tendsto.norm
  have hqaNorm : 0 < ‖q a‖ := norm_pos_iff.mpr hq0
  have hqLarge : ∀ᶠ z in 𝓝 a, ‖q a‖ / 2 < ‖q z‖ := by
    have hgt : Set.Ioi (‖q a‖ / 2) ∈ 𝓝 ‖q a‖ := Ioi_mem_nhds (by linarith)
    simpa [Set.mem_Ioi] using hqNormT.eventually hgt
  have hqInvBound : ∀ᶠ z in 𝓝 a, ‖(q z)⁻¹‖ ≤ 2 / ‖q a‖ := by
    filter_upwards [hqLarge] with z hz
    rw [norm_inv]
    have hqz : 0 < ‖q z‖ := (by positivity : (0 : ℝ) < ‖q a‖ / 2).trans hz
    calc
      ‖q z‖⁻¹ ≤ (‖q a‖ / 2)⁻¹ := (inv_le_inv₀ hqz (by positivity)).2 hz.le
      _ = 2 / ‖q a‖ := by field_simp [ne_of_gt hqaNorm]
  have hpEqInv : ∀ᶠ z in 𝓝[≠] a, p z = (q z)⁻¹ := by
    filter_upwards [hgu, hfactorP, hlarge, self_mem_nhdsWithin] with z hguZ hfactorZ hbig hz
    have hzneq : z ≠ a := by simpa using hz
    have hfz : f z ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖f z‖)
    have hpow : (z - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzneq)
    have hInv : (f z)⁻¹ = (z - a) ^ m * q z := by
      calc
        (f z)⁻¹ = u z := by rfl
        _ = g z := hguZ.symm
        _ = (z - a) ^ m * q z := hfactorZ
    have hqz : q z ≠ 0 := by
      intro hqz
      rw [hqz] at hInv
      exact (inv_ne_zero hfz) (by simpa using hInv)
    have hInv' : f z = ((z - a) ^ m * q z)⁻¹ := by
      calc
        f z = ((f z)⁻¹)⁻¹ := by simp
        _ = ((z - a) ^ m * q z)⁻¹ := by rw [hInv]
    change (z - a) ^ m * f z = (q z)⁻¹
    calc
      (z - a) ^ m * f z = (z - a) ^ m * ((z - a) ^ m * q z)⁻¹ := by rw [hInv']
      _ = (z - a) ^ m * ((q z)⁻¹ * ((z - a) ^ m)⁻¹) := by rw [mul_inv_rev]
      _ = (q z)⁻¹ := by field_simp [hpow]
  have hqInvBoundP : ∀ᶠ z in 𝓝[≠] a, ‖(q z)⁻¹‖ ≤ 2 / ‖q a‖ :=
    hqInvBound.filter_mono nhdsWithin_le_nhds
  have hpBoundP : ∀ᶠ z in 𝓝[≠] a, ‖p z‖ ≤ 2 / ‖q a‖ := by
    filter_upwards [hpEqInv, hqInvBoundP] with z heq hb
    rw [heq]
    exact hb
  rcases Metric.mem_nhdsWithin_iff.mp hpBoundP with ⟨δ, hδ, hδball⟩
  let r₀ : ℝ := min δ R
  have hr₀pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀δ : r₀ ≤ δ := by dsimp [r₀]; exact min_le_left _ _
  have hpBound : ∀ z ∈ openAnnulus a 0 r₀, ‖p z‖ ≤ 2 / ‖q a‖ := by
    intro z hz
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < r₀ at hz
    have hzball : z ∈ ball a δ := by
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact hz.2.trans_le hr₀δ
    have hzneq : z ≠ a := by
      intro hza
      subst z
      simpa using hz.1
    exact hδball ⟨hzball, by simpa using hzneq⟩
  have hpNeg : ∀ n : ℕ, laurentCoefficient p a ρ (-((n : ℤ) + 1)) = 0 := by
    intro n
    exact laurentCoefficient_neg_eq_zero_of_bounded hR hpDiff hρ hr₀pos hpBound n
  obtain ⟨H, hH, hHval, hHp⟩ :=
    analytic_extension_of_zero_negative_laurent_coefficients hR hpDiff hρ hpNeg
  have hqInvT : Filter.Tendsto (fun z => (q z)⁻¹) (𝓝 a) (𝓝 ((q a)⁻¹)) :=
    (hq.continuousAt.inv₀ hq0).tendsto
  have hHpInv : ∀ᶠ z in 𝓝[≠] a, H z = (q z)⁻¹ := by
    filter_upwards [hHp, hpEqInv] with z hHz hpz
    exact hHz.trans hpz
  have hHpunct : Filter.Tendsto H (𝓝[≠] a) (𝓝 (H a)) :=
    hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hHinvP : Filter.Tendsto H (𝓝[≠] a) (𝓝 ((q a)⁻¹)) :=
    Filter.Tendsto.congr' (hHpInv.mono (fun _ h => h.symm))
      (hqInvT.mono_left nhdsWithin_le_nhds)
  have hHval' : H a = (q a)⁻¹ := tendsto_nhds_unique hHpunct hHinvP
  have hPzeroCoeff : laurentCoefficient p a ρ 0 ≠ 0 := by
    intro hzero
    apply inv_ne_zero hq0
    have hHvalzero : H a = 0 := by rw [hHval, hzero]
    rw [hHvalzero] at hHval'
    exact hHval'.symm
  have hleading : laurentCoefficient f a ρ (-(m : ℤ)) ≠ 0 := by
    intro hzero
    apply hPzeroCoeff
    calc
      laurentCoefficient p a ρ 0 = laurentCoefficient f a ρ (0 - (m : ℤ)) := by
        rw [show p = (fun z => (z - a) ^ m * f z) by rfl]
        exact laurentCoefficient_mul_sub_pow hρ.1 f m 0
      _ = laurentCoefficient f a ρ (-(m : ℤ)) := by congr 1 <;> omega
      _ = 0 := hzero
  have hvanish : ∀ k : ℕ, m ≤ k →
      laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0 := by
    intro k hmk
    let n : ℕ := k - m
    have hnm : n + m = k := by dsimp [n]; exact Nat.sub_add_cancel hmk
    have hindex : -((n : ℤ) + 1) - (m : ℤ) = -((k : ℤ) + 1) := by rw [← hnm]; omega
    have hshift := laurentCoefficient_mul_sub_pow (a := a) hρ.1 f m (-((n : ℤ) + 1))
    rw [hindex] at hshift
    rw [← hshift]
    exact hpNeg n
  exact ⟨m, hmpos, hleading, hvanish⟩

/-- Natural indices of the nonzero negative Laurent coefficients. -/
def laurentNegativeSupport (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : Set ℕ :=
  {k | laurentCoefficient f a ρ (-((k : ℤ) + 1)) ≠ 0}

/-- The negative Laurent coefficients vanish, the removable-singularity condition. -/
def laurentRemovable (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : Prop :=
  ∀ n : ℕ, laurentCoefficient f a ρ (-((n : ℤ) + 1)) = 0

/-- The negative Laurent coefficients have exact pole order `m`. -/
def laurentPoleOrder (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ laurentCoefficient f a ρ (-(m : ℤ)) ≠ 0 ∧
    ∀ k : ℕ, m ≤ k → laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0

/-- A finite-order pole's own principal part has an analytic remainder germ. -/
theorem analytic_extension_of_laurentPoleOrder {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) (m : ℕ) (horder : laurentPoleOrder f a ρ m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      g a = laurentCoefficient f a ρ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, g z = f z - laurentPrincipalPart f a ρ m z :=
  analytic_extension_after_principal_part_subtraction hR hf hρ m horder.2.2

/-- Subtracting the Laurent principal parts at finitely many poles leaves an analytic remainder.
At points off the pole set, the returned function is the original function minus those parts. -/
theorem analytic_remainder_of_finite_laurent_poles {f : ℂ → ℂ} (P : Finset ℂ) (U : Set ℂ)
    (hOff : ∀ z ∈ U, z ∉ (P : Set ℂ) → AnalyticAt ℂ f z)
    (R ρ : ℂ → ℝ) (m : ℂ → ℕ)
    (hR : ∀ a ∈ P, 0 < R a)
    (hρ : ∀ a ∈ P, ρ a ∈ Set.Ioo 0 (R a))
    (hf : ∀ a ∈ P, DifferentiableOn ℂ f (openAnnulus a 0 (R a)))
    (horder : ∀ a ∈ P, laurentPoleOrder f a (ρ a) (m a)) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
      ∀ z ∈ U, z ∉ (P : Set ℂ) →
        h z = f z - ∑ a ∈ P, laurentPrincipalPart f a (ρ a) (m a) z := by
  classical
  let part : ℂ → ℂ → ℂ := fun a z => laurentPrincipalPart f a (ρ a) (m a) z
  let total : ℂ → ℂ := fun z => ∑ a ∈ P, part a z
  let other : ℂ → ℂ → ℂ := fun a z =>
    ∑ b ∈ P, if b = a then (0 : ℂ) else part b z
  have hLocalExtension : ∀ a ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, g z = f z - part a z := by
    intro a ha
    obtain ⟨g, hg, _, hnear⟩ :=
      analytic_extension_of_laurentPoleOrder (hR a ha) (hf a ha) (hρ a ha) (m a)
        (horder a ha)
    exact ⟨g, hg, by simpa [part] using hnear⟩
  choose g hg hgnear using hLocalExtension
  have hPartAnalytic {a b : ℂ} (hab : a ≠ b) : AnalyticAt ℂ (part b) a := by
    dsimp [part]
    exact laurentPrincipalPart_analyticAt_of_ne (f := f) (a := a) (b := b)
      (ρ := ρ b) (m := m b) hab
  have hPclosed : IsClosed (P : Set ℂ) := P.finite_toSet.isClosed
  have htotalDecomp (a : ℂ) (ha : a ∈ P) (z : ℂ) :
      total z = part a z + other a z := by
    dsimp [total, other]
    have hotherErase :
        (∑ b ∈ P, if b = a then (0 : ℂ) else part b z) =
          ∑ b ∈ P.erase a, part b z := by
      have hErase :
          (∑ b ∈ P.erase a, if b = a then (0 : ℂ) else part b z) =
            ∑ b ∈ P, if b = a then (0 : ℂ) else part b z := by
        simpa using Finset.add_sum_erase P
          (fun b => if b = a then (0 : ℂ) else part b z) ha
      have hEraseParts :
          (∑ b ∈ P.erase a, if b = a then (0 : ℂ) else part b z) =
            ∑ b ∈ P.erase a, part b z := by
        apply Finset.sum_congr rfl
        intro b hb
        simp [Finset.ne_of_mem_erase hb]
      exact hErase.symm.trans hEraseParts
    rw [hotherErase]
    exact (Finset.add_sum_erase P (fun b => part b z) ha).symm
  have hotherAnalytic (a : ℂ) (ha : a ∈ P) : AnalyticAt ℂ (other a) a := by
    have hsum : AnalyticAt ℂ
        (∑ b ∈ P, fun z : ℂ => if b = a then (0 : ℂ) else part b z) a := by
      apply Finset.analyticAt_sum
      intro b hb
      by_cases hba : b = a
      · subst b
        simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) a)
      · simpa [hba] using hPartAnalytic (a := a) (b := b) (ne_comm.mp hba)
    have hsumEq :
        (∑ b ∈ P, fun z : ℂ => if b = a then (0 : ℂ) else part b z) = other a := by
      funext z
      simp [other]
    rw [← hsumEq]
    exact hsum
  let remainder : ℂ → ℂ := fun z =>
    if hz : z ∈ (P : Set ℂ) then g z hz z - other z z else f z - total z
  have hAtPole (a : ℂ) (ha : a ∈ P) : AnalyticAt ℂ remainder a := by
    have hmodel : AnalyticAt ℂ (fun z => g a ha z - other a z) a :=
      (hg a ha).sub (hotherAnalytic a ha)
    have hvalue : remainder a = g a ha a - other a a := by
      simp [remainder, ha, other]
    have havoidOther : ∀ᶠ z in 𝓝 a, z ∉ (P.erase a : Set ℂ) := by
      have hclosed : IsClosed (P.erase a : Set ℂ) := (P.erase a).finite_toSet.isClosed
      have hnot : a ∉ (P.erase a : Set ℂ) := by simp
      exact hclosed.isOpen_compl.mem_nhds hnot
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hgnear a ha)
    have hballN : ∀ᶠ z in 𝓝 a, z ∈ Metric.ball a r := Metric.ball_mem_nhds a hr
    have hEq : remainder =ᶠ[𝓝 a] fun z => g a ha z - other a z := by
      filter_upwards [hballN, havoidOther] with z hzball hzother
      by_cases hza : z = a
      · subst z
        exact hvalue
      · have hznotP : z ∉ (P : Set ℂ) := by
          intro hzP
          apply hzother
          change z ∈ P.erase a
          exact Finset.mem_erase.mpr ⟨hza, hzP⟩
        have hlocal : g a ha z = f z - part a z := hball ⟨hzball, hza⟩
        calc
          remainder z = f z - total z := by simp only [remainder, dite_eq_right hznotP]
          _ = f z - (part a z + other a z) := by rw [htotalDecomp a ha z]
          _ = (f z - part a z) - other a z := by ring
          _ = g a ha z - other a z := by rw [← hlocal]
    exact hmodel.congr hEq.symm
  refine ⟨remainder, ?_, ?_⟩
  · intro z hzU
    by_cases hzP : z ∈ (P : Set ℂ)
    · have hzP' : z ∈ P := by simpa using hzP
      exact hAtPole z hzP'
    · have hsum : AnalyticAt ℂ total z := by
        have hsum' : AnalyticAt ℂ (∑ a ∈ P, fun w : ℂ => part a w) z := by
          apply Finset.analyticAt_sum
          intro a ha
          have hza : z ≠ a := by
            intro h
            exact hzP (by simpa [h] using ha)
          exact hPartAnalytic (a := z) (b := a) hza
        have hsumEq : (∑ a ∈ P, fun w : ℂ => part a w) = total := by
          funext w
          simp [total]
        rw [← hsumEq]
        exact hsum'
      have hbase : AnalyticAt ℂ (fun w => f w - total w) z := (hOff z hzU hzP).sub hsum
      have hEq : remainder =ᶠ[𝓝 z] fun w => f w - total w := by
        filter_upwards [hPclosed.isOpen_compl.mem_nhds hzP] with w hw
        simp only [remainder, dite_eq_right hw]
      exact hbase.congr hEq.symm
  · intro z hzU hznotP
    simp only [remainder, dite_eq_right hznotP]
    simp [total, part]

/-- The negative Laurent coefficients have a finite nonempty tail with order `m`. -/
def laurentPole (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ laurentCoefficient f a ρ (-(m : ℤ)) ≠ 0 ∧
    ∀ k : ℕ, m ≤ k → laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0

/-- Infinitely many negative Laurent coefficients are nonzero, the essential condition. -/
def laurentEssential (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : Prop :=
  (laurentNegativeSupport f a ρ).Infinite

/-- A finite nonempty negative Laurent support has a maximal pole order. -/
theorem laurentPole_of_finite_nonempty_negative_support {a : ℂ} {ρ : ℝ} {f : ℂ → ℂ}
    (hfinite : (laurentNegativeSupport f a ρ).Finite)
    (hnonempty : (laurentNegativeSupport f a ρ).Nonempty) : laurentPole f a ρ := by
  classical
  let F : Finset ℕ := hfinite.toFinset
  have hFnonempty : F.Nonempty := hfinite.toFinset_nonempty.mpr hnonempty
  let K : ℕ := F.max' hFnonempty
  have hKmem : K ∈ laurentNegativeSupport f a ρ := by
    exact hfinite.mem_toFinset.mp (Finset.max'_mem F hFnonempty)
  refine ⟨K + 1, Nat.succ_pos _, ?_, ?_⟩
  · simpa [laurentNegativeSupport, Nat.cast_succ] using hKmem
  · intro k hmk
    by_contra hk
    have hkSupport : k ∈ laurentNegativeSupport f a ρ := by
      simpa [laurentNegativeSupport] using hk
    have hkFinset : k ∈ F := hfinite.mem_toFinset.mpr hkSupport
    have hkMax : k ≤ K := by
      simpa [K] using (Finset.le_max' F k hkFinset)
    omega

/-- A Laurent pole has finite negative support. -/
theorem laurentNegativeSupport_finite_of_pole {a : ℂ} {ρ : ℝ} {f : ℂ → ℂ}
    (hpole : laurentPole f a ρ) : (laurentNegativeSupport f a ρ).Finite := by
  classical
  rcases hpole with ⟨m, hm, hleading, hvanish⟩
  let B : Set ℕ := Set.range (fun i : Fin m => (i : ℕ))
  have hBfinite : B.Finite := Set.finite_range _
  apply hBfinite.subset
  intro k hk
  have hkm : k < m := by
    by_contra hnot
    have hmk : m ≤ k := Nat.le_of_not_lt hnot
    have hzero := hvanish k hmk
    change laurentCoefficient f a ρ (-((k : ℤ) + 1)) ≠ 0 at hk
    exact hk hzero
  exact Set.mem_range.mpr ⟨⟨k, hkm⟩, rfl⟩


/-- An analytic nonzero extension after clearing a power certifies a finite pole. -/
theorem laurentPole_of_nonzero_analytic_extension {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) (m : ℕ) (hm : 0 < m) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a) (hg0 : g a ≠ 0)
    (hnear : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z) : laurentPoleOrder f a ρ m := by
  let p : ℂ → ℂ := fun z => (z - a) ^ m * f z
  have hpDiff : DifferentiableOn ℂ p (openAnnulus a 0 R) := by
    dsimp [p]
    exact ((differentiableOn_id.sub_const a).pow m).mul hf
  have hnearP : ∀ᶠ z in 𝓝[≠] a, g z = p z := by
    filter_upwards [hnear] with z hz
    simpa [p] using hz
  obtain ⟨r, hr, M, hbound⟩ := analytic_extension_implies_bounded_near hg hnearP
  have hpneg : ∀ n : ℕ, laurentCoefficient p a ρ (-((n : ℤ) + 1)) = 0 :=
    (laurent_negative_coefficients_zero_iff_bounded_near hR hpDiff hρ).2
      ⟨r, hr, M, hbound⟩
  obtain ⟨G, hG, hGval, hGp⟩ :=
    analytic_extension_of_zero_negative_laurent_coefficients hR hpDiff hρ hpneg
  have hGeqg : ∀ᶠ z in 𝓝[≠] a, G z = g z := by
    filter_upwards [hGp, hnearP] with z hGz hgz
    exact hGz.trans hgz.symm
  have hGto : Filter.Tendsto G (𝓝[≠] a) (𝓝 (G a)) :=
    hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hGvalue : G a = g a := by
    have hgto : Filter.Tendsto g (𝓝[≠] a) (𝓝 (G a)) :=
      Filter.Tendsto.congr' hGeqg hGto
    exact tendsto_nhds_unique hgto
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hpzero : laurentCoefficient p a ρ 0 ≠ 0 := by
    have hpvalue : laurentCoefficient p a ρ 0 = g a := hGval.symm.trans hGvalue
    rw [hpvalue]
    exact hg0
  have hvanish : ∀ k : ℕ, m ≤ k →
      laurentCoefficient f a ρ (-((k : ℤ) + 1)) = 0 := by
    intro k hmk
    let n : ℕ := k - m
    have hnm : n + m = k := by dsimp [n]; exact Nat.sub_add_cancel hmk
    have hindex : -((n : ℤ) + 1) - (m : ℤ) = -((k : ℤ) + 1) := by rw [← hnm]; omega
    have hshift := laurentCoefficient_mul_sub_pow (a := a) hρ.1 f m (-((n : ℤ) + 1))
    rw [hindex] at hshift
    rw [← hshift]
    exact hpneg n
  refine ⟨hm, ?_, hvanish⟩
  have hpzero' : laurentCoefficient p a ρ 0 =
      laurentCoefficient f a ρ (0 - (m : ℤ)) := by
    rw [show p = (fun z => (z - a) ^ m * f z) by rfl]
    exact laurentCoefficient_mul_sub_pow hρ.1 f m 0
  rw [hpzero'] at hpzero
  simpa [sub_eq_add_neg] using hpzero

/-- For fixed `m ≥ 1`, a nonzero analytic extension after clearing `(z-a)^m` is exactly a pole of order `m`. -/
theorem laurentPoleOrder_iff_analytic_extension {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) (m : ℕ) (hm : 0 < m) :
    laurentPoleOrder f a ρ m ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z := by
  constructor
  · rintro ⟨_, hleading, hvanish⟩
    obtain ⟨g, hg, hvalue, hnear⟩ :=
      analytic_extension_of_finite_negative_part hR hf hρ m hvanish
    refine ⟨g, hg, hvalue, ?_, hnear⟩
    rw [hvalue]
    exact hleading
  · rintro ⟨g, hg, hvalue, hg0, hnear⟩
    exact laurentPole_of_nonzero_analytic_extension hR hf hρ m hm hg hg0 hnear

/-- A pole is equivalent to a nonzero analytic extension after clearing its order. -/
theorem laurentPole_iff_analytic_extension {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) :
    laurentPole f a ρ ↔ ∃ m : ℕ, 0 < m ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z := by
  constructor
  · rintro ⟨m, hm, hleading, hvanish⟩
    obtain ⟨g, hg, hvalue, hnear⟩ :=
      analytic_extension_of_finite_negative_part hR hf hρ m hvanish
    refine ⟨m, hm, g, hg, hvalue, ?_, hnear⟩
    rw [hvalue]
    exact hleading
  · rintro ⟨m, hm, g, hg, hvalue, hg0, hnear⟩
    rcases laurentPole_of_nonzero_analytic_extension hR hf hρ m hm hg hg0 hnear with
      ⟨hm', hleading, hvanish⟩
    exact ⟨m, hm', hleading, hvanish⟩

/-- A finite nonzero principal part is equivalent to divergence of the modulus. -/
theorem laurentPole_iff_norm_tendsto_atTop {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) :
    laurentPole f a ρ ↔
      Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop := by
  constructor
  · rintro ⟨m, hm, hleading, hvanish⟩
    exact norm_tendsto_atTop_of_finite_principal_part hR hf hρ m hm hleading hvanish
  · exact finite_principal_part_of_norm_tendsto_atTop hR hf hρ

/-- An essential Laurent part is neither bounded nor divergent in modulus. -/
theorem laurentEssential_not_bounded_or_tendsto {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) (hess : laurentEssential f a ρ) :
    (¬ ∃ r > 0, ∃ M : ℝ, ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M) ∧
      ¬ Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop := by
  constructor
  · rintro ⟨r, hr, M, hbound⟩
    have hzero : laurentRemovable f a ρ :=
      (laurent_negative_coefficients_zero_iff_bounded_near hR hf hρ).2 ⟨r, hr, M, hbound⟩
    obtain ⟨k, hk⟩ := hess.nonempty
    change laurentCoefficient f a ρ (-((k : ℤ) + 1)) ≠ 0 at hk
    exact hk (hzero k)
  · intro ht
    have hpole : laurentPole f a ρ := finite_principal_part_of_norm_tendsto_atTop hR hf hρ ht
    exact hess (laurentNegativeSupport_finite_of_pole hpole)

/-- A removable singularity is equivalent to boundedness and its value-`c₀` extension. -/
theorem laurentRemovable_iff_bounded_and_extension {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) :
    laurentRemovable f a ρ ↔
      (∃ r > 0, ∃ M : ℝ, ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M) ∧
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        g a = laurentCoefficient f a ρ 0 ∧ ∀ᶠ z in 𝓝[≠] a, g z = f z) := by
  constructor
  · intro hzero
    exact ⟨(laurent_negative_coefficients_zero_iff_bounded_near hR hf hρ).1 hzero,
      analytic_extension_of_zero_negative_laurent_coefficients hR hf hρ hzero⟩
  · rintro ⟨hbounded, _⟩
    exact (laurent_negative_coefficients_zero_iff_bounded_near hR hf hρ).2 hbounded

/-- Laurent support has exactly the removable, pole, or essential trichotomy. -/
@[book_ref "cha-c02-thm-singularity-class"]
theorem isolated_singularity_classification {a : ℂ} {R ρ : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus a 0 R))
    (hρ : ρ ∈ Set.Ioo 0 R) :
    (laurentRemovable f a ρ ∨ laurentPole f a ρ ∨ laurentEssential f a ρ) ∧
    ¬ (laurentRemovable f a ρ ∧ laurentPole f a ρ) ∧
    ¬ (laurentRemovable f a ρ ∧ laurentEssential f a ρ) ∧
    ¬ (laurentPole f a ρ ∧ laurentEssential f a ρ) ∧
    (laurentRemovable f a ρ ↔
      (∃ r > 0, ∃ M : ℝ, ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M) ∧
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        g a = laurentCoefficient f a ρ 0 ∧ ∀ᶠ z in 𝓝[≠] a, g z = f z)) ∧
    (laurentPole f a ρ ↔
      (∃ m : ℕ, 0 < m ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧ g a ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z) ∧
      Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop) ∧
    (∀ m : ℕ, 0 < m →
      (laurentPoleOrder f a ρ m ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧ g a ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z)) ∧
    (laurentEssential f a ρ →
      (¬ ∃ r > 0, ∃ M : ℝ, ∀ z ∈ openAnnulus a 0 r, ‖f z‖ ≤ M) ∧
      ¬ Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop) := by
  classical
  let S := laurentNegativeSupport f a ρ
  have htrichotomy : laurentRemovable f a ρ ∨ laurentPole f a ρ ∨ laurentEssential f a ρ := by
    by_cases hfinite : S.Finite
    · by_cases hnonempty : S.Nonempty
      · exact Or.inr (Or.inl (laurentPole_of_finite_nonempty_negative_support hfinite hnonempty))
      · left
        intro n
        have hnot : n ∉ S := fun hn => hnonempty ⟨n, hn⟩
        change ¬ laurentCoefficient f a ρ (-((n : ℤ) + 1)) ≠ 0 at hnot
        exact not_not.mp hnot
    · exact Or.inr (Or.inr hfinite)
  have hnotRemPole : ¬ (laurentRemovable f a ρ ∧ laurentPole f a ρ) := by
    rintro ⟨hrem, ⟨m, hm, hleading, hvanish⟩⟩
    have hzero := hrem (m - 1)
    have hcast : (↑(m - 1) : ℤ) + 1 = (m : ℤ) := by
      exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ m by omega))
    rw [hcast] at hzero
    exact hleading hzero
  have hnotRemEss : ¬ (laurentRemovable f a ρ ∧ laurentEssential f a ρ) := by
    rintro ⟨hrem, hess⟩
    have hnonempty : S.Nonempty := hess.nonempty
    rcases hnonempty with ⟨k, hk⟩
    change laurentCoefficient f a ρ (-((k : ℤ) + 1)) ≠ 0 at hk
    exact hk (hrem k)
  have hnotPoleEss : ¬ (laurentPole f a ρ ∧ laurentEssential f a ρ) := by
    rintro ⟨hpole, hess⟩
    exact hess (laurentNegativeSupport_finite_of_pole hpole)
  have hremEquiv := laurentRemovable_iff_bounded_and_extension hR hf hρ
  have hpoleEquiv : laurentPole f a ρ ↔
      (∃ m : ℕ, 0 < m ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧ g a ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z) ∧
      Filter.Tendsto (fun z => ‖f z‖) (𝓝[≠] a) Filter.atTop := by
    constructor
    · intro hpole
      exact ⟨(laurentPole_iff_analytic_extension hR hf hρ).1 hpole,
        (laurentPole_iff_norm_tendsto_atTop hR hf hρ).1 hpole⟩
    · rintro ⟨hext, ht⟩
      exact (laurentPole_iff_analytic_extension hR hf hρ).2 hext
  have hfixedPoleEquiv : ∀ m : ℕ, 0 < m →
      (laurentPoleOrder f a ρ m ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
        g a = laurentCoefficient f a ρ (-(m : ℤ)) ∧ g a ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z) := by
    intro m hm
    exact laurentPoleOrder_iff_analytic_extension hR hf hρ m hm
  exact ⟨htrichotomy, hnotRemPole, hnotRemEss, hnotPoleEss, hremEquiv, hpoleEquiv, hfixedPoleEquiv,
    fun hess => laurentEssential_not_bounded_or_tendsto hR hf hρ hess⟩

/-- The identity theorem on a connected open set, with the textbook's accumulation-point
hypothesis stated explicitly. -/
@[book_ref "cha-c02-cor-identity"]
theorem identity_theorem_of_accumulation_point {U : Set ℂ} {f g : ℂ → ℂ}
    (hUopen : IsOpen U) (hUconn : IsConnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hacc : ∃ a ∈ U, ∀ r > 0, ∃ z ∈ U, 0 < ‖z - a‖ ∧ ‖z - a‖ < r ∧ f z = g z) :
    EqOn f g U := by
  rcases hacc with ⟨a, ha, hnear⟩
  have hclosure : a ∈ closure ({z | f z = g z} \ {a}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    rcases hnear ε hε with ⟨z, hz, hpos, hsmall, hfg⟩
    refine ⟨z, ⟨hfg, ?_⟩, ?_⟩
    · intro hza
      subst z
      norm_num at hpos
    · rw [dist_comm, dist_eq_norm]
      exact hsmall
  exact (hf.analyticOnNhd hUopen).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd hUopen) hUconn.isPreconnected ha hclosure

/-- The isolated-zero clause of the identity theorem. -/
@[book_ref "cha-c02-cor-identity"]
theorem zeros_are_isolated_of_nonconstant {U : Set ℂ} {f : ℂ → ℂ}
    (hUopen : IsOpen U) (hUconn : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hnonconstant : ¬ ∃ c : ℂ, EqOn f (fun _ => c) U) :
    ∀ a ∈ U, ∃ r > 0, ∀ z ∈ U, 0 < ‖z - a‖ ∧ ‖z - a‖ < r → f z ≠ 0 := by
  intro a ha
  by_contra hnoRadius
  have hacc : ∃ a ∈ U, ∀ r > 0, ∃ z ∈ U,
      0 < ‖z - a‖ ∧ ‖z - a‖ < r ∧ f z = 0 := by
    refine ⟨a, ha, fun r hr => ?_⟩
    by_contra hnoZero
    apply hnoRadius
    refine ⟨r, hr, fun z hz hdist => ?_⟩
    by_contra hnotZero
    rcases hdist with ⟨hpos, hsmall⟩
    exact hnoZero ⟨z, hz, hpos, hsmall, hnotZero⟩
  have hzero : EqOn f (fun _ => (0 : ℂ)) U :=
    identity_theorem_of_accumulation_point hUopen hUconn hf (differentiableOn_const (0 : ℂ)) hacc
  exact hnonconstant ⟨0, hzero⟩

/-- A nonconstant holomorphic function on a connected open set has no interior local maximum
of its modulus. -/
@[book_ref "cha-c02-thm-max-modulus"]
theorem maximum_modulus_principle {U : Set ℂ} {f : ℂ → ℂ}
    (hUopen : IsOpen U) (hUconn : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hnonconstant : ¬ ∃ c : ℂ, EqOn f (fun _ => c) U) :
    ¬ ∃ a ∈ U, IsLocalMax (norm ∘ f) a := by
  rintro ⟨a, ha, hmax⟩
  have hdiff : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z := by
    filter_upwards [hUopen.mem_nhds ha] with z hz
    exact hf.differentiableAt (hUopen.mem_nhds hz)
  have hlocal : ∀ᶠ z in 𝓝 a, f z = f a :=
    Complex.eventually_eq_of_isLocalMax_norm hdiff hmax
  have hglobal : EqOn f (fun _ => f a) U :=
    (hf.analyticOnNhd hUopen).eqOn_of_preconnected_of_eventuallyEq
      (by fun_prop) hUconn.isPreconnected ha hlocal
  exact hnonconstant ⟨f a, hglobal⟩

/-- The homological Cauchy theorem for a closed contour: a holomorphic function near the contour has zero integral when its winding number vanishes off the domain. -/
theorem contourIntegral_eq_zero_of_zero_winding_outside {x : ℂ}
    (γ : PiecewiseC1Contour x x) (U : Set ℂ) (hUopen : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (himage : γ.image ⊆ U)
    (hzero : ∀ w, w ∉ U → ∀ hw : w ∉ γ.image, windingNumber γ w hw = 0) :
    contourIntegral f γ = 0 := by
  classical
  have hfcontU : ContinuousOn f U := by
    intro z hz
    exact (hf.differentiableAt (hUopen.mem_nhds hz)).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f γ.image := hfcontU.mono himage
  let V : Set ℂ := zeroWindingSet γ
  have hVopen : IsOpen V := by simpa [V] using isOpen_zeroWindingSet γ
  have hVsub : V ⊆ γ.imageᶜ := by
    intro w hwV
    rcases hwV with ⟨hwNot, _⟩
    exact hwNot
  let H : ℂ → ℂ := fun w => contourIntegral (fun z => dslope f w z) γ
  let J : ℂ → ℂ := fun w => contourIntegral (fun z => f z * (z - w)⁻¹) γ
  let F : ℂ → ℂ := fun w => if w ∈ U then H w else J w
  have hHdiff : DifferentiableOn ℂ H U := by
    simpa [H] using contourIntegral_dslope_differentiableOn γ U hUopen hf himage
  have hJdiff : DifferentiableOn ℂ J V := by
    simpa [J] using contourIntegral_cauchyKernel_differentiableOn γ V hVopen hVsub hfcont
  have hF_eq_J_on_V : ∀ w ∈ V, F w = J w := by
    intro w hwV
    by_cases hwU : w ∈ U
    · rcases hwV with ⟨hwNot, hwIndex⟩
      have hEq := contourIntegral_dslope_eq_cauchyKernel_of_zero_winding
        γ U hUopen hf himage hwU hwNot hwIndex
      simp [F, H, J, hwU, hEq]
    · simp [F, hwU]
  have hFdiff : Differentiable ℂ F := by
    intro w
    by_cases hwU : w ∈ U
    · have hHat : DifferentiableAt ℂ H w := (hHdiff w hwU).differentiableAt (hUopen.mem_nhds hwU)
      apply hHat.congr_of_eventuallyEq
      filter_upwards [hUopen.mem_nhds hwU] with z hz
      simp [F, hz]
    · have hwNot : w ∉ γ.image := fun hz => hwU (himage hz)
      have hwV : w ∈ V := ⟨hwNot, hzero w hwU hwNot⟩
      have hJat : DifferentiableAt ℂ J w := (hJdiff w hwV).differentiableAt (hVopen.mem_nhds hwV)
      apply hJat.congr_of_eventuallyEq
      filter_upwards [hVopen.mem_nhds hwV] with z hzV
      exact hF_eq_J_on_V z hzV
  obtain ⟨B, _, hB⟩ := γ.exists_nonneg_norm_bound
  have hCbound : 0 ≤ ‖(2 * π * I : ℂ)⁻¹‖ * contourLength γ :=
    mul_nonneg (norm_nonneg _) (contourLength_nonneg γ)
  let R := B + ‖(2 * π * I : ℂ)⁻¹‖ * contourLength γ + 1
  have hRgtB : B < R := by dsimp [R]; linarith
  have hRfar : B + ‖(2 * π * I : ℂ)⁻¹‖ * contourLength γ < R := by
    dsimp [R]
    linarith
  have hfar : ∀ᶠ w : ℂ in Filter.cocompact ℂ, R ≤ ‖w‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop R
  have hF_eq_J : F =ᶠ[Filter.cocompact ℂ] J := by
    filter_upwards [hfar] with w hw
    have hwNot : w ∉ γ.image := by
      intro hwmem
      exact (not_lt_of_ge (hB w hwmem)) (lt_of_lt_of_le hRgtB hw)
    have hwFar : B + ‖(2 * π * I : ℂ)⁻¹‖ * contourLength γ < ‖w‖ :=
      lt_of_lt_of_le hRfar hw
    have hwIndex := windingNumber_eq_zero_of_norm_gt γ hwNot hB hwFar
    by_cases hwU : w ∈ U
    · have hEq := contourIntegral_dslope_eq_cauchyKernel_of_zero_winding
        γ U hUopen hf himage hwU hwNot hwIndex
      simp [F, H, J, hwU, hEq]
    · simp [F, hwU]
  have hJto : Filter.Tendsto J (Filter.cocompact ℂ) (𝓝 0) := by
    simpa [J] using contourIntegral_cauchyKernel_tendsto_zero γ hfcont
  have hFto : Filter.Tendsto F (Filter.cocompact ℂ) (𝓝 0) :=
    Filter.Tendsto.congr' hF_eq_J.symm hJto
  have hFconst : F = Function.const ℂ 0 := hFdiff.eq_const_of_tendsto_cocompact hFto
  have hJzero : J =ᶠ[Filter.cocompact ℂ] (fun _ => (0 : ℂ)) := by
    filter_upwards [hF_eq_J] with w hw
    calc
      J w = F w := hw.symm
      _ = 0 := by simpa using congrFun hFconst w
  have hWJtoZero : Filter.Tendsto (fun w => w * J w)
      (Filter.cocompact ℂ) (𝓝 0) := by
    have hEq : (fun w => w * J w) =ᶠ[Filter.cocompact ℂ] (fun _ => (0 : ℂ)) := by
      filter_upwards [hJzero] with w hw
      simp [hw]
    exact Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
  let G : ℂ → ℂ := fun w => contourIntegral (fun z => z * f z * (z - w)⁻¹) γ
  let C : ℂ := contourIntegral f γ
  have hGto : Filter.Tendsto G (Filter.cocompact ℂ) (𝓝 0) := by
    simpa [G] using contourIntegral_cauchyKernel_tendsto_zero γ (continuousOn_id.mul hfcont)
  have hWeightedEq : (fun w => w * J w) =ᶠ[Filter.cocompact ℂ] (fun w => G w - C) := by
    filter_upwards [hfar] with w hw
    have hwNot : w ∉ γ.image := by
      intro hwmem
      exact (not_lt_of_ge (hB w hwmem)) (lt_of_lt_of_le hRgtB hw)
    have hne (z : ℂ) (hz : z ∈ γ.image) : z - w ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hzw
      apply hwNot
      have hEq : z = w := by simpa using hzw
      rw [← hEq]
      exact hz
    have hkernel : ∀ z ∈ γ.image,
        w * (f z * (z - w)⁻¹) = (z * f z) * (z - w)⁻¹ - f z := by
      intro z hz
      field_simp [hne z hz] <;> ring
    have hscale : w * J w = contourIntegral (fun z => w * (f z * (z - w)⁻¹)) γ := by
      dsimp [J]
      rw [← contourIntegral_const_mul]
    have hinv : ContinuousOn (fun z : ℂ => (z - w)⁻¹) γ.image := by
      apply (continuousOn_id.sub continuousOn_const).inv₀
      exact hne
    have hGcont : ContinuousOn (fun z => (z * f z) * (z - w)⁻¹) γ.image :=
      (continuousOn_id.mul hfcont).mul hinv
    have hsub : contourIntegral (fun z => (z * f z) * (z - w)⁻¹ - f z) γ = G w - C := by
      change contourIntegral (fun z => (z * f z) * (z - w)⁻¹ - f z) γ =
        contourIntegral (fun z => (z * f z) * (z - w)⁻¹) γ - contourIntegral f γ
      exact contourIntegral_sub_of_continuousOn _ f γ γ.image hGcont hfcont Subset.rfl
    calc
      w * J w = contourIntegral (fun z => w * (f z * (z - w)⁻¹)) γ := hscale
      _ = contourIntegral (fun z => (z * f z) * (z - w)⁻¹ - f z) γ :=
        contourIntegral_congr_on_image γ _ _ hkernel
      _ = G w - C := hsub
  have hGminus : Filter.Tendsto (fun w => G w - C)
      (Filter.cocompact ℂ) (𝓝 (-C)) := by
    simpa using hGto.sub_const C
  have hWJtoMinusC : Filter.Tendsto (fun w => w * J w)
      (Filter.cocompact ℂ) (𝓝 (-C)) :=
    Filter.Tendsto.congr' hWeightedEq.symm hGminus
  have hlimit : (0 : ℂ) = -C := tendsto_nhds_unique hWJtoZero hWJtoMinusC
  have hCzero : C = 0 := neg_eq_zero.mp hlimit.symm
  simpa [C] using hCzero
/-- A finite Laurent-pole decomposition gives the homological residue formula once the analytic
remainder has zero winding outside its domain. -/
theorem contourIntegral_eq_laurent_residues_of_finite_poles {x : ℂ}
    (γ : PiecewiseC1Contour x x) (U : Set ℂ) (hUopen : IsOpen U)
    (himage : γ.image ⊆ U) (P : Finset ℂ) {f : ℂ → ℂ}
    (hOff : ∀ z ∈ U, z ∉ (P : Set ℂ) → AnalyticAt ℂ f z)
    (R ρ : ℂ → ℝ) (m : ℂ → ℕ)
    (hR : ∀ a ∈ P, 0 < R a)
    (hρ : ∀ a ∈ P, ρ a ∈ Set.Ioo 0 (R a))
    (hAnnulusDiff : ∀ a ∈ P, DifferentiableOn ℂ f (openAnnulus a 0 (R a)))
    (horder : ∀ a ∈ P, laurentPoleOrder f a (ρ a) (m a))
    (hPdisj : ∀ a ∈ P, a ∉ γ.image)
    (hzero : ∀ w, w ∉ U → ∀ hw : w ∉ γ.image, windingNumber γ w hw = 0) :
    contourIntegral f γ = (2 * π * I : ℂ) *
      ∑ a ∈ P.attach, residue f a.1 (ρ a.1) *
        windingNumber γ a.1 (hPdisj a.1 a.2) := by
  classical
  obtain ⟨h, hAnalytic, hrem⟩ := analytic_remainder_of_finite_laurent_poles
    (f := f) P U hOff R ρ m hR hρ hAnnulusDiff horder
  have hhdiff : DifferentiableOn ℂ h U := hAnalytic.differentiableOn
  have hzeroRem : contourIntegral h γ = 0 :=
    contourIntegral_eq_zero_of_zero_winding_outside γ U hUopen hhdiff himage hzero
  have hhcont : ContinuousOn h U := by
    intro z hz
    exact (hAnalytic z hz).continuousAt.continuousWithinAt
  let part : ℂ → ℂ → ℂ := fun a z => laurentPrincipalPart f a (ρ a) (m a) z
  let total : ℂ → ℂ := fun z => ∑ a ∈ P, part a z
  let W : Set ℂ := {z | z ∈ U ∧ z ∉ (P : Set ℂ)}
  have hImageW : γ.image ⊆ W := by
    intro z hz
    refine ⟨himage hz, ?_⟩
    intro hzP
    have hzm : z ∈ P := by simpa using hzP
    exact hPdisj z hzm hz
  have hrem' : ∀ z ∈ U, z ∉ (P : Set ℂ) → h z = f z - total z := by
    intro z hzU hzP
    simpa [total, part] using hrem z hzU hzP
  have hdecomp : ∀ z ∈ γ.image, f z = h z + total z := by
    intro z hz
    have hzP : z ∉ (P : Set ℂ) := hImageW hz |>.2
    rw [hrem' z (himage hz) hzP]
    ring
  have hPartCont : ∀ a ∈ P, ContinuousOn (part a) W := by
    intro a ha z hz
    have hza : z ≠ a := by
      intro hEq
      exact hz.2 (by simpa [hEq] using ha)
    exact (laurentPrincipalPart_analyticAt_of_ne (f := f) (a := z) (b := a)
      (ρ := ρ a) (m := m a) hza).continuousAt.continuousWithinAt
  have hTotalCont : ContinuousOn total W := continuousOn_finsetSum P hPartCont
  have hHcontW : ContinuousOn h W := hhcont.mono (fun _ hz => hz.1)
  have hsumIntegral := contourIntegral_finset_sum_of_continuousOn P part γ W hPartCont hImageW
  have hterm (a : ℂ) (ha : a ∈ P) :
      contourIntegral (part a) γ = residue f a (ρ a) *
        ((2 * π * I : ℂ) * windingNumber γ a (hPdisj a ha)) := by
    have hLaurent := contourIntegral_laurentPrincipalPart γ (hPdisj a ha) f (ρ a) (m a)
      (horder a ha).1
    simpa [part, residue] using hLaurent
  have hresidueSum : (∑ a ∈ P, contourIntegral (part a) γ) =
      (2 * π * I : ℂ) * ∑ a ∈ P.attach, residue f a.1 (ρ a.1) *
        windingNumber γ a.1 (hPdisj a.1 a.2) := by
    calc
      (∑ a ∈ P, contourIntegral (part a) γ) =
          ∑ a ∈ P.attach, contourIntegral (part a.1) γ := by rw [← Finset.sum_attach]
      _ = ∑ a ∈ P.attach, (2 * π * I : ℂ) *
          (residue f a.1 (ρ a.1) * windingNumber γ a.1 (hPdisj a.1 a.2)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hterm a.1 a.2]
        ring
      _ = (2 * π * I : ℂ) *
          ∑ a ∈ P.attach, residue f a.1 (ρ a.1) * windingNumber γ a.1 (hPdisj a.1 a.2) := by
        rw [Finset.mul_sum]
  calc
    contourIntegral f γ = contourIntegral (fun z => h z + total z) γ :=
      contourIntegral_congr_on_image γ f _ hdecomp
    _ = contourIntegral h γ + contourIntegral total γ :=
      contourIntegral_add_of_continuousOn h total γ W hHcontW hTotalCont hImageW
    _ = (2 * π * I : ℂ) *
        ∑ a ∈ P.attach, residue f a.1 (ρ a.1) *
        windingNumber γ a.1 (hPdisj a.1 a.2) := by
      rw [hzeroRem, hsumIntegral, hresidueSum]
      simp

/-- Away from the center, a local integer-power factorization adds the signed simple-pole term
to the logarithmic derivative. -/
theorem logDeriv_eq_of_local_zpow_factorization {a : ℂ} {R : ℝ} {m : ℤ}
    {f g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (hgnonzero : ∀ z ∈ closedBall a R, g z ≠ 0)
    (hfactor : ∀ z ∈ closedBall a R, z ≠ a → f z = (z - a) ^ m * g z)
    {z : ℂ} (hz : z ∈ ball a R) (hza : z ≠ a) :
    logDeriv f z = (m : ℂ) / (z - a) + logDeriv g z := by
  let q : ℂ → ℂ := fun w => (w - a) ^ m * g w
  have hSopen : IsOpen (ball a R \ ({a} : Set ℂ)) := isOpen_ball.sdiff isClosed_singleton
  have hzS : z ∈ ball a R \ ({a} : Set ℂ) := ⟨hz, by simpa using hza⟩
  have hlocal : f =ᶠ[𝓝 z] q := by
    filter_upwards [hSopen.mem_nhds hzS] with w hw
    exact hfactor w (ball_subset_closedBall hw.1) (by simpa using hw.2)
  have hpowDiff : DifferentiableAt ℂ (fun w => (w - a) ^ m) z :=
    (differentiableAt_id.sub_const a).zpow (Or.inl (sub_ne_zero.mpr hza))
  have hpowNe : (z - a) ^ m ≠ 0 := zpow_ne_zero _ (sub_ne_zero.mpr hza)
  have hgDiff : DifferentiableAt ℂ g z := (hg z (ball_subset_closedBall hz)).differentiableAt
  have hEq : logDeriv f z = logDeriv q z := (logDeriv_congr_nhds hlocal).self_of_nhds
  have hmul := logDeriv_mul z hpowNe (hgnonzero z (ball_subset_closedBall hz)) hpowDiff hgDiff
  have hpow : logDeriv (fun w => (w - a) ^ m) z = (m : ℂ) / (z - a) := by
    calc
      logDeriv (fun w => (w - a) ^ m) z = (m : ℂ) * (z - a)⁻¹ := by
        simpa [Function.comp_def, logDeriv_apply] using
          (logDeriv_fun_zpow (f := fun w : ℂ => w - a) (x := z)
            (differentiableAt_id.sub_const a) m)
      _ = (m : ℂ) / (z - a) := by rw [div_eq_mul_inv]
  calc
    logDeriv f z = logDeriv q z := hEq
    _ = logDeriv (fun w => (w - a) ^ m) z + logDeriv g z := by
      have hq : q = (fun w => (w - a) ^ m) * g := by funext w; rfl
      rw [hq]
      exact hmul
    _ = (m : ℂ) / (z - a) + logDeriv g z := by rw [hpow]
/-- A meromorphic function with finite order has an exact signed-power factorization on a small
closed ball, with the analytic factor nowhere zero on that ball. -/
theorem exists_closedBall_local_zpow_factorization_of_meromorphicOrderAt
    {a : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f a)
    (hfinite : meromorphicOrderAt f a ≠ ⊤) :
    ∃ R : ℝ, 0 < R ∧ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall a R) ∧
      (∀ z ∈ closedBall a R, g z ≠ 0) ∧
      (∀ z ∈ closedBall a R, z ≠ a →
        f z = (z - a) ^ (meromorphicOrderAt f a).untop₀ * g z) := by
  obtain ⟨g, hg, hg0, hfactor⟩ := (meromorphicOrderAt_ne_top_iff hf).mp hfinite
  obtain ⟨r₁, hr₁, hgBall⟩ := hg.exists_ball_analyticOnNhd
  have hnorm : ContinuousAt (fun z : ℂ => ‖g z‖) a := hg.continuousAt.norm
  have hposEvent : ∀ᶠ z in 𝓝 a, 0 < ‖g z‖ := by
    have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝 ‖g a‖ := Ioi_mem_nhds (norm_pos_iff.mpr hg0)
    simpa [Set.mem_Ioi] using hnorm.eventually hIoi
  have hnonzeroEvent : ∀ᶠ z in 𝓝 a, g z ≠ 0 := by
    filter_upwards [hposEvent] with z hz
    exact norm_pos_iff.mp hz
  obtain ⟨r₂, hr₂, hnonzeroBall⟩ := Metric.mem_nhds_iff.mp hnonzeroEvent
  have hfactorSet : {z : ℂ | f z = (z - a) ^ (meromorphicOrderAt f a).untop₀ * g z}
      ∈ 𝓝[≠] a := by
    filter_upwards [hfactor] with z hz
    simpa [smul_eq_mul] using hz
  obtain ⟨r₃, hr₃, hfactorBall⟩ := Metric.mem_nhdsWithin_iff.mp hfactorSet
  let R : ℝ := min r₁ (min r₂ r₃) / 2
  have hMpos : 0 < min r₁ (min r₂ r₃) := by positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRM : R < min r₁ (min r₂ r₃) := by dsimp [R]; linarith [hMpos]
  have hR₁ : R < r₁ := lt_of_lt_of_le hRM (min_le_left _ _)
  have hR₂le : min r₁ (min r₂ r₃) ≤ r₂ :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hR₂ : R < r₂ := lt_of_lt_of_le hRM hR₂le
  have hR₃le : min r₁ (min r₂ r₃) ≤ r₃ :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hR₃ : R < r₃ := lt_of_lt_of_le hRM hR₃le
  have hball₁ (z : ℂ) (hz : z ∈ closedBall a R) : z ∈ ball a r₁ := by
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hz).trans_lt hR₁
  have hball₂ (z : ℂ) (hz : z ∈ closedBall a R) : z ∈ ball a r₂ := by
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hz).trans_lt hR₂
  have hball₃ (z : ℂ) (hz : z ∈ closedBall a R) : z ∈ ball a r₃ := by
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hz).trans_lt hR₃
  have hgClosed : AnalyticOnNhd ℂ g (closedBall a R) := by
    intro z hz
    exact hgBall z (hball₁ z hz)
  have hgnonzero : ∀ z ∈ closedBall a R, g z ≠ 0 := by
    intro z hz
    exact hnonzeroBall (hball₂ z hz)
  refine ⟨R, hRpos, g, hgClosed, hgnonzero, ?_⟩
  intro z hz hza
  have hzpunct : z ∈ ball a r₃ \ ({a} : Set ℂ) :=
    ⟨hball₃ z hz, by simpa using hza⟩
  simpa [smul_eq_mul] using hfactorBall hzpunct

/-- A local negative integer-power factor with a nowhere-zero analytic unit has the corresponding finite Laurent pole order. -/
theorem laurentPoleOrder_of_local_negative_zpow_factorization {a : ℂ} {R ρ : ℝ} {m : ℕ}
    {f g : ℂ → ℂ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo 0 R) (hm : 0 < m)
    (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (hgnonzero : ∀ z ∈ closedBall a R, g z ≠ 0)
    (hfactor : ∀ z ∈ closedBall a R, z ≠ a →
      f z = (z - a) ^ (-(m : ℤ)) * g z) :
    laurentPoleOrder f a ρ m := by
  let q : ℂ → ℂ := fun z => (z - a) ^ (-(m : ℤ)) * g z
  have hfDiff : DifferentiableOn ℂ f (openAnnulus a 0 R) := by
    intro z hz
    change 0 < ‖z - a‖ ∧ ‖z - a‖ < R at hz
    have hzball : z ∈ ball a R := by
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact hz.2
    have hzclosed : z ∈ closedBall a R := ball_subset_closedBall hzball
    have hza : z ≠ a := by
      intro hza
      subst z
      simpa using hz.1
    have hqAnalytic : AnalyticAt ℂ q z := by
      dsimp [q]
      exact ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hza)).mul
        (hg z hzclosed)
    have hSopen : IsOpen (ball a R \ ({a} : Set ℂ)) := isOpen_ball.sdiff isClosed_singleton
    have hzS : z ∈ ball a R \ ({a} : Set ℂ) := ⟨hzball, by simpa using hza⟩
    have hlocal : f =ᶠ[𝓝 z] q := by
      filter_upwards [hSopen.mem_nhds hzS] with w hw
      exact hfactor w (ball_subset_closedBall hw.1) (by simpa using hw.2)
    exact (hqAnalytic.congr hlocal.symm).differentiableAt.differentiableWithinAt
  have hnear : ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ m * f z := by
    change {z | g z = (z - a) ^ m * f z} ∈ 𝓝[≠] a
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨R, hR, ?_⟩
    intro z hz
    have hza : z ≠ a := by simpa using hz.2
    have hzclosed : z ∈ closedBall a R := ball_subset_closedBall hz.1
    have hcancel : (z - a) ^ m * (z - a) ^ (-(m : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (sub_ne_zero.mpr hza)]
      simp
    have hfac := hfactor z hzclosed hza
    calc
      g z = 1 * g z := by simp
      _ = ((z - a) ^ m * (z - a) ^ (-(m : ℤ))) * g z := by rw [hcancel]
      _ = (z - a) ^ m * ((z - a) ^ (-(m : ℤ)) * g z) := by ring
      _ = (z - a) ^ m * f z := by rw [hfac]
  have hga : AnalyticAt ℂ g a := hg a (Metric.mem_closedBall_self (le_of_lt hR))
  exact laurentPole_of_nonzero_analytic_extension hR hfDiff hρ m hm hga
    (hgnonzero a (Metric.mem_closedBall_self (le_of_lt hR))) hnear

/-- A negative meromorphic order is a finite Laurent pole after clearing its absolute multiplicity. -/
theorem exists_local_laurentPoleOrder_of_meromorphicOrderAt_lt_zero
    {a : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f a)
    (horder : meromorphicOrderAt f a < 0) :
    ∃ (R ρ : ℝ) (m : ℕ) (g : ℂ → ℂ),
      0 < R ∧ ρ ∈ Set.Ioo 0 R ∧ 0 < m ∧
      AnalyticOnNhd ℂ g (closedBall a R) ∧
      (∀ z ∈ closedBall a R, g z ≠ 0) ∧
      (∀ z ∈ closedBall a R, z ≠ a →
        f z = (z - a) ^ (-(m : ℤ)) * g z) ∧
      laurentPoleOrder f a ρ m := by
  have hfinite : meromorphicOrderAt f a ≠ ⊤ := by
    intro htop
    rw [htop] at horder
    simp at horder
  obtain ⟨R, hR, g, hg, hgnz, hfactor⟩ :=
    exists_closedBall_local_zpow_factorization_of_meromorphicOrderAt hf hfinite
  let n : ℤ := (meromorphicOrderAt f a).untop₀
  have hcoe : (n : WithTop ℤ) = meromorphicOrderAt f a := by
    simpa [n] using WithTop.coe_untop₀_of_ne_top hfinite
  have hnltTop : (n : WithTop ℤ) < 0 := by rw [hcoe]; exact horder
  have hnlt : n < 0 := WithTop.coe_lt_zero.mp hnltTop
  cases hn : n with
  | ofNat k =>
      have hnonneg : 0 ≤ n := by simp [hn]
      exact False.elim ((not_lt_of_ge hnonneg) hnlt)
  | negSucc k =>
      let m : ℕ := k + 1
      have hm : 0 < m := by dsimp [m]; exact Nat.succ_pos k
      have hpowexp : (meromorphicOrderAt f a).untop₀ = -(m : ℤ) := by
        change n = -(m : ℤ)
        rw [hn, Int.negSucc_eq]
        simp [m, Nat.cast_add]
      have hfactor' : ∀ z ∈ closedBall a R, z ≠ a →
          f z = (z - a) ^ (-(m : ℤ)) * g z := by
        intro z hz hza
        simpa [hpowexp] using hfactor z hz hza
      let ρ : ℝ := R / 2
      have hρ : ρ ∈ Set.Ioo 0 R := by
        rw [Set.mem_Ioo]
        constructor <;> dsimp [ρ] <;> linarith [hR]
      have hPole := laurentPoleOrder_of_local_negative_zpow_factorization
        hR hρ hm hg hgnz hfactor'
      exact ⟨R, ρ, m, g, hR, hρ, hm, hg, hgnz, hfactor', hPole⟩


/-- The logarithmic derivative has residue equal to the signed order in a local integer-power
factorization; positive exponents cover zeros and negative exponents cover poles. -/
theorem residue_logDeriv_of_local_zpow_factorization {a : ℂ} {R ρ : ℝ} {m : ℤ}
    {f g : ℂ → ℂ} (hρ : ρ ∈ Set.Ioo 0 R)
    (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (hgnonzero : ∀ z ∈ closedBall a R, g z ≠ 0)
    (hfactor : ∀ z ∈ closedBall a R, z ≠ a → f z = (z - a) ^ m * g z) :
    residue (logDeriv f) a ρ = (m : ℂ) := by
  have hclosed : closedBall a ρ ⊆ closedBall a R := closedBall_subset_closedBall hρ.2.le
  have hball : ball a ρ ⊆ closedBall a R := ball_subset_closedBall.trans hclosed
  have hlogG (z : ℂ) (hz : z ∈ closedBall a R) : AnalyticAt ℂ (logDeriv g) z := by
    dsimp [logDeriv]
    exact (hg.deriv z hz).div (hg z hz) (hgnonzero z hz)
  have hlogGcont : ContinuousOn (logDeriv g) (closedBall a ρ) := by
    intro z hz
    exact (hlogG z (hclosed hz)).continuousAt.continuousWithinAt
  have hlogGcircle : (∮ w in C(a, ρ), logDeriv g w) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.1.le Set.countable_empty
    · exact hlogGcont
    · intro z hz
      exact (hlogG z (hball hz.1)).differentiableAt
  have hlogFactorAt (z : ℂ) (hz : z ∈ ball a R) (hza : z ≠ a) :
      logDeriv f z = (m : ℂ) / (z - a) + logDeriv g z :=
    logDeriv_eq_of_local_zpow_factorization hg hgnonzero hfactor hz hza
  have hKernelCont : ContinuousOn (fun w : ℂ => (m : ℂ) * (w - a)⁻¹) (sphere a ρ) := by
    apply continuousOn_const.mul
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro w hw
    apply sub_ne_zero.mpr
    intro hwa
    have hwDist : dist w a = ρ := Metric.mem_sphere.mp hw
    have hwa' : w = a := by simpa using hwa
    have hzero : (0 : ℝ) = ρ := by simpa [hwa'] using hwDist
    exact (ne_of_gt hρ.1) hzero.symm
  have hLogGcontSphere : ContinuousOn (logDeriv g) (sphere a ρ) :=
    hlogGcont.mono sphere_subset_closedBall
  have hKernelCircle : CircleIntegrable (fun w : ℂ => (m : ℂ) * (w - a)⁻¹) a ρ :=
    hKernelCont.circleIntegrable hρ.1.le
  have hLogGcircleInt : CircleIntegrable (logDeriv g) a ρ :=
    hLogGcontSphere.circleIntegrable hρ.1.le
  have hLogEqCircle : (∮ w in C(a, ρ), logDeriv f w) =
      (∮ w in C(a, ρ), (m : ℂ) * (w - a)⁻¹ + logDeriv g w) := by
    apply circleIntegral.integral_congr hρ.1.le
    intro w hw
    have hwDist : dist w a = ρ := Metric.mem_sphere.mp hw
    have hwBall : w ∈ ball a R := Metric.mem_ball.mpr (by rw [hwDist]; exact hρ.2)
    have hwa : w ≠ a := by
      intro heq
      have hzero : (0 : ℝ) = ρ := by simpa [heq] using hwDist
      exact (ne_of_gt hρ.1) hzero.symm
    simpa [div_eq_mul_inv] using hlogFactorAt w hwBall hwa
  have hKernelInt : (∮ w in C(a, ρ), (w - a)⁻¹) = 2 * π * I := by
    simpa using circleIntegral.integral_sub_inv_of_mem_ball
      (c := a) (w := a) (R := ρ) (mem_ball_self hρ.1)
  have hLogInt : (∮ w in C(a, ρ), logDeriv f w) = (2 * π * I : ℂ) * (m : ℂ) := by
    calc
      (∮ w in C(a, ρ), logDeriv f w) =
          ∮ w in C(a, ρ), (m : ℂ) * (w - a)⁻¹ + logDeriv g w := hLogEqCircle
      _ = (∮ w in C(a, ρ), (m : ℂ) * (w - a)⁻¹) +
          (∮ w in C(a, ρ), logDeriv g w) := circleIntegral.integral_add hKernelCircle hLogGcircleInt
      _ = (m : ℂ) * (2 * π * I) + 0 := by
        rw [circleIntegral.integral_const_mul, hKernelInt, hlogGcircle]
      _ = (2 * π * I : ℂ) * (m : ℂ) := by ring
  have hResidue : residue (logDeriv f) a ρ =
      (2 * π * I : ℂ)⁻¹ * (∮ w in C(a, ρ), logDeriv f w) := by
    simp [residue, laurentCoefficient, logDeriv]
  calc
    residue (logDeriv f) a ρ =
        (2 * π * I : ℂ)⁻¹ * (∮ w in C(a, ρ), logDeriv f w) := hResidue
    _ = (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ) * (m : ℂ)) := by rw [hLogInt]
    _ = (m : ℂ) := by field_simp [Complex.two_pi_I_ne_zero]

/-- The logarithmic derivative is differentiable on the punctured neighborhood supplied by a local
integer-power factorization. -/
theorem differentiableOn_logDeriv_of_local_zpow_factorization {a : ℂ} {R : ℝ} {m : ℤ}
    {f g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (hgnonzero : ∀ z ∈ closedBall a R, g z ≠ 0)
    (hfactor : ∀ z ∈ closedBall a R, z ≠ a → f z = (z - a) ^ m * g z) :
    DifferentiableOn ℂ (logDeriv f) (openAnnulus a 0 R) := by
  have hlogG (z : ℂ) (hz : z ∈ closedBall a R) : AnalyticAt ℂ (logDeriv g) z := by
    dsimp [logDeriv]
    exact (hg.deriv z hz).div (hg z hz) (hgnonzero z hz)
  have hformula (z : ℂ) (hz : z ∈ openAnnulus a 0 R) :
      logDeriv f z = (m : ℂ) / (z - a) + logDeriv g z := by
    change ‖z - a‖ ∈ Set.Ioo 0 R at hz
    have hzball : z ∈ ball a R := Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.2)
    have hza : z ≠ a := by
      intro heq
      subst z
      simpa using hz.1
    exact logDeriv_eq_of_local_zpow_factorization hg hgnonzero hfactor hzball hza
  have hkernel (z : ℂ) (hz : z ∈ openAnnulus a 0 R) :
      AnalyticAt ℂ (fun w => (m : ℂ) / (w - a)) z := by
    have hza : z ≠ a := by
      intro heq
      subst z
      change ‖a - a‖ ∈ Set.Ioo 0 R at hz
      norm_num at hz
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hza)
  have hRHSdiff : DifferentiableOn ℂ
      (fun z => (m : ℂ) / (z - a) + logDeriv g z) (openAnnulus a 0 R) := by
    intro z hz
    change ‖z - a‖ ∈ Set.Ioo 0 R at hz
    have hzClosed : z ∈ closedBall a R := Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact le_of_lt hz.2)
    exact ((hkernel z hz).add (hlogG z hzClosed)).differentiableAt.differentiableWithinAt
  exact (differentiableOn_congr hformula).mpr hRHSdiff
/-- A nonzero local signed order gives a simple pole of the logarithmic derivative.
The extension after clearing one factor has value equal to that signed order. -/
theorem laurentPoleOrder_logDeriv_of_local_zpow_factorization {a : ℂ} {R ρ : ℝ} {m : ℤ}
    {f g : ℂ → ℂ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo 0 R)
    (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (hgnonzero : ∀ z ∈ closedBall a R, g z ≠ 0)
    (hfactor : ∀ z ∈ closedBall a R, z ≠ a → f z = (z - a) ^ m * g z)
    (hm : m ≠ 0) : laurentPoleOrder (logDeriv f) a ρ 1 := by
  have hlogDiff := differentiableOn_logDeriv_of_local_zpow_factorization hg hgnonzero hfactor
  let q : ℂ → ℂ := fun z => (m : ℂ) + (z - a) * logDeriv g z
  have haClosed : a ∈ closedBall a R := Metric.mem_closedBall_self (le_of_lt hR)
  have hlogGAt : AnalyticAt ℂ (logDeriv g) a := by
    dsimp [logDeriv]
    exact (hg.deriv a haClosed).div (hg a haClosed) (hgnonzero a haClosed)
  have hqAnalytic : AnalyticAt ℂ q a := by
    dsimp [q]
    exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hlogGAt)
  have hqval : q a = (m : ℂ) := by simp [q]
  have hqne : q a ≠ 0 := by
    rw [hqval]
    exact_mod_cast hm
  have hnear : ∀ᶠ z in 𝓝[≠] a, q z = (z - a) ^ 1 * logDeriv f z := by
    change {z | q z = (z - a) ^ 1 * logDeriv f z} ∈ 𝓝[≠] a
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨R, hR, ?_⟩
    intro z hz
    have hzball : z ∈ ball a R := hz.1
    have hza : z ≠ a := by simpa using hz.2
    have hformula' := logDeriv_eq_of_local_zpow_factorization hg hgnonzero hfactor hzball hza
    calc
      q z = (z - a) * ((m : ℂ) / (z - a) + logDeriv g z) := by
        dsimp [q]
        field_simp [sub_ne_zero.mpr hza]
      _ = (z - a) * logDeriv f z := by rw [← hformula']
      _ = (z - a) ^ 1 * logDeriv f z := by rw [pow_one]
  exact laurentPole_of_nonzero_analytic_extension hR hlogDiff hρ 1 (by norm_num)
    hqAnalytic hqne hnear
/-- The logarithmic-derivative contour integral is the signed sum of local zero/pole orders
weighted by winding, once all singularities in the contour neighborhood have local power factors. -/
theorem contourIntegral_logDeriv_eq_signed_orders_of_finite_local_factors {x : ℂ}
    (γ : PiecewiseC1Contour x x) (U : Set ℂ) (hUopen : IsOpen U)
    (himage : γ.image ⊆ U) (P : Finset ℂ) {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, z ∉ (P : Set ℂ) → AnalyticAt ℂ f z)
    (hfnz : ∀ z ∈ U, z ∉ (P : Set ℂ) → f z ≠ 0)
    (R ρ : ℂ → ℝ) (hR : ∀ a ∈ P, 0 < R a)
    (hρ : ∀ a ∈ P, ρ a ∈ Set.Ioo 0 (R a))
    (g : ℂ → ℂ → ℂ) (orders : ℂ → ℤ)
    (hg : ∀ a ∈ P, AnalyticOnNhd ℂ (g a) (closedBall a (R a)))
    (hgnz : ∀ a ∈ P, ∀ z ∈ closedBall a (R a), g a z ≠ 0)
    (hfactor : ∀ a ∈ P, ∀ z ∈ closedBall a (R a), z ≠ a →
      f z = (z - a) ^ (orders a) * g a z)
    (horder : ∀ a ∈ P, orders a ≠ 0)
    (hPdisj : ∀ a ∈ P, a ∉ γ.image)
    (hzero : ∀ w, w ∉ U → ∀ hw : w ∉ γ.image, windingNumber γ w hw = 0) :
    contourIntegral (logDeriv f) γ = (2 * π * I : ℂ) *
      ∑ a ∈ P.attach, (orders a.1 : ℂ) * windingNumber γ a.1 (hPdisj a.1 a.2) := by
  classical
  have hlogOff : ∀ z ∈ U, z ∉ (P : Set ℂ) → AnalyticAt ℂ (logDeriv f) z := by
    intro z hzU hzP
    dsimp [logDeriv]
    exact (hf z hzU hzP).deriv.div (hf z hzU hzP) (hfnz z hzU hzP)
  have hAnnulusDiff : ∀ a ∈ P,
      DifferentiableOn ℂ (logDeriv f) (openAnnulus a 0 (R a)) := by
    intro a ha
    exact differentiableOn_logDeriv_of_local_zpow_factorization (hg a ha) (hgnz a ha)
      (hfactor a ha)
  have hsimplePole : ∀ a ∈ P, laurentPoleOrder (logDeriv f) a (ρ a) 1 := by
    intro a ha
    exact laurentPoleOrder_logDeriv_of_local_zpow_factorization (hR a ha) (hρ a ha)
      (hg a ha) (hgnz a ha) (hfactor a ha) (horder a ha)
  have hres (a : ℂ) (ha : a ∈ P) :
      residue (logDeriv f) a (ρ a) = (orders a : ℂ) := by
    exact residue_logDeriv_of_local_zpow_factorization (hρ a ha) (hg a ha)
      (hgnz a ha) (hfactor a ha)
  have hfinite := contourIntegral_eq_laurent_residues_of_finite_poles
    γ U hUopen himage P (f := logDeriv f) hlogOff R ρ (fun _ => 1) hR hρ
    hAnnulusDiff hsimplePole hPdisj hzero
  calc
    contourIntegral (logDeriv f) γ = (2 * π * I : ℂ) *
        ∑ a ∈ P.attach, residue (logDeriv f) a.1 (ρ a.1) *
          windingNumber γ a.1 (hPdisj a.1 a.2) := hfinite
    _ = (2 * π * I : ℂ) *
        ∑ a ∈ P.attach, (orders a.1 : ℂ) * windingNumber γ a.1 (hPdisj a.1 a.2) := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [hres a.1 a.2]

/-- A meromorphic function in normal form on a preconnected set, nonzero at one point, has only finitely many zeros and poles on any compact subset. -/
theorem finite_nonzero_meromorphicOrderAt_on_compact {f : ℂ → ℂ} {U K : Set ℂ}
    (hNF : MeromorphicNFOn f U) (hU : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hfz₀ : f z₀ ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    {z : ℂ | z ∈ K ∧ meromorphicOrderAt f z ≠ 0}.Finite := by
  classical
  have horder₀ : meromorphicOrderAt f z₀ = 0 :=
    (hNF hz₀).meromorphicOrderAt_eq_zero_iff.mpr hfz₀
  have horder₀finite : meromorphicOrderAt f z₀ ≠ ⊤ := by
    simp [horder₀]
  have hfiniteOrder (z : ℂ) (hz : z ∈ U) : meromorphicOrderAt f z ≠ ⊤ :=
    hNF.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      hU hz₀ hz horder₀finite
  have hNFK : MeromorphicNFOn f K := fun z hz => hNF (hKU hz)
  have hmeroK : MeromorphicOn f K := hNFK.meromorphicOn
  have hdivisorSupportFinite : (MeromorphicOn.divisor f K).support.Finite :=
    hmeroK.divisor_support_finite_of_subset hK Set.Subset.rfl
  have hsupport : {z : ℂ | z ∈ K ∧ meromorphicOrderAt f z ≠ 0} ⊆
      (MeromorphicOn.divisor f K).support := by
    intro z hz
    change MeromorphicOn.divisor f K z ≠ 0
    intro hzero
    rw [MeromorphicOn.divisor_apply hmeroK hz.1] at hzero
    simp only [WithTop.untop₀_eq_zero] at hzero
    rcases hzero with hzero | htop
    · exact hz.2 hzero
    · exact hfiniteOrder z (hKU hz.1) htop
  exact hdivisorSupportFinite.subset hsupport

/-- On a compact thickening of an open contour region, meromorphic normal form and one nonzero value give a finite signed-order formula for the logarithmic derivative. -/
theorem contourIntegral_logDeriv_eq_signed_orders_of_compact_meromorphicNFOn
    {x : ℂ} (γ : PiecewiseC1Contour x x) {f : ℂ → ℂ}
    (U K W : Set ℂ) (hUopen : IsOpen U) (himage : γ.image ⊆ U)
    (hNF : MeromorphicNFOn f W) (hW : IsPreconnected W)
    (hK : IsCompact K) (hUK : U ⊆ K) (hKW : K ⊆ W)
    (hbase : ∃ z₀ ∈ W, f z₀ ≠ 0)
    (hboundary : ∀ z ∈ γ.image, f z ≠ 0)
    (hzero : ∀ w, w ∉ U → ∀ hw : w ∉ γ.image, windingNumber γ w hw = 0) :
    ∃ (P : Finset ℂ) (hPdisj : ∀ a ∈ P, a ∉ γ.image),
      (∀ a ∈ P, a ∈ U ∧ meromorphicOrderAt f a ≠ 0) ∧
      (∀ a ∈ U, meromorphicOrderAt f a ≠ 0 → a ∈ P) ∧
      contourIntegral (logDeriv f) γ = (2 * π * I : ℂ) *
        ∑ a ∈ P.attach, ((meromorphicOrderAt f a.1).untop₀ : ℂ) *
          windingNumber γ a.1 (hPdisj a.1 a.2) := by
  classical
  obtain ⟨z₀, hz₀, hfz₀⟩ := hbase
  have horder₀ : meromorphicOrderAt f z₀ = 0 :=
    (hNF hz₀).meromorphicOrderAt_eq_zero_iff.mpr hfz₀
  have horder₀finite : meromorphicOrderAt f z₀ ≠ ⊤ := by
    simp [horder₀]
  have hfiniteOrder (z : ℂ) (hz : z ∈ W) : meromorphicOrderAt f z ≠ ⊤ :=
    hNF.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      hW hz₀ hz horder₀finite
  have hfiniteK := finite_nonzero_meromorphicOrderAt_on_compact
    hNF hW hz₀ hfz₀ hK hKW
  let Q : Set ℂ := {z | z ∈ U ∧ meromorphicOrderAt f z ≠ 0}
  have hQfinite : Q.Finite := by
    apply hfiniteK.subset
    intro z hz
    exact ⟨hUK hz.1, hz.2⟩
  let P : Finset ℂ := hQfinite.toFinset
  have hPspec (a : ℂ) : a ∈ P ↔ a ∈ U ∧ meromorphicOrderAt f a ≠ 0 := by
    change a ∈ hQfinite.toFinset ↔ a ∈ Q
    exact hQfinite.mem_toFinset
  have hboundaryOrder (z : ℂ) (hz : z ∈ γ.image) : meromorphicOrderAt f z = 0 :=
    (hNF (hKW (hUK (himage hz)))).meromorphicOrderAt_eq_zero_iff.mpr (hboundary z hz)
  have hPdisj : ∀ a ∈ P, a ∉ γ.image := by
    intro a ha hγ
    have haOrder := (hPspec a).mp ha |>.2
    exact haOrder (hboundaryOrder a hγ)
  have horderZero (z : ℂ) (hzU : z ∈ U) (hzP : z ∉ (P : Set ℂ)) :
      meromorphicOrderAt f z = 0 := by
    by_contra hne
    exact hzP ((hPspec z).mpr ⟨hzU, hne⟩)
  have hfOff : ∀ z ∈ U, z ∉ (P : Set ℂ) → AnalyticAt ℂ f z := by
    intro z hzU hzP
    exact (hNF (hKW (hUK hzU))).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [horderZero z hzU hzP])
  have hfnzOff : ∀ z ∈ U, z ∉ (P : Set ℂ) → f z ≠ 0 := by
    intro z hzU hzP
    exact (hNF (hKW (hUK hzU))).meromorphicOrderAt_eq_zero_iff.mp
      (horderZero z hzU hzP)
  have hlocal (a : ℂ) (ha : a ∈ P) :
      ∃ R : ℝ, 0 < R ∧ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall a R) ∧
        (∀ z ∈ closedBall a R, g z ≠ 0) ∧
        (∀ z ∈ closedBall a R, z ≠ a →
          f z = (z - a) ^ (meromorphicOrderAt f a).untop₀ * g z) := by
    have haU := (hPspec a).mp ha |>.1
    have haW : a ∈ W := hKW (hUK haU)
    exact exists_closedBall_local_zpow_factorization_of_meromorphicOrderAt
      (hNF haW).meromorphicAt (hfiniteOrder a haW)
  choose R₀ hR₀ g₀ hg₀ hgnz₀ hfactor₀ using hlocal
  let R : ℂ → ℝ := fun a => if ha : a ∈ P then R₀ a ha else 1
  have hR : ∀ a ∈ P, 0 < R a := by
    intro a ha
    simpa [R, ha] using hR₀ a ha
  let g : ℂ → ℂ → ℂ := fun a z => if ha : a ∈ P then g₀ a ha z else 0
  have hg : ∀ a ∈ P, AnalyticOnNhd ℂ (g a) (closedBall a (R a)) := by
    intro a ha
    simpa [g, R, ha] using hg₀ a ha
  have hgnz : ∀ a ∈ P, ∀ z ∈ closedBall a (R a), g a z ≠ 0 := by
    intro a ha z hz
    have hz₀ : z ∈ closedBall a (R₀ a ha) := by simpa [R, ha] using hz
    simpa [g, R, ha] using hgnz₀ a ha z hz₀
  have hfactor : ∀ a ∈ P, ∀ z ∈ closedBall a (R a), z ≠ a →
      f z = (z - a) ^ (meromorphicOrderAt f a).untop₀ * g a z := by
    intro a ha z hz hza
    have hz₀ : z ∈ closedBall a (R₀ a ha) := by simpa [R, ha] using hz
    simpa [g, R, ha] using hfactor₀ a ha z hz₀ hza
  let ρ : ℂ → ℝ := fun a => R a / 2
  have hρ : ∀ a ∈ P, ρ a ∈ Set.Ioo 0 (R a) := by
    intro a ha
    rw [Set.mem_Ioo]
    constructor <;> dsimp [ρ] <;> linarith [hR a ha]
  let orders : ℂ → ℤ := fun a => (meromorphicOrderAt f a).untop₀
  have horder : ∀ a ∈ P, orders a ≠ 0 := by
    intro a ha
    have haData := (hPspec a).mp ha
    change (meromorphicOrderAt f a).untop₀ ≠ 0
    intro hzeroOrder
    have hcases : meromorphicOrderAt f a = 0 ∨ meromorphicOrderAt f a = ⊤ := by
      simpa only [WithTop.untop₀_eq_zero] using hzeroOrder
    rcases hcases with hzeroOrder | htop
    · exact haData.2 hzeroOrder
    · exact hfiniteOrder a (hKW (hUK haData.1)) htop
  refine ⟨P, hPdisj, ?_, ?_, ?_⟩
  · intro a ha
    exact (hPspec a).mp ha
  · intro a ha horderNZ
    exact (hPspec a).mpr ⟨ha, horderNZ⟩
  · exact contourIntegral_logDeriv_eq_signed_orders_of_finite_local_factors
      γ U hUopen himage P hfOff hfnzOff R ρ hR hρ g orders hg hgnz hfactor horder hPdisj hzero

/-- A strict boundary perturbation does not change the contour integral of the logarithmic derivative.
The proof uses the principal logarithm of `1 + g / f` on a neighborhood of the contour, which is
available because `‖g / f‖ < 1`; no logarithm on the interior domain is required. -/
theorem contourIntegral_logDeriv_add_eq_of_strict_boundary {x : ℂ}
    (γ : PiecewiseC1Contour x x) {U : Set ℂ} (hUopen : IsOpen U)
    (himage : γ.image ⊆ U) {f g : ℂ → ℂ}
    (hf : ∀ z ∈ U, AnalyticAt ℂ f z) (hg : ∀ z ∈ U, AnalyticAt ℂ g z)
    (hstrict : ∀ z ∈ γ.image, ‖g z‖ < ‖f z‖) :
    contourIntegral (logDeriv (fun z => f z + g z)) γ = contourIntegral (logDeriv f) γ := by
  let V : Set ℂ := {z | z ∈ U ∧ ‖g z‖ < ‖f z‖}
  let q : ℂ → ℂ := fun z => 1 + g z / f z
  have hVopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hfc : ContinuousAt f z := (hf z hz.1).continuousAt
    have hgc : ContinuousAt g z := (hg z hz.1).continuousAt
    have hdiff : ContinuousAt (fun w => ‖g w‖ - ‖f w‖) z := hgc.norm.sub hfc.norm
    have hlt : ‖g z‖ - ‖f z‖ < 0 := sub_neg.mpr hz.2
    filter_upwards [hUopen.mem_nhds hz.1, hdiff.eventually (Iio_mem_nhds hlt)] with w hwU hwlt
    exact ⟨hwU, sub_neg.mp hwlt⟩
  have himageV : γ.image ⊆ V := by
    intro z hz
    exact ⟨himage hz, hstrict z hz⟩
  have hfnz (z : ℂ) (hz : z ∈ V) : f z ≠ 0 := by
    have hpos : 0 < ‖f z‖ := lt_of_le_of_lt (norm_nonneg _) hz.2
    exact norm_pos_iff.mp hpos
  have hqArg (z : ℂ) (hz : z ∈ V) : q z ∈ Complex.slitPlane := by
    dsimp [q]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hfnz z hz))).2 hz.2
  have hqAnalytic (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ q z := by
    dsimp [q]
    exact analyticAt_const.add ((hg z hz.1).div (hf z hz.1) (hfnz z hz))
  have hqNe (z : ℂ) (hz : z ∈ V) : q z ≠ 0 := Complex.slitPlane_ne_zero (hqArg z hz)
  have hprod (z : ℂ) (hz : z ∈ V) : q z * f z = f z + g z := by
    dsimp [q]
    field_simp [hfnz z hz]
  have hsumNe (z : ℂ) (hz : z ∈ V) : f z + g z ≠ 0 := by
    intro hzero
    have hprodZero : q z * f z = 0 := by rw [hprod z hz, hzero]
    exact (mul_ne_zero (hqNe z hz) (hfnz z hz)) hprodZero
  have hlocal (z : ℂ) (hz : z ∈ V) :
      (fun w => f w + g w) =ᶠ[𝓝 z] (q * f) := by
    filter_upwards [hVopen.mem_nhds hz] with w hw
    change f w + g w = q w * f w
    exact (hprod w hw).symm
  have hlogEq (z : ℂ) (hz : z ∈ V) :
      logDeriv (fun w => f w + g w) z = logDeriv q z + logDeriv f z := by
    have hcongr : logDeriv (fun w => f w + g w) z = logDeriv (q * f) z :=
      (logDeriv_congr_nhds (hlocal z hz)).self_of_nhds
    have hmul := logDeriv_mul z (hqNe z hz) (hfnz z hz)
      (hqAnalytic z hz).differentiableAt (hf z hz.1).differentiableAt
    calc
      logDeriv (fun w => f w + g w) z = logDeriv (q * f) z := hcongr
      _ = logDeriv q z + logDeriv f z := hmul
  have hpoint (z : ℂ) (hz : z ∈ V) :
      logDeriv (fun w => f w + g w) z - logDeriv f z = logDeriv q z := by
    rw [hlogEq z hz]
    ring
  have hplusAnalytic (z : ℂ) (hz : z ∈ V) :
      AnalyticAt ℂ (fun w => f w + g w) z := (hf z hz.1).add (hg z hz.1)
  have hlogPlusAnalytic (z : ℂ) (hz : z ∈ V) :
      AnalyticAt ℂ (logDeriv (fun w => f w + g w)) z := by
    dsimp [logDeriv]
    exact (hplusAnalytic z hz).deriv.div (hplusAnalytic z hz) (hsumNe z hz)
  have hlogFAnalytic (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ (logDeriv f) z := by
    dsimp [logDeriv]
    exact (hf z hz.1).deriv.div (hf z hz.1) (hfnz z hz)
  have hlogQAnalytic (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ (logDeriv q) z := by
    dsimp [logDeriv]
    exact (hqAnalytic z hz).deriv.div (hqAnalytic z hz) (hqNe z hz)
  have hlogPlusCont : ContinuousOn (logDeriv (fun w => f w + g w)) V := by
    intro z hz
    exact (hlogPlusAnalytic z hz).continuousAt.continuousWithinAt
  have hlogFCont : ContinuousOn (logDeriv f) V := by
    intro z hz
    exact (hlogFAnalytic z hz).continuousAt.continuousWithinAt
  have hlogQCont : ContinuousOn (logDeriv q) V := by
    intro z hz
    exact (hlogQAnalytic z hz).continuousAt.continuousWithinAt
  have hprimitive (z : ℂ) (hz : z ∈ V) :
      HasDerivAt (Complex.log ∘ q) (logDeriv q z) z := by
    have hclog := (hqAnalytic z hz).differentiableAt.hasDerivAt.clog (hqArg z hz)
    simpa [Function.comp_def, logDeriv] using hclog
  have hlogQInt : contourIntegral (logDeriv q) γ = 0 :=
    contourIntegral_eq_zero_of_closed (logDeriv q) (Complex.log ∘ q) γ V
      hlogQCont himageV hprimitive
  have hdiffInt : contourIntegral
      (fun z => logDeriv (fun w => f w + g w) z - logDeriv f z) γ = 0 := by
    calc
      contourIntegral (fun z => logDeriv (fun w => f w + g w) z - logDeriv f z) γ =
          contourIntegral (logDeriv q) γ :=
        contourIntegral_congr_on_image γ _ _ (fun z hz => hpoint z (himageV hz))
      _ = 0 := hlogQInt
  have hsubInt := contourIntegral_sub_of_continuousOn
    (logDeriv (fun w => f w + g w)) (logDeriv f) γ V hlogPlusCont hlogFCont himageV
  rw [hsubInt] at hdiffInt
  exact sub_eq_zero.mp hdiffInt
/-- Strict boundary dominance preserves the winding-weighted signed divisor sum on a compactly thickened contour region. This is the log-derivative homotopy form needed before Jordan geometry turns winding weights into interior multiplicities. -/
theorem contourIntegral_logDeriv_strict_boundary_preserves_signed_order_sum
    {x : ℂ} (γ : PiecewiseC1Contour x x) {f g : ℂ → ℂ}
    (U K W : Set ℂ) (hUopen : IsOpen U) (himage : γ.image ⊆ U)
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticOnNhd ℂ g W)
    (hW : IsPreconnected W) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKW : K ⊆ W)
    (hstrict : ∀ z ∈ γ.image, ‖g z‖ < ‖f z‖)
    (hzero : ∀ w, w ∉ U → ∀ hw : w ∉ γ.image, windingNumber γ w hw = 0) :
    ∃ (P Q : Finset ℂ)
      (hPdisj : ∀ a ∈ P, a ∉ γ.image) (hQdisj : ∀ a ∈ Q, a ∉ γ.image),
      (∀ a ∈ P, a ∈ U ∧ meromorphicOrderAt f a ≠ 0) ∧
      (∀ a ∈ U, meromorphicOrderAt f a ≠ 0 → a ∈ P) ∧
      (∀ a ∈ Q, a ∈ U ∧ meromorphicOrderAt (fun z => f z + g z) a ≠ 0) ∧
      (∀ a ∈ U, meromorphicOrderAt (fun z => f z + g z) a ≠ 0 → a ∈ Q) ∧
      (∑ a ∈ P.attach, ((meromorphicOrderAt f a.1).untop₀ : ℂ) *
        windingNumber γ a.1 (hPdisj a.1 a.2)) =
      (∑ a ∈ Q.attach, ((meromorphicOrderAt (fun z => f z + g z) a.1).untop₀ : ℂ) *
        windingNumber γ a.1 (hQdisj a.1 a.2)) := by
  classical
  have hplus : AnalyticOnNhd ℂ (fun z => f z + g z) W := by
    intro z hz
    exact (hf z hz).add (hg z hz)
  have hboundaryF : ∀ z ∈ γ.image, f z ≠ 0 := by
    intro z hz
    apply norm_pos_iff.mp
    exact lt_of_le_of_lt (norm_nonneg _) (hstrict z hz)
  have hboundaryPlus : ∀ z ∈ γ.image, f z + g z ≠ 0 := by
    intro z hz hsum
    have hfeq : f z = -g z := by
      calc
        f z = (f z + g z) - g z := by ring
        _ = -g z := by rw [hsum]; ring
    have hnorm : ‖g z‖ = ‖f z‖ := by rw [hfeq, norm_neg]
    exact (ne_of_lt (hstrict z hz)) hnorm
  obtain ⟨z, hzγ⟩ := γ.nonempty_image
  have hzW : z ∈ W := hKW (hUK (himage hzγ))
  have hbaseF : ∃ z₀ ∈ W, f z₀ ≠ 0 := ⟨z, hzW, hboundaryF z hzγ⟩
  have hbasePlus : ∃ z₀ ∈ W, f z₀ + g z₀ ≠ 0 := ⟨z, hzW, hboundaryPlus z hzγ⟩
  have hformulaF := contourIntegral_logDeriv_eq_signed_orders_of_compact_meromorphicNFOn
    γ U K W hUopen himage hf.meromorphicNFOn hW hK hUK hKW hbaseF hboundaryF hzero
  have hformulaPlus := contourIntegral_logDeriv_eq_signed_orders_of_compact_meromorphicNFOn
    γ U K W hUopen himage hplus.meromorphicNFOn hW hK hUK hKW hbasePlus hboundaryPlus hzero
  rcases hformulaF with ⟨P, hPdisj, hPmem, hPcomplete, hFInt⟩
  rcases hformulaPlus with ⟨Q, hQdisj, hQmem, hQcomplete, hPlusInt⟩
  have hfU : ∀ z ∈ U, AnalyticAt ℂ f z := by
    intro z hz
    exact hf z (hKW (hUK hz))
  have hgU : ∀ z ∈ U, AnalyticAt ℂ g z := by
    intro z hz
    exact hg z (hKW (hUK hz))
  have hlogEq := contourIntegral_logDeriv_add_eq_of_strict_boundary
    γ hUopen himage hfU hgU hstrict
  let SF : ℂ := ∑ a ∈ P.attach, ((meromorphicOrderAt f a.1).untop₀ : ℂ) *
    windingNumber γ a.1 (hPdisj a.1 a.2)
  let SPlus : ℂ := ∑ a ∈ Q.attach,
    ((meromorphicOrderAt (fun z => f z + g z) a.1).untop₀ : ℂ) *
      windingNumber γ a.1 (hQdisj a.1 a.2)
  have hFInt' : contourIntegral (logDeriv f) γ = (2 * π * I : ℂ) * SF := by
    simpa [SF] using hFInt
  have hPlusInt' : contourIntegral (logDeriv (fun z => f z + g z)) γ =
      (2 * π * I : ℂ) * SPlus := by
    simpa [SPlus] using hPlusInt
  have hprod : (2 * π * I : ℂ) * SPlus = (2 * π * I : ℂ) * SF := by
    rw [← hPlusInt', ← hFInt']
    exact hlogEq
  have hsum : SF = SPlus := by
    have hc : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    calc
      SF = (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ) * SF) := by field_simp [hc]
      _ = (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ) * SPlus) := by rw [hprod.symm]
      _ = SPlus := by field_simp [hc]
  exact ⟨P, Q, hPdisj, hQdisj, hPmem, hPcomplete, hQmem, hQcomplete, hsum⟩


end ComplexHarmonicAnalysis.CauchyTheoryAndResidues
