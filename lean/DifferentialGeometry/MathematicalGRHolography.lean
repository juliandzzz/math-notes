module
public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialGeometry.MathematicalGRHolography

noncomputable section

/-- A coordinate array for a covariant two-tensor in dimension `n`. -/
abbrev CovariantTwoTensor (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The Einstein tensor, with the convention used in the GR notes. -/
def einsteinTensor {n : ℕ} (ricci metric : CovariantTwoTensor n) (scalar : ℝ) : CovariantTwoTensor n :=
  ricci - (scalar / 2) • metric

/-- For any linear metric contraction, trace reversal has trace `(1 - n / 2) R`.
The contraction hypotheses encode `tr(Ric) = R` and `tr(g) = n`. -/
@[book_ref "p9-mgr-def-einstein"]
theorem einsteinTensor_trace {n : ℕ} (contract : CovariantTwoTensor n →ₗ[ℝ] ℝ)
    (ricci metric : CovariantTwoTensor n) (scalar : ℝ)
    (hRicci : contract ricci = scalar) (hMetric : contract metric = n) :
    contract (einsteinTensor ricci metric scalar) = (1 - (n : ℝ) / 2) * scalar := by
  simp [einsteinTensor, hRicci, hMetric]
  ring

/-- In four dimensions the Einstein trace is `-R`; thus vacuum Einstein implies `R = 0`.
This deliberately does not assert the false converse `R = 0 → G = 0`. -/
@[book_ref "p9-mgr-def-einstein"]
theorem einsteinTensor_trace_four (contract : CovariantTwoTensor 4 →ₗ[ℝ] ℝ)
    (ricci metric : CovariantTwoTensor 4) (scalar : ℝ)
    (hRicci : contract ricci = scalar) (hMetric : contract metric = 4) :
    contract (einsteinTensor ricci metric scalar) = -scalar := by
  rw [einsteinTensor_trace contract ricci metric scalar hRicci hMetric]
  norm_num

/-- In dimension four, vacuum Einstein is equivalent to vacuum Ricci, not merely to `R = 0`.
Here the scalar is the metric contraction of Ricci and the metric contraction has trace four. -/
@[book_ref "p9-mgr-def-einstein"]
theorem einstein_vacuum_iff_ricci_vacuum (contract : CovariantTwoTensor 4 →ₗ[ℝ] ℝ)
    (ricci metric : CovariantTwoTensor 4) (scalar : ℝ)
    (hRicciTrace : contract ricci = scalar) (hMetricTrace : contract metric = 4) :
    einsteinTensor ricci metric scalar = 0 ↔ ricci = 0 := by
  constructor
  · intro hEinstein
    have hTrace : contract (einsteinTensor ricci metric scalar) = 0 := by
      rw [hEinstein]
      simp
    have hScalar : scalar = 0 := by
      rw [einsteinTensor_trace_four contract ricci metric scalar hRicciTrace hMetricTrace] at hTrace
      linarith
    have hTensor : ricci - (scalar / 2) • metric = 0 := by
      simpa [einsteinTensor] using hEinstein
    rw [hScalar] at hTensor
    simpa using hTensor
  · intro hRicci
    have hScalar : scalar = 0 := by
      rw [← hRicciTrace, hRicci]
      simp
    simp [einsteinTensor, hRicci, hScalar]

/-- The Schwarzschild lapse in ingoing coordinates, expressed in geometrized units. -/
def schwarzschildMetricFactor (M r : ℝ) : ℝ := 1 - 2 * M * r⁻¹

/-- The Schwarzschild horizon radius for `G_N = 1`. -/
def schwarzschildHorizonRadius (M : ℝ) : ℝ := 2 * M

/-- Surface gravity computed as half the radial derivative of the Schwarzschild lapse. -/
def schwarzschildSurfaceGravity (M : ℝ) : ℝ :=
  deriv (fun r : ℝ => schwarzschildMetricFactor M r) (schwarzschildHorizonRadius M) / 2

/-- The area of the Schwarzschild horizon sphere. -/
def schwarzschildHorizonArea (M : ℝ) : ℝ :=
  4 * Real.pi * (schwarzschildHorizonRadius M) ^ 2

/-- Differentiating the Schwarzschild lapse gives `κ = 1 / (4 M)` for positive mass. -/
@[book_ref "p9-mgr-prop-kappa"]
theorem schwarzschild_surface_gravity (M : ℝ) (hM : 0 < M) :
    schwarzschildSurfaceGravity M = 1 / (4 * M) := by
  unfold schwarzschildSurfaceGravity schwarzschildHorizonRadius schwarzschildMetricFactor
  rw [deriv_const_sub, deriv_const_mul_field, deriv_inv]
  field_simp [ne_of_gt hM]
  norm_num

/-- The horizon area is `16 π M²` for the Schwarzschild black hole with `G_N = 1`. -/
@[book_ref "p9-mgr-prop-kappa"]
theorem schwarzschild_horizon_area (M : ℝ) :
    schwarzschildHorizonArea M = 16 * Real.pi * M ^ 2 := by
  simp [schwarzschildHorizonArea, schwarzschildHorizonRadius]
  ring

/-- The Schwarzschild surface gravity and area satisfy the Smarr identity. -/
@[book_ref "p9-mgr-thm-bh-laws"]
theorem schwarzschild_smarr (M : ℝ) (hM : 0 < M) :
    M = schwarzschildSurfaceGravity M * schwarzschildHorizonArea M / (4 * Real.pi) := by
  rw [schwarzschild_surface_gravity M hM, schwarzschild_horizon_area M]
  field_simp [Real.pi_ne_zero, ne_of_gt hM]
  norm_num

/-- Kerr surface gravity inferred from the Christodoulou variables, in `G_N = 1` units. -/
def kerrSurfaceGravity (M A J : ℝ) : ℝ :=
  (1 / (4 * M)) * (1 - (8 * Real.pi * J / A) ^ 2)

/-- Kerr horizon angular velocity in terms of mass, area, and angular momentum. -/
def kerrAngularVelocity (M A J : ℝ) : ℝ := 4 * Real.pi * J / (A * M)

/-- The Christodoulou mass relation `M² = A/(16π) + 4πJ²/A` in geometrized units. -/
def christodoulouMassRelation (M A J : ℝ) : Prop :=
  M ^ 2 = A / (16 * Real.pi) + 4 * Real.pi * J ^ 2 / A

/-- The tangent equation obtained by differentiating the Christodoulou mass relation. -/
def christodoulouVariationRelation (M A J dM dA dJ : ℝ) : Prop :=
  2 * M * dM = (1 / (16 * Real.pi) - 4 * Real.pi * J ^ 2 / A ^ 2) * dA
    + (8 * Real.pi * J / A) * dJ

/-- Christodoulou mass formula implies the Kerr Smarr identity. -/
@[book_ref "p9-mgr-thm-bh-laws"]
theorem kerr_smarr_from_christodoulou (M A J : ℝ) (hM : 0 < M) (hA : 0 < A)
    (hMass : christodoulouMassRelation M A J) :
    M = kerrSurfaceGravity M A J * A / (4 * Real.pi)
      + 2 * kerrAngularVelocity M A J * J := by
  dsimp [christodoulouMassRelation] at hMass
  unfold kerrSurfaceGravity kerrAngularVelocity
  field_simp [Real.pi_ne_zero, ne_of_gt hM, ne_of_gt hA] at hMass ⊢
  nlinarith [hMass]

/-- Differentiating the Christodoulou mass relation gives the Kerr first law.
The hypothesis is its tangent equation; the theorem converts its two coefficients to `κ/(8π)` and `Ω_H`. -/
@[book_ref "p9-mgr-exer-kerr-first-law"]
theorem kerr_first_law_from_christodoulou (M A J dM dA dJ : ℝ)
    (hM : 0 < M) (hA : 0 < A)
    (hVariation : christodoulouVariationRelation M A J dM dA dJ) :
    dM = kerrSurfaceGravity M A J / (8 * Real.pi) * dA
      + kerrAngularVelocity M A J * dJ := by
  dsimp [christodoulouVariationRelation] at hVariation
  unfold kerrSurfaceGravity kerrAngularVelocity
  field_simp [Real.pi_ne_zero, ne_of_gt hM, ne_of_gt hA] at hVariation ⊢
  nlinarith [hVariation]

/-- A differentiable family satisfying the Christodoulou mass formula has the corresponding
tangent relation at every point where the horizon area is nonzero. -/
theorem christodoulou_variation_from_mass_path (mass area angularMomentum : ℝ → ℝ) (t : ℝ)
    (hMassDiff : DifferentiableAt ℝ mass t) (hAreaDiff : DifferentiableAt ℝ area t)
    (hAngularDiff : DifferentiableAt ℝ angularMomentum t) (hAreaNe : area t ≠ 0)
    (hMass : ∀ s, christodoulouMassRelation (mass s) (area s) (angularMomentum s)) :
    christodoulouVariationRelation (mass t) (area t) (angularMomentum t)
      (deriv mass t) (deriv area t) (deriv angularMomentum t) := by
  have hFormula : (fun s : ℝ => mass s ^ 2) =
      (fun s => area s / (16 * Real.pi) + 4 * Real.pi * (angularMomentum s) ^ 2 / area s) := by
    funext s
    exact hMass s
  have hMassDerivative : deriv (fun s : ℝ => mass s ^ 2) t =
      2 * mass t * deriv mass t := by
    rw [deriv_fun_pow' hMassDiff 2]
    simp [Finset.sum_range_succ]; ring
  have hAreaTermDiff : DifferentiableAt ℝ (fun s : ℝ => area s / (16 * Real.pi)) t :=
    hAreaDiff.div_const (16 * Real.pi)
  have hNumeratorDiff : DifferentiableAt ℝ (fun s : ℝ => 4 * Real.pi * (angularMomentum s) ^ 2) t :=
    (hAngularDiff.pow 2).const_mul (4 * Real.pi)
  have hRatioDiff : DifferentiableAt ℝ
      (fun s : ℝ => 4 * Real.pi * (angularMomentum s) ^ 2 / area s) t :=
    hNumeratorDiff.div hAreaDiff hAreaNe
  have hAreaDerivative : deriv (fun s : ℝ => area s / (16 * Real.pi)) t =
      deriv area t / (16 * Real.pi) := by
    rw [deriv_div_const]
  have hNumeratorDerivative : deriv (fun s : ℝ => 4 * Real.pi * (angularMomentum s) ^ 2) t =
      4 * Real.pi * (2 * angularMomentum t * deriv angularMomentum t) := by
    rw [deriv_const_mul_field, deriv_fun_pow' hAngularDiff 2]
    simp [Finset.sum_range_succ]; ring
  have hRatioDerivative : deriv
      (fun s : ℝ => 4 * Real.pi * (angularMomentum s) ^ 2 / area s) t =
      (4 * Real.pi * (2 * angularMomentum t * deriv angularMomentum t) * area t
        - (4 * Real.pi * (angularMomentum t) ^ 2) * deriv area t) / area t ^ 2 := by
    rw [deriv_fun_div hNumeratorDiff hAreaDiff hAreaNe, hNumeratorDerivative]
  have hSumDiff : DifferentiableAt ℝ
      (fun s : ℝ => area s / (16 * Real.pi)
        + 4 * Real.pi * (angularMomentum s) ^ 2 / area s) t :=
    hAreaTermDiff.add hRatioDiff
  have hRightDerivative :
      deriv (fun s : ℝ => area s / (16 * Real.pi)
        + 4 * Real.pi * (angularMomentum s) ^ 2 / area s) t =
      deriv area t / (16 * Real.pi) +
        (4 * Real.pi * (2 * angularMomentum t * deriv angularMomentum t) * area t
          - (4 * Real.pi * (angularMomentum t) ^ 2) * deriv area t) / area t ^ 2 := by
    rw [deriv_fun_add hAreaTermDiff hRatioDiff, hAreaDerivative, hRatioDerivative]
  have hDerivative := congrArg (fun f : ℝ → ℝ => deriv f t) hFormula
  rw [hMassDerivative, hRightDerivative] at hDerivative
  have hCoefficients :
      deriv area t / (16 * Real.pi) +
        (4 * Real.pi * (2 * angularMomentum t * deriv angularMomentum t) * area t
          - (4 * Real.pi * (angularMomentum t) ^ 2) * deriv area t) / area t ^ 2 =
      (1 / (16 * Real.pi) - 4 * Real.pi * (angularMomentum t) ^ 2 / area t ^ 2)
          * deriv area t + (8 * Real.pi * angularMomentum t / area t) * deriv angularMomentum t := by
    field_simp [Real.pi_ne_zero, hAreaNe]; ring
  dsimp [christodoulouVariationRelation]
  calc
    2 * mass t * deriv mass t =
        deriv area t / (16 * Real.pi) +
          (4 * Real.pi * (2 * angularMomentum t * deriv angularMomentum t) * area t
            - (4 * Real.pi * (angularMomentum t) ^ 2) * deriv area t) / area t ^ 2 := hDerivative
    _ = _ := hCoefficients

/-- Along any differentiable family obeying the Christodoulou formula, its exact first variation
is the Kerr first law. -/
@[book_ref "p9-mgr-exer-kerr-first-law"]
theorem kerr_first_law_along_christodoulou_path (mass area angularMomentum : ℝ → ℝ) (t : ℝ)
    (hMassDiff : DifferentiableAt ℝ mass t) (hAreaDiff : DifferentiableAt ℝ area t)
    (hAngularDiff : DifferentiableAt ℝ angularMomentum t) (hAreaNe : area t ≠ 0)
    (hMassPositive : 0 < mass t) (hAreaPositive : 0 < area t)
    (hMass : ∀ s, christodoulouMassRelation (mass s) (area s) (angularMomentum s)) :
    deriv mass t = kerrSurfaceGravity (mass t) (area t) (angularMomentum t)
        / (8 * Real.pi) * deriv area t
      + kerrAngularVelocity (mass t) (area t) (angularMomentum t) * deriv angularMomentum t := by
  have hVariation := christodoulou_variation_from_mass_path mass area angularMomentum t
    hMassDiff hAreaDiff hAngularDiff hAreaNe hMass
  exact kerr_first_law_from_christodoulou (mass t) (area t) (angularMomentum t)
    (deriv mass t) (deriv area t) (deriv angularMomentum t)
    hMassPositive hAreaPositive hVariation

/-- If a differentiable expansion obeys the Riccati inequality, its reciprocal
has derivative at least `1/k` wherever the expansion is nonzero. -/
@[book_ref "p9-mgr-cor-focusing"]
theorem raychaudhuri_reciprocal_derivative (theta : ℝ → ℝ) (s k : ℝ)
    (hDiff : DifferentiableAt ℝ theta s) (hNe : theta s ≠ 0)
    (hRiccati : deriv theta s ≤ -(1 / k) * theta s ^ 2) :
    1 / k ≤ deriv (fun x => (theta x)⁻¹) s := by
  rw [deriv_fun_inv'' hDiff hNe]
  have hSquare : 0 < theta s ^ 2 := sq_pos_of_ne_zero hNe
  apply (le_div_iff₀ hSquare).2
  nlinarith [hRiccati]

/-- Finite-parameter Raychaudhuri focusing: no finite differentiable expansion can stay
negative on the whole interval through `k / |theta₀|` while satisfying `theta′ ≤ -theta²/k`.
This is the precise real-valued blow-up formulation: the reciprocal would have to reach zero,
while a finite negative expansion has a strictly negative reciprocal. -/
@[book_ref "p9-mgr-cor-focusing"]
theorem raychaudhuri_finite_parameter_focusing (theta : ℝ → ℝ) (theta₀ k : ℝ)
    (hk : 0 < k) (hTheta₀ : theta₀ < 0) (hDiff : Differentiable ℝ theta)
    (hInitial : theta 0 = theta₀)
    (hNegative : ∀ s ∈ Set.Icc (0 : ℝ) (k / |theta₀|), theta s < 0)
    (hRiccati : ∀ s ∈ Set.Icc (0 : ℝ) (k / |theta₀|),
      deriv theta s ≤ -(1 / k) * theta s ^ 2) : False := by
  let T := k / |theta₀|
  let f := fun s : ℝ => (theta s)⁻¹ - s / k
  have hAbs : 0 < |theta₀| := abs_pos.mpr (ne_of_lt hTheta₀)
  have hT : 0 < T := by dsimp [T]; exact div_pos hk hAbs
  have hTdiv : T / k = -theta₀⁻¹ := by
    dsimp [T]
    rw [abs_of_neg hTheta₀]
    field_simp [ne_of_lt hTheta₀, ne_of_gt hk]
  have hThetaNe : ∀ s ∈ Set.Icc (0 : ℝ) T, theta s ≠ 0 := by
    intro s hs
    exact ne_of_lt (hNegative s (by simpa [T] using hs))
  have hRecipDiff : DifferentiableOn ℝ (fun s : ℝ => (theta s)⁻¹) (Set.Icc 0 T) :=
    hDiff.differentiableOn.inv hThetaNe
  have hLinearDiff : DifferentiableOn ℝ (fun s : ℝ => s / k) (Set.Icc 0 T) := by
    fun_prop
  have hFDiff : DifferentiableOn ℝ f (Set.Icc 0 T) := by
    dsimp [f]
    exact hRecipDiff.sub hLinearDiff
  have hFMono : MonotoneOn f (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hFDiff.continuousOn
      (hFDiff.mono interior_subset)
    intro s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := interior_subset hs
    have hRecip := raychaudhuri_reciprocal_derivative theta s k
      hDiff.differentiableAt (hThetaNe s hsIcc) (hRiccati s (by simpa [T] using hsIcc))
    have hFDeriv : deriv f s = deriv (fun x => (theta x)⁻¹) s - 1 / k := by
      change deriv (fun x : ℝ => (theta x)⁻¹ - x / k) s =
        deriv (fun x : ℝ => (theta x)⁻¹) s - 1 / k
      have hInvAt : DifferentiableAt ℝ (fun x : ℝ => (theta x)⁻¹) s :=
        (hDiff.differentiableAt).inv (hThetaNe s hsIcc)
      have hLinearAt : DifferentiableAt ℝ (fun x : ℝ => x / k) s := by fun_prop
      rw [deriv_fun_sub hInvAt hLinearAt]
      rw [deriv_div_const]
      simp
    rw [hFDeriv]
    linarith
  have hEnd := hFMono (show (0 : ℝ) ∈ Set.Icc 0 T by exact ⟨le_rfl, hT.le⟩)
    (show T ∈ Set.Icc 0 T by exact ⟨hT.le, le_rfl⟩) hT.le
  have hEndExpanded : theta₀⁻¹ ≤ (theta T)⁻¹ - T / k := by
    simpa [f, hInitial] using hEnd
  rw [hTdiv] at hEndExpanded
  have hThetaT : theta T < 0 := hNegative T (by simpa [T] using
    (show T ∈ Set.Icc (0 : ℝ) T from ⟨hT.le, le_rfl⟩))
  have hRecipT : (theta T)⁻¹ < 0 := inv_neg''.2 hThetaT
  linarith

/-- The Breitenlohner--Freedman bound is exactly the real-root criterion for the
quadratic `Δ(Δ - d) = m²L²`. -/
@[book_ref "p9-mgr-def-gkpw"]
theorem breitenlohner_freedman_real_roots_iff (d massSquared L : ℝ) :
    (∃ Δ : ℝ, Δ * (Δ - d) = massSquared * L ^ 2) ↔
      massSquared * L ^ 2 ≥ -(d ^ 2) / 4 := by
  constructor
  · rintro ⟨Δ, hΔ⟩
    have hDisc : (2 * Δ - d) ^ 2 = d ^ 2 + 4 * (massSquared * L ^ 2) := by
      nlinarith [hΔ]
    have hNonneg : 0 ≤ d ^ 2 + 4 * (massSquared * L ^ 2) := by
      rw [← hDisc]
      positivity
    nlinarith [hNonneg]
  · intro hBound
    have hDisc : 0 ≤ d ^ 2 + 4 * (massSquared * L ^ 2) := by
      nlinarith [hBound]
    refine ⟨(d + Real.sqrt (d ^ 2 + 4 * (massSquared * L ^ 2))) / 2, ?_⟩
    have hSqrt := Real.sq_sqrt hDisc
    nlinarith [hSqrt]

/-- An abstract RT variational model. `boundary` records homology class, `minimizingRegion`
is an area minimizer in that class, and the perimeter functional is nonnegative and submodular. -/
structure RTAreaModel (Bulk Boundary : Type*) where
  area : Set Bulk → ℝ
  boundary : Set Bulk → Set Boundary
  minimizingRegion : Set Boundary → Set Bulk
  area_nonnegative : ∀ U, 0 ≤ area U
  area_submodular : ∀ U V, area (U ∪ V) + area (U ∩ V) ≤ area U + area V
  boundary_union : ∀ U V, boundary (U ∪ V) = boundary U ∪ boundary V
  boundary_inter : ∀ U V, boundary (U ∩ V) = boundary U ∩ boundary V
  minimizingRegion_boundary : ∀ R, boundary (minimizingRegion R) = R
  area_minimal : ∀ R U, boundary U = R → area (minimizingRegion R) ≤ area U

/-- RT entropy, including the `1/(4 G_N)` normalization. -/
def rtEntropy {Bulk Boundary : Type*} (G : RTAreaModel Bulk Boundary)
    (NewtonConstant : ℝ) (R : Set Boundary) : ℝ :=
  G.area (G.minimizingRegion R) / (4 * NewtonConstant)

/-- Nonnegative area gives nonnegative RT entropy for positive Newton constant. -/
@[book_ref "p9-mgr-def-rt"]
theorem rtEntropy_nonnegative {Bulk Boundary : Type*} (G : RTAreaModel Bulk Boundary)
    (NewtonConstant : ℝ) (hG : 0 < NewtonConstant) (R : Set Boundary) :
    0 ≤ rtEntropy G NewtonConstant R := by
  unfold rtEntropy
  exact div_nonneg (G.area_nonnegative _) (by positivity)

/-- Minimal RT areas obey strong subadditivity by intersection/union cut-and-paste. -/
theorem rt_minimal_area_strong_subadditivity {Bulk Boundary : Type*}
    (G : RTAreaModel Bulk Boundary) (A B C : Set Boundary)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (_hBC : Disjoint B C) :
    G.area (G.minimizingRegion B) + G.area (G.minimizingRegion (A ∪ B ∪ C))
      ≤ G.area (G.minimizingRegion (A ∪ B)) + G.area (G.minimizingRegion (B ∪ C)) := by
  let U := G.minimizingRegion (A ∪ B)
  let V := G.minimizingRegion (B ∪ C)
  have hBoundaryU : G.boundary U = A ∪ B := by
    simpa [U] using G.minimizingRegion_boundary (A ∪ B)
  have hBoundaryV : G.boundary V = B ∪ C := by
    simpa [V] using G.minimizingRegion_boundary (B ∪ C)
  have hUnion : (A ∪ B) ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext x
    simp [or_assoc, or_left_comm]
  have hInter : (A ∪ B) ∩ (B ∪ C) = B := by
    ext x
    constructor
    · rintro ⟨hxAB, hxBC⟩
      rcases hxAB with hxA | hxB
      · rcases hxBC with hxB | hxC
        · exact False.elim ((Set.disjoint_left.mp hAB) hxA hxB)
        · exact False.elim ((Set.disjoint_left.mp hAC) hxA hxC)
      · exact hxB
    · intro hxB
      exact ⟨Or.inr hxB, Or.inl hxB⟩
  have hBoundaryUnion : G.boundary (U ∪ V) = A ∪ B ∪ C := by
    rw [G.boundary_union, hBoundaryU, hBoundaryV]
    exact hUnion
  have hBoundaryInter : G.boundary (U ∩ V) = B := by
    rw [G.boundary_inter, hBoundaryU, hBoundaryV]
    exact hInter
  have hMinInter := G.area_minimal B (U ∩ V) hBoundaryInter
  have hMinUnion := G.area_minimal (A ∪ B ∪ C) (U ∪ V) hBoundaryUnion
  calc
    G.area (G.minimizingRegion B) + G.area (G.minimizingRegion (A ∪ B ∪ C))
        ≤ G.area (U ∩ V) + G.area (U ∪ V) := add_le_add hMinInter hMinUnion
    _ ≤ G.area U + G.area V := by linarith [G.area_submodular U V]
    _ = G.area (G.minimizingRegion (A ∪ B)) + G.area (G.minimizingRegion (B ∪ C)) := by rfl

/-- Ryu--Takayanagi strong subadditivity follows from nonnegative submodular area and
minimality in each homology class. The theorem is stated at fixed UV cutoff. -/
@[book_ref "p9-mgr-thm-ssa"]
theorem rt_strong_subadditivity {Bulk Boundary : Type*}
    (G : RTAreaModel Bulk Boundary) (NewtonConstant : ℝ) (hG : 0 < NewtonConstant)
    (A B C : Set Boundary) (hAB : Disjoint A B) (hAC : Disjoint A C) (_hBC : Disjoint B C) :
    rtEntropy G NewtonConstant (A ∪ B) + rtEntropy G NewtonConstant (B ∪ C)
      ≥ rtEntropy G NewtonConstant B + rtEntropy G NewtonConstant (A ∪ B ∪ C) := by
  have hArea := rt_minimal_area_strong_subadditivity G A B C hAB hAC _hBC
  have hScaled := div_le_div_of_nonneg_right hArea (by positivity : 0 ≤ 4 * NewtonConstant)
  simpa [rtEntropy, add_div] using hScaled

end

end DifferentialGeometry.MathematicalGRHolography
