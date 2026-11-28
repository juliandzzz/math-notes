module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.SLESingularSPDE

open scoped BigOperators
noncomputable section

/-- The Bessel dimension associated with chordal SLE parameter `kappa`. -/
@[book_ref "p11-sle-thm-rohde-schramm"]
def besselDimension (kappa : ℝ) : ℝ := 1 + 4 / kappa

@[book_ref "p11-sle-thm-rohde-schramm"]
theorem besselDimension_at_four : besselDimension 4 = 2 := by
  norm_num [besselDimension]

@[book_ref "p11-sle-thm-rohde-schramm"]
theorem besselDimension_at_eight : besselDimension 8 = (3 : ℝ) / 2 := by
  norm_num [besselDimension]

@[book_ref "p11-sle-thm-rohde-schramm"]
theorem besselDimension_two_threshold (kappa : ℝ) (hk : kappa ≠ 0) :
    besselDimension kappa = 2 ↔ kappa = 4 := by
  unfold besselDimension
  constructor
  · intro h
    have hmul := congrArg (fun x : ℝ => x * kappa) h
    field_simp [hk] at hmul
    nlinarith
  · rintro rfl
    norm_num

/-- Beffara's trace-dimension formula, encoded as its exact real-valued expression. -/
@[book_ref "p11-sle-thm-beffara"]
def beffaraDimension (kappa : ℝ) : ℝ := min (1 + kappa / 8) 2

@[book_ref "p11-sle-thm-beffara"]
theorem beffaraDimension_at_four : beffaraDimension 4 = (3 : ℝ) / 2 := by
  norm_num [beffaraDimension]

@[book_ref "p11-sle-thm-beffara"]
theorem beffaraDimension_at_eight : beffaraDimension 8 = 2 := by
  norm_num [beffaraDimension]

@[book_ref "p11-sle-thm-beffara"]
theorem beffaraDimension_below_cap (kappa : ℝ) (hk : kappa ≤ 8) :
    beffaraDimension kappa = 1 + kappa / 8 := by
  unfold beffaraDimension
  apply min_eq_left
  have hdiv : kappa / 8 ≤ (8 : ℝ) / 8 :=
    div_le_div_of_nonneg_right hk (by norm_num)
  norm_num at hdiv
  linarith

@[book_ref "p11-sle-thm-beffara"]
theorem beffaraDimension_at_cap (kappa : ℝ) (hk : 8 ≤ kappa) :
    beffaraDimension kappa = 2 := by
  unfold beffaraDimension
  apply min_eq_right
  have hdiv : (8 : ℝ) / 8 ≤ kappa / 8 :=
    div_le_div_of_nonneg_right hk (by norm_num)
  norm_num at hdiv
  linarith

@[book_ref "p11-sle-thm-beffara"]
theorem beffaraDimension_gt_one (kappa : ℝ) (hk : 0 < kappa) :
    1 < beffaraDimension kappa := by
  unfold beffaraDimension
  apply lt_min
  · have hdiv : 0 < kappa / 8 := div_pos hk (by norm_num)
    linarith
  · norm_num

@[book_ref "p11-sle-thm-beffara"]
theorem beffaraDimension_le_two (kappa : ℝ) : beffaraDimension kappa ≤ 2 := by
  exact min_le_right _ _

/-- The SLE/CFT central charge. -/
@[book_ref "p11-sle-rem-models"]
def centralCharge (kappa : ℝ) : ℝ :=
  ((6 - kappa) * (3 * kappa - 8)) / (2 * kappa)

@[book_ref "p11-sle-thm-locality-restriction"]
def restrictionExponent (kappa : ℝ) : ℝ := (6 - kappa) / (2 * kappa)

@[book_ref "p11-sle-rem-models"]
theorem centralCharge_duality (kappa : ℝ) (hk : kappa ≠ 0) :
    centralCharge kappa = centralCharge (16 / kappa) := by
  unfold centralCharge
  have hdual : (16 : ℝ) / kappa ≠ 0 := div_ne_zero (by norm_num) hk
  field_simp [hk, hdual]
  ring

@[book_ref "p11-sle-rem-models"]
theorem centralCharge_percolation : centralCharge 6 = 0 := by
  norm_num [centralCharge]

@[book_ref "p11-sle-rem-models"]
theorem centralCharge_selfAvoidingWalk : centralCharge ((8 : ℝ) / 3) = 0 := by
  norm_num [centralCharge]

@[book_ref "p11-sle-rem-models"]
theorem centralCharge_ising : centralCharge 3 = (1 : ℝ) / 2 := by
  norm_num [centralCharge]

@[book_ref "p11-sle-rem-models"]
theorem centralCharge_gaussianFreeField : centralCharge 4 = 1 := by
  norm_num [centralCharge]

@[book_ref "p11-sle-thm-locality-restriction"]
theorem restrictionExponent_selfAvoidingWalk :
    restrictionExponent ((8 : ℝ) / 3) = (5 : ℝ) / 8 := by
  norm_num [restrictionExponent]

@[book_ref "p11-sle-thm-locality-restriction"]
theorem restrictionExponent_ising_value : restrictionExponent 3 = (1 : ℝ) / 2 := by
  norm_num [restrictionExponent]

/-- Boundary Kac weight `h_(1,2)` in the SLE parameterization. -/
@[book_ref "p11-sle-prop-virasoro-bpz"]
def virasoroKacWeight12 (kappa : ℝ) : ℝ := restrictionExponent kappa

@[book_ref "p11-sle-prop-virasoro-bpz"]
theorem virasoroKacWeight12_formula (kappa : ℝ) :
    virasoroKacWeight12 kappa = (6 - kappa) / (2 * kappa) := rfl

@[book_ref "p11-sle-prop-virasoro-bpz"]
theorem virasoroKacWeight12_is_restrictionExponent (kappa : ℝ) :
    virasoroKacWeight12 kappa = restrictionExponent kappa := rfl

/-- Scalar coefficients of `L_1 chi` and `L_2 chi` for
`chi = (L_{-2} - (kappa/4) L_{-1}^2)|h_(1,2)>`. -/
@[book_ref "p11-sle-prop-virasoro-bpz"]
theorem virasoro_level_two_null_vector (kappa : ℝ) (hk : kappa ≠ 0) :
    (3 - (kappa / 4) * (4 * virasoroKacWeight12 kappa + 2) = 0) ∧
    (4 * virasoroKacWeight12 kappa + centralCharge kappa / 2 -
      6 * (kappa / 4) * virasoroKacWeight12 kappa = 0) := by
  constructor
  · unfold virasoroKacWeight12 restrictionExponent
    field_simp [hk]
    ring
  · unfold virasoroKacWeight12 restrictionExponent centralCharge
    field_simp [hk]
    ring

/-- Parabolic homogeneous dimension for scaling `(2,1,...,1)`. -/
@[book_ref "p11-sle-def-whitenoise"]
def parabolicHomogeneousDimension (d : ℝ) : ℝ := d + 2

@[book_ref "p11-sle-def-whitenoise"]
theorem parabolicScalingDimension (d : ℝ) :
    parabolicHomogeneousDimension d = d + 2 := rfl

/-- White-noise regularity predicted by parabolic scaling. -/
@[book_ref "p11-sle-prop-wn-reg"]
def whiteNoiseRegularity (d : ℝ) : ℝ := -parabolicHomogeneousDimension d / 2

@[book_ref "p11-sle-prop-wn-reg"]
theorem whiteNoiseRegularity_formula (d : ℝ) :
    whiteNoiseRegularity d = -(d + 2) / 2 := rfl

/-- Regularity of the stochastic heat convolution `P * xi`. -/
@[book_ref "p11-sle-prop-wn-reg"]
def stochasticHeatRegularity (d : ℝ) : ℝ := 1 - d / 2

@[book_ref "p11-sle-prop-wn-reg"]
theorem stochasticHeatRegularity_formula (d : ℝ) :
    stochasticHeatRegularity d = 1 - d / 2 := rfl

@[book_ref "p11-sle-prop-wn-reg"]
theorem heatConvolution_lifts_whiteNoise_by_two (d : ℝ) :
    stochasticHeatRegularity d = whiteNoiseRegularity d + 2 := by
  unfold stochasticHeatRegularity whiteNoiseRegularity parabolicHomogeneousDimension
  ring

/-- Regularity of the cubic `Phi^4_d` term after heat smoothing. -/
@[book_ref "p11-sle-rem-breakdown"]
def phi4CubicAfterHeatRegularity (d : ℝ) : ℝ := 5 - 3 * d / 2

/-- Linear stochastic-heat regularity in spatial dimension `d`. -/
@[book_ref "p11-sle-rem-breakdown"]
def phi4LinearRegularity (d : ℝ) : ℝ := 1 - d / 2

@[book_ref "p11-sle-rem-breakdown"]
theorem phi4_subcritical_iff_dimension_lt_four (d : ℝ) :
    phi4CubicAfterHeatRegularity d > phi4LinearRegularity d ↔ d < 4 := by
  unfold phi4CubicAfterHeatRegularity phi4LinearRegularity
  constructor <;> intro h <;> linarith

@[book_ref "p11-sle-rem-breakdown"]
theorem phi4_critical_at_four :
    phi4CubicAfterHeatRegularity 4 = phi4LinearRegularity 4 := by
  norm_num [phi4CubicAfterHeatRegularity, phi4LinearRegularity]

/-- Probabilists' Hermite polynomials, parameterized by the variance. -/
@[book_ref "p11-sle-def-wick"]
def hermitePolynomial : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, x, _ => x
  | n + 2, x, c =>
      x * hermitePolynomial (n + 1) x c - (n + 1 : ℝ) * c * hermitePolynomial n x c

@[book_ref "p11-sle-def-wick"]
theorem hermitePolynomial_recurrence (n : ℕ) (x c : ℝ) :
    hermitePolynomial (n + 2) x c =
      x * hermitePolynomial (n + 1) x c - (n + 1 : ℝ) * c * hermitePolynomial n x c := rfl

@[book_ref "p11-sle-def-wick"]
theorem hermitePolynomial_two (x c : ℝ) :
    hermitePolynomial 2 x c = x ^ 2 - c := by
  simp [hermitePolynomial]
  ring

@[book_ref "p11-sle-def-wick"]
theorem hermitePolynomial_three (x c : ℝ) :
    hermitePolynomial 3 x c = x ^ 3 - 3 * c * x := by
  simp [hermitePolynomial]
  ring

/-- The cubic Wick expansion used in the Da Prato--Debussche shift. -/
@[book_ref "p11-sle-thm-dpd"]
theorem wick_cubic_shift_expansion (v z c : ℝ) :
    (v + z) ^ 3 - 3 * c * (v + z) =
      v ^ 3 + 3 * v ^ 2 * z + 3 * v * hermitePolynomial 2 z c +
        hermitePolynomial 3 z c := by
  rw [hermitePolynomial_two, hermitePolynomial_three]
  ring

/-- Scalar Gaussian moments determined by `m_(n+2) = (n+1) c m_n`. -/
def centeredGaussianMoment : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, c => (n + 1 : ℝ) * c * centeredGaussianMoment n c

def gaussianHermiteMeanTwo (c : ℝ) : ℝ :=
  centeredGaussianMoment 2 c - c * centeredGaussianMoment 0 c

def gaussianHermiteMeanThree (c : ℝ) : ℝ :=
  centeredGaussianMoment 3 c - 3 * c * centeredGaussianMoment 1 c

def gaussianHermiteSelfInnerTwo (c : ℝ) : ℝ :=
  centeredGaussianMoment 4 c - 2 * c * centeredGaussianMoment 2 c +
    c ^ 2 * centeredGaussianMoment 0 c

def gaussianHermiteSelfInnerThree (c : ℝ) : ℝ :=
  centeredGaussianMoment 6 c - 6 * c * centeredGaussianMoment 4 c +
    9 * c ^ 2 * centeredGaussianMoment 2 c

@[book_ref "p11-sle-prop-wick-2d"]
theorem gaussianHermiteExpectationIdentities (c : ℝ) :
    gaussianHermiteMeanTwo c = 0 ∧
    gaussianHermiteMeanThree c = 0 ∧
    gaussianHermiteSelfInnerTwo c = 2 * c ^ 2 ∧
    gaussianHermiteSelfInnerThree c = 6 * c ^ 3 := by
  constructor
  · simp [gaussianHermiteMeanTwo, centeredGaussianMoment]
  constructor
  · simp [gaussianHermiteMeanThree, centeredGaussianMoment]
  constructor
  · simp [gaussianHermiteSelfInnerTwo, centeredGaussianMoment] <;> ring
  · simp [gaussianHermiteSelfInnerThree, centeredGaussianMoment] <;> ring

/-- Logarithmic spatial derivatives, which equal derivatives of `log z`
for positive differentiable `z`. -/
def coleHopfSpatialFirst (z_x z : ℝ) : ℝ := z_x / z

def coleHopfSpatialSecond (z_xx z_x z : ℝ) : ℝ :=
  z_xx / z - (z_x / z) ^ 2

def coleHopfItoDrift (z_t bracket z : ℝ) : ℝ :=
  z_t / z - bracket / (2 * z ^ 2)

@[book_ref "p11-sle-prop-cole-hopf"]
theorem coleHopf_heat_equation_transformation
    (z z_x z_xx z_t q : ℝ) (hz : 0 < z)
    (hheat : z_t = z_xx + q * z) :
    z_t / z = coleHopfSpatialSecond z_xx z_x z +
      (coleHopfSpatialFirst z_x z) ^ 2 + q := by
  unfold coleHopfSpatialSecond coleHopfSpatialFirst
  rw [hheat]
  field_simp [ne_of_gt hz]
  ring

@[book_ref "p11-sle-prop-cole-hopf"]
theorem coleHopf_ito_counterterm_transformation
    (z z_x z_xx z_t q c bracket : ℝ) (hz : 0 < z)
    (hheat : z_t = z_xx + q * z)
    (hbracket : bracket = z ^ 2 * c) :
    coleHopfItoDrift z_t bracket z =
      coleHopfSpatialSecond z_xx z_x z +
        (coleHopfSpatialFirst z_x z) ^ 2 + q - c / 2 := by
  unfold coleHopfItoDrift coleHopfSpatialSecond coleHopfSpatialFirst
  rw [hheat, hbracket]
  field_simp [ne_of_gt hz]
  ring

end

end ProbabilityStatistics.SLESingularSPDE
