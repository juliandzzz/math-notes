module

public import Mathlib
public meta import WebMeta
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import ComplexHarmonicAnalysis.FourierTransform



@[expose] public section

namespace ComplexHarmonicAnalysis.DistributionsAndSobolevSpaces

noncomputable section

open MeasureTheory Real LineDeriv Laplacian
open scoped _root_.FourierTransform SchwartzMap ENNReal

variable {n : ℕ}

/-- The test-function space for Schwartz probes on Euclidean `n`-space. -/
abbrev TestSpace (n : ℕ) := SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ

/-- A tempered distribution is a continuous complex-linear functional on Schwartz space.
This is Mathlib's continuous-dual model of the textbook's Schwartz-seminorm-continuous maps. -/
@[book_ref "cha-c06-def-tempered"]
abbrev TemperedDistributions (n : ℕ) :=
  _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ

/-- Every `Lᵖ` function for `p ≥ 1` acts on Schwartz probes by integration. -/
@[book_ref "cha-c06-ex-regular-dist"]
theorem lpFunctionPairing {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : TestSpace n) :
    MeasureTheory.Lp.toTemperedDistribution f φ =
      ∫ x, φ x • (f : EuclideanSpace ℝ (Fin n) → ℂ) x := by
  simp

/-- A Dirac distribution acts by point evaluation on Schwartz probes. -/
@[book_ref "cha-c06-ex-delta-nontempered"]
theorem dirac_apply (a : EuclideanSpace ℝ (Fin n)) (φ : TestSpace n) :
    _root_.TemperedDistribution.delta a φ = φ a := rfl

/-- Distributional differentiation transfers the derivative to the probe with a minus sign. -/
@[book_ref "cha-c06-def-dist-ops"]
theorem distributionalDerivative_apply
    (T : _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ)
    (v : EuclideanSpace ℝ (Fin n)) (φ : TestSpace n) :
    (∂_{v} T) φ = T (-∂_{v} φ) := by
  simp

/-- Multiplication of a distribution by a coordinate acts on the probe by multiplying it
by that coordinate. -/
@[book_ref "cha-c06-def-dist-ops"]
theorem coordinateMultiplication_apply
    (T : _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ)
    (v : EuclideanSpace ℝ (Fin n)) (φ : TestSpace n) :
    _root_.TemperedDistribution.smulLeftCLM ℂ (fun x => (inner ℝ x v : ℂ)) T φ =
      T (SchwartzMap.smulLeftCLM ℂ (fun x => (inner ℝ x v : ℂ)) φ) := by
  exact _root_.TemperedDistribution.smulLeftCLM_apply_apply _ T φ

/-- Multiplying the derivative of a point mass by its coordinate recovers the negative point mass. -/
@[book_ref "cha-c06-ex-weak-derivs"]
theorem coordinate_mul_derivative_delta_zero :
    _root_.TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
      (_root_.TemperedDistribution.derivCLM ℂ (_root_.TemperedDistribution.delta (0 : ℝ))) =
        -_root_.TemperedDistribution.delta (0 : ℝ) := by
  ext φ
  have hg : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hmul : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ =
      (fun x : ℝ => (x : ℂ) * φ x) := by
    ext x
    simp [SchwartzMap.smulLeftCLM_apply hg]
  have hderiv : deriv (fun x : ℝ => (x : ℂ) * φ x) 0 = φ 0 := by
    have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id 0).ofReal_comp
    have hφ : HasDerivAt φ (deriv φ 0) 0 := φ.hasDerivAt 0
    have hfun : (fun x : ℝ => (x : ℂ) * φ x) = (fun x : ℝ => (x : ℂ)) * φ := by
      ext x
      rfl
    rw [hfun]
    simpa only [one_mul, Complex.ofReal_zero, zero_mul, add_zero] using (hid.mul hφ).deriv
  simp [_root_.TemperedDistribution.smulLeftCLM_apply_apply,
    _root_.TemperedDistribution.derivCLM_apply_apply, hmul, hderiv]

/-- The distributional Fourier transform is defined by duality on Schwartz probes. -/
@[book_ref "cha-c06-def-dist-ft"]
theorem distributionalFourier_apply
    (T : _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ)
    (φ : TestSpace n) :
    𝓕 T φ = T (𝓕 φ) := rfl

/-- Fourier transformation exchanges directional differentiation with multiplication by
the corresponding frequency coordinate. The companion identity converts multiplication by
the physical coordinate into frequency differentiation. -/
@[book_ref "cha-c06-thm-dist-rules"]
theorem fourierDistributionalDerivative_rule
    (T : _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ)
    (v : EuclideanSpace ℝ (Fin n)) :
    𝓕 (∂_{v} T) =
        (2 * π * Complex.I) •
          _root_.TemperedDistribution.smulLeftCLM ℂ (fun ξ => (inner ℝ ξ v : ℂ)) (𝓕 T) ∧
      ∂_{v} (𝓕 T) =
        𝓕 (-(2 * π * Complex.I) •
          _root_.TemperedDistribution.smulLeftCLM ℂ (fun x => (inner ℝ x v : ℂ)) T) := by
  exact ⟨_root_.TemperedDistribution.fourier_lineDerivOp_eq T v,
    _root_.TemperedDistribution.lineDerivOp_fourier_eq T v⟩

/-- The Fourier transform of the point mass at the origin is the regular distribution
of the constant function `1` (represented by Lebesgue measure). -/
@[book_ref "cha-c06-ex-delta-ft"]
theorem fourier_delta_zero :
    𝓕 (_root_.TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin n))) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toTemperedDistribution :=
  _root_.TemperedDistribution.fourier_delta_zero

/-- Fourier transformation of the distributional Laplacian is the quadratic frequency
multiplier. -/
@[book_ref "cha-c06-ex-laplacian"]
theorem fourier_laplacian_multiplier
    (T : _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ) :
    Δ T =
      -(2 * π) ^ 2 •
        _root_.TemperedDistribution.fourierMultiplierCLM ℂ
          (fun ξ => Complex.ofReal (‖ξ‖ ^ 2)) T :=
  _root_.TemperedDistribution.laplacian_eq_fourierMultiplierCLM T

/-- In one dimension, the Fourier transform of the derivative of `δ₀` is the linear
frequency function multiplied by `2πi`. -/
@[book_ref "cha-ex-delta-derivative"]
theorem fourier_derivative_delta_zero :
    𝓕 (∂_{(1 : ℝ)} (_root_.TemperedDistribution.delta (0 : ℝ))) =
      (2 * π * Complex.I) •
        _root_.TemperedDistribution.smulLeftCLM ℂ (fun ξ : ℝ => (ξ : ℂ))
          (volume : Measure ℝ).toTemperedDistribution := by
  rw [_root_.TemperedDistribution.fourier_lineDerivOp_eq,
    _root_.TemperedDistribution.fourier_delta_zero]
  congr 2
  ext ξ
  simp

end

end ComplexHarmonicAnalysis.DistributionsAndSobolevSpaces
