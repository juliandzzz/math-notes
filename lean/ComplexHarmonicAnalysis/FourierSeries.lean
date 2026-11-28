module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace ComplexHarmonicAnalysis.FourierSeries

open MeasureTheory
open scoped ENNReal

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Circle := AddCircle (1 : ℝ)
abbrev CircleMeasure : Measure Circle := AddCircle.haarAddCircle (T := (1 : ℝ))
abbrev CircleL1 := Lp ℂ 1 CircleMeasure
abbrev CircleL2 := Lp ℂ 2 CircleMeasure

/-- The circle characters form the orthonormal trigonometric system in `L²(ℝ/ℤ)`. -/
@[book_ref "cha-c04-lem-orthogonality"]
theorem orthogonality :
    Orthonormal ℂ (fun k : ℤ => _root_.fourierLp (T := (1 : ℝ)) 2 k) := by
  exact _root_.orthonormal_fourier (T := (1 : ℝ))

/-- The `k`th Fourier coefficient of an `L¹` function on the unit circle. -/
@[book_ref "cha-c04-def-coeff-sum"]
def FourierCoefficient (f : CircleL1) (k : ℤ) : ℂ :=
  _root_.fourierCoeff (T := (1 : ℝ)) (f : Circle → ℂ) k

/-- A continuous trigonometric polynomial with frequencies bounded by `N`. -/
@[book_ref "cha-c04-def-coeff-sum"]
def TrigonometricPolynomial (p : C(Circle, ℂ)) : Prop :=
  ∃ N : ℕ, ∃ a : ℤ → ℂ,
    p = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k • _root_.fourier (T := (1 : ℝ)) k

/-- The symmetric Fourier partial sum, as a continuous trigonometric polynomial. -/
@[book_ref "cha-c04-def-coeff-sum"]
def PartialSum (f : CircleL1) (N : ℕ) : C(Circle, ℂ) :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    FourierCoefficient f k • _root_.fourier (T := (1 : ℝ)) k

/-- The Dirichlet kernel on the unit circle. -/
@[book_ref "cha-c04-def-kernels"]
def DirichletKernel (N : ℕ) : C(Circle, ℂ) :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _root_.fourier (T := (1 : ℝ)) k

/-- The Fejér kernel, the arithmetic mean of the first Dirichlet kernels. -/
@[book_ref "cha-c04-def-kernels"]
def FejerKernel (N : ℕ) : C(Circle, ℂ) :=
  ((N + 1 : ℂ)⁻¹) • ∑ j ∈ Finset.range (N + 1), DirichletKernel j

/-- The Cesàro mean of the symmetric Fourier partial sums. -/
@[book_ref "cha-c04-def-fejer-mean"]
def FejerMean (f : CircleL1) (N : ℕ) : C(Circle, ℂ) :=
  ((N + 1 : ℂ)⁻¹) • ∑ j ∈ Finset.range (N + 1), PartialSum f j

/-- Trigonometric polynomials are dense in `L²` on the unit circle. -/
@[book_ref "cha-c04-lem-density"]
theorem trigonometric_polynomials_dense :
    (Submodule.span ℂ (Set.range (fun k : ℤ => _root_.fourierLp (T := (1 : ℝ)) 2 k))).topologicalClosure = ⊤ := by
  exact _root_.span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := (2 : ℝ≥0∞)) (by norm_num)

/-- The Fourier series of an `L²` function converges in the `L²` space of the circle. -/
@[book_ref "cha-c04-thm-parseval"]
theorem fourier_expansion (f : CircleL2) :
    HasSum (fun k : ℤ => _root_.fourierCoeff (T := (1 : ℝ)) f k •
      _root_.fourierLp (T := (1 : ℝ)) 2 k) f := by
  exact _root_.hasSum_fourier_series_L2 (T := (1 : ℝ)) f

/-- Parseval's identity on the unit circle. -/
@[book_ref "cha-c04-thm-parseval"]
theorem parseval (f : CircleL2) :
    ∑' k : ℤ, ‖_root_.fourierCoeff (T := (1 : ℝ)) f k‖ ^ 2 =
      ∫ x : Circle, ‖f x‖ ^ 2 ∂CircleMeasure := by
  exact _root_.tsum_sq_fourierCoeff (T := (1 : ℝ)) f

/-- The fourth-power Basel sum, with the zero-index term included as zero. -/
@[book_ref "cha-ex-zeta4"]
theorem fourth_power_basel_sum :
    ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 = Real.pi ^ 4 / 90 := by
  exact _root_.hasSum_zeta_four.tsum_eq

end

end ComplexHarmonicAnalysis.FourierSeries
