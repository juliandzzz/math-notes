module

public import Mathlib
public meta import WebMeta
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier



@[expose] public section

namespace ComplexHarmonicAnalysis.FourierTransform

noncomputable section

open Filter MeasureTheory
open scoped _root_.FourierTransform RealInnerProductSpace ComplexInnerProductSpace Convolution Topology
open LineDeriv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-!
# Fourier transform

This module records the Fourier transform using Mathlib's integral and Schwartz-space
constructions. Statements not developed by the local Mathlib APIs are intentionally left
as honest gaps rather than replaced by weaker proxy theorems.
-/

/-- The Fourier transform of an `L¹` function, as a bounded continuous function.
Its values are the integral with the `2π` normalization used in the notes. -/
@[book_ref "cha-c05-def-ft"]
noncomputable def fourierTransformL1 (f : Lp (α := V) ℂ 1) : BoundedContinuousFunction V ℂ :=
  Real.Lp.fourierTransform f

/-- The defining integral of the `L¹` Fourier transform. -/
@[book_ref "cha-c05-def-ft"]
theorem fourierTransformL1_apply (f : Lp (α := V) ℂ 1) (ξ : V) :
    fourierTransformL1 f ξ = ∫ x, 𝐞 (-⟪x, ξ⟫) • (f : V → ℂ) x := by
  rw [fourierTransformL1, Real.Lp.fourierTransform_apply, Real.fourier_eq]

/-- The inverse Fourier integral on `L¹`, using the opposite phase sign. -/
@[book_ref "cha-c05-def-ft"]
def inverseFourierTransformL1 (f : Lp (α := V) ℂ 1) : V → ℂ :=
  𝓕⁻ (f : V → ℂ)

/-- The inverse-transform definition has the positive phase in the textbook. -/
@[book_ref "cha-c05-def-ft"]
theorem inverseFourierTransformL1_apply (f : Lp (α := V) ℂ 1) (x : V) :
    inverseFourierTransformL1 f x = ∫ ξ, 𝐞 ⟪ξ, x⟫ • (f : V → ℂ) ξ := by
  rw [inverseFourierTransformL1, Real.fourierInv_eq]

/-- The pointwise Fourier transform is bounded by the `L¹` norm.
This is the boundedness part of the stated bounded-and-uniformly-continuous lemma. -/
@[book_ref "cha-c05-lem-bounded-cont"]
theorem norm_fourier_le_integral_norm (f : V → ℂ) (_hf : Integrable f) (ξ : V) :
    ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  exact Real.norm_fourier_le_integral_norm f ξ

/-- The Fourier transform of an integrable function is continuous and vanishes at infinity. -/
@[book_ref "cha-c05-thm-riemann-lebesgue"]
theorem riemann_lebesgue (f : V → ℂ) (hf : Integrable f) :
    Continuous (𝓕 f) ∧ Tendsto (𝓕 f) (cocompact V) (𝓝 0) := by
  constructor
  · have h := VectorFourier.fourierIntegral_continuous
      (L := innerₗ V) Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    convert h using 1
  · convert tendsto_integral_exp_inner_smul_cocompact f using 1
    ext ξ
    exact Real.fourier_eq f ξ

/-- The convolution theorem for two `L¹` functions. -/
@[book_ref "cha-c05-lem-algebra"]
theorem fourier_convolution (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ = 𝓕 f ξ * 𝓕 g ξ :=
  Real.fourier_mul_convolution_eq hf hg ξ

/-- The Fubini multiplication identity for arbitrary integrable functions. -/
@[book_ref "cha-c05-lem-fubini-pairing"]
theorem fubini_fourier_pairing (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) :
    ∫ ξ, (𝓕 f ξ) * g ξ = ∫ x, f x * (𝓕 g x) := by
  simpa [Real.fourier_eq, VectorFourier.fourierIntegral] using
    (VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (M := ContinuousLinearMap.mul ℂ ℂ) (e := 𝐞) (μ := volume) (ν := volume)
      (L := innerₗ V) Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg)

/-- The textbook rescaling of a kernel on `ℝⁿ`. -/
@[book_ref "cha-c05-def-approx-id"]
def rescaledKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((ε ^ n)⁻¹ : ℝ) • φ (ε⁻¹ • x)

/-- A unit-mass integrable kernel whose rescalings concentrate at the origin.
This is the approximate-identity condition stated in the chapter. -/
@[book_ref "cha-c05-def-approx-id"]
def IsApproximateIdentity {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  Integrable φ ∧ (∫ x, φ x = 1) ∧
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanSpace ℝ (Fin n) | δ < ‖x‖},
        ‖rescaledKernel φ ε x‖) (𝓝[>] 0) (𝓝 0)

/-- Mathlib's `SchwartzMap` is the Schwartz space of smooth rapidly decreasing functions. -/
@[book_ref "cha-c05-def-schwartz"]
abbrev SchwartzSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  SchwartzMap V ℂ

/-- The Fourier transform acts continuously on the Schwartz space, hence preserves it. -/
@[book_ref "cha-c05-prop-schwartz-invariance"]
theorem fourier_continuous_on_schwartz :
    Continuous (SchwartzMap.fourierTransformCLM ℂ : SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ) := by
  exact (SchwartzMap.fourierTransformCLM ℂ).continuous

/-- Fourier transformation exchanges a directional derivative for multiplication by frequency.
Taking `v` to be a coordinate vector gives the chapter's derivative exercise. -/
@[book_ref "cha-c05-prop-schwartz-invariance" "cha-ex-deriv"]
theorem fourier_line_derivative (f : SchwartzMap V ℂ) (v : V) :
    𝓕 (∂_{v} f) = (2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (𝓕 f) :=
  SchwartzMap.fourier_lineDerivOp_eq f v

/-- Fourier inversion on Schwartz functions, in both composition orders. -/
@[book_ref "cha-c05-thm-inversion"]
theorem fourier_inversion_schwartz (f : SchwartzMap V ℂ) :
    𝓕⁻ (𝓕 f) = f ∧ 𝓕 (𝓕⁻ f) = f := by
  exact ⟨FourierTransform.fourierInv_fourier_eq f, FourierTransform.fourier_fourierInv_eq f⟩

/-- Plancherel's identity on Schwartz functions.
Mathlib's complex inner product is conjugate-linear in its first argument; reversing the two
arguments gives the chapter's `f * conj g` convention. -/
@[book_ref "cha-c05-thm-plancherel-schwartz"]
theorem plancherel_schwartz (f g : SchwartzMap V ℂ) :
    ∫ ξ, inner ℂ (𝓕 g ξ) (𝓕 f ξ) = ∫ x, inner ℂ (g x) (f x) :=
  SchwartzMap.integral_inner_fourier_fourier g f

/-- The Schwartz Fourier transform preserves the `L²` norm. -/
@[book_ref "cha-c05-thm-plancherel-schwartz"]
theorem fourier_schwartz_L2_norm (f : SchwartzMap V ℂ) :
    ‖(𝓕 f).toLp 2‖ = ‖f.toLp 2‖ :=
  SchwartzMap.norm_fourier_toL2_eq f

/-- Schwartz functions are dense in `L²`, the density consequence stated in the chapter. -/
@[book_ref "cha-c05-l2-density"]
theorem schwartz_dense_L2 :
    DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure V)) := by
  exact SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := V) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top

/-- The `L²` Fourier transform as a complex-linear isometric equivalence. -/
@[book_ref "cha-c05-thm-plancherel-l2"]
noncomputable def fourierTransformL2 : Lp (α := V) ℂ 2 ≃ₗᵢ[ℂ] Lp (α := V) ℂ 2 :=
  Lp.fourierTransformₗᵢ V ℂ

/-- The `L²` Fourier transform preserves the norm. -/
@[book_ref "cha-c05-thm-plancherel-l2"]
theorem fourier_L2_norm (f : Lp (α := V) ℂ 2) : ‖𝓕 f‖ = ‖f‖ :=
  Lp.norm_fourier_eq f

/-- The `L²` Fourier transform preserves the inner product. -/
@[book_ref "cha-c05-thm-plancherel-l2"]
theorem fourier_L2_inner (f g : Lp (α := V) ℂ 2) :
    inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g :=
  Lp.inner_fourier_eq f g

/-- The `L²` extension agrees with Fourier transformation on Schwartz functions. -/
@[book_ref "cha-c05-thm-plancherel-l2"]
theorem fourier_L2_agrees_on_schwartz (f : SchwartzMap V ℂ) :
    𝓕 (f.toLp 2) = (𝓕 f).toLp 2 :=
  SchwartzMap.toLp_fourier_eq f

/-- The standard Gaussian is a fixed point of the Euclidean Fourier transform. -/
@[book_ref "cha-c05-ex-gaussian"]
theorem gaussian_fixed_point (ξ : V) :
    𝓕 (fun x : V => Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ =
      Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  have hπ : 0 < (Real.pi : ℂ).re := by exact_mod_cast Real.pi_pos
  calc
    𝓕 (fun x : V => Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ =
        ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi : ℂ)) := by
      simpa using (fourier_gaussian_innerProductSpace (V := V) (b := (Real.pi : ℂ)) hπ ξ)
    _ = Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
      have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpow : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) = 1 := by
        simp [hne]
      rw [hpow]
      field_simp [hne]

/-- Gaussian scaling, in the dimension-dependent form of the explicit Gaussian formula. -/
@[book_ref "cha-ex-gaussian-scale"]
theorem gaussian_scaling (a : ℝ) (ha : 0 < a) (ξ : V) :
    𝓕 (fun x : V => Complex.exp (-((Real.pi : ℂ) * (a : ℂ)) * (‖x‖ : ℂ) ^ 2)) ξ =
      ((Real.pi : ℂ) / ((Real.pi : ℂ) * (a : ℂ))) ^ (Module.finrank ℝ V / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 /
          ((Real.pi : ℂ) * (a : ℂ))) := by
  have hb : 0 < ((Real.pi : ℂ) * (a : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos Real.pi_pos ha
  simpa only [mul_assoc] using
    (fourier_gaussian_innerProductSpace (V := V)
      (b := (Real.pi : ℂ) * (a : ℂ)) hb ξ)

end

end ComplexHarmonicAnalysis.FourierTransform
