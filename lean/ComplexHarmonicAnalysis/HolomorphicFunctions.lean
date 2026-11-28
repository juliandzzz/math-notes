module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
public import Mathlib
public meta import WebMeta




@[expose]
public section

/-!
# Complex and harmonic analysis

Small checked companions to the standalone analysis notes. The first declaration
formalizes a polynomial derivative; the second is the finite geometric-sum
identity underlying orthogonality of distinct characters on a finite cyclic group.
Neither declaration formalizes the surrounding analytic contour or convergence
arguments.
-/

namespace ComplexHarmonicAnalysis.HolomorphicFunctions

-- BEGIN: cha-complex-derivative
/-- The complex derivative of a quadratic polynomial is its formal derivative. -/
theorem quadratic_derivative (c z : ℂ) :
    HasDerivAt (fun w : ℂ => w ^ 2 + c) (2 * z) z := by
  simpa using (hasDerivAt_pow 2 z).add_const c
-- END: cha-complex-derivative

-- BEGIN: cha-geometric-sum
private theorem geom_sum_mul_one_sub (z : ℂ) (n : ℕ) :
    (1 - z) * (∑ k ∈ Finset.range n, z ^ k) = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      (1 - z) * ((∑ k ∈ Finset.range n, z ^ k) + z ^ n) =
          (1 - z) * (∑ k ∈ Finset.range n, z ^ k) + (1 - z) * z ^ n := by ring
      _ = (1 - z ^ n) + (z ^ n - z ^ (n + 1)) := by rw [ih]; ring
      _ = 1 - z ^ (n + 1) := by ring

/-- A nontrivial root of unity has vanishing geometric sum. -/
theorem geometric_sum_vanishes (z : ℂ) (n : ℕ)
    (hz : z ≠ 1) (hn : z ^ n = 1) :
    ∑ k ∈ Finset.range n, z ^ k = 0 := by
  have hmul := geom_sum_mul_one_sub z n
  simp [hn] at hmul
  have hfactor : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  exact hmul.resolve_left hfactor
-- END: cha-geometric-sum

end ComplexHarmonicAnalysis.HolomorphicFunctions



@[expose] public section

namespace ComplexHarmonicAnalysis.HolomorphicFunctions

open Filter Set
open scoped Topology

/-- Existence of the complex difference-quotient derivative at a point. -/
@[book_ref "cha-c01-def-holomorphic"]
def ComplexDifferentiableAt (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ f' : ℂ, HasDerivAt f f' z

/-- Holomorphicity on a set means complex differentiability at every point of it. -/
@[book_ref "cha-c01-def-holomorphic"]
def HolomorphicOn (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsOpen U ∧ ∀ z ∈ U, ComplexDifferentiableAt f z

/-- Holomorphicity at a point means holomorphicity on a disk neighborhood. -/
@[book_ref "cha-c01-def-holomorphic"]
def HolomorphicAt (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ U ∧ HolomorphicOn (Metric.ball z r) f

/-- Entire functions are holomorphic on the whole complex plane. -/
@[book_ref "cha-c01-def-holomorphic"]
def Entire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f

/-- A domain is a connected open subset of the complex plane. -/
@[book_ref "cha-c01-def-holomorphic"]
def Domain (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U

/-- The real and imaginary coordinate partials of a real-Fréchet-differentiable complex map.
They are obtained by applying its real Fréchet derivative to the coordinate directions `1` and `I`. -/
noncomputable def partialXRe (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ f z 1).re

noncomputable def partialXIm (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ f z 1).im

noncomputable def partialYRe (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ f z Complex.I).re

noncomputable def partialYIm (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ f z Complex.I).im

/-- The Wirtinger derivative with respect to `z` for a real-differentiable map. -/
@[book_ref "cha-c01-def-wirtinger"]
noncomputable def wirtingerZ (f : ℂ → ℂ) (z : ℂ)
    (_hf : DifferentiableAt ℝ f z) : ℂ :=
  (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- The Wirtinger derivative with respect to `conj z` for a real-differentiable map. -/
@[book_ref "cha-c01-def-wirtinger"]
noncomputable def wirtingerConj (f : ℂ → ℂ) (z : ℂ)
    (_hf : DifferentiableAt ℝ f z) : ℂ :=
  (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

/-- The Cauchy–Riemann criterion at a point, expressed using the real Fréchet derivative.
The four coordinates of that derivative are exactly the real and imaginary coordinate partials. -/
@[book_ref "cha-c01-thm-cr"]
theorem cauchyRiemann_criterion (f : ℂ → ℂ) (z : ℂ) :
    DifferentiableAt ℂ f z ↔
      DifferentiableAt ℝ f z ∧
        partialXRe f z = partialYIm f z ∧
        partialYRe f z = -partialXIm f z := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  constructor
  · rintro ⟨hd, hA⟩
    refine ⟨hd, ?_, ?_⟩
    · have h := congrArg Complex.im hA
      simpa [partialXRe, partialYIm, Complex.mul_re, Complex.mul_im] using h.symm
    · have h := congrArg Complex.re hA
      simpa [partialYRe, partialXIm, Complex.mul_re, Complex.mul_im] using h
  · rintro ⟨hd, h₁, h₂⟩
    refine ⟨hd, ?_⟩
    apply Complex.ext
    · simpa [partialYRe, partialXIm, Complex.mul_re, Complex.mul_im] using h₂
    · simpa [partialXRe, partialYIm, Complex.mul_re, Complex.mul_im] using h₁.symm

/-- Under the Cauchy–Riemann equations, the complex derivative is `u_x + i v_x`. -/
@[book_ref "cha-c01-thm-cr"]
theorem cauchyRiemann_derivative (f : ℂ → ℂ) (z : ℂ)
    (hd : DifferentiableAt ℝ f z)
    (h₁ : partialXRe f z = partialYIm f z)
    (h₂ : partialYRe f z = -partialXIm f z) :
    HasDerivAt f ((partialXRe f z : ℂ) + Complex.I * (partialXIm f z : ℂ)) z := by
  have hlinear : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
    apply Complex.ext
    · simpa [partialYRe, partialXIm, Complex.mul_re, Complex.mul_im] using h₂
    · simpa [partialXRe, partialYIm, Complex.mul_re, Complex.mul_im] using h₁.symm
  have hvalue : fderiv ℝ f z 1 = (partialXRe f z : ℂ) + Complex.I * (partialXIm f z : ℂ) := by
    apply Complex.ext <;> simp [partialXRe, partialXIm]
  rw [← hvalue]
  exact complexOfReal_hasDerivAt hd hlinear

/-- Complex differentiability at a point implies continuity there. -/
@[book_ref "cha-c01-prop-diff-cont"]
theorem complexDifferentiability_implies_continuity {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' z) : ContinuousAt f z := hf.continuousAt

/-- The complex derivative of the square and of every affine map. -/
@[book_ref "cha-c01-ex-first-maps"]
theorem quadratic_and_affine_derivatives (a b z : ℂ) :
    HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z ∧
    HasDerivAt (fun w : ℂ => a * w + b) a z := by
  constructor
  · simpa using (hasDerivAt_pow 2 z).add_const (0 : ℂ)
  · simpa using ((hasDerivAt_id z).const_mul a).add_const b

/-- Complex conjugation is not complex differentiable at any point. -/
@[book_ref "cha-c01-ex-first-maps"]
theorem conjugation_nowhere_complex_differentiable (z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w : ℂ => star w) z := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  rintro ⟨_, hcr⟩
  have hfun : (fun w : ℂ => star w) = (Complex.conjCLE : ℂ → ℂ) := by
    funext w
    simp
  have hconj : fderiv ℝ (fun w : ℂ => star w) z = Complex.conjCLE := by
    rw [hfun]
    exact Complex.conjCLE.fderiv
  rw [hconj] at hcr
  have him := congrArg Complex.im hcr
  norm_num at him

/-- The squared-modulus function `z ↦ z * conj z`. -/
noncomputable def squaredModulus (z : ℂ) : ℂ := z * star z

/-- Its real Fréchet partial derivatives, written in complex coordinates. -/
theorem squared_modulus_real_partials (z : ℂ) :
    partialXRe squaredModulus z = 2 * z.re ∧
    partialXIm squaredModulus z = 0 ∧
    partialYRe squaredModulus z = 2 * z.im ∧
    partialYIm squaredModulus z = 0 := by
  have hId : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_id
  have hConj : DifferentiableAt ℝ (fun w : ℂ => star w) z :=
    Complex.differentiable_conj.differentiableAt
  have hConjFun : (fun w : ℂ => star w) = (Complex.conjCLE : ℂ → ℂ) := by
    funext w
    simp
  have hConjDeriv : fderiv ℝ (fun w : ℂ => star w) z = Complex.conjCLE := by
    rw [hConjFun]
    exact Complex.conjCLE.fderiv
  have hfd : fderiv ℝ squaredModulus z =
      z • Complex.conjCLE + star z • (ContinuousLinearMap.id ℝ ℂ) := by
    change fderiv ℝ (fun w : ℂ => w * star w) z = _
    rw [fderiv_fun_mul hId hConj]
    rw [hConjDeriv]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (fderiv ℝ squaredModulus z 1).re = _
    rw [hfd]
    simp
    ring
  · change (fderiv ℝ squaredModulus z 1).im = _
    rw [hfd]
    simp
  · change (fderiv ℝ squaredModulus z Complex.I).re = _
    rw [hfd]
    simp
    ring
  · change (fderiv ℝ squaredModulus z Complex.I).im = _
    rw [hfd]
    simp

/-- The squared modulus is complex differentiable exactly at the origin. -/
@[book_ref "cha-c01-ex-pointwise-only"]
theorem squared_modulus_differentiable_iff (z : ℂ) :
    DifferentiableAt ℂ squaredModulus z ↔ z = 0 := by
  rw [cauchyRiemann_criterion]
  constructor
  · rintro ⟨_, hcrx, hcry⟩
    rcases squared_modulus_real_partials z with ⟨hxr, hxi, hyr, hyi⟩
    have hx : z.re = 0 := by rw [hxr, hyi] at hcrx; nlinarith
    have hy : z.im = 0 := by rw [hyr, hxi] at hcry; nlinarith
    apply Complex.ext
    · simpa using hx
    · simpa using hy
  · intro hz
    subst z
    have hd : DifferentiableAt ℝ squaredModulus 0 := by
      change DifferentiableAt ℝ (fun w : ℂ => w * star w) 0
      fun_prop
    rcases squared_modulus_real_partials 0 with ⟨hxr, hxi, hyr, hyi⟩
    refine ⟨hd, ?_, ?_⟩
    · rw [hxr, hyi]
      norm_num
    · rw [hyr, hxi]
      norm_num

/-- The squared modulus has complex derivative zero at the origin. -/
@[book_ref "cha-c01-ex-first-maps"]
theorem squared_modulus_derivative_at_zero : HasDerivAt squaredModulus 0 0 := by
  have hdiff : DifferentiableAt ℂ squaredModulus 0 :=
    (squared_modulus_differentiable_iff 0).2 rfl
  have hcr := (cauchyRiemann_criterion squaredModulus 0).mp hdiff |>.2
  have hparts := squared_modulus_real_partials 0
  have hvalue : (partialXRe squaredModulus 0 : ℂ) +
      Complex.I * (partialXIm squaredModulus 0 : ℂ) = 0 := by
    rw [hparts.1, hparts.2.1]
    norm_num
  simpa [hvalue] using
    cauchyRiemann_derivative squaredModulus 0 hdiff.real_of_complex hcr.1 hcr.2

/-- Multiplication by `I` is the rotation-scaling example with derivative `I`. -/
@[book_ref "cha-c01-ex-jacobians"]
theorem multiplication_by_i_has_derivative (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I z := by
  simpa using (hasDerivAt_id z).const_mul Complex.I

/-- The determinant of the real Jacobian of a complex map, in coordinate-partial form. -/
@[book_ref "cha-c01-rem-geometry"]
noncomputable def realJacobianDeterminant (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  partialXRe f z * partialYIm f z - partialYRe f z * partialXIm f z

/-- A holomorphic differential scales lengths and has positive Jacobian determinant when nonzero. -/
@[book_ref "cha-c01-rem-geometry"]
theorem holomorphic_differential_geometry (f : ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableAt ℂ f z) :
    (∀ h : ℂ, ‖(deriv f z) * h‖ = ‖deriv f z‖ * ‖h‖) ∧
    realJacobianDeterminant f z = (partialXRe f z) ^ 2 + (partialXIm f z) ^ 2 ∧
    (deriv f z ≠ 0 → 0 < realJacobianDeterminant f z) := by
  have hcr := (cauchyRiemann_criterion f z).mp hf |>.2
  have hderiv := cauchyRiemann_derivative f z hf.real_of_complex hcr.1 hcr.2
  have hval : deriv f z = (partialXRe f z : ℂ) + Complex.I * (partialXIm f z : ℂ) :=
    hderiv.deriv
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [norm_mul]
  · simp [realJacobianDeterminant, hcr.1, hcr.2]
    ring
  · intro hne
    have hnot : ¬ (partialXRe f z = 0 ∧ partialXIm f z = 0) := by
      intro hzero
      have hzeroDeriv : deriv f z = 0 := by
        simpa [hzero.1, hzero.2] using hval
      exact hne hzeroDeriv
    rw [show realJacobianDeterminant f z = (partialXRe f z) ^ 2 + (partialXIm f z) ^ 2 by
      simp [realJacobianDeterminant, hcr.1, hcr.2]
      ring]
    by_cases hx : partialXRe f z = 0
    · have hy : partialXIm f z ≠ 0 := by
        intro hy
        exact hnot ⟨hx, hy⟩
      have hpos := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg (partialXRe f z)]
    · have hpos := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg (partialXIm f z)]

/-- The holomorphic polynomial `z^2` satisfies Cauchy–Riemann and has derivative `2z`. -/
@[book_ref "cha-ex-cr"]
theorem harmonic_polynomial_cauchyRiemann :
    ∀ z : ℂ,
      HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z ∧
        partialXRe (fun w : ℂ => w ^ 2) z = partialYIm (fun w : ℂ => w ^ 2) z ∧
        partialYRe (fun w : ℂ => w ^ 2) z = -partialXIm (fun w : ℂ => w ^ 2) z := by
  intro z
  have hderiv : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (0 : ℂ)
  have hcr := (cauchyRiemann_criterion (fun w : ℂ => w ^ 2) z).mp hderiv.differentiableAt
  exact ⟨hderiv, hcr.2.1, hcr.2.2⟩

/-- The complex-linear maps of `ℂ` are precisely the real-linear maps commuting with multiplication by `I`. -/
@[book_ref "cha-c01-lem-c-linear"]
theorem realLinear_complexLinear_criterion (A : ℂ →ₗ[ℝ] ℂ) :
    A Complex.I = Complex.I * A 1 ↔ ∃ c : ℂ, ∀ h : ℂ, A h = c * h := by
  constructor
  · intro hI
    let B : ℂ →ₗ[ℂ] ℂ := A.complexOfReal (by simpa [smul_eq_mul] using hI)
    refine ⟨B 1, ?_⟩
    intro h
    have hB : B h = h • B 1 := by
      simpa [smul_eq_mul] using (map_smul B h (1 : ℂ))
    simpa [B, LinearMap.coe_complexOfReal, smul_eq_mul, mul_comm] using hB
  · rintro ⟨c, hc⟩
    rw [hc Complex.I, hc 1]
    ring

/-- The complex derivative rules: sum, product, quotient, and composition. -/
@[book_ref "cha-c01-thm-complex-differentiation-rules"]
theorem complex_differentiation_rules {f g : ℂ → ℂ} {z f' g' : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => f w + g w) (f' + g') z ∧
    HasDerivAt (fun w => f w * g w) (f' * g z + f z * g') z ∧
    (g z ≠ 0 → HasDerivAt (fun w => f w / g w)
      ((f' * g z - f z * g') / (g z) ^ 2) z) ∧
    (HasDerivAt g g' (f z) → HasDerivAt (fun w => g (f w)) (g' * f') z) := by
  refine ⟨hf.add hg, hf.mul hg, ?_, ?_⟩
  · intro hgz
    exact hf.div hg hgz
  · intro hcomp
    simpa [Function.comp_def, mul_comm] using hcomp.comp z hf

/-- Exponential, trigonometric, and principal-logarithm derivatives on their exact domains. -/
@[book_ref "cha-c01-ex-exp-trig"]
theorem exponential_trigonometric_and_log_derivatives :
    (∀ z : ℂ, HasDerivAt Complex.exp (Complex.exp z) z) ∧
    (∀ z w : ℂ, Complex.exp (z + w) = Complex.exp z * Complex.exp w) ∧
    (∀ z : ℂ, Complex.exp z ≠ 0) ∧
    (∀ z : ℂ, HasDerivAt Complex.sin (Complex.cos z) z) ∧
    (∀ z : ℂ, HasDerivAt Complex.cos (-Complex.sin z) z) ∧
    (∀ z ∈ Complex.slitPlane, HasDerivAt Complex.log z⁻¹ z) := by
  refine ⟨Complex.hasDerivAt_exp, ?_, Complex.exp_ne_zero, Complex.hasDerivAt_sin,
    Complex.hasDerivAt_cos, ?_⟩
  · intro z w
    exact Complex.exp_add z w
  · intro z hz
    exact Complex.hasDerivAt_log hz

/-- A holomorphic function with zero derivative on a connected open set is constant. -/
@[book_ref "cha-c01-prop-zero-deriv"]
theorem zero_derivative_on_connected_open_is_constant
    {U : Set ℂ} {f : ℂ → ℂ} (hconnected : IsConnected U)
    (hf : HolomorphicOn U f) (hzero : ∀ z ∈ U, deriv f z = 0)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  apply hf.1.is_const_of_fderiv_eq_zero hconnected.isPreconnected
    (fun z hz => ((hf.2 z hz).choose_spec).differentiableAt.differentiableWithinAt) ?_ hx hy
  intro z hz
  have hderiv : HasDerivAt f 0 z := by
    rcases hf.2 z hz with ⟨d, hd⟩
    have hval : deriv f z = d := hd.deriv
    rw [hzero z hz] at hval
    have hd0 : d = 0 := hval.symm
    subst d
    exact hd
  simpa using hderiv.hasFDerivAt.fderiv

/-- A real-valued holomorphic function on a connected open set is constant. -/
@[book_ref "cha-ex-real"]
theorem real_valued_holomorphic_is_constant
    {U : Set ℂ} {f : ℂ → ℂ} (hconnected : IsConnected U)
    (hf : HolomorphicOn U f) (hreal : ∀ z ∈ U, (f z).im = 0)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  apply zero_derivative_on_connected_open_is_constant hconnected hf ?_ hx hy
  intro z hz
  rcases hf.2 z hz with ⟨d, hfd⟩
  have hdC : DifferentiableAt ℂ f z := hfd.differentiableAt
  have hdR : DifferentiableAt ℝ f z := hdC.real_of_complex
  have hzeroIm : (fun w : ℂ => (f w).im) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [hf.1.mem_nhds hz] with w hw
    simp [hreal w hw]
  have hpart : fderiv ℝ (fun w : ℂ => (f w).im) z = 0 := by
    simpa using hzeroIm.fderiv_eq
  have him : DifferentiableAt ℝ Complex.im (f z) :=
    Complex.differentiable_im.differentiableAt
  have himderiv : fderiv ℝ Complex.im (f z) = Complex.imCLM := by
    change fderiv ℝ (Complex.imCLM : ℂ → ℝ) (f z) = Complex.imCLM
    exact Complex.imCLM.fderiv
  have hchain : fderiv ℝ (fun w : ℂ => (f w).im) z =
      (Complex.imCLM).comp (fderiv ℝ f z) := by
    calc
      fderiv ℝ (fun w : ℂ => (f w).im) z =
          (fderiv ℝ Complex.im (f z)).comp (fderiv ℝ f z) := by
        simpa [Function.comp_def] using fderiv_comp (f := f) (x := z) him hdR
      _ = (Complex.imCLM).comp (fderiv ℝ f z) := by rw [himderiv]
  have hImX : partialXIm f z = 0 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hpart
    rw [hchain] at h
    simpa [partialXIm, Complex.imCLM_apply] using h
  have hImY : partialYIm f z = 0 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) hpart
    rw [hchain] at h
    simpa [partialYIm, Complex.imCLM_apply] using h
  have hcr := (cauchyRiemann_criterion f z).mp hdC |>.2
  have hReX : partialXRe f z = 0 := by rw [hcr.1, hImY]
  have hReY : partialYRe f z = 0 := by rw [hcr.2, hImX]; ring
  have hderiv := cauchyRiemann_derivative f z hdR hcr.1 hcr.2
  have hvalue : (partialXRe f z : ℂ) + Complex.I * (partialXIm f z : ℂ) = 0 := by
    simp [hReX, hImX]
  have hzero : deriv f z = 0 := by
    have := hderiv.deriv
    rw [hvalue] at this
    exact this
  exact hzero

/-- A pointwise Cauchy–Riemann counterexample from the exercise solutions. -/
@[book_ref "cha-ex-false-cr"]
noncomputable def falseConverseFunction (z : ℂ) : ℂ :=
  if z = 0 then 0 else
    ((z.re ^ 3 : ℝ) + Complex.I * (z.im ^ 3 : ℝ)) / (z.re ^ 2 + z.im ^ 2 : ℝ)

/-- The axis partials of this function satisfy Cauchy–Riemann, but its complex derivative fails. -/
@[book_ref "cha-ex-false-cr"]
theorem false_converse_counterexample :
    HasDerivAt (fun t : ℝ => (falseConverseFunction (t : ℂ)).re) 1 0 ∧
    HasDerivAt (fun t : ℝ => (falseConverseFunction (t : ℂ)).im) 0 0 ∧
    HasDerivAt (fun t : ℝ => (falseConverseFunction (Complex.I * (t : ℂ))).re) 0 0 ∧
    HasDerivAt (fun t : ℝ => (falseConverseFunction (Complex.I * (t : ℂ))).im) 1 0 ∧
    ¬ DifferentiableAt ℂ falseConverseFunction 0 := by
  have hrealPath : (fun t : ℝ => falseConverseFunction (t : ℂ)) = Complex.ofRealCLM := by
    funext t
    by_cases ht : t = 0
    · simp [falseConverseFunction, ht]
    · simp [falseConverseFunction, ht]
      field_simp
  have himagPath :
      (fun t : ℝ => falseConverseFunction (Complex.I * (t : ℂ))) =
        fun t : ℝ => Complex.I * (t : ℂ) := by
    funext t
    by_cases ht : t = 0
    · simp [falseConverseFunction, ht]
    · simp [falseConverseFunction, ht, Complex.mul_re, Complex.mul_im]
      field_simp [ht]
  have hrealRe : (fun t : ℝ => (falseConverseFunction (t : ℂ)).re) = id := by
    funext t
    rw [congrFun hrealPath t]
    simp [Complex.ofRealCLM_apply]
  have hrealIm : (fun t : ℝ => (falseConverseFunction (t : ℂ)).im) = fun _ => 0 := by
    funext t
    rw [congrFun hrealPath t]
    simp [Complex.ofRealCLM_apply]
  have himagRe :
      (fun t : ℝ => (falseConverseFunction (Complex.I * (t : ℂ))).re) = fun _ => 0 := by
    funext t
    rw [congrFun himagPath t]
    simp [Complex.mul_re]
  have himagIm :
      (fun t : ℝ => (falseConverseFunction (Complex.I * (t : ℂ))).im) = id := by
    funext t
    rw [congrFun himagPath t]
    simp [Complex.mul_im]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hrealRe] using (hasDerivAt_id (0 : ℝ))
  · simpa [hrealIm] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · simpa [himagRe] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · simpa [himagIm] using (hasDerivAt_id (0 : ℝ))
  · intro hdiff
    let d := deriv falseConverseFunction 0
    have hderiv : HasDerivAt falseConverseFunction d 0 := hdiff.hasDerivAt
    have hrealComp : HasDerivAt (fun t : ℝ => falseConverseFunction (t : ℂ)) d 0 := by
      simpa only [Complex.ofRealCLM_apply] using hderiv.comp_ofReal
    have hrealKnown : HasDerivAt (fun t : ℝ => falseConverseFunction (t : ℂ)) 1 0 := by
      rw [hrealPath]
      exact Complex.ofRealCLM.hasDerivAt
    have hd : d = 1 := hrealComp.unique hrealKnown
    have hdiagPath :
        (fun t : ℝ => falseConverseFunction ((t : ℂ) * (1 + Complex.I))) =
          (fun t : ℝ => (t : ℂ) * (1 + Complex.I) / 2) := by
      funext t
      by_cases ht : t = 0
      · simp [falseConverseFunction, ht]
      · have harg : (t : ℂ) * (1 + Complex.I) ≠ 0 := by
          apply mul_ne_zero
          · exact_mod_cast ht
          · intro h
            have hre := congrArg Complex.re h
            norm_num at hre
        simp [falseConverseFunction, harg, Complex.mul_re, Complex.mul_im]
        field_simp [ht]
        ring
    have hinner : HasDerivAt (fun w : ℂ => w * (1 + Complex.I)) (1 + Complex.I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (1 + Complex.I)
    have hcomplexComp :
      HasDerivAt (fun w : ℂ => falseConverseFunction (w * (1 + Complex.I)))
          ((1 + Complex.I) * d) 0 := by
      simpa [Function.comp_def, mul_comm] using
        HasDerivAt.comp_of_eq (𝕜 := ℂ) 0 hderiv hinner (by simp)
    have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) * (1 + Complex.I))
        (1 + Complex.I) 0 := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (1 + Complex.I)
    have hdiagComp :
        HasDerivAt (fun t : ℝ => falseConverseFunction ((t : ℂ) * (1 + Complex.I)))
          ((1 + Complex.I) * d) 0 := by
      simpa [Function.comp_def] using hcomplexComp.comp_ofReal
    have hdiagKnown :
        HasDerivAt (fun t : ℝ => falseConverseFunction ((t : ℂ) * (1 + Complex.I)))
          ((1 + Complex.I) / 2) 0 := by
      rw [hdiagPath]
      exact hpath.div_const (2 : ℂ)
    have hcontradiction : (1 + Complex.I : ℂ) = (1 + Complex.I) / 2 := by
      simpa [hd] using hdiagComp.unique hdiagKnown
    have htwice := congrArg (fun w : ℂ => w * 2) hcontradiction
    have hre := congrArg Complex.re htwice
    norm_num at hre

/-- The axis-only square-root example from the chapter. -/
@[book_ref "cha-c01-ex-axis-only"]
noncomputable def axisOnlyFunction (z : ℂ) : ℂ :=
  Complex.ofReal (Real.sqrt (abs (z.re * z.im)))

/-- Its four coordinate-axis partial derivatives at the origin are all zero. -/
@[book_ref "cha-c01-ex-axis-only"]
theorem axis_only_example_zero_axis_partials :
    HasDerivAt (fun t : ℝ => (axisOnlyFunction (t : ℂ)).re) 0 0 ∧
    HasDerivAt (fun t : ℝ => (axisOnlyFunction (t : ℂ)).im) 0 0 ∧
    HasDerivAt (fun t : ℝ => (axisOnlyFunction (Complex.I * (t : ℂ))).re) 0 0 ∧
    HasDerivAt (fun t : ℝ => (axisOnlyFunction (Complex.I * (t : ℂ))).im) 0 0 := by
  have hreal : (fun t : ℝ => axisOnlyFunction (t : ℂ)) = fun _ => 0 := by
    funext t
    simp [axisOnlyFunction]
  have himag :
      (fun t : ℝ => axisOnlyFunction (Complex.I * (t : ℂ))) = fun _ => 0 := by
    funext t
    simp [axisOnlyFunction, Complex.mul_re, Complex.mul_im]
  have hrealRe : (fun t : ℝ => (axisOnlyFunction (t : ℂ)).re) = fun _ => 0 := by
    funext t
    rw [congrFun hreal t]
    simp
  have hrealIm : (fun t : ℝ => (axisOnlyFunction (t : ℂ)).im) = fun _ => 0 := by
    funext t
    rw [congrFun hreal t]
    simp
  have himagRe :
      (fun t : ℝ => (axisOnlyFunction (Complex.I * (t : ℂ))).re) = fun _ => 0 := by
    funext t
    rw [congrFun himag t]
    simp
  have himagIm :
      (fun t : ℝ => (axisOnlyFunction (Complex.I * (t : ℂ))).im) = fun _ => 0 := by
    funext t
    rw [congrFun himag t]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [hrealRe, hrealIm, himagRe, himagIm] using
    (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- The diagonal approach prevents complex differentiability of the axis-only example. -/
@[book_ref "cha-c01-ex-axis-only"]
theorem axis_only_example_not_complex_differentiable :
    ¬ DifferentiableAt ℂ axisOnlyFunction 0 := by
  intro hdiff
  let d := deriv axisOnlyFunction 0
  have hderiv : HasDerivAt axisOnlyFunction d 0 := hdiff.hasDerivAt
  have hrealPath : (fun t : ℝ => axisOnlyFunction (t : ℂ)) = fun _ => 0 := by
    funext t
    simp [axisOnlyFunction]
  have hrealComp : HasDerivAt (fun t : ℝ => axisOnlyFunction (t : ℂ)) d 0 := by
    simpa only [Complex.ofRealCLM_apply] using hderiv.comp_ofReal
  have hrealKnown : HasDerivAt (fun t : ℝ => axisOnlyFunction (t : ℂ)) 0 0 := by
    simpa [hrealPath] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hd : d = 0 := hrealComp.unique hrealKnown
  have hinner : HasDerivAt (fun w : ℂ => w * (1 + Complex.I)) (1 + Complex.I) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const (1 + Complex.I)
  have hcomplexComp :
      HasDerivAt (fun w : ℂ => axisOnlyFunction (w * (1 + Complex.I)))
        ((1 + Complex.I) * d) 0 := by
    simpa [Function.comp_def, mul_comm] using
      HasDerivAt.comp_of_eq (𝕜 := ℂ) 0 hderiv hinner (by simp)
  have hdiagPath :
      (fun t : ℝ => axisOnlyFunction ((t : ℂ) * (1 + Complex.I))) =
        fun t : ℝ => (Real.sqrt (abs (t * t)) : ℂ) := by
    funext t
    simp [axisOnlyFunction, Complex.mul_re, Complex.mul_im]
  have hdiagRe :
      (fun t : ℝ => (axisOnlyFunction ((t : ℂ) * (1 + Complex.I))).re) =
        fun t => abs t := by
    funext t
    rw [congrFun hdiagPath t]
    simp only [Complex.ofReal_re]
    rw [abs_mul]
    have hsquare : abs t * abs t = (abs t) ^ 2 := by ring
    rw [hsquare, Real.sqrt_sq_eq_abs]
    simp
  have hrealDiag :
      HasDerivAt (fun t : ℝ => (axisOnlyFunction ((t : ℂ) * (1 + Complex.I))).re)
        (((1 + Complex.I) * d).re) 0 := by
    simpa [Function.comp_def] using hcomplexComp.real_of_complex
  have habs : HasDerivAt (abs : ℝ → ℝ) 0 0 := by
    simpa [hdiagRe, hd] using hrealDiag
  exact not_differentiableAt_abs_zero habs.differentiableAt

end ComplexHarmonicAnalysis.HolomorphicFunctions
