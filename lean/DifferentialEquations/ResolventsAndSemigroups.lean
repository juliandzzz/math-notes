module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.ResolventsAndSemigroups

open Set
open scoped Topology

/-!
# Resolvents, semigroups, and propagators

The scalar decay exercise is formalized at the level of its generator, resolvent, and
Laplace integral.  The heat exercise is formalized coefficientwise for each sine
mode.  The general generator-structure theorem and the infinite-dimensional
Dirichlet heat spectrum theorem are left as honest gaps: their statements require
the construction of a strongly continuous semigroup generator and the full
unbounded Dirichlet Laplacian spectral theory, neither of which is supplied by the
available upstream modules.  The forced-wave Duhamel formula is also left as a gap
because a faithful proof requires differentiating a parameter-dependent Bochner
integral (and comparing it with the spatial wave kernel).
-/

section ScalarDecay

/-- The scalar decay orbit over the complex field. -/
noncomputable def scalarDecayComplex (a : ℝ) (t : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * t) * x

/-- The scalar decay orbit over the real field. -/
noncomputable def scalarDecayReal (a t x : ℝ) : ℝ :=
  Real.exp (-a * t) * x

/-- The difference quotient generator of the complex scalar decay is `-a I`. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayGeneratorComplex (a : ℝ) (x : ℂ) :
    HasDerivAt (fun t : ℝ => scalarDecayComplex a t x) (-(a : ℂ) * x) 0 := by
  have harg : HasDerivAt (fun t : ℝ => (-(a : ℂ)) * (t : ℂ)) (-(a : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(a : ℂ))).comp_ofReal
  have h := harg.cexp.mul_const x
  simpa [scalarDecayComplex] using h

/-- The difference quotient generator of the real scalar decay is `-a I`. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayGeneratorReal (a x : ℝ) :
    HasDerivAt (fun t : ℝ => scalarDecayReal a t x) (-a * x) 0 := by
  have harg : HasDerivAt (fun t : ℝ => -a * t) (-a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
  have h := harg.exp.mul_const x
  simpa [scalarDecayReal] using h

/-- The scalar resolvent set is the set on which `lambda I - (-a I)` is bijective.
This definition is over either scalar field, real or complex. -/
def scalarDecayResolventSet {K : Type*} [RCLike K] (a : ℝ) : Set K :=
  {lam | Function.Bijective (fun x : K => (lam + (a : K)) * x)}

/-- Scalar multiplication by `c` is invertible exactly when `c` is nonzero. -/
theorem scalarMultiplicationBijectiveIff {K : Type*} [RCLike K] (c : K) :
    Function.Bijective (fun x : K => c * x) ↔ c ≠ 0 := by
  constructor
  · intro h hc
    have h01 : (0 : K) = 1 := h.1 (by simp [hc])
    exact one_ne_zero h01.symm
  · intro hc
    constructor
    · intro x y hxy
      have h' := congrArg (fun z : K => c⁻¹ * z) hxy
      simpa [hc] using h'
    · intro y
      refine ⟨c⁻¹ * y, ?_⟩
      simp [hc]

/-- The scalar decay resolvent set is the complement of the singleton `{-a}`.
The equation being inverted is multiplication by `lambda + a`, namely
`lambda I - A` for `A x = -a x`. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayResolventSet_eq {K : Type*} [RCLike K] (a : ℝ) :
    scalarDecayResolventSet (K := K) a = {lam | lam ≠ -(a : K)} := by
  ext lam
  change Function.Bijective (fun x : K => (lam + (a : K)) * x) ↔ lam ≠ -(a : K)
  rw [scalarMultiplicationBijectiveIff]
  constructor
  · intro h hlam
    subst lam
    exact h (by simp)
  · intro h hzero
    apply h
    exact add_eq_zero_iff_eq_neg.mp hzero

/-- On the scalar resolvent set, division by `lambda + a` is the two-sided
resolvent operator. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayResolvent_formula {K : Type*} [RCLike K]
    (a : ℝ) (lam x : K) (hlam : lam ≠ -(a : K)) :
    (lam + (a : K)) * ((lam + (a : K))⁻¹ * x) = x ∧
      (lam + (a : K))⁻¹ * ((lam + (a : K)) * x) = x := by
  have hc : lam + (a : K) ≠ 0 := by
    intro hc
    apply hlam
    exact add_eq_zero_iff_eq_neg.mp hc
  constructor <;> simp [hc]

/-- The scalar resolvent operator is bounded, with the expected multiplication bound. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayResolvent_bound {K : Type*} [RCLike K]
    (a : ℝ) (lam : K) (hlam : lam ≠ -(a : K)) (x : K) :
    lam + (a : K) ≠ 0 ∧
      ‖(lam + (a : K))⁻¹ * x‖ ≤ ‖(lam + (a : K))⁻¹‖ * ‖x‖ := by
  constructor
  · intro h
    exact hlam (add_eq_zero_iff_eq_neg.mp h)
  · rw [norm_mul]

/-- The Laplace transform of complex scalar decay on its exact convergence
half-plane. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayLaplaceComplex (a : ℝ) (lam : ℂ) (hlam : -a < lam.re) (x : ℂ) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-lam * t) *
      Complex.exp (-(a : ℂ) * t) * x) = x / (lam + a) := by
  have hrate : (-(lam + (a : ℂ))).re < 0 := by
    simp
    linarith
  have hden : lam + (a : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hexp (t : ℝ) :
      Complex.exp (-lam * t) * Complex.exp (-(a : ℂ) * t) * x =
        Complex.exp (-(lam + (a : ℂ)) * t) * x := by
    rw [← Complex.exp_add]
    congr 1
    ring_nf
  calc
    (∫ t : ℝ in Ioi 0, Complex.exp (-lam * t) * Complex.exp (-(a : ℂ) * t) * x) =
        ∫ t : ℝ in Ioi 0, Complex.exp (-(lam + (a : ℂ)) * t) * x := by
      congr 1
      funext t
      exact hexp t
    _ = (∫ t : ℝ in Ioi 0, Complex.exp (-(lam + (a : ℂ)) * t)) * x := by
      rw [MeasureTheory.integral_mul_const]
    _ = (-Complex.exp (-(lam + (a : ℂ)) * 0) / (-(lam + (a : ℂ)))) * x := by
      simpa using congrArg (fun z : ℂ => z * x)
        (integral_exp_mul_complex_Ioi hrate 0)
    _ = x / (lam + a) := by
      simp only [mul_zero, Complex.exp_zero]
      field_simp [hden]

/-- The Laplace transform of real scalar decay on its exact convergence
half-line. -/
@[book_ref "de-extB-ex-scalar-resolvent"]
theorem scalarDecayLaplaceReal (a lam x : ℝ) (hlam : -a < lam) :
    (∫ t : ℝ in Ioi 0, Real.exp (-lam * t) * Real.exp (-a * t) * x) =
      x / (lam + a) := by
  have hrate : -(lam + a) < 0 := by linarith
  have hden : lam + a ≠ 0 := ne_of_gt (by linarith)
  have hexp (t : ℝ) :
      Real.exp (-lam * t) * Real.exp (-a * t) * x =
        Real.exp (-(lam + a) * t) * x := by
    rw [← Real.exp_add]
    congr 1
    ring_nf
  calc
    (∫ t : ℝ in Ioi 0, Real.exp (-lam * t) * Real.exp (-a * t) * x) =
        ∫ t : ℝ in Ioi 0, Real.exp (-(lam + a) * t) * x := by
      congr 1
      funext t
      exact hexp t
    _ = (∫ t : ℝ in Ioi 0, Real.exp (-(lam + a) * t)) * x := by
      rw [MeasureTheory.integral_mul_const]
    _ = (-Real.exp (-(lam + a) * 0) / (-(lam + a))) * x := by
      simpa using congrArg (fun z : ℝ => z * x)
        (integral_exp_mul_Ioi hrate 0)
    _ = x / (lam + a) := by
      simp only [mul_zero, Real.exp_zero]
      field_simp [hden]

end ScalarDecay

section HeatModes

/-- The Dirichlet heat decay rate of sine mode `n`, with the textbook parameters. -/
noncomputable def dirichletHeatRate (κ L : ℝ) (n : ℕ) : ℝ :=
  κ * ((n : ℝ) * Real.pi / L) ^ 2

/-- Each sine coefficient of the heat resolvent is multiplied by
`(lambda + mu_n)⁻¹`; this modewise identity is also bounded by the
first-mode denominator for positive real `lambda`. -/
@[book_ref "de-extB-ex-heat-resolvent"]
theorem dirichletHeatResolventMode (κ L lam : ℝ) (n : ℕ) (g_n : ℂ)
    (hκ : 0 < κ) (hL : 0 < L) (hlam : 0 < lam) (hn : 1 ≤ n) :
    (lam + dirichletHeatRate κ L n) *
        (g_n / (lam + dirichletHeatRate κ L n)) = g_n ∧
      ‖g_n / (lam + dirichletHeatRate κ L n)‖ ≤
        ‖g_n‖ / (lam + dirichletHeatRate κ L 1) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbase : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have hfreq : Real.pi / L ≤ (n : ℝ) * Real.pi / L := by
    calc
      Real.pi / L = 1 * (Real.pi / L) := by ring
      _ ≤ (n : ℝ) * (Real.pi / L) := mul_le_mul_of_nonneg_right hn' hbase.le
      _ = (n : ℝ) * Real.pi / L := by ring
  have hsq : (Real.pi / L) ^ 2 ≤ ((n : ℝ) * Real.pi / L) ^ 2 := by
    nlinarith [hfreq, hbase]
  have hrate : dirichletHeatRate κ L 1 ≤ dirichletHeatRate κ L n := by
    unfold dirichletHeatRate
    simpa using mul_le_mul_of_nonneg_left hsq hκ.le
  have hrate1 : 0 < dirichletHeatRate κ L 1 := by
    unfold dirichletHeatRate
    positivity
  have hden1 : 0 < lam + dirichletHeatRate κ L 1 := by positivity
  have hden : 0 < lam + dirichletHeatRate κ L n := by linarith
  have hdenle : lam + dirichletHeatRate κ L 1 ≤
      lam + dirichletHeatRate κ L n := by linarith
  have hInv' : 1 / (lam + dirichletHeatRate κ L n) ≤
      1 / (lam + dirichletHeatRate κ L 1) :=
    one_div_le_one_div_of_le hden1 hdenle
  have hInv : (lam + dirichletHeatRate κ L n)⁻¹ ≤
      (lam + dirichletHeatRate κ L 1)⁻¹ :=
    by simpa only [one_div] using hInv'
  constructor
  · have hdenC : (lam + dirichletHeatRate κ L n : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hden)
    field_simp [hdenC]
  · calc
      ‖g_n / (lam + dirichletHeatRate κ L n)‖ =
          ‖g_n‖ * (lam + dirichletHeatRate κ L n)⁻¹ := by
        rw [norm_div, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hden, div_eq_mul_inv]
      _ ≤ ‖g_n‖ * (lam + dirichletHeatRate κ L 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hInv (norm_nonneg g_n)
      _ = ‖g_n‖ / (lam + dirichletHeatRate κ L 1) := by
        rw [div_eq_mul_inv]

end HeatModes

end DifferentialEquations.ResolventsAndSemigroups
