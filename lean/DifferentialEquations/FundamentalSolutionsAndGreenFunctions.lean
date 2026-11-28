module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.FundamentalSolutionsAndGreenFunctions

noncomputable section

open MeasureTheory

/-!
Formalized elementary calculations from the chapter.  General-domain Green symmetry,
the heat Duhamel distributional verification, polar-coordinate transfer to full
two-dimensional local integrability, and the zero-parameter kernel limit remain
honest gaps because their analytic infrastructure is not developed here.
-/

/-- The radial profile of the planar fundamental solution, on positive radii. -/
@[book_ref "de-extA-ex-planar-flux"]
def planarPhiTwoRadial (r : ℝ) : ℝ := -(1 / (2 * Real.pi)) * Real.log r

/-- The radial derivative of the planar logarithmic fundamental solution. -/
@[book_ref "de-extA-ex-planar-flux"]
theorem deriv_planarPhiTwoRadial {r : ℝ} (hr : 0 < r) :
    deriv planarPhiTwoRadial r = -1 / (2 * Real.pi * r) := by
  have h := (Real.hasDerivAt_log hr.ne').const_mul (-(1 / (2 * Real.pi)))
  change deriv (fun x : ℝ => -(1 / (2 * Real.pi)) * Real.log x) r = _
  rw [h.deriv]
  field_simp [Real.pi_ne_zero, hr.ne']

/-- The outward flux of the negative radial gradient is one at every radius. -/
@[book_ref "de-extA-ex-planar-flux"]
theorem planarPhiTwoRadial_negativeFlux {r : ℝ} (hr : 0 < r) :
    -(2 * Real.pi * r * deriv planarPhiTwoRadial r) = 1 := by
  rw [deriv_planarPhiTwoRadial hr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hr.ne', hpi]

/-- The polar-coordinate density for the absolute logarithm is interval integrable.
This is the one-dimensional radial integrability calculation underlying local
integrability of the planar logarithmic kernel. -/
@[book_ref "de-extA-ex-planar-flux"]
theorem planarLogRadialDensity_intervalIntegrable (ρ : ℝ) :
    IntervalIntegrable (fun r : ℝ => |Real.log r| * r) volume 0 ρ := by
  have hlog : IntervalIntegrable Real.log volume 0 ρ :=
    intervalIntegral.intervalIntegrable_log'
  have habs : IntervalIntegrable (fun r : ℝ => |Real.log r|) volume 0 ρ := hlog.abs
  exact habs.mul_continuousOn continuousOn_id

/-- The interval Green kernel for `-u'' + α u` with positive `α`, written using
the homogeneous solutions `sinh(√α x)` and `sinh(√α (L-x))`. -/
@[book_ref "de-extA-ex-interval-green"]
def intervalGreenAlpha (L α x y : ℝ) : ℝ :=
  Real.sinh (Real.sqrt α * min x y) * Real.sinh (Real.sqrt α * (L - max x y)) /
    (Real.sqrt α * Real.sinh (Real.sqrt α * L))

/-- The left-branch formula for the positive-parameter interval Green kernel. -/
def intervalGreenLeftBranch (L α y x : ℝ) : ℝ :=
  (Real.sinh (Real.sqrt α * (L - y)) /
    (Real.sqrt α * Real.sinh (Real.sqrt α * L))) * Real.sinh (Real.sqrt α * x)

/-- The right-branch formula for the positive-parameter interval Green kernel. -/
def intervalGreenRightBranch (L α y x : ℝ) : ℝ :=
  (Real.sinh (Real.sqrt α * y) /
    (Real.sqrt α * Real.sinh (Real.sqrt α * L))) * Real.sinh (Real.sqrt α * (L - x))

/-- Before the pole, the min/max kernel is the left-branch formula. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_eq_leftBranch {L α x y : ℝ} (hxy : x ≤ y) :
    intervalGreenAlpha L α x y = intervalGreenLeftBranch L α y x := by
  simp [intervalGreenAlpha, intervalGreenLeftBranch, min_eq_left hxy, max_eq_right hxy]
  ring

/-- After the pole, the min/max kernel is the right-branch formula. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_eq_rightBranch {L α x y : ℝ} (hyx : y ≤ x) :
    intervalGreenAlpha L α x y = intervalGreenRightBranch L α y x := by
  simp [intervalGreenAlpha, intervalGreenRightBranch, min_eq_right hyx, max_eq_left hyx]
  ring

/-- The left homogeneous solution used before the pole. -/
@[book_ref "de-extA-ex-interval-green"]
def intervalGreenLeftHomogeneous (α x : ℝ) : ℝ := Real.sinh (Real.sqrt α * x)

/-- The right homogeneous solution used after the pole. -/
@[book_ref "de-extA-ex-interval-green"]
def intervalGreenRightHomogeneous (L α x : ℝ) : ℝ :=
  Real.sinh (Real.sqrt α * (L - x))

private theorem hasDerivAt_affine (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t) b x := by
  convert (hasDerivAt_const (c := a) (x := x)).add (hasDerivAt_const_mul b) using 1
  ring

private theorem deriv_sinh_affine (a b x : ℝ) :
    deriv (fun t : ℝ => Real.sinh (a + b * t)) x = Real.cosh (a + b * x) * b := by
  exact ((Real.hasDerivAt_sinh (a + b * x)).comp x (hasDerivAt_affine a b x)).deriv

private theorem deriv_deriv_sinh_affine (a b x : ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => Real.sinh (a + b * s)) t) x =
      Real.sinh (a + b * x) * b * b := by
  have hfirst : deriv (fun s : ℝ => Real.sinh (a + b * s)) =
      fun t : ℝ => Real.cosh (a + b * t) * b := by
    funext t
    exact deriv_sinh_affine a b t
  rw [hfirst]
  exact (((Real.hasDerivAt_cosh (a + b * x)).comp x (hasDerivAt_affine a b x)).mul_const b).deriv

/-- The left homogeneous solution satisfies the equation `-u'' + α u = 0`. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenLeftHomogeneous_solves (α x : ℝ) (hα : 0 < α) :
    deriv (deriv (intervalGreenLeftHomogeneous α)) x =
      α * intervalGreenLeftHomogeneous α x := by
  change deriv (fun t : ℝ => deriv (fun s : ℝ => Real.sinh (Real.sqrt α * s)) t) x =
    α * Real.sinh (Real.sqrt α * x)
  have hleft : deriv (fun t : ℝ => deriv (fun s : ℝ => Real.sinh (Real.sqrt α * s)) t) x =
      Real.sinh (Real.sqrt α * x) * Real.sqrt α * Real.sqrt α := by
    simpa only [zero_add] using (deriv_deriv_sinh_affine 0 (Real.sqrt α) x)
  have hk : Real.sqrt α * Real.sqrt α = α := by
    calc
      Real.sqrt α * Real.sqrt α = (Real.sqrt α) ^ 2 := by ring
      _ = α := Real.sq_sqrt hα.le
  rw [hleft]
  calc
    Real.sinh (Real.sqrt α * x) * Real.sqrt α * Real.sqrt α =
        Real.sinh (Real.sqrt α * x) * (Real.sqrt α * Real.sqrt α) := by ring
    _ = α * Real.sinh (Real.sqrt α * x) := by rw [hk]; ring

/-- The right homogeneous solution satisfies the equation `-u'' + α u = 0`. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenRightHomogeneous_solves (L α x : ℝ) (hα : 0 < α) :
    deriv (deriv (intervalGreenRightHomogeneous L α)) x =
      α * intervalGreenRightHomogeneous L α x := by
  let k := Real.sqrt α
  have hfun : (fun t : ℝ => Real.sinh (k * (L - t))) =
      fun t : ℝ => Real.sinh (k * L + -k * t) := by
    funext t
    congr 1
    ring
  rw [show intervalGreenRightHomogeneous L α = fun t => Real.sinh (k * (L - t)) by rfl]
  rw [hfun, deriv_deriv_sinh_affine (k * L) (-k) x]
  have hk : k * k = α := by
    dsimp [k]
    calc
      Real.sqrt α * Real.sqrt α = (Real.sqrt α) ^ 2 := by ring
      _ = α := Real.sq_sqrt hα.le
  change Real.sinh (k * L + -k * x) * (-k) * (-k) =
    α * Real.sinh (k * L + -k * x)
  calc
    Real.sinh (k * L + -k * x) * (-k) * (-k) =
        Real.sinh (k * L + -k * x) * (k * k) := by ring
    _ = α * Real.sinh (k * L + -k * x) := by rw [hk]; ring

/-- The two interval-kernel branches have the derivative jump `-1` at the pole. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_branchDerivative_jump {L α y : ℝ}
    (hL : 0 < L) (hα : 0 < α) (_hy : 0 < y) (_hyL : y < L) :
    deriv (fun x : ℝ => intervalGreenRightBranch L α y x) y -
      deriv (fun x : ℝ => intervalGreenLeftBranch L α y x) y = -1 := by
  let k := Real.sqrt α
  let d := k * Real.sinh (k * L)
  let cL := Real.sinh (k * (L - y)) / d
  let cR := Real.sinh (k * y) / d
  have hk : k ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  have hs : Real.sinh (k * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.2 hα) hL)).ne'
  have hd : d ≠ 0 := mul_ne_zero hk hs
  have hsinL : HasDerivAt (fun x : ℝ => Real.sinh (k * x))
      (Real.cosh (k * y) * k) y :=
    (Real.hasDerivAt_sinh (k * y)).comp y (hasDerivAt_const_mul k)
  have hleft : HasDerivAt (fun x : ℝ => intervalGreenLeftBranch L α y x)
      (cL * (Real.cosh (k * y) * k)) y := by
    change HasDerivAt (fun x : ℝ => cL * Real.sinh (k * x)) _ y
    exact hsinL.const_mul cL
  have harg : HasDerivAt (fun x : ℝ => k * (L - x)) (-k) y := by
    have hsub : HasDerivAt (fun x : ℝ => L - x) (-1) y := by
      convert (hasDerivAt_const (c := L) (x := y)).sub (hasDerivAt_id y) using 1
      · ext x
        simp
      · norm_num
    simpa using hsub.const_mul k
  have hsinR : HasDerivAt (fun x : ℝ => Real.sinh (k * (L - x)))
      (Real.cosh (k * (L - y)) * -k) y :=
    by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sinh (k * (L - y))).comp y harg
  have hright : HasDerivAt (fun x : ℝ => intervalGreenRightBranch L α y x)
      (cR * (Real.cosh (k * (L - y)) * -k)) y := by
    change HasDerivAt (fun x : ℝ => cR * Real.sinh (k * (L - x))) _ y
    exact hsinR.const_mul cR
  rw [hright.deriv, hleft.deriv]
  dsimp [cR, cL, d]
  field_simp [hk, hs]
  have hsum : Real.sinh (k * y) * Real.cosh (k * (L - y)) +
      Real.cosh (k * y) * Real.sinh (k * (L - y)) = Real.sinh (k * L) := by
    rw [← Real.sinh_add]
    congr 1
    ring
  nlinarith [hsum]

/-- The formula for the interval Green kernel is symmetric in its spatial arguments. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_symmetric (L α x y : ℝ) :
    intervalGreenAlpha L α x y = intervalGreenAlpha L α y x := by
  simp [intervalGreenAlpha, min_comm, max_comm]

/-- The interval kernel vanishes at the left endpoint for interior poles. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_left_endpoint {L α y : ℝ} (hy : 0 ≤ y) :
    intervalGreenAlpha L α 0 y = 0 := by
  simp [intervalGreenAlpha, min_eq_left hy]

/-- The interval kernel vanishes at the right endpoint for poles in the interval. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_right_endpoint {L α y : ℝ} (hyL : y ≤ L) :
    intervalGreenAlpha L α L y = 0 := by
  simp [intervalGreenAlpha, min_eq_right hyL, max_eq_left hyL]

/-- For positive length and parameter, the denominator in the hyperbolic
interval-kernel formula is strictly positive. -/
theorem intervalGreenAlpha_denominator_pos {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    0 < Real.sqrt α * Real.sinh (Real.sqrt α * L) := by
  have hk : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  exact mul_pos hk (Real.sinh_pos_iff.mpr (mul_pos hk hL))

/-- For positive length and parameter, the interval kernel is continuous through
the diagonal where the two branch formulas meet. -/
@[book_ref "de-extA-ex-interval-green"]
theorem intervalGreenAlpha_continuous {L α y : ℝ} (_hL : 0 < L) (_hα : 0 < α) :
    Continuous (fun x : ℝ => intervalGreenAlpha L α x y) := by
  unfold intervalGreenAlpha
  fun_prop

end

end DifferentialEquations.FundamentalSolutionsAndGreenFunctions
