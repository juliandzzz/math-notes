module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.StochasticCalculusMalliavin

open scoped BigOperators
noncomputable section

/-- The discrete Kunita--Watanabe estimate for two finite increment sequences. -/
@[book_ref "p11-scm-thm-kw"]
theorem discreteKunitaWatanabe {n : ℕ} (dM dN : Fin n → ℝ) :
    (∑ k, |dM k * dN k|) ≤
      Real.sqrt (∑ k, (dM k) ^ 2) * Real.sqrt (∑ k, (dN k) ^ 2) := by
  simpa [abs_mul, sq_abs] using
    (Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun k => |dM k|) (fun k => |dN k|))

/-- The real-valued Doléans--Dade exponential at a martingale value and bracket value. -/
def doleansDadeExponential (m quadraticVariation : ℝ) : ℝ :=
  Real.exp (m - quadraticVariation / 2)

/-- Multiplying the stochastic exponential by its bracket compensator cancels the drift
in its logarithm and recovers the ordinary exponential. -/
@[book_ref "p11-scm-def-dd-exp"]
theorem doleansDadeCompensatorCancellation (m quadraticVariation : ℝ) :
    doleansDadeExponential m quadraticVariation * Real.exp (quadraticVariation / 2) =
      Real.exp m := by
  unfold doleansDadeExponential
  rw [← Real.exp_add]
  congr 1
  ring

/-- A probability-weighted Cauchy--Schwarz (Hölder) bound, in a finite model. -/
theorem finiteProbabilitySecondMomentBound {n : ℕ} (w x : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : (∑ i, w i) = 1) :
    (∑ i, w i * x i) ^ 2 ≤ ∑ i, w i * (x i) ^ 2 := by
  have hsqrt (i : Fin n) : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (w i)) (g := fun i => Real.sqrt (w i) * x i)
  have hleft : (∑ i, w i * x i) = ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      w i * x i = Real.sqrt (w i) ^ 2 * x i := by rw [hsqrt i]
      _ = Real.sqrt (w i) * (Real.sqrt (w i) * x i) := by ring
  have hweight : (∑ i, Real.sqrt (w i) ^ 2) = 1 := by
    rw [← hprob]
    apply Finset.sum_congr rfl
    intro i hi
    exact hsqrt i
  have hsecond : (∑ i, (Real.sqrt (w i) * x i) ^ 2) = ∑ i, w i * (x i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, hsqrt i]
  calc
    (∑ i, w i * x i) ^ 2 = (∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i)) ^ 2 := by rw [hleft]
    _ ≤ (∑ i, Real.sqrt (w i) ^ 2) * (∑ i, (Real.sqrt (w i) * x i) ^ 2) := hcs
    _ = ∑ i, w i * (x i) ^ 2 := by rw [hweight, hsecond]; ring

/-- The finite-probability exponential-moment step used with Novikov's condition:
the quarter-bracket exponential is square-integrable whenever the half-bracket moment is finite. -/
@[book_ref "p11-scm-prop-novikov"]
theorem finiteNovikovExponentialHolder {n : ℕ} (w q : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : (∑ i, w i) = 1) :
    (∑ i, w i * Real.exp (q i / 4)) ^ 2 ≤
      ∑ i, w i * Real.exp (q i / 2) := by
  have h := finiteProbabilitySecondMomentBound w (fun i => Real.exp (q i / 4)) hw hprob
  have hexp (i : Fin n) : Real.exp (q i / 4) ^ 2 = Real.exp (q i / 2) := by
    calc
      Real.exp (q i / 4) ^ 2 = Real.exp (q i / 4) * Real.exp (q i / 4) := by ring
      _ = Real.exp (q i / 4 + q i / 4) := by rw [← Real.exp_add]
      _ = Real.exp (q i / 2) := by congr 1; ring
  simpa only [hexp] using h

/-- The unnormalised standard-Gaussian density kernel; its constant normaliser cancels in IBP. -/
def gaussianKernel (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

/-- The finite-dimensional Cameron--Martin density-shift factor in one Gaussian coordinate. -/
@[book_ref "p11-scm-cor-cm"]
theorem gaussianKernelShift (x h : ℝ) :
    gaussianKernel (x - h) = gaussianKernel x * Real.exp (h * x - h ^ 2 / 2) := by
  unfold gaussianKernel
  rw [← Real.exp_add]
  congr 1
  ring

/-- The one-dimensional diffusion generator `b f' + (a/2) f''`. -/
def diffusionGenerator (drift variance : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  drift * deriv f x + variance / 2 * deriv (deriv f) x

private lemma deriv_exp_affine (slope offset x : ℝ) :
    deriv (fun y : ℝ => Real.exp (slope * y + offset)) x =
      slope * Real.exp (slope * x + offset) := by
  have hlin : HasDerivAt (fun y : ℝ => slope * y + offset) slope x := by
    convert ((hasDerivAt_id x).const_mul slope).const_add offset using 1
    · funext y
      change slope * y + offset = offset + slope * y
      ring
    · ring
  have hexp := (Real.hasDerivAt_exp (slope * x + offset)).comp x hlin
  simpa [Function.comp_def, mul_comm] using hexp.deriv

private lemma deriv2_exp_affine (slope offset x : ℝ) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => Real.exp (slope * z + offset)) y) x =
      slope ^ 2 * Real.exp (slope * x + offset) := by
  have hfirst :
      (fun y : ℝ => deriv (fun z : ℝ => Real.exp (slope * z + offset)) y) =
        fun y => slope * Real.exp (slope * y + offset) := by
    funext y
    exact deriv_exp_affine slope offset y
  rw [hfirst]
  have hlin : HasDerivAt (fun y : ℝ => slope * y + offset) slope x := by
    convert ((hasDerivAt_id x).const_mul slope).const_add offset using 1
    · funext y
      change slope * y + offset = offset + slope * y
      ring
    · ring
  have hexp := (Real.hasDerivAt_exp (slope * x + offset)).comp x hlin
  have hscaled := hexp.const_mul slope
  simpa [Function.comp_def, pow_two, mul_assoc, mul_comm, mul_left_comm] using hscaled.deriv

/-- On an exponential test function, the time derivative plus diffusion generator minus the
potential is the corresponding scalar symbol times the function. This is the algebraic
infinitesimal Feynman--Kac operator identity. -/
@[book_ref "p11-scm-thm-feynman-kac"]
theorem feynmanKacInfinitesimalIdentity (drift variance potential timeRate spaceRate t x : ℝ) :
    deriv (fun s : ℝ => Real.exp (spaceRate * x + timeRate * s)) t +
      diffusionGenerator drift variance
        (fun y : ℝ => Real.exp (spaceRate * y + timeRate * t)) x -
      potential * Real.exp (spaceRate * x + timeRate * t) =
        (timeRate + drift * spaceRate + variance / 2 * spaceRate ^ 2 - potential) *
          Real.exp (spaceRate * x + timeRate * t) := by
  have htime : deriv (fun s : ℝ => Real.exp (spaceRate * x + timeRate * s)) t =
      timeRate * Real.exp (spaceRate * x + timeRate * t) := by
    have hfun : (fun s : ℝ => Real.exp (spaceRate * x + timeRate * s)) =
        fun s => Real.exp (timeRate * s + spaceRate * x) := by
      funext s
      exact congrArg Real.exp (by ring)
    rw [hfun]
    simpa [add_comm] using deriv_exp_affine timeRate (spaceRate * x) t
  rw [htime]
  simp [diffusionGenerator, deriv_exp_affine, deriv2_exp_affine]
  ring

/-- Odd sign convention for Tanaka's coefficient, including `sgn 0 = 0`. The note's displayed
convention assigns `-1` at zero, for which oddness is false at zero. -/
def tanakaSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

@[simp] theorem tanakaSign_neg (x : ℝ) : tanakaSign (-x) = -tanakaSign x := by
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · have hnotpos : ¬ 0 < x := not_lt_of_ge (le_of_lt hneg)
    simp [tanakaSign, hneg, hnotpos, neg_pos.mpr hneg]
  · simp [tanakaSign, hzero]
  · have hnotneg : ¬ x < 0 := not_lt_of_ge (le_of_lt hpos)
    simp [tanakaSign, hpos, hnotneg, neg_lt_zero.mpr hpos]

/-- A discrete Tanaka step driven by the given increment `dB`. -/
def TanakaStep (x xNext dB : ℝ) : Prop := xNext - x = tanakaSign x * dB

/-- Sign symmetry preserves each Tanaka Euler step with exactly the same driving increment. -/
theorem tanakaStep_negate {x xNext dB : ℝ} (h : TanakaStep x xNext dB) :
    TanakaStep (-x) (-xNext) dB := by
  change -xNext - -x = tanakaSign (-x) * dB
  rw [tanakaSign_neg]
  rw [show -xNext - -x = -(xNext - x) by ring, h]
  ring

/-- Pointwise negation preserves a whole discrete Tanaka solution against the same driver. -/
theorem tanakaSolution_negate {X B : ℕ → ℝ}
    (h : ∀ n, TanakaStep (X n) (X (n + 1)) (B (n + 1) - B n)) :
    ∀ n, TanakaStep (-X n) (-X (n + 1)) (B (n + 1) - B n) := by
  intro n
  exact tanakaStep_negate (h n)
/-- Integral-equation form of Tanaka's SDE with zero initial value. The operator `I B H` models
the Itô integral of integrand `H` against the fixed driver path `B`. -/
def TanakaIntegralSolution
    (I : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)) (B X : ℝ → ℝ) : Prop :=
  X 0 = 0 ∧ ∀ t, X t - X 0 = I B (fun s => tanakaSign (X s)) t

/-- Oddness of integration in its integrand makes the Tanaka equation invariant under `X ↦ -X`,
with the driver `B` unchanged. -/
@[book_ref "p11-scm-thm-tanaka"]
theorem tanakaIntegralNegateSameDriver
    {I : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)} {B X : ℝ → ℝ}
    (hOdd : ∀ (H : ℝ → ℝ) t, I B (fun s => -H s) t = -I B H t)
    (hX : TanakaIntegralSolution I B X) :
    TanakaIntegralSolution I B (fun t => -X t) := by
  refine ⟨by simpa using congrArg (fun y : ℝ => -y) hX.1, ?_⟩
  intro t
  change -X t - -X 0 = I B (fun s => tanakaSign (-X s)) t
  calc
    -X t - -X 0 = -(X t - X 0) := by ring
    _ = -(I B (fun s => tanakaSign (X s)) t) := by rw [hX.2 t]
    _ = I B (fun s => -tanakaSign (X s)) t := (hOdd (fun s => tanakaSign (X s)) t).symm
    _ = I B (fun s => tanakaSign (-X s)) t := by
      congr 1
      funext s
      exact (tanakaSign_neg (X s)).symm

/-- A nonzero integral solution and its sign reversal are distinct solutions with the same driver. -/
theorem tanakaPathwiseNonuniqueness
    {I : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)} {B X : ℝ → ℝ}
    (hOdd : ∀ (H : ℝ → ℝ) t, I B (fun s => -H s) t = -I B H t)
    (hX : TanakaIntegralSolution I B X) (hnz : ∃ t, X t ≠ 0) :
    ∃ Y : ℝ → ℝ, TanakaIntegralSolution I B Y ∧ ∃ t, X t ≠ Y t := by
  refine ⟨fun t => -X t, tanakaIntegralNegateSameDriver hOdd hX, ?_⟩
  obtain ⟨t, ht⟩ := hnz
  refine ⟨t, ?_⟩
  intro heq
  have hzero : X t = 0 := by linarith [heq]
  exact ht hzero

/-- If a solution is nonzero somewhere, its negative is a distinct solution with the same driver. -/
theorem tanakaNegateDistinct {X : ℕ → ℝ} (hnz : ∃ n, X n ≠ 0) :
    ∃ n, X n ≠ -X n := by
  obtain ⟨n, hn⟩ := hnz
  refine ⟨n, ?_⟩
  intro heq
  have hzero : X n = 0 := by linarith [heq]
  exact hn hzero

/-- The unnormalised standard-Gaussian expectation. The omitted positive normalising constant
does not affect the integration-by-parts identity. -/
noncomputable def gaussianExpectation (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x * gaussianKernel x

/-- The one-dimensional Skorokhod adjoint on smooth cylinder functions: `δ(u) = x u - u'`. -/
def gaussianDivergence (u : ℝ → ℝ) (x : ℝ) : ℝ := x * u x - deriv u x

/-- Gaussian integration by parts for test functions whose two weighted integrands have support
in a finite window. Boundary terms vanish at the window endpoints, yielding `E[f' g] = E[f δ(g)]`.
The same identity holds for the normalized Gaussian expectation because its normalizing factor
multiplies both sides. -/
@[book_ref "p11-scm-thm-ibp"]
theorem gaussianIntegrationByParts {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (deriv f x) x)
    (hg : ∀ x, HasDerivAt g (deriv g x) x)
    (hfc : ContinuousOn (deriv f) (Set.uIcc a b))
    (hgc : ContinuousOn (deriv g) (Set.uIcc a b))
    (hboundary : f b * g b * gaussianKernel b = f a * g a * gaussianKernel a)
    (hleftSupport : Function.support (fun x => deriv f x * g x * gaussianKernel x) ⊆ Set.Ioc a b)
    (hrightSupport : Function.support (fun x => f x * gaussianDivergence g x * gaussianKernel x) ⊆ Set.Ioc a b) :
    gaussianExpectation (fun x => deriv f x * g x) =
      gaussianExpectation (fun x => f x * gaussianDivergence g x) := by
  let F : ℝ → ℝ := fun x => f x * g x * gaussianKernel x
  let D : ℝ → ℝ := fun x =>
    deriv f x * g x * gaussianKernel x + f x * deriv g x * gaussianKernel x -
      x * f x * g x * gaussianKernel x
  let L : ℝ → ℝ := fun x => deriv f x * g x * gaussianKernel x
  let R : ℝ → ℝ := fun x => f x * gaussianDivergence g x * gaussianKernel x
  have hderivF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (D x) x := by
    intro x hx
    have hq : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const (2 : ℝ)) using 1
      · funext y
        dsimp [id]
      · dsimp [id]
        ring
    have hweight : HasDerivAt gaussianKernel (-x * gaussianKernel x) x := by
      change HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2))
        (-x * Real.exp (-(x ^ 2) / 2)) x
      simpa [Function.comp_def, Function.id_def, mul_comm] using hq.exp
    have hfg : HasDerivAt (fun y : ℝ => f y * g y)
        (deriv f x * g x + f x * deriv g x) x := (hf x).mul (hg x)
    have hprod := hfg.mul hweight
    convert hprod using 1
    · dsimp [D, gaussianKernel]
      ring
  have hfcont : ContinuousOn f (Set.uIcc a b) :=
    HasDerivAt.continuousOn (fun x hx => hf x)
  have hgcont : ContinuousOn g (Set.uIcc a b) :=
    HasDerivAt.continuousOn (fun x hx => hg x)
  have hDcont : ContinuousOn D (Set.uIcc a b) := by
    dsimp [D, gaussianKernel]
    fun_prop (disch := assumption)
  have hDint : IntervalIntegrable D MeasureTheory.volume a b := hDcont.intervalIntegrable
  have hFTC : (∫ x in a..b, D x) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF hDint
  have hFends : F b = F a := by
    simpa [F] using hboundary
  have hDzero : (∫ x in a..b, D x) = 0 := by
    rw [hFTC, hFends, sub_self]
  have hLcont : ContinuousOn L (Set.uIcc a b) := by
    dsimp [L, gaussianKernel]
    fun_prop (disch := assumption)
  have hRcont : ContinuousOn R (Set.uIcc a b) := by
    dsimp [R, gaussianDivergence, gaussianKernel]
    fun_prop (disch := assumption)
  have hLint : IntervalIntegrable L MeasureTheory.volume a b := hLcont.intervalIntegrable
  have hRint : IntervalIntegrable R MeasureTheory.volume a b := hRcont.intervalIntegrable
  have hpoint : ∀ x, L x = R x + D x := by
    intro x
    dsimp [L, R, D, gaussianDivergence]
    ring
  have hfun : L = fun x => R x + D x := funext hpoint
  have hinterval : (∫ x in a..b, L x) = (∫ x in a..b, R x) := by
    rw [hfun, intervalIntegral.integral_add hRint hDint, hDzero, add_zero]
  have hleft : gaussianExpectation (fun x => deriv f x * g x) = (∫ x in a..b, L x) := by
    unfold gaussianExpectation
    exact (intervalIntegral.integral_eq_integral_of_support_subset hleftSupport).symm
  have hright : gaussianExpectation (fun x => f x * gaussianDivergence g x) =
      (∫ x in a..b, R x) := by
    unfold gaussianExpectation
    exact (intervalIntegral.integral_eq_integral_of_support_subset hrightSupport).symm
  rw [hleft, hright, hinterval]

end

end ProbabilityStatistics.StochasticCalculusMalliavin