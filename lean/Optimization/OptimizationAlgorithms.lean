module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace Optimization.OptimizationAlgorithms

open Set Filter
open scoped BigOperators InnerProductSpace Topology

/-! # First-order, proximal, Newton, and stochastic methods

Definitions below use Euclidean spaces and explicitly state the iteration rules. The descent lemma, nonconvex, smooth-convex, and strongly-convex gradient-descent rates, the subgradient rate, proximal definitions, and the proximal-gradient rate are proved here; acceleration, Newton local convergence, and stochastic-gradient convergence remain honest gaps in the formalization report.
-/

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A differentiable objective has an `L`-Lipschitz gradient on `C` when its gradient varies by at most `L` times the distance. -/
@[book_ref "oc-u4-def-smooth"]
def HasLipschitzGradient {n : ℕ} (C : Set (Point n)) (f : Point n → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ (∀ x ∈ C, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖
/-- Descent lemma for a differentiable function with Lipschitz gradient on a convex set. -/
@[book_ref "oc-u4-lem-descent"]
theorem descentLemma {n : ℕ} {C : Set (Point n)} {f : Point n → ℝ} {L : ℝ}
    (hconv : Convex ℝ C) (hsmooth : HasLipschitzGradient C f L)
    (x y : Point n) (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let d : Point n := y - x
  let p : ℝ → Point n := fun t => x + t • d
  have hp_mem (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : p t ∈ C := by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
    have hrepr : p t = (1 - t) • x + t • y := by
      dsimp [p, d]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hrepr]
    exact hconv hx hy (sub_nonneg.mpr htIcc.2) htIcc.1 (by ring)
  have hgradLip : LipschitzOnWith L.toNNReal (gradient f) C := by
    apply (lipschitzOnWith_iff_dist_le_mul (K := L.toNNReal)).2
    intro a ha b hb
    simpa [dist_eq_norm, Real.coe_toNNReal L (le_of_lt hsmooth.1)] using hsmooth.2.2 a ha b hb
  have hp_cont : Continuous p := by
    dsimp [p]
    fun_prop
  have hgradPath_cont : ContinuousOn (fun t => gradient f (p t)) (Set.uIcc (0 : ℝ) 1) :=
    hgradLip.continuousOn.comp hp_cont.continuousOn hp_mem
  have hdot_cont : ContinuousOn (fun t => ⟪gradient f (p t), d⟫_ℝ) (Set.uIcc (0 : ℝ) 1) := by
    exact continuous_inner.continuousOn.comp (hgradPath_cont.prodMk continuousOn_const)
      (by intro t ht; exact Set.mem_univ _)
  have hline (t : ℝ) : HasDerivAt p d t := by
    dsimp [p]
    simpa using (hasDerivAt_id t).smul_const d |>.const_add x
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (p s)) (⟪gradient f (p t), d⟫_ℝ) t := by
    have hfd := (hsmooth.2.1 (p t) (hp_mem t ht)).hasFDerivAt
    simpa [Function.comp_def, inner_gradient_left] using
      HasFDerivAt.comp_hasDerivAt t hfd (hline t)
  have hderiv_int : IntervalIntegrable (fun t => ⟪gradient f (p t), d⟫_ℝ) MeasureTheory.volume 0 1 :=
    hdot_cont.intervalIntegrable
  have hFTC : (∫ t in (0 : ℝ)..1, ⟪gradient f (p t), d⟫_ℝ) = f y - f x := by
    simpa [p, d] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hderiv_int
  have hconst_int : IntervalIntegrable (fun _ : ℝ => ⟪gradient f x, d⟫_ℝ) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hrem_eq : f y - f x - ⟪gradient f x, d⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (p t) - gradient f x, d⟫_ℝ := by
    calc
      _ = (∫ t in (0 : ℝ)..1, ⟪gradient f (p t), d⟫_ℝ) -
          (∫ t in (0 : ℝ)..1, ⟪gradient f x, d⟫_ℝ) := by rw [hFTC]; simp
      _ = ∫ t in (0 : ℝ)..1, (⟪gradient f (p t), d⟫_ℝ - ⟪gradient f x, d⟫_ℝ) := by
        rw [← intervalIntegral.integral_sub hderiv_int hconst_int]
      _ = ∫ t in (0 : ℝ)..1, ⟪gradient f (p t) - gradient f x, d⟫_ℝ := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp [inner_sub_left]
  have hrem_cont : ContinuousOn (fun t => ⟪gradient f (p t) - gradient f x, d⟫_ℝ)
      (Set.uIcc (0 : ℝ) 1) := by
    have hconst_cont : ContinuousOn (fun _ : ℝ => ⟪gradient f x, d⟫_ℝ)
        (Set.uIcc (0 : ℝ) 1) := continuousOn_const
    have h := hdot_cont.sub hconst_cont
    convert h using 1
    funext t
    simp [inner_sub_left]
  have hupper_cont : Continuous (fun t : ℝ => L * t * ‖d‖ ^ 2) := by fun_prop
  have hrem_int : IntervalIntegrable (fun t => ⟪gradient f (p t) - gradient f x, d⟫_ℝ) MeasureTheory.volume 0 1 :=
    hrem_cont.intervalIntegrable
  have hupper_int : IntervalIntegrable (fun t : ℝ => L * t * ‖d‖ ^ 2) MeasureTheory.volume 0 1 :=
    hupper_cont.intervalIntegrable 0 1
  have hpointwise (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ⟪gradient f (p t) - gradient f x, d⟫_ℝ ≤ L * t * ‖d‖ ^ 2 := by
    have htU : t ∈ Set.uIcc (0 : ℝ) 1 := by simpa using ht
    have hgrad := hsmooth.2.2 (p t) (hp_mem t htU) x hx
    have hpdiff : p t - x = t • d := by dsimp [p]; abel
    rw [hpdiff] at hgrad
    have hgrad' : ‖gradient f (p t) - gradient f x‖ ≤ L * (t * ‖d‖) := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using hgrad
    calc
      ⟪gradient f (p t) - gradient f x, d⟫_ℝ ≤ |⟪gradient f (p t) - gradient f x, d⟫_ℝ| := le_abs_self _
      _ ≤ ‖gradient f (p t) - gradient f x‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hgrad' (norm_nonneg _)
      _ = L * t * ‖d‖ ^ 2 := by ring
  have hIntMono :
      (∫ t in (0 : ℝ)..1, ⟪gradient f (p t) - gradient f x, d⟫_ℝ) ≤
        ∫ t in (0 : ℝ)..1, L * t * ‖d‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num) hrem_int hupper_int hpointwise
  have hupper_eval : (∫ t in (0 : ℝ)..1, L * t * ‖d‖ ^ 2) = (L / 2) * ‖d‖ ^ 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (L * ‖d‖ ^ 2) * t := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = (L * ‖d‖ ^ 2) * (∫ t in (0 : ℝ)..1, t) := intervalIntegral.integral_const_mul _ _
      _ = (L / 2) * ‖d‖ ^ 2 := by norm_num [integral_id]; ring
  have hfinal : f y - f x - ⟪gradient f x, d⟫_ℝ ≤ (L / 2) * ‖d‖ ^ 2 := by
    rw [hrem_eq]
    exact hIntMono.trans_eq hupper_eval
  dsimp [d] at hfinal
  linarith

/-- The `L`-smooth convex hypotheses on a convex open domain. -/
@[book_ref "oc-u4-def-smooth"]
def IsLSmoothConvexOn {n : ℕ} (C : Set (Point n)) (f : Point n → ℝ) (L : ℝ) : Prop :=
  Convex ℝ C ∧ IsOpen C ∧ ConvexOn ℝ C f ∧ HasLipschitzGradient C f L

/-- Gradient descent with positive step sizes follows the stated gradient update. -/
@[book_ref "oc-u4-def-gd"]
def GradientDescent {n : ℕ} (f : Point n → ℝ) (x : ℕ → Point n) (η : ℕ → ℝ) : Prop :=
  (∀ z, DifferentiableAt ℝ f z) ∧ (∀ k, 0 < η k) ∧
    ∀ k, x (k + 1) = x k - η k • gradient f (x k)

/-- The minimum squared gradient norm among the first `k` iterates, defined when `k > 0`. -/
noncomputable def minimumGradientSquared {n : ℕ} (f : Point n → ℝ)
    (x : ℕ → Point n) (k : ℕ) (hk : 0 < k) : ℝ :=
  (Finset.range k).inf' ⟨0, Finset.mem_range.mpr hk⟩ (fun j => ‖gradient f (x j)‖ ^ 2)
private theorem smoothGradientDescentOneStep {n : ℕ} (f : Point n → ℝ) (L : ℝ)
    (hsmooth : HasLipschitzGradient Set.univ f L) (x₀ x₁ : Point n)
    (hstep : x₁ = x₀ - (1 / L) • gradient f x₀) :
    f x₁ ≤ f x₀ - (1 / (2 * L)) * ‖gradient f x₀‖ ^ 2 := by
  have hL : L ≠ 0 := ne_of_gt hsmooth.1
  have hdescent := descentLemma (C := Set.univ) (f := f) (L := L) convex_univ hsmooth
    x₀ x₁ (Set.mem_univ _) (Set.mem_univ _)
  rw [hstep] at hdescent
  have hdiff : (x₀ - (1 / L) • gradient f x₀) - x₀ = -((1 / L) • gradient f x₀) := by abel
  rw [hdiff] at hdescent
  have hinner : ⟪gradient f x₀, -((1 / L) • gradient f x₀)⟫_ℝ =
      -((1 / L) * ‖gradient f x₀‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖-((1 / L) • gradient f x₀)‖ ^ 2 =
      (1 / L) ^ 2 * ‖gradient f x₀‖ ^ 2 := by
    have hInv : 0 < (1 / L : ℝ) := one_div_pos.mpr hsmooth.1
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hInv]
    ring
  rw [hinner, hnorm] at hdescent
  have hcoeff : -(1 / L * ‖gradient f x₀‖ ^ 2) +
      (L / 2) * ((1 / L) ^ 2 * ‖gradient f x₀‖ ^ 2) =
        -(1 / (2 * L) * ‖gradient f x₀‖ ^ 2) := by
    field_simp [hL] <;> ring
  have hrewrite : f x₀ + -(1 / L * ‖gradient f x₀‖ ^ 2) +
      (L / 2) * ((1 / L) ^ 2 * ‖gradient f x₀‖ ^ 2) =
        f x₀ - (1 / (2 * L)) * ‖gradient f x₀‖ ^ 2 := by
    calc
      _ = f x₀ + (-(1 / L * ‖gradient f x₀‖ ^ 2) +
          (L / 2) * ((1 / L) ^ 2 * ‖gradient f x₀‖ ^ 2)) := by ring
      _ = f x₀ + -(1 / (2 * L) * ‖gradient f x₀‖ ^ 2) := by rw [hcoeff]
      _ = _ := by ring
  rw [hstep]
  exact hdescent.trans_eq hrewrite

@[book_ref "oc-u4-prop-gd-nonconvex"]
theorem nonconvexGradientDecay {n : ℕ} (f : Point n → ℝ) (x : ℕ → Point n)
    (L fInf : ℝ) (hsmooth : HasLipschitzGradient Set.univ f L)
    (hLower : ∀ z, fInf ≤ f z)
    (hgd : GradientDescent f x (fun _ => 1 / L)) :
    ∀ (k : ℕ) (hk : 1 ≤ k), minimumGradientSquared f x k (Nat.zero_lt_of_lt hk) ≤
      (2 * L * (f (x 0) - fInf)) / (k : ℝ) := by
  intro k hk
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hL : L ≠ 0 := ne_of_gt hsmooth.1
  have h2Lnonneg : 0 ≤ 2 * L := mul_nonneg (by norm_num) (le_of_lt hsmooth.1)
  have hstep (j : ℕ) : x (j + 1) = x j - (1 / L) • gradient f (x j) := by
    simpa using hgd.2.2 j
  have hone (j : ℕ) : f (x (j + 1)) ≤ f (x j) - (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 :=
    smoothGradientDescentOneStep f L hsmooth (x j) (x (j + 1)) (hstep j)
  have hgrad_step (j : ℕ) : ‖gradient f (x j)‖ ^ 2 ≤
      2 * L * (f (x j) - f (x (j + 1))) := by
    have h := hone j
    have hcoef : 2 * L * (1 / (2 * L)) = 1 := by field_simp [hL]
    have hgap : (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 ≤ f (x j) - f (x (j + 1)) := by linarith
    calc
      ‖gradient f (x j)‖ ^ 2 = (2 * L * (1 / (2 * L))) * ‖gradient f (x j)‖ ^ 2 := by rw [hcoef]; ring
      _ ≤ 2 * L * (f (x j) - f (x (j + 1))) := by
        calc
          2 * L * (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 =
              2 * L * ((1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2) := by ring
          _ ≤ 2 * L * (f (x j) - f (x (j + 1))) :=
            mul_le_mul_of_nonneg_left hgap h2Lnonneg
  have htelescope (j : ℕ) :
      (∑ i ∈ Finset.range j, (f (x i) - f (x (i + 1)))) = f (x 0) - f (x j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum := Finset.sum_le_sum (s := Finset.range k) (fun i _ => hgrad_step i)
  have hsum_left :
      (∑ i ∈ Finset.range k, 2 * L * (f (x i) - f (x (i + 1)))) =
        2 * L * ∑ i ∈ Finset.range k, (f (x i) - f (x (i + 1))) := by rw [← Finset.mul_sum]
  rw [hsum_left, htelescope] at hsum
  have hsum_lower : (∑ i ∈ Finset.range k, ‖gradient f (x i)‖ ^ 2) ≤
      2 * L * (f (x 0) - fInf) := by
    have hgap : f (x 0) - f (x k) ≤ f (x 0) - fInf := sub_le_sub_left (hLower (x k)) _
    exact hsum.trans (mul_le_mul_of_nonneg_left hgap h2Lnonneg)
  let m := minimumGradientSquared f x k hk0
  have hm_le : ∀ i ∈ Finset.range k, m ≤ ‖gradient f (x i)‖ ^ 2 := by
    intro i hi
    dsimp [m, minimumGradientSquared]
    exact Finset.inf'_le (f := fun j => ‖gradient f (x j)‖ ^ 2) hi
  have hsum_min : (k : ℝ) * m ≤ ∑ i ∈ Finset.range k, ‖gradient f (x i)‖ ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.range k) (fun i hi => hm_le i hi)
    simpa [m, Finset.sum_const, Finset.card_range] using h
  have hfinal : (k : ℝ) * m ≤ 2 * L * (f (x 0) - fInf) := hsum_min.trans hsum_lower
  dsimp [m, minimumGradientSquared] at hfinal ⊢
  exact (le_div_iff₀ hkR).2 (by simpa [mul_comm] using hfinal)

private theorem convexGradientLowerBound {n : ℕ} {f : Point n → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (x y : Point n) : f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  let γ : ℝ →ᴬ[ℝ] Point n := ContinuousAffineMap.lineMap x y
  let γa : ℝ →ᵃ[ℝ] Point n := γ.toAffineMap
  let φ : ℝ → ℝ := f ∘ γ
  have hφconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine ((hconv.comp_affineMap γa).subset (by intro t ht; exact Set.mem_univ _) (convex_Icc 0 1)).congr ?_
    intro t ht
    rfl
  have hfx : DifferentiableAt ℝ f x := hdiff x
  have hγ : HasFDerivAt (γ : ℝ → Point n) γ.contLinear 0 := γ.hasFDerivAt (x := 0)
  have hγderiv : HasDerivAt (γ : ℝ → Point n) (γ.contLinear 1) 0 := hγ.hasDerivAt
  have hγlin : γ.contLinear 1 = y - x := by
    simp [γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
  have hγderiv' : HasDerivAt (γ : ℝ → Point n) (y - x) 0 := by
    rw [← hγlin]
    exact hγderiv
  have hslope : fderiv ℝ f x (y - x) ≤ slope φ 0 1 :=
    hφconv.le_slope_of_hasDerivAt (x := 0) (y := 1) (by norm_num) (by norm_num)
      (by norm_num)
      (hfx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγderiv' (by
        change x = AffineMap.lineMap (k := ℝ) x y 0
        simp))
  have hγ0 : (γ : ℝ → Point n) 0 = x := by
    change AffineMap.lineMap (k := ℝ) x y 0 = x
    simp
  have hγ1 : (γ : ℝ → Point n) 1 = y := by
    change AffineMap.lineMap (k := ℝ) x y 1 = y
    simp
  have hslope' : fderiv ℝ f x (y - x) ≤ f y - f x := by
    rw [slope_def_field] at hslope
    simp only [sub_zero, div_one] at hslope
    simpa [φ, hγ0, hγ1] using hslope
  have hfirst : ⟪gradient f x, y - x⟫_ℝ ≤ f y - f x := by
    simpa [inner_gradient_left] using hslope'
  linarith

private theorem smoothConvexGradientDescentOneStep {n : ℕ} (f : Point n → ℝ) (L : ℝ)
    (hsmooth : HasLipschitzGradient Set.univ f L) (hconv : ConvexOn ℝ Set.univ f)
    (x xStar xNext : Point n)
    (hstep : xNext = x - (1 / L) • gradient f x) :
    f xNext - f xStar ≤ (L / 2) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) := by
  have hdescent := smoothGradientDescentOneStep f L hsmooth x xNext hstep
  have hfirst := convexGradientLowerBound hconv (fun z => hsmooth.2.1 z (Set.mem_univ _)) x xStar
  have hfirst' : f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
    have hrel : xStar - x = -(x - xStar) := by abel
    rw [hrel, inner_neg_right] at hfirst
    linarith
  have hnorm : ‖xNext - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * (1 / L) * ⟪gradient f x, x - xStar⟫_ℝ +
        (1 / L) ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [hstep]
    have hrel : (x - (1 / L) • gradient f x) - xStar =
        (x - xStar) - (1 / L) • gradient f x := by abel
    rw [hrel]
    have hsq := norm_sub_sq_real (x - xStar) ((1 / L) • gradient f x)
    rw [real_inner_smul_right, real_inner_comm (gradient f x) (x - xStar)] at hsq
    have hInv : 0 < (1 / L : ℝ) := one_div_pos.mpr hsmooth.1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hInv] at hsq
    nlinarith [hsq]
  have hidentity : (L / 2) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) =
      ⟪gradient f x, x - xStar⟫_ℝ - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    rw [hnorm]
    field_simp [ne_of_gt hsmooth.1] <;> ring
  have hdescentGap : f xNext - f xStar ≤
      (f x - f xStar) - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by linarith
  calc
    f xNext - f xStar ≤ (f x - f xStar) - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := hdescentGap
    _ ≤ ⟪gradient f x, x - xStar⟫_ℝ - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by nlinarith [hfirst']
    _ = (L / 2) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) := hidentity.symm

/-- The exact-step objective-gap bound for smooth convex gradient descent. -/
@[book_ref "oc-u4-thm-gd-rate"]
theorem smoothConvexGradientDescentRate {n : ℕ} (f : Point n → ℝ) (x : ℕ → Point n)
    (xStar : Point n) (L : ℝ) (hconv : IsLSmoothConvexOn Set.univ f L)
    (_hmin : ∀ z, f xStar ≤ f z)
    (hgd : GradientDescent f x (fun _ => 1 / L)) :
    ∀ k : ℕ, 1 ≤ k → f (x k) - f xStar ≤ (L * ‖x 0 - xStar‖ ^ 2) / (2 * (k : ℝ)) := by
  intro k hk
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hsmooth := hconv.2.2.2
  have hconvex := hconv.2.2.1
  have hstep (j : ℕ) : x (j + 1) = x j - (1 / L) • gradient f (x j) := by
    simpa using hgd.2.2 j
  have hone (j : ℕ) : f (x (j + 1)) - f xStar ≤
      (L / 2) * (‖x j - xStar‖ ^ 2 - ‖x (j + 1) - xStar‖ ^ 2) :=
    smoothConvexGradientDescentOneStep f L hsmooth hconvex (x j) xStar (x (j + 1)) (hstep j)
  have hmono (j : ℕ) : f (x (j + 1)) ≤ f (x j) := by
    have h := smoothGradientDescentOneStep f L hsmooth (x j) (x (j + 1)) (hstep j)
    have hnonneg : 0 ≤ (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg (by norm_num) (le_of_lt hsmooth.1))) (sq_nonneg _)
    linarith
  have hmonoTo : ∀ m n : ℕ, m ≤ n → f (x n) ≤ f (x m) := by
    intro m n
    induction n generalizing m with
    | zero =>
        intro hmn
        have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst m
        exact le_rfl
    | succ n ih =>
        intro hmn
        by_cases hm : m ≤ n
        · exact (hmono n).trans (ih m hm)
        · have hm' : m = n + 1 := by omega
          subst m
          exact le_rfl
  have htelescope (j : ℕ) :
      (∑ i ∈ Finset.range j, (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2)) =
        ‖x 0 - xStar‖ ^ 2 - ‖x j - xStar‖ ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hsum := Finset.sum_le_sum (s := Finset.range k) (fun i _ => hone i)
  have hsumRight :
      (∑ i ∈ Finset.range k, (L / 2) * (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2)) =
        (L / 2) * (‖x 0 - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) := by
    rw [← Finset.mul_sum, htelescope]
  rw [hsumRight] at hsum
  have hsumUpper : (∑ i ∈ Finset.range k, (f (x (i + 1)) - f xStar)) ≤
      (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
    calc
      (∑ i ∈ Finset.range k, (f (x (i + 1)) - f xStar)) ≤
          (L / 2) * (‖x 0 - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) := hsum
      _ ≤ (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt hsmooth.1) (by norm_num))
        nlinarith [sq_nonneg ‖x k - xStar‖]
  have hvalTerm (i : ℕ) (hi : i ∈ Finset.range k) : f (x k) ≤ f (x (i + 1)) := by
    have hi' : i < k := Finset.mem_range.mp hi
    have hidx : i + 1 ≤ k := Nat.succ_le_of_lt hi'
    exact hmonoTo (i + 1) k hidx
  have hvalSum : (k : ℝ) * f (x k) ≤ ∑ i ∈ Finset.range k, f (x (i + 1)) := by
    have h := Finset.sum_le_sum (s := Finset.range k) (fun i hi => hvalTerm i hi)
    simpa [Finset.sum_const, Finset.card_range] using h
  have hsumGap : (∑ i ∈ Finset.range k, (f (x (i + 1)) - f xStar)) =
      (∑ i ∈ Finset.range k, f (x (i + 1))) - (k : ℝ) * f xStar := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_range]
  have hsumLower : (k : ℝ) * (f (x k) - f xStar) ≤
      ∑ i ∈ Finset.range k, (f (x (i + 1)) - f xStar) := by
    rw [hsumGap]
    calc
      (k : ℝ) * (f (x k) - f xStar) = (k : ℝ) * f (x k) - (k : ℝ) * f xStar := by ring
      _ ≤ (∑ i ∈ Finset.range k, f (x (i + 1))) - (k : ℝ) * f xStar := sub_le_sub_right hvalSum _
  have hfinalMul : (k : ℝ) * (f (x k) - f xStar) ≤ (L / 2) * ‖x 0 - xStar‖ ^ 2 :=
    hsumLower.trans hsumUpper
  apply (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).2
  nlinarith [hfinalMul]

private theorem stronglyConvexGradientPL {n : ℕ} (f : Point n → ℝ) (μ : ℝ)
    (hμ : 0 < μ)
    (hstrong : ∀ x y, f y ≥ f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2)
    (x xStar : Point n) : 2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2 := by
  let d : Point n := xStar - x
  let q : ℝ := 1 / μ
  have hq : μ * q = 1 := by dsimp [q]; field_simp [ne_of_gt hμ]
  have hqSq : μ * q ^ 2 = q := by
    calc
      μ * q ^ 2 = (μ * q) * q := by ring
      _ = q := by rw [hq]; ring
  have hnorm : ‖d + q • gradient f x‖ ^ 2 =
      ‖d‖ ^ 2 + 2 * q * ⟪gradient f x, d⟫_ℝ + q ^ 2 * ‖gradient f x‖ ^ 2 := by
    have h := norm_sub_sq_real d (-(q • gradient f x))
    rw [inner_neg_right, real_inner_smul_right, real_inner_comm (gradient f x) d] at h
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hμ)] at h
    have hvec : d - -(q • gradient f x) = d + q • gradient f x := by abel
    rw [hvec] at h
    nlinarith [h]
  have hcomplete : -(q / 2) * ‖gradient f x‖ ^ 2 ≤
      ⟪gradient f x, d⟫_ℝ + (μ / 2) * ‖d‖ ^ 2 := by
    have hscale : 0 ≤ μ * ‖d + q • gradient f x‖ ^ 2 :=
      mul_nonneg (le_of_lt hμ) (sq_nonneg _)
    rw [hnorm] at hscale
    ring_nf at hscale
    rw [hq, hqSq] at hscale
    nlinarith [hscale]
  have hstrong' := hstrong x xStar
  have hlower : f x - (q / 2) * ‖gradient f x‖ ^ 2 ≤ f xStar := by
    dsimp [d] at hcomplete
    linarith [hstrong']
  have hgap : f x - f xStar ≤ (q / 2) * ‖gradient f x‖ ^ 2 := by linarith
  have hscaled : 2 * μ * (f x - f xStar) ≤ 2 * μ * ((q / 2) * ‖gradient f x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  have hscaled_eq : 2 * μ * ((q / 2) * ‖gradient f x‖ ^ 2) = ‖gradient f x‖ ^ 2 := by
    calc
      2 * μ * ((q / 2) * ‖gradient f x‖ ^ 2) = (μ * q) * ‖gradient f x‖ ^ 2 := by ring
      _ = ‖gradient f x‖ ^ 2 := by
        rw [hq]
        ring
  exact hscaled.trans_eq hscaled_eq

/-- The geometric objective-gap rate for strongly convex exact-step gradient descent. Positive dimension is needed for its `μ ≤ L` conclusion: ℝ⁰ has no distinct points with which to compare the strong-convex lower and smooth upper models. -/
@[book_ref "oc-u4-thm-gd-strong"]
theorem strongConvexGradientDescentRate {n : ℕ} (hn : 0 < n)
    (f : Point n → ℝ) (x : ℕ → Point n) (xStar : Point n) (μ L : ℝ)
    (hsmooth : HasLipschitzGradient Set.univ f L) (hμ : 0 < μ)
    (hstrong : ∀ u v, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ + (μ / 2) * ‖v - u‖ ^ 2)
    (hmin : ∀ z, f xStar ≤ f z)
    (hgd : GradientDescent f x (fun _ => 1 / L)) :
    μ ≤ L ∧ ∀ k : ℕ, f (x k) - f xStar ≤
      (1 - μ / L) ^ k * (f (x 0) - f xStar) := by
  let i : Fin n := ⟨0, hn⟩
  let e : Point n := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he : e ≠ 0 := by
    intro heq
    have hzero : e.ofLp = 0 := by
      have h := congrArg (fun v : Point n => v.ofLp) heq
      simpa using h
    have hcoord := congrFun hzero i
    have hval : e.ofLp i = (1 : ℝ) := by simp [e]
    rw [hval] at hcoord
    norm_num at hcoord
  have hnormPos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hupper := descentLemma (C := Set.univ) (f := f) (L := L) convex_univ hsmooth
    (0 : Point n) e (Set.mem_univ _) (Set.mem_univ _)
  have hlower := hstrong (0 : Point n) e
  have hcoeff : (μ / 2) * ‖e‖ ^ 2 ≤ (L / 2) * ‖e‖ ^ 2 := by
    have hupper' : f e ≤ f 0 + ⟪gradient f 0, e⟫_ℝ + (L / 2) * ‖e‖ ^ 2 := by simpa using hupper
    have hlower' : f 0 + ⟪gradient f 0, e⟫_ℝ + (μ / 2) * ‖e‖ ^ 2 ≤ f e := by simpa using hlower
    linarith
  have hcoef' : μ / 2 ≤ L / 2 := (mul_le_mul_iff_of_pos_right hnormPos).mp hcoeff
  have hμL : μ ≤ L := by linarith [hcoef']
  have hq : 0 ≤ 1 - μ / L := by
    have hratio : μ / L ≤ 1 := (div_le_one hsmooth.1).2 hμL
    linarith
  have hstep (j : ℕ) : x (j + 1) = x j - (1 / L) • gradient f (x j) := by
    simpa using hgd.2.2 j
  have hrec (j : ℕ) : f (x (j + 1)) - f xStar ≤ (1 - μ / L) * (f (x j) - f xStar) := by
    have hdescent := smoothGradientDescentOneStep f L hsmooth (x j) (x (j + 1)) (hstep j)
    have hPL := stronglyConvexGradientPL f μ hμ hstrong (x j) xStar
    have hcoeff : (1 / (2 * L)) * (2 * μ * (f (x j) - f xStar)) =
        (μ / L) * (f (x j) - f xStar) := by field_simp [ne_of_gt hsmooth.1] <;> ring
    have hdecrease : f (x (j + 1)) - f xStar ≤
        (f (x j) - f xStar) - (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 := by linarith [hdescent]
    calc
      f (x (j + 1)) - f xStar ≤
          (f (x j) - f xStar) - (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 := hdecrease
      _ ≤ (1 - μ / L) * (f (x j) - f xStar) := by
        have hcoefNonneg : 0 ≤ 1 / (2 * L) :=
          le_of_lt (one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hsmooth.1))
        have hscale : (μ / L) * (f (x j) - f xStar) ≤
            (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 := by
          calc
            (μ / L) * (f (x j) - f xStar) =
                (1 / (2 * L)) * (2 * μ * (f (x j) - f xStar)) := hcoeff.symm
            _ ≤ (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hPL hcoefNonneg
        calc
          (f (x j) - f xStar) - (1 / (2 * L)) * ‖gradient f (x j)‖ ^ 2 ≤
              (f (x j) - f xStar) - (μ / L) * (f (x j) - f xStar) :=
            sub_le_sub_left hscale _
          _ = (1 - μ / L) * (f (x j) - f xStar) := by ring
  have hiter (k : ℕ) : f (x k) - f xStar ≤
      (1 - μ / L) ^ k * (f (x 0) - f xStar) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        calc
          f (x (k + 1)) - f xStar ≤ (1 - μ / L) * (f (x k) - f xStar) := hrec k
          _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * (f (x 0) - f xStar)) :=
            mul_le_mul_of_nonneg_left ih hq
          _ = _ := by ring
  exact ⟨hμL, hiter⟩
/-- Nesterov's accelerated sequence, including its initial conditions and scalar momentum recurrence. -/
@[book_ref "oc-u4-def-acc"]
def AcceleratedGradient {n : ℕ} (f : Point n → ℝ) (L : ℝ)
    (x y : ℕ → Point n) (t : ℕ → ℝ) : Prop :=
  IsLSmoothConvexOn Set.univ f L ∧ 0 < L ∧ x 0 = y 0 ∧ t 0 = 1 ∧
    (∀ k, x (k + 1) = y k - (1 / L) • gradient f (y k)) ∧
    (∀ k, t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2) ∧
    (∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))

private def acceleratedAuxiliaryPoint {n : ℕ} (x : ℕ → Point n) (t : ℕ → ℝ) : ℕ → Point n
  | 0 => x 0
  | k + 1 => t k • x (k + 1) - (t k - 1) • x k

private theorem acceleratedParameterRecurrence {n : ℕ} {f : Point n → ℝ} {L : ℝ}
    {x y : ℕ → Point n} {t : ℕ → ℝ} (hacc : AcceleratedGradient f L x y t) (k : ℕ) :
    t (k + 1) ^ 2 - t (k + 1) = t k ^ 2 := by
  rcases hacc with ⟨_, _, _, _, _, ht, _⟩
  rw [ht k]
  have hsqrt := Real.sq_sqrt (show 0 ≤ 1 + 4 * t k ^ 2 by positivity)
  nlinarith [hsqrt]

private theorem acceleratedParameterStep {n : ℕ} {f : Point n → ℝ} {L : ℝ}
    {x y : ℕ → Point n} {t : ℕ → ℝ} (hacc : AcceleratedGradient f L x y t) (k : ℕ) :
    t k + 1 / 2 < t (k + 1) := by
  rcases hacc with ⟨_, _, _, _, _, ht, _⟩
  rw [ht k]
  have hsqrt : 2 * t k < Real.sqrt (1 + 4 * t k ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  nlinarith

private theorem acceleratedParameterLowerBound {n : ℕ} {f : Point n → ℝ} {L : ℝ}
    {x y : ℕ → Point n} {t : ℕ → ℝ} (hacc : AcceleratedGradient f L x y t) :
    ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k := by
  let hacc' := hacc
  rcases hacc with ⟨_, _, _, ht0, _, _, _⟩
  intro k
  induction k with
  | zero => simpa [ht0]
  | succ k ih =>
      have hcast : ((↑(k + 1 : ℕ) : ℝ) + 2) / 2 = ((↑k : ℝ) + 2) / 2 + 1 / 2 := by
        push_cast
        ring
      rw [hcast]
      linarith [ih, acceleratedParameterStep hacc' k]

private theorem acceleratedParameterPositive {n : ℕ} {f : Point n → ℝ} {L : ℝ}
    {x y : ℕ → Point n} {t : ℕ → ℝ} (hacc : AcceleratedGradient f L x y t) :
    ∀ k : ℕ, 0 < t k := by
  intro k
  have h := acceleratedParameterLowerBound hacc k
  have hpos : 0 < ((k : ℝ) + 2) / 2 := by positivity
  exact hpos.trans_le h

private theorem acceleratedMomentumRelation {n : ℕ} {f : Point n → ℝ} {L : ℝ}
    {x y : ℕ → Point n} {t : ℕ → ℝ} (hacc : AcceleratedGradient f L x y t) (k : ℕ) :
    t k • y k - (t k - 1) • x k = acceleratedAuxiliaryPoint x t k := by
  let hacc' := hacc
  rcases hacc with ⟨_, _, hxy, ht0, _, _, hy⟩
  cases k with
  | zero => simp [acceleratedAuxiliaryPoint, ht0, hxy]
  | succ k =>
      have htpos := acceleratedParameterPositive hacc' (k + 1)
      have hquot : t (k + 1) * ((t k - 1) / t (k + 1)) = t k - 1 := by
        field_simp [ne_of_gt htpos]
      rw [hy k]
      simp [acceleratedAuxiliaryPoint, smul_add, smul_smul, hquot, sub_smul, smul_sub]
      abel

set_option maxHeartbeats 1000000 in
private theorem acceleratedEnergyStep {n : ℕ} {f : Point n → ℝ} {L : ℝ}
    {x y : ℕ → Point n} {t : ℕ → ℝ} (hacc : AcceleratedGradient f L x y t)
    (xStar : Point n) (k : ℕ) :
    t k ^ 2 * (f (x (k + 1)) - f xStar) +
        (L / 2) * ‖acceleratedAuxiliaryPoint x t (k + 1) - xStar‖ ^ 2 ≤
      t k * (t k - 1) * (f (x k) - f xStar) +
        (L / 2) * ‖acceleratedAuxiliaryPoint x t k - xStar‖ ^ 2 := by
  let hacc' := hacc
  rcases hacc with ⟨hlsmooth, hL, _, _, hx, _, _⟩
  rcases hlsmooth with ⟨_, _, hconvex, hsmooth⟩
  let v := acceleratedAuxiliaryPoint x t
  let g : Point n := gradient f (y k)
  have htpos : 0 < t k := acceleratedParameterPositive hacc' k
  have htge : 1 ≤ t k := by
    have h := acceleratedParameterLowerBound hacc' k
    have hk : 0 ≤ (k : ℝ) := by positivity
    nlinarith [h, hk]
  have hdiff : ∀ z, DifferentiableAt ℝ f z := fun z => hsmooth.2.1 z (Set.mem_univ _)
  have hconvexX := convexGradientLowerBound hconvex hdiff (y k) (x k)
  have hconvexStar := convexGradientLowerBound hconvex hdiff (y k) xStar
  have hconvexX' : ⟪g, x k - y k⟫_ℝ ≤ f (x k) - f (y k) := by
    dsimp [g]
    linarith [hconvexX]
  have hconvexStar' : ⟪g, xStar - y k⟫_ℝ ≤ f xStar - f (y k) := by
    dsimp [g]
    linarith [hconvexStar]
  have hmomentum := acceleratedMomentumRelation hacc' k
  have hvector :
      (t k - 1) • (x k - y k) + (xStar - y k) +
          (acceleratedAuxiliaryPoint x t k - xStar) = 0 := by
    rw [← hmomentum]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hinner :
      (t k - 1) * ⟪g, x k - y k⟫_ℝ + ⟪g, xStar - y k⟫_ℝ +
          ⟪g, acceleratedAuxiliaryPoint x t k - xStar⟫_ℝ = 0 := by
    have h := congrArg (fun z : Point n => ⟪g, z⟫_ℝ) hvector
    simpa [inner_add_right, inner_sub_right, real_inner_smul_right] using h
  have hconvexXScaled :
      (t k - 1) * ⟪g, x k - y k⟫_ℝ ≤ (t k - 1) * (f (x k) - f (y k)) :=
    mul_le_mul_of_nonneg_left hconvexX' (sub_nonneg.mpr htge)
  have hsum_nonneg :
      0 ≤ (t k - 1) * (f (x k) - f (y k)) + (f xStar - f (y k)) +
          ⟪g, acceleratedAuxiliaryPoint x t k - xStar⟫_ℝ := by
    nlinarith [hconvexXScaled, hconvexStar', hinner]
  have hconvexCombo :
      t k * (f (y k) - f xStar) ≤
        (t k - 1) * (f (x k) - f xStar) +
          ⟪g, acceleratedAuxiliaryPoint x t k - xStar⟫_ℝ := by
    nlinarith [hsum_nonneg]
  have hconvexComboScaled :
      t k ^ 2 * (f (y k) - f xStar) ≤
        t k * (t k - 1) * (f (x k) - f xStar) +
          t k * ⟪g, acceleratedAuxiliaryPoint x t k - xStar⟫_ℝ := by
    calc
      t k ^ 2 * (f (y k) - f xStar) =
          t k * (t k * (f (y k) - f xStar)) := by ring
      _ ≤ t k * ((t k - 1) * (f (x k) - f xStar) +
            ⟪g, acceleratedAuxiliaryPoint x t k - xStar⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hconvexCombo (le_of_lt htpos)
      _ = _ := by ring
  have hstep : x (k + 1) = y k - (1 / L) • g := by
    simpa [g] using hx k
  have hdescent := smoothGradientDescentOneStep f L hsmooth (y k) (x (k + 1)) hstep
  have hdescentGap : f (x (k + 1)) - f xStar ≤
      f (y k) - f xStar - (1 / (2 * L)) * ‖g‖ ^ 2 := by
    dsimp [g] at hdescent ⊢
    linarith
  have hdescentScaled :
      t k ^ 2 * (f (x (k + 1)) - f xStar) ≤
        t k ^ 2 * (f (y k) - f xStar) - (t k ^ 2 / (2 * L)) * ‖g‖ ^ 2 := by
    calc
      t k ^ 2 * (f (x (k + 1)) - f xStar) ≤
          t k ^ 2 * (f (y k) - f xStar - (1 / (2 * L)) * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdescentGap (sq_nonneg _)
      _ = _ := by ring
  have hvstep : v (k + 1) - v k = t k • (x (k + 1) - y k) := by
    have hmomentumV : t k • y k - (t k - 1) • x k = v k := by simpa [v] using hmomentum
    rw [show v (k + 1) = t k • x (k + 1) - (t k - 1) • x k by rfl, ← hmomentumV]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hxstep : x (k + 1) - y k = -((1 / L) • g) := by
    rw [hstep]
    abel
  have hvdiff : v (k + 1) - v k = -((t k / L) • g) := by
    rw [hvstep, hxstep]
    simp only [smul_neg, smul_smul]
    congr 1
    field_simp [ne_of_gt hL] <;> ring
  have hcoefPos : 0 < t k / L := div_pos htpos hL
  have hvec : v (k + 1) - xStar = (v k - xStar) - (t k / L) • g := by
    calc
      v (k + 1) - xStar = (v (k + 1) - v k) + (v k - xStar) := by abel
      _ = -((t k / L) • g) + (v k - xStar) := by rw [hvdiff]
      _ = _ := by abel
  have hnorm : ‖v (k + 1) - xStar‖ ^ 2 =
      ‖v k - xStar‖ ^ 2 - 2 * (t k / L) * ⟪g, v k - xStar⟫_ℝ +
        (t k / L) ^ 2 * ‖g‖ ^ 2 := by
    rw [hvec]
    have hsq := norm_sub_sq_real (v k - xStar) ((t k / L) • g)
    rw [real_inner_smul_right, real_inner_comm g (v k - xStar)] at hsq
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hcoefPos] at hsq
    nlinarith [hsq]
  have hpotentialIdentity :
      (L / 2) * (‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2) =
        t k * ⟪g, v k - xStar⟫_ℝ - (t k ^ 2 / (2 * L)) * ‖g‖ ^ 2 := by
    rw [hnorm]
    field_simp [ne_of_gt hL] <;> ring
  have henergyCore :
      t k ^ 2 * (f (x (k + 1)) - f xStar) ≤
        t k * (t k - 1) * (f (x k) - f xStar) +
          (L / 2) * (‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2) := by
    calc
      t k ^ 2 * (f (x (k + 1)) - f xStar) ≤
          t k ^ 2 * (f (y k) - f xStar) - (t k ^ 2 / (2 * L)) * ‖g‖ ^ 2 := hdescentScaled
      _ ≤ t k * (t k - 1) * (f (x k) - f xStar) +
            t k * ⟪g, v k - xStar⟫_ℝ - (t k ^ 2 / (2 * L)) * ‖g‖ ^ 2 :=
        sub_le_sub_right hconvexComboScaled _
      _ = _ := by nlinarith [hpotentialIdentity]
  dsimp [v] at henergyCore ⊢
  nlinarith [henergyCore]

/-- Nesterov's accelerated method has the exact quadratic objective-gap rate. -/
@[book_ref "oc-u4-thm-acc-rate"]
theorem acceleratedGradientRate {n : ℕ} (f : Point n → ℝ) (L : ℝ)
    (x y : ℕ → Point n) (t : ℕ → ℝ) (xStar : Point n)
    (hacc : AcceleratedGradient f L x y t) (hmin : ∀ z, f xStar ≤ f z) :
    ∀ k : ℕ, 1 ≤ k → f (x k) - f xStar ≤
      (2 * L * ‖x 0 - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  intro k hk
  cases k with
  | zero => omega
  | succ j =>
      let P : ℕ → ℝ := fun i =>
        t i ^ 2 * (f (x (i + 1)) - f xStar) +
          (L / 2) * ‖acceleratedAuxiliaryPoint x t (i + 1) - xStar‖ ^ 2
      have hL : 0 < L := hacc.2.1
      have ht0 : t 0 = 1 := hacc.2.2.2.1
      have hbase := acceleratedEnergyStep hacc xStar 0
      have hPbase : P 0 ≤ (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
        simpa [P, ht0, acceleratedAuxiliaryPoint] using hbase
      have hstep (i : ℕ) : P (i + 1) ≤ P i := by
        have h := acceleratedEnergyStep hacc xStar (i + 1)
        have hcoef : t (i + 1) * (t (i + 1) - 1) = t i ^ 2 := by
          nlinarith [acceleratedParameterRecurrence hacc i]
        rw [hcoef] at h
        simpa [P] using h
      have hbound (i : ℕ) : P i ≤ P 0 := by
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (hstep i).trans ih
      have hpotential :
          t j ^ 2 * (f (x (j + 1)) - f xStar) ≤
            (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
        have h := hbound j
        dsimp [P] at h
        have hnonneg :
            0 ≤ (L / 2) * ‖acceleratedAuxiliaryPoint x t (j + 1) - xStar‖ ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg _)
        dsimp [P] at hPbase
        have htotal := h.trans hPbase
        linarith [htotal, hnonneg]
      let m : ℝ := ((j + 1 : ℕ) : ℝ) + 1
      have hmCast : m = (j : ℝ) + 2 := by
        dsimp [m]
        push_cast
        ring
      have hm : 0 < m := by rw [hmCast]; positivity
      have htLower : m / 2 ≤ t j := by
        rw [hmCast]
        exact acceleratedParameterLowerBound hacc j
      have htNonneg : 0 ≤ t j := le_of_lt (acceleratedParameterPositive hacc j)
      have hsquare : (m / 2) ^ 2 ≤ t j ^ 2 := by
        have hmul := mul_le_mul htLower htLower (by positivity) htNonneg
        simpa [pow_two] using hmul
      have hgap : 0 ≤ f (x (j + 1)) - f xStar := sub_nonneg.mpr (hmin (x (j + 1)))
      have hscaled := mul_le_mul_of_nonneg_right hsquare hgap
      have hmult :
          (f (x (j + 1)) - f xStar) * m ^ 2 ≤ 2 * L * ‖x 0 - xStar‖ ^ 2 := by
        nlinarith [hscaled, hpotential]
      have hfinal : f (x (j + 1)) - f xStar ≤
          (2 * L * ‖x 0 - xStar‖ ^ 2) / m ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hm)).2
        simpa [mul_comm] using hmult
      simpa [m] using hfinal

/-- The subgradient inequality defining a subgradient of a convex real-valued function. -/
def IsSubgradient {n : ℕ} (f : Point n → ℝ) (x g : Point n) : Prop :=
  ∀ y, f y ≥ f x + ⟪g, y - x⟫_ℝ

/-- The subgradient method chooses a subgradient and takes the stated positive-size step. -/
@[book_ref "oc-u4-def-subgradient"]
def SubgradientMethod {n : ℕ} (f : Point n → ℝ)
    (x g : ℕ → Point n) (η : ℕ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ (∀ k, 0 < η k) ∧
    (∀ k, IsSubgradient f (x k) (g k)) ∧
    (∀ k, x (k + 1) = x k - η k • g k)

private theorem subgradient_norm_le_of_lipschitz {n : ℕ} (f : Point n → ℝ)
    (x g : Point n) (G : ℝ)
    (hLip : ∀ y z, |f y - f z| ≤ G * ‖y - z‖)
    (hsub : IsSubgradient f x g) (hG : 0 ≤ G) : ‖g‖ ≤ G := by
  by_cases hg : ‖g‖ = 0
  · simpa [hg] using hG
  have hnormpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
  have hsubg := hsub (x + g)
  have hstep : (x + g) - x = g := by abel
  rw [hstep, real_inner_self_eq_norm_sq] at hsubg
  have hlip := hLip x (x + g)
  have hdiff : x - (x + g) = -g := by abel
  rw [hdiff, norm_neg] at hlip
  have hlow := (abs_le.mp hlip).1
  have hsq : ‖g‖ ^ 2 ≤ G * ‖g‖ := by
    linarith
  by_contra hnot
  have hGg : G < ‖g‖ := lt_of_not_ge hnot
  have hcontr : 0 < ‖g‖ * (‖g‖ - G) := mul_pos hnormpos (sub_pos.mpr hGg)
  nlinarith

/-- The ergodic average of the first `k` points of a sequence. -/
noncomputable def subgradientAverage {n : ℕ} (x : ℕ → Point n) (k : ℕ) : Point n :=
  (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, x i

private theorem subgradient_method_fixed_step_bound {n : ℕ} (f : Point n → ℝ)
    (x g : ℕ → Point n) (η G : ℝ) (xStar : Point n)
    (hmethod : SubgradientMethod f x g (fun _ => η))
    (_hmin : ∀ y, f xStar ≤ f y)
    (hLip : ∀ y z, |f y - f z| ≤ G * ‖y - z‖) (hG : 0 < G)
    (k : ℕ) (hk : 1 ≤ k) :
    f (subgradientAverage x k) - f xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * η * k) + (η * G ^ 2) / 2 := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hη : 0 < η := by simpa using hmethod.2.1 0
  have hsub (i : ℕ) : IsSubgradient f (x i) (g i) := by
    simpa using hmethod.2.2.1 i
  have hstep (i : ℕ) : x (i + 1) = x i - η • g i := by
    simpa using hmethod.2.2.2 i
  have hstep_bound (i : ℕ) :
      2 * η * (f (x i) - f xStar) ≤
        (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2) + η ^ 2 * G ^ 2 := by
    have hgnorm := subgradient_norm_le_of_lipschitz f (x i) (g i) G hLip (hsub i)
      (le_of_lt hG)
    have hinner : f (x i) - f xStar ≤ ⟪g i, x i - xStar⟫_ℝ := by
      have h := hsub i xStar
      have hrel : xStar - x i = -(x i - xStar) := by abel
      rw [hrel, inner_neg_right] at h
      linarith
    have hrec : ‖x (i + 1) - xStar‖ ^ 2 =
        ‖x i - xStar‖ ^ 2 - 2 * η * ⟪g i, x i - xStar⟫_ℝ + η ^ 2 * ‖g i‖ ^ 2 := by
      calc
        ‖x (i + 1) - xStar‖ ^ 2 = ‖(x i - xStar) - η • g i‖ ^ 2 := by rw [hstep i]; congr 1 <;> abel
        _ = ‖x i - xStar‖ ^ 2 - 2 * η * ⟪g i, x i - xStar⟫_ℝ + η ^ 2 * ‖g i‖ ^ 2 := by
          have hnorm := norm_sub_sq_real (x i - xStar) (η • g i)
          rw [real_inner_smul_right, real_inner_comm (g i) (x i - xStar)] at hnorm
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hnorm
          nlinarith [hnorm]
    have hprod : 0 ≤ (G - ‖g i‖) * (G + ‖g i‖) :=
      mul_nonneg (sub_nonneg.mpr hgnorm) (add_nonneg (le_of_lt hG) (norm_nonneg _))
    have hgnormsq : ‖g i‖ ^ 2 ≤ G ^ 2 := by nlinarith [hprod]
    have hinner_scaled : 2 * η * (f (x i) - f xStar) ≤ 2 * η * ⟪g i, x i - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    have hgnorm_scaled : η ^ 2 * ‖g i‖ ^ 2 ≤ η ^ 2 * G ^ 2 :=
      mul_le_mul_of_nonneg_left hgnormsq (sq_nonneg η)
    rw [hrec]
    nlinarith
  have htelescope (j : ℕ) :
      (∑ i ∈ Finset.range j, (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2)) =
        ‖x 0 - xStar‖ ^ 2 - ‖x j - xStar‖ ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum := Finset.sum_le_sum (s := Finset.range k) (fun i _ => hstep_bound i)
  have hsum_eq :
      (∑ i ∈ Finset.range k,
        ((‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2) + η ^ 2 * G ^ 2)) =
        (‖x 0 - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) + (k : ℝ) * (η ^ 2 * G ^ 2) := by
    rw [Finset.sum_add_distrib, htelescope]
    simp
  have hsum_left :
      (∑ i ∈ Finset.range k, 2 * η * (f (x i) - f xStar)) =
        2 * η * ∑ i ∈ Finset.range k, (f (x i) - f xStar) := by
    rw [← Finset.mul_sum]
  rw [hsum_left, hsum_eq] at hsum
  have hsum_bound :
      2 * η * ∑ i ∈ Finset.range k, (f (x i) - f xStar) ≤
        ‖x 0 - xStar‖ ^ 2 + (k : ℝ) * (η ^ 2 * G ^ 2) := by
    have hnonneg : 0 ≤ ‖x k - xStar‖ ^ 2 := sq_nonneg _
    nlinarith [hsum]
  have hden : 0 < 2 * η := by positivity
  have hsum_div :
      (∑ i ∈ Finset.range k, (f (x i) - f xStar)) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η) + (k : ℝ) * (η * G ^ 2) / 2 := by
    have hdiv :
        (∑ i ∈ Finset.range k, (f (x i) - f xStar)) ≤
          (‖x 0 - xStar‖ ^ 2 + (k : ℝ) * (η ^ 2 * G ^ 2)) / (2 * η) := by
      exact (le_div_iff₀ hden).2 (by simpa [mul_assoc, mul_comm] using hsum_bound)
    have hcalc :
        (‖x 0 - xStar‖ ^ 2 + (k : ℝ) * (η ^ 2 * G ^ 2)) / (2 * η) =
          ‖x 0 - xStar‖ ^ 2 / (2 * η) + (k : ℝ) * (η * G ^ 2) / 2 := by
      field_simp [ne_of_gt hη]
    rw [hcalc] at hdiv
    exact hdiv
  have hweights : (∑ i ∈ Finset.range k, (1 / (k : ℝ))) = 1 := by
    simp [Finset.sum_const, Finset.card_range]
    field_simp [ne_of_gt hkR]
  have hjensen := hmethod.1.map_sum_le
    (t := Finset.range k) (w := fun _ : ℕ => 1 / (k : ℝ)) (p := x)
    (by intro i hi; positivity) hweights (by intro i hi; simp)
  have havg : subgradientAverage x k =
      ∑ i ∈ Finset.range k, (1 / (k : ℝ)) • x i := by
    simp [subgradientAverage, Finset.smul_sum]
  have hjensen_avg :
      f (subgradientAverage x k) ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, f (x i) := by
    rw [← havg] at hjensen
    simpa [smul_eq_mul, Finset.mul_sum] using hjensen
  have hsum_f :
      (∑ i ∈ Finset.range k, (f (x i) - f xStar)) =
        (∑ i ∈ Finset.range k, f (x i)) - (k : ℝ) * f xStar := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_range]
  have havg_gap : f (subgradientAverage x k) - f xStar ≤
      (1 / (k : ℝ)) * ((∑ i ∈ Finset.range k, f (x i)) - (k : ℝ) * f xStar) := by
    have hJ := hjensen_avg
    have hleft :
        (1 / (k : ℝ)) * (∑ i ∈ Finset.range k, f (x i)) - f xStar =
          (1 / (k : ℝ)) * ((∑ i ∈ Finset.range k, f (x i)) - (k : ℝ) * f xStar) := by
      field_simp [ne_of_gt hkR]
    rw [← hleft]
    linarith [hJ]
  have hscaled :
      (1 / (k : ℝ)) * (∑ i ∈ Finset.range k, (f (x i) - f xStar)) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η * k) + (η * G ^ 2) / 2 := by
    calc
      _ ≤ (1 / (k : ℝ)) * (‖x 0 - xStar‖ ^ 2 / (2 * η) + (k : ℝ) * (η * G ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hsum_div (by positivity)
      _ = _ := by field_simp [ne_of_gt hkR, ne_of_gt hη]
  rw [hsum_f] at hscaled
  exact havg_gap.trans hscaled

@[book_ref "oc-u4-thm-subgradient-rate"]
theorem subgradientMethod_rate {n : ℕ} (f : Point n → ℝ)
    (x g : ℕ → Point n) (η G : ℝ) (xStar : Point n)
    (hmethod : SubgradientMethod f x g (fun _ => η))
    (hmin : ∀ y, f xStar ≤ f y)
    (hLip : ∀ y z, |f y - f z| ≤ G * ‖y - z‖) (hG : 0 < G) :
    (∀ k : ℕ, 1 ≤ k → f (subgradientAverage x k) - f xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * η * k) + (η * G ^ 2) / 2) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < ‖x 0 - xStar‖ →
      η = ‖x 0 - xStar‖ / (G * Real.sqrt (k : ℝ)) →
      f (subgradientAverage x k) - f xStar ≤
        ‖x 0 - xStar‖ * G / Real.sqrt (k : ℝ)) := by
  constructor
  · intro k hk
    exact subgradient_method_fixed_step_bound f x g η G xStar hmethod hmin hLip hG k hk
  · intro k hk hD hη
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    have hsqrtpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkR
    have hbase := subgradient_method_fixed_step_bound f x g η G xStar hmethod hmin hLip hG k hk
    rw [hη] at hbase
    have hcalc :
        ‖x 0 - xStar‖ ^ 2 / (2 * (‖x 0 - xStar‖ / (G * Real.sqrt (k : ℝ))) * k) +
          (‖x 0 - xStar‖ / (G * Real.sqrt (k : ℝ)) * G ^ 2) / 2 =
            ‖x 0 - xStar‖ * G / Real.sqrt (k : ℝ) := by
      field_simp [ne_of_gt hD, ne_of_gt hG, ne_of_gt hkR, ne_of_gt hsqrtpos]
      nlinarith [Real.sq_sqrt hkR.le]
    calc
      f (subgradientAverage x k) - f xStar ≤
          ‖x 0 - xStar‖ ^ 2 / (2 * (‖x 0 - xStar‖ / (G * Real.sqrt (k : ℝ))) * k) +
            (‖x 0 - xStar‖ / (G * Real.sqrt (k : ℝ)) * G ^ 2) / 2 := hbase
      _ = ‖x 0 - xStar‖ * G / Real.sqrt (k : ℝ) := hcalc
/-- An extended-real function is proper, lower-semicontinuous, and convex when it never takes
`-∞`, is finite somewhere, is lower-semicontinuous, and has a convex epigraph. -/
def ProperLowerSemicontinuousConvex {n : ℕ} (g : Point n → EReal) : Prop :=
  (∀ x, g x ≠ ⊥) ∧ (∃ x, g x ≠ ⊤) ∧ LowerSemicontinuous g ∧
    Convex ℝ {p : Point n × ℝ | g p.1 ≤ (p.2 : EReal)}

/-- The extended-real proximal subproblem objective for `τ > 0`. -/
noncomputable def proximalObjective {n : ℕ} (g : Point n → EReal) (τ : ℝ)
    (z x : Point n) : EReal :=
  g x + (((1 / (2 * τ)) * ‖x - z‖ ^ 2 : ℝ) : EReal)

/-- The proximal operator as the exact set of minimizers of its extended-real objective.
Under the stated proper, lower-semicontinuous, convex hypotheses this set is a singleton. -/
@[book_ref "oc-u4-def-prox"]
noncomputable def proximalOperator {n : ℕ} (g : Point n → EReal) (τ : ℝ) (z : Point n)
    (_hg : ProperLowerSemicontinuousConvex g) (_hτ : 0 < τ) : Set (Point n) :=
  {x | ∀ y, proximalObjective g τ z x ≤ proximalObjective g τ z y}

/-- Proximal-gradient iterates select the minimizer of each proximal subproblem. -/
@[book_ref "oc-u4-def-prox"]
noncomputable def ProximalGradientMethod {n : ℕ} (f : Point n → ℝ) (g : Point n → EReal)
    (L η : ℝ) (x : ℕ → Point n) : Prop :=
  ∃ (_hf : IsLSmoothConvexOn Set.univ f L), ∃ hg : ProperLowerSemicontinuousConvex g,
    ∃ hη : 0 < η, η ≤ 1 / L ∧
      ∀ k, x (k + 1) ∈ proximalOperator g η
        (x k - η • gradient f (x k)) hg hη

/-- The extended-real composite objective `f + g`. -/
noncomputable def proximalCompositeObjective {n : ℕ} (f : Point n → ℝ)
    (g : Point n → EReal) (x : Point n) : EReal := (f x : EReal) + g x

private theorem proximalCompositeMinimizer_ne_top {n : ℕ} (f : Point n → ℝ)
    (g : Point n → EReal) (xStar : Point n)
    (hg : ProperLowerSemicontinuousConvex g)
    (hmin : ∀ z, proximalCompositeObjective f g xStar ≤ proximalCompositeObjective f g z) :
    g xStar ≠ ⊤ := by
  obtain ⟨z, hzTop⟩ := hg.2.1
  have hzBot : g z ≠ ⊥ := hg.1 z
  have hzRepr : ((g z).toReal : EReal) = g z := EReal.coe_toReal hzTop hzBot
  have hFz : proximalCompositeObjective f g z = ((f z + (g z).toReal : ℝ) : EReal) := by
    unfold proximalCompositeObjective
    rw [← hzRepr]
    norm_cast
  have hFzLt : proximalCompositeObjective f g z < ⊤ := by
    rw [hFz]
    exact EReal.coe_lt_top _
  have hFstarNeTop : proximalCompositeObjective f g xStar ≠ ⊤ := by
    intro htop
    have hle := hmin z
    rw [htop] at hle
    exact (not_le_of_gt hFzLt) hle
  intro hstarTop
  apply hFstarNeTop
  simp [proximalCompositeObjective, hstarTop]

private theorem proximalCompositeObjective_toReal {n : ℕ} (f : Point n → ℝ)
    (g : Point n → EReal) (hg : ProperLowerSemicontinuousConvex g)
    (x : Point n) (hTop : g x ≠ ⊤) :
    (proximalCompositeObjective f g x).toReal = f x + (g x).toReal := by
  have hrepr : ((g x).toReal : EReal) = g x := EReal.coe_toReal hTop (hg.1 x)
  have hvalue : proximalCompositeObjective f g x = ((f x + (g x).toReal : ℝ) : EReal) := by
    unfold proximalCompositeObjective
    rw [← hrepr]
    norm_cast
  rw [hvalue]
  rfl

private theorem proximalOutput_ne_top {n : ℕ} (g : Point n → EReal) (τ : ℝ)
    (z xStar y : Point n) (hg : ProperLowerSemicontinuousConvex g) (hτ : 0 < τ)
    (hStarTop : g xStar ≠ ⊤)
    (hprox : y ∈ proximalOperator g τ z hg hτ) : g y ≠ ⊤ := by
  have hStarRepr : ((g xStar).toReal : EReal) = g xStar :=
    EReal.coe_toReal hStarTop (hg.1 xStar)
  have hObjStar : proximalObjective g τ z xStar =
      (((g xStar).toReal + (1 / (2 * τ)) * ‖xStar - z‖ ^ 2 : ℝ) : EReal) := by
    unfold proximalObjective
    rw [← hStarRepr]
    norm_cast
  have hObjStarLt : proximalObjective g τ z xStar < ⊤ := by
    rw [hObjStar]
    exact EReal.coe_lt_top _
  have hmin : ∀ w, proximalObjective g τ z y ≤ proximalObjective g τ z w := by
    simpa [proximalOperator] using hprox
  have hObjYLt : proximalObjective g τ z y < ⊤ := (hmin xStar).trans_lt hObjStarLt
  intro hyTop
  have hObjY : proximalObjective g τ z y = ⊤ := by
    unfold proximalObjective
    rw [hyTop]
    rw [EReal.top_add_coe]
  exact (ne_of_lt hObjYLt) hObjY

private theorem proximalObjectiveRealComparison {n : ℕ} (g : Point n → EReal) (τ : ℝ)
    (z xStar y : Point n) (hg : ProperLowerSemicontinuousConvex g) (hτ : 0 < τ)
    (hStarTop : g xStar ≠ ⊤) (hYTop : g y ≠ ⊤)
    (hprox : y ∈ proximalOperator g τ z hg hτ) :
    (g y).toReal + (1 / (2 * τ)) * ‖y - z‖ ^ 2 ≤
      (g xStar).toReal + (1 / (2 * τ)) * ‖xStar - z‖ ^ 2 := by
  have hYRepr : ((g y).toReal : EReal) = g y := EReal.coe_toReal hYTop (hg.1 y)
  have hStarRepr : ((g xStar).toReal : EReal) = g xStar :=
    EReal.coe_toReal hStarTop (hg.1 xStar)
  have hObjY : proximalObjective g τ z y =
      (((g y).toReal + (1 / (2 * τ)) * ‖y - z‖ ^ 2 : ℝ) : EReal) := by
    unfold proximalObjective
    rw [← hYRepr]
    norm_cast
  have hObjStar : proximalObjective g τ z xStar =
      (((g xStar).toReal + (1 / (2 * τ)) * ‖xStar - z‖ ^ 2 : ℝ) : EReal) := by
    unfold proximalObjective
    rw [← hStarRepr]
    norm_cast
  have hmin : ∀ w, proximalObjective g τ z y ≤ proximalObjective g τ z w := by
    simpa [proximalOperator] using hprox
  have hle := hmin xStar
  rw [hObjY, hObjStar] at hle
  exact EReal.coe_le_coe_iff.mp hle

private theorem properConvex_interpolation {n : ℕ} (g : Point n → EReal)
    (hg : ProperLowerSemicontinuousConvex g) (x y : Point n)
    (hxTop : g x ≠ ⊤) (hyTop : g y ≠ ⊤) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    g ((1 - t) • x + t • y) ≤
      (((1 - t) * (g x).toReal + t * (g y).toReal : ℝ) : EReal) := by
  have hxRepr : ((g x).toReal : EReal) = g x := EReal.coe_toReal hxTop (hg.1 x)
  have hyRepr : ((g y).toReal : EReal) = g y := EReal.coe_toReal hyTop (hg.1 y)
  have hxEpi : (x, (g x).toReal) ∈ {p : Point n × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    change g x ≤ ((g x).toReal : EReal)
    rw [hxRepr]
  have hyEpi : (y, (g y).toReal) ∈ {p : Point n × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    change g y ≤ ((g y).toReal : EReal)
    rw [hyRepr]
  have hcombo :
      (1 - t) • (x, (g x).toReal) + t • (y, (g y).toReal) ∈
        {p : Point n × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    (convex_iff_add_mem.mp hg.2.2.2 hxEpi hyEpi) (by linarith) ht0 (by ring)
  change g ((1 - t) • x + t • y) ≤
    (((1 - t) * (g x).toReal + t * (g y).toReal : ℝ) : EReal) at hcombo
  exact hcombo

private theorem norm_add_smul_sq {n : ℕ} (a v : Point n) (r : ℝ) (hr : 0 ≤ r) :
    ‖a + r • v‖ ^ 2 = ‖a‖ ^ 2 + 2 * r * ⟪v, a⟫_ℝ + r ^ 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_sq_real a (-(r • v))
  rw [inner_neg_right, real_inner_smul_right, real_inner_comm v a] at h
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at h
  have hvec : a - -(r • v) = a + r • v := by abel
  rw [hvec] at h
  nlinarith [h]


private theorem proximalThreePoint {n : ℕ} (g : Point n → EReal) (τ : ℝ)
    (z x y : Point n) (hg : ProperLowerSemicontinuousConvex g) (hτ : 0 < τ)
    (hxTop : g x ≠ ⊤) (hyTop : g y ≠ ⊤)
    (hprox : y ∈ proximalOperator g τ z hg hτ) :
    (g y).toReal + (1 / (2 * τ)) * ‖y - z‖ ^ 2 +
        (1 / (2 * τ)) * ‖x - y‖ ^ 2 ≤
      (g x).toReal + (1 / (2 * τ)) * ‖x - z‖ ^ 2 := by
  let A : ℝ := 1 / (2 * τ)
  have hA : 0 < A := by
    dsimp [A]
    exact one_div_pos.mpr (mul_pos (by norm_num) hτ)
  let C : ℝ := A * ‖x - y‖ ^ 2
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (le_of_lt hA) (sq_nonneg _)
  have hbound (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      (g y).toReal ≤ (g x).toReal + 2 * A * ⟪x - y, y - z⟫_ℝ + t * C := by
    let yT : Point n := (1 - t) • y + t • x
    have hinterp : g yT ≤
        (((1 - t) * (g y).toReal + t * (g x).toReal : ℝ) : EReal) :=
      properConvex_interpolation g hg y x hyTop hxTop t (le_of_lt ht0) (le_of_lt ht1)
    have hyTTop : g yT ≠ ⊤ := by
      intro htop
      rw [htop] at hinterp
      exact (not_le_of_gt (EReal.coe_lt_top _)) hinterp
    have hinterpReal : (g yT).toReal ≤
        (1 - t) * (g y).toReal + t * (g x).toReal := by
      rw [← EReal.coe_toReal hyTTop (hg.1 yT)] at hinterp
      exact EReal.coe_le_coe_iff.mp hinterp
    have hcmp := proximalObjectiveRealComparison g τ z yT y hg hτ hyTTop hyTop hprox
    have hyT_eq : yT = y + t • (x - y) := by
      dsimp [yT]
      module
    have hvec : yT - z = (y - z) + t • (x - y) := by
      rw [hyT_eq]
      abel
    have hnorm : ‖yT - z‖ ^ 2 =
        ‖y - z‖ ^ 2 + 2 * t * ⟪x - y, y - z⟫_ℝ + t ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hvec]
      exact norm_add_smul_sq (y - z) (x - y) t (le_of_lt ht0)
    have hbase : (g y).toReal + A * ‖y - z‖ ^ 2 ≤
        ((1 - t) * (g y).toReal + t * (g x).toReal) + A * ‖yT - z‖ ^ 2 := by
      calc
        _ ≤ (g yT).toReal + A * ‖yT - z‖ ^ 2 := hcmp
        _ ≤ _ := by
          have h := add_le_add_left hinterpReal (A * ‖yT - z‖ ^ 2)
          simpa [add_comm] using h
    have hbase' := hbase
    rw [hnorm] at hbase'
    have hmul : 0 ≤ t * ((g x).toReal - (g y).toReal +
        2 * A * ⟪x - y, y - z⟫_ℝ + t * (A * ‖x - y‖ ^ 2)) := by
      nlinarith [hbase']
    have hfactor := (mul_nonneg_iff_of_pos_left ht0).mp hmul
    linarith
  have hfirst : (g y).toReal ≤
      (g x).toReal + 2 * A * ⟪x - y, y - z⟫_ℝ := by
    by_contra hnot
    let δ : ℝ := (g y).toReal - ((g x).toReal + 2 * A * ⟪x - y, y - z⟫_ℝ)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨t, ht0, hsmall⟩ := exists_pos_mul_lt hδ (C + δ + 1)
    have hcoeff : C ≤ C + δ + 1 := by linarith [hC, hδ]
    have hsmallC : C * t < δ := by
      calc
        C * t ≤ (C + δ + 1) * t := mul_le_mul_of_nonneg_right hcoeff (le_of_lt ht0)
        _ < δ := hsmall
    have ht1 : t < 1 := by
      by_contra hnot1
      have htge : 1 ≤ t := le_of_not_gt hnot1
      have hδplus : 0 ≤ δ + 1 := by linarith
      have hlower : δ + 1 ≤ (δ + 1) * t := by
        calc
          δ + 1 = (δ + 1) * 1 := by ring
          _ ≤ (δ + 1) * t := mul_le_mul_of_nonneg_left htge hδplus
      have hupper : (δ + 1) * t ≤ (C + δ + 1) * t :=
        mul_le_mul_of_nonneg_right (by linarith [hC] : δ + 1 ≤ C + δ + 1) (le_of_lt ht0)
      linarith [hsmall]
    have hboundT := hbound t ht0 ht1
    rw [mul_comm t C] at hboundT
    dsimp [δ] at hsmallC
    linarith
  have hnorm : ‖x - z‖ ^ 2 =
      ‖y - z‖ ^ 2 + 2 * ⟪x - y, y - z⟫_ℝ + ‖x - y‖ ^ 2 := by
    have hvec : (y - z) + 1 • (x - y) = x - z := by module
    calc
      ‖x - z‖ ^ 2 = ‖(y - z) + 1 • (x - y)‖ ^ 2 := by rw [hvec]
      _ = _ := by simpa using norm_add_smul_sq (y - z) (x - y) 1 (by norm_num)
  have hnormWeighted : A * ‖x - z‖ ^ 2 =
      A * ‖y - z‖ ^ 2 + 2 * A * ⟪x - y, y - z⟫_ℝ + A * ‖x - y‖ ^ 2 := by
    rw [hnorm]
    ring
  change (g y).toReal + A * ‖y - z‖ ^ 2 + A * ‖x - y‖ ^ 2 ≤
    (g x).toReal + A * ‖x - z‖ ^ 2
  rw [hnormWeighted]
  nlinarith [hfirst]

private theorem proximalStepCoefficient (L η : ℝ) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) : L / 2 ≤ 1 / (2 * η) := by
  have hprod : L * η ≤ 1 := by
    calc
      L * η ≤ L * (1 / L) := mul_le_mul_of_nonneg_left hηL (le_of_lt hL)
      _ = 1 := by field_simp [ne_of_gt hL]
  have hform : L / 2 = (L * η) / (2 * η) := by
    field_simp [ne_of_gt hη]
  rw [hform]
  exact div_le_div_of_nonneg_right hprod (le_of_lt (mul_pos (by norm_num) hη))

private theorem proximalGradientPotentialStep {n : ℕ} (f : Point n → ℝ)
    (g : Point n → EReal) (L η : ℝ) (xPrev xStar xNext : Point n)
    (hconv : IsLSmoothConvexOn Set.univ f L) (hg : ProperLowerSemicontinuousConvex g)
    (hη : 0 < η) (hηL : η ≤ 1 / L)
    (hmin : ∀ z, proximalCompositeObjective f g xStar ≤ proximalCompositeObjective f g z)
    (hprox : xNext ∈ proximalOperator g η (xPrev - η • gradient f xPrev) hg hη) :
    (proximalCompositeObjective f g xNext).toReal -
      (proximalCompositeObjective f g xStar).toReal ≤
        (1 / (2 * η)) * (‖xPrev - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) := by
  let A : ℝ := 1 / (2 * η)
  let z : Point n := xPrev - η • gradient f xPrev
  let y : Point n := xNext
  have hL : 0 < L := hconv.2.2.2.1
  have hcoef := proximalStepCoefficient L η hL hη hηL
  have hStarTop := proximalCompositeMinimizer_ne_top f g xStar hg hmin
  have hyTop := proximalOutput_ne_top g η z xStar y hg hη hStarTop hprox
  have hprox3 := proximalThreePoint g η z xStar y hg hη hStarTop hyTop hprox
  have hvecProx : (y - z) + 1 • (xStar - y) = xStar - z := by module
  have hnormProx : ‖xStar - z‖ ^ 2 =
      ‖y - z‖ ^ 2 + 2 * ⟪xStar - y, y - z⟫_ℝ + ‖xStar - y‖ ^ 2 := by
    calc
      ‖xStar - z‖ ^ 2 = ‖(y - z) + 1 • (xStar - y)‖ ^ 2 := by rw [hvecProx]
      _ = _ := by simpa using norm_add_smul_sq (y - z) (xStar - y) 1 (by norm_num)
  have hnormProxWeighted : A * ‖xStar - z‖ ^ 2 =
      A * ‖y - z‖ ^ 2 + 2 * A * ⟪xStar - y, y - z⟫_ℝ + A * ‖xStar - y‖ ^ 2 := by
    rw [hnormProx]
    ring
  have hproxGap : (g y).toReal - (g xStar).toReal ≤
      2 * A * ⟪xStar - y, y - z⟫_ℝ := by
    change (g y).toReal + A * ‖y - z‖ ^ 2 + A * ‖xStar - y‖ ^ 2 ≤
      (g xStar).toReal + A * ‖xStar - z‖ ^ 2 at hprox3
    rw [hnormProxWeighted] at hprox3
    linarith
  have hconvFirst := convexGradientLowerBound hconv.2.2.1
    (fun a => hconv.2.2.2.2.1 a (Set.mem_univ _)) xPrev xStar
  have hconvGap : f xPrev - f xStar ≤ ⟪gradient f xPrev, xPrev - xStar⟫_ℝ := by
    have hrel : xStar - xPrev = -(xPrev - xStar) := by abel
    rw [hrel, inner_neg_right] at hconvFirst
    linarith
  have hdescent := descentLemma (C := Set.univ) (f := f) (L := L)
    hconv.1 hconv.2.2.2 xPrev y (Set.mem_univ _) (Set.mem_univ _)
  have hinnerSum : ⟪gradient f xPrev, y - xPrev⟫_ℝ +
      ⟪gradient f xPrev, xPrev - xStar⟫_ℝ = ⟪gradient f xPrev, y - xStar⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hfd : f y - f xStar ≤
      ⟪gradient f xPrev, y - xStar⟫_ℝ + (L / 2) * ‖y - xPrev‖ ^ 2 := by
    calc
      _ ≤ ⟪gradient f xPrev, y - xPrev⟫_ℝ +
          ⟪gradient f xPrev, xPrev - xStar⟫_ℝ + (L / 2) * ‖y - xPrev‖ ^ 2 := by
        linarith [hdescent, hconvGap]
      _ = _ := by rw [hinnerSum]
  have hstepRel : y - z = (y - xPrev) + η • gradient f xPrev := by
    dsimp [z]
    module
  have hproxInner : ⟪xStar - y, y - z⟫_ℝ =
      ⟪xStar - y, y - xPrev⟫_ℝ + η * ⟪xStar - y, gradient f xPrev⟫_ℝ := by
    rw [hstepRel, inner_add_right, real_inner_smul_right]
  have hηcoef : 2 * A * η = 1 := by
    dsimp [A]
    field_simp [ne_of_gt hη] <;> ring
  have hcancel : ⟪gradient f xPrev, y - xStar⟫_ℝ +
      2 * A * ⟪xStar - y, y - z⟫_ℝ =
        2 * A * ⟪xStar - y, y - xPrev⟫_ℝ := by
    have hneg : y - xStar = -(xStar - y) := by abel
    rw [hneg, inner_neg_right, real_inner_comm (xStar - y) (gradient f xPrev), hproxInner]
    calc
      _ = -⟪xStar - y, gradient f xPrev⟫_ℝ +
          2 * A * ⟪xStar - y, y - xPrev⟫_ℝ +
            (2 * A * η) * ⟪xStar - y, gradient f xPrev⟫_ℝ := by ring
      _ = _ := by rw [hηcoef]; ring
  have hnormStep : 2 * ⟪xStar - y, y - xPrev⟫_ℝ =
      ‖xPrev - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 - ‖y - xPrev‖ ^ 2 := by
    have hvec : (xStar - y) + 1 • (y - xPrev) = xStar - xPrev := by module
    have hnorm : ‖xStar - xPrev‖ ^ 2 =
        ‖xStar - y‖ ^ 2 + 2 * ⟪y - xPrev, xStar - y⟫_ℝ + ‖y - xPrev‖ ^ 2 := by
      calc
        ‖xStar - xPrev‖ ^ 2 = ‖(xStar - y) + 1 • (y - xPrev)‖ ^ 2 := by rw [hvec]
        _ = _ := by simpa using norm_add_smul_sq (xStar - y) (y - xPrev) 1 (by norm_num)
    have hprev : ‖xStar - xPrev‖ ^ 2 = ‖xPrev - xStar‖ ^ 2 := by
      rw [show xStar - xPrev = -(xPrev - xStar) by abel, norm_neg]
    have hnext : ‖xStar - y‖ ^ 2 = ‖y - xStar‖ ^ 2 := by
      rw [show xStar - y = -(y - xStar) by abel, norm_neg]
    rw [hprev, hnext, real_inner_comm (xStar - y) (y - xPrev)] at hnorm
    linarith
  have hpotEq : 2 * A * ⟪xStar - y, y - xPrev⟫_ℝ +
      (L / 2) * ‖y - xPrev‖ ^ 2 =
        A * (‖xPrev - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2) +
          (L / 2 - A) * ‖y - xPrev‖ ^ 2 := by
    calc
      _ = A * (2 * ⟪xStar - y, y - xPrev⟫_ℝ) + (L / 2) * ‖y - xPrev‖ ^ 2 := by ring
      _ = A * (‖xPrev - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 - ‖y - xPrev‖ ^ 2) +
          (L / 2) * ‖y - xPrev‖ ^ 2 := by rw [hnormStep]
      _ = _ := by ring
  rw [proximalCompositeObjective_toReal f g hg y hyTop,
    proximalCompositeObjective_toReal f g hg xStar hStarTop]
  calc
    _ = (f y - f xStar) + ((g y).toReal - (g xStar).toReal) := by ring
    _ ≤ 2 * A * ⟪xStar - y, y - xPrev⟫_ℝ + (L / 2) * ‖y - xPrev‖ ^ 2 := by
      have h := add_le_add hfd hproxGap
      have h' : (f y - f xStar) + ((g y).toReal - (g xStar).toReal) ≤
          (⟪gradient f xPrev, y - xStar⟫_ℝ + 2 * A * ⟪xStar - y, y - z⟫_ℝ) +
            (L / 2) * ‖y - xPrev‖ ^ 2 := by linarith
      rw [hcancel] at h'
      linarith
    _ = A * (‖xPrev - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2) +
        (L / 2 - A) * ‖y - xPrev‖ ^ 2 := hpotEq
    _ ≤ A * (‖xPrev - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2) := by
      have hterm : (L / 2 - A) * ‖y - xPrev‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef) (sq_nonneg _)
      linarith

private theorem proximalGradientMonotoneStep {n : ℕ} (f : Point n → ℝ)
    (g : Point n → EReal) (L η : ℝ) (xPrev xNext : Point n)
    (hconv : IsLSmoothConvexOn Set.univ f L) (hg : ProperLowerSemicontinuousConvex g)
    (hη : 0 < η) (hηL : η ≤ 1 / L) (hprevTop : g xPrev ≠ ⊤)
    (hprox : xNext ∈ proximalOperator g η (xPrev - η • gradient f xPrev) hg hη) :
    (proximalCompositeObjective f g xNext).toReal ≤
      (proximalCompositeObjective f g xPrev).toReal := by
  let A : ℝ := 1 / (2 * η)
  let z : Point n := xPrev - η • gradient f xPrev
  let y : Point n := xNext
  have hL : 0 < L := hconv.2.2.2.1
  have hcoef := proximalStepCoefficient L η hL hη hηL
  have hA : 0 < A := by dsimp [A]; exact one_div_pos.mpr (mul_pos (by norm_num) hη)
  have hnextTop := proximalOutput_ne_top g η z xPrev y hg hη hprevTop hprox
  have hprox3 := proximalThreePoint g η z xPrev y hg hη hprevTop hnextTop hprox
  have hvecProx : (y - z) + 1 • (xPrev - y) = xPrev - z := by module
  have hnormProx : ‖xPrev - z‖ ^ 2 =
      ‖y - z‖ ^ 2 + 2 * ⟪xPrev - y, y - z⟫_ℝ + ‖xPrev - y‖ ^ 2 := by
    calc
      ‖xPrev - z‖ ^ 2 = ‖(y - z) + 1 • (xPrev - y)‖ ^ 2 := by rw [hvecProx]
      _ = _ := by simpa using norm_add_smul_sq (y - z) (xPrev - y) 1 (by norm_num)
  have hnormProxWeighted : A * ‖xPrev - z‖ ^ 2 =
      A * ‖y - z‖ ^ 2 + 2 * A * ⟪xPrev - y, y - z⟫_ℝ + A * ‖xPrev - y‖ ^ 2 := by
    rw [hnormProx]
    ring
  have hproxGap : (g y).toReal - (g xPrev).toReal ≤
      2 * A * ⟪xPrev - y, y - z⟫_ℝ := by
    change (g y).toReal + A * ‖y - z‖ ^ 2 + A * ‖xPrev - y‖ ^ 2 ≤
      (g xPrev).toReal + A * ‖xPrev - z‖ ^ 2 at hprox3
    rw [hnormProxWeighted] at hprox3
    linarith
  have hdescent := descentLemma (C := Set.univ) (f := f) (L := L)
    hconv.1 hconv.2.2.2 xPrev y (Set.mem_univ _) (Set.mem_univ _)
  have hstepRel : y - z = (y - xPrev) + η • gradient f xPrev := by
    dsimp [z]
    module
  have hinnerRaw : ⟪xPrev - y, y - z⟫_ℝ =
      -‖y - xPrev‖ ^ 2 - η * ⟪gradient f xPrev, y - xPrev⟫_ℝ := by
    have hneg : xPrev - y = -(y - xPrev) := by abel
    rw [hneg, hstepRel, inner_add_right, real_inner_smul_right, inner_neg_left]
    rw [inner_neg_left]
    rw [real_inner_self_eq_norm_sq, real_inner_comm (gradient f xPrev) (y - xPrev)]
    ring
  have hηcoef : 2 * A * η = 1 := by
    dsimp [A]
    field_simp [ne_of_gt hη] <;> ring
  have hproxDecrease : (g y).toReal - (g xPrev).toReal ≤
      -2 * A * ‖y - xPrev‖ ^ 2 - ⟪gradient f xPrev, y - xPrev⟫_ℝ := by
    calc
      _ ≤ 2 * A * ⟪xPrev - y, y - z⟫_ℝ := hproxGap
      _ = -2 * A * ‖y - xPrev‖ ^ 2 - (2 * A * η) * ⟪gradient f xPrev, y - xPrev⟫_ℝ := by
        rw [hinnerRaw]
        ring
      _ = _ := by rw [hηcoef]; ring
  have hfd : f y - f xPrev ≤
      ⟪gradient f xPrev, y - xPrev⟫_ℝ + (L / 2) * ‖y - xPrev‖ ^ 2 := by
    linarith [hdescent]
  rw [proximalCompositeObjective_toReal f g hg y hnextTop,
    proximalCompositeObjective_toReal f g hg xPrev hprevTop]
  have hgap : (f y - f xPrev) + ((g y).toReal - (g xPrev).toReal) ≤
      (L / 2 - 2 * A) * ‖y - xPrev‖ ^ 2 := by
    nlinarith [hfd, hproxDecrease]
  have hcoef' : L / 2 ≤ 2 * A := by nlinarith [hcoef, hA]
  have hterm : (L / 2 - 2 * A) * ‖y - xPrev‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef') (sq_nonneg _)
  have hgap' : (f y + (g y).toReal) - (f xPrev + (g xPrev).toReal) ≤ 0 := by
    calc
      _ = (f y - f xPrev) + ((g y).toReal - (g xPrev).toReal) := by ring
      _ ≤ _ := hgap
      _ ≤ 0 := hterm
  linarith

/-- Proximal gradient attains the `O(1/k)` composite-objective rate. -/
@[book_ref "oc-u4-thm-prox-gradient-rate"]
theorem proximalGradientRate {n : ℕ} (f : Point n → ℝ) (g : Point n → EReal)
    (x : ℕ → Point n) (xStar : Point n) (L η : ℝ)
    (hmethod : ProximalGradientMethod f g L η x)
    (hmin : ∀ z, proximalCompositeObjective f g xStar ≤ proximalCompositeObjective f g z) :
    ∀ k : ℕ, 1 ≤ k →
      (proximalCompositeObjective f g (x k)).toReal -
        (proximalCompositeObjective f g xStar).toReal ≤
          ‖x 0 - xStar‖ ^ 2 / (2 * η * (k : ℝ)) := by
  rcases hmethod with ⟨hconv, hg, hη, hηL, hprox⟩
  let fStar : ℝ := (proximalCompositeObjective f g xStar).toReal
  let Fbar : ℕ → ℝ := fun j => (proximalCompositeObjective f g (x j)).toReal
  let A : ℝ := 1 / (2 * η)
  have hA : 0 < A := by dsimp [A]; exact one_div_pos.mpr (mul_pos (by norm_num) hη)
  have hStarTop := proximalCompositeMinimizer_ne_top f g xStar hg hmin
  have hpotential (j : ℕ) : Fbar (j + 1) - fStar ≤
      A * (‖x j - xStar‖ ^ 2 - ‖x (j + 1) - xStar‖ ^ 2) := by
    simpa [Fbar, fStar, A] using proximalGradientPotentialStep f g L η
      (x j) xStar (x (j + 1)) hconv hg hη hηL hmin (hprox j)
  have hiterTop (j : ℕ) (hj : 1 ≤ j) : g (x j) ≠ ⊤ := by
    have h := proximalOutput_ne_top g η
      (x (j - 1) - η • gradient f (x (j - 1))) xStar (x (j - 1 + 1))
      hg hη hStarTop (hprox (j - 1))
    simpa only [Nat.sub_add_cancel hj] using h
  have hmonoStep (j : ℕ) (hj : 1 ≤ j) : Fbar (j + 1) ≤ Fbar j := by
    have h := proximalGradientMonotoneStep f g L η (x j) (x (j + 1))
      hconv hg hη hηL (hiterTop j hj) (hprox j)
    simpa [Fbar] using h
  have hmonoTo : ∀ m n : ℕ, 1 ≤ m → m ≤ n → Fbar n ≤ Fbar m := by
    intro m n
    induction n generalizing m with
    | zero =>
        intro hm hmn
        omega
    | succ n ih =>
        intro hm hmn
        by_cases hmn' : m ≤ n
        · have hstep := hmonoStep n (by omega)
          exact hstep.trans (ih m hm hmn')
        · have hmeq : m = n + 1 := by omega
          subst m
          exact le_rfl
  have htelescope (j : ℕ) :
      (∑ i ∈ Finset.range j, (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2)) =
        ‖x 0 - xStar‖ ^ 2 - ‖x j - xStar‖ ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  intro k hk
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hsum := Finset.sum_le_sum (s := Finset.range k) (fun i _ => hpotential i)
  have hsumRight :
      (∑ i ∈ Finset.range k, A * (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2)) =
        A * (‖x 0 - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) := by
    rw [← Finset.mul_sum, htelescope]
  rw [hsumRight] at hsum
  have hsumUpper : (∑ i ∈ Finset.range k, (Fbar (i + 1) - fStar)) ≤
      A * ‖x 0 - xStar‖ ^ 2 := by
    calc
      _ ≤ A * (‖x 0 - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) := hsum
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hA)
        nlinarith [sq_nonneg ‖x k - xStar‖]
  have hvalTerm (i : ℕ) (hi : i ∈ Finset.range k) : Fbar k ≤ Fbar (i + 1) := by
    have hi' : i < k := Finset.mem_range.mp hi
    exact hmonoTo (i + 1) k (by omega) (by omega)
  have hvalSum : (k : ℝ) * Fbar k ≤ ∑ i ∈ Finset.range k, Fbar (i + 1) := by
    have h := Finset.sum_le_sum (s := Finset.range k) (fun i hi => hvalTerm i hi)
    simpa [Finset.sum_const, Finset.card_range] using h
  have hsumGap : (∑ i ∈ Finset.range k, (Fbar (i + 1) - fStar)) =
      (∑ i ∈ Finset.range k, Fbar (i + 1)) - (k : ℝ) * fStar := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_range]
  have hsumLower : (k : ℝ) * (Fbar k - fStar) ≤
      ∑ i ∈ Finset.range k, (Fbar (i + 1) - fStar) := by
    rw [hsumGap]
    calc
      (k : ℝ) * (Fbar k - fStar) = (k : ℝ) * Fbar k - (k : ℝ) * fStar := by ring
      _ ≤ (∑ i ∈ Finset.range k, Fbar (i + 1)) - (k : ℝ) * fStar :=
        sub_le_sub_right hvalSum _
  have hfinalMul : (k : ℝ) * (Fbar k - fStar) ≤ A * ‖x 0 - xStar‖ ^ 2 :=
    hsumLower.trans hsumUpper
  have hAeq : (2 * η) * A = 1 := by
    dsimp [A]
    field_simp [ne_of_gt hη] <;> ring
  have hscale : (k : ℝ) * (Fbar k - fStar) * (2 * η) ≤ ‖x 0 - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hfinalMul (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hη))
    calc
      (k : ℝ) * (Fbar k - fStar) * (2 * η) = (2 * η) * ((k : ℝ) * (Fbar k - fStar)) := by ring
      _ ≤ (2 * η) * (A * ‖x 0 - xStar‖ ^ 2) := hmul
      _ = ((2 * η) * A) * ‖x 0 - xStar‖ ^ 2 := by ring
      _ = 1 * ‖x 0 - xStar‖ ^ 2 := by rw [hAeq]
      _ = ‖x 0 - xStar‖ ^ 2 := by ring
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hη) hkR)).2
  calc
    (Fbar k - fStar) * (2 * η * (k : ℝ)) =
        (k : ℝ) * (Fbar k - fStar) * (2 * η) := by ring
    _ ≤ ‖x 0 - xStar‖ ^ 2 := hscale








/-- One stochastic-gradient iteration uses the sampled gradient estimate in place of the exact gradient. -/
@[book_ref "oc-u4-def-sgd"]
def StochasticGradientUpdate {n : ℕ} (x g : Point n) (η : ℝ) : Point n :=
  x - η • g

open MeasureTheory

/-- A conditionally unbiased stochastic-gradient oracle with bounded conditional variance.
The listed square-integrability conditions are the moments needed to take expectations in the descent argument. -/
def IsStochasticGradientOracle {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (x g : ℕ → Ω → Point n) (f : Point n → ℝ) (sigmaSq : ℝ) : Prop :=
  ∀ k, AEStronglyMeasurable[history k] (fun ω => gradient f (x k ω)) P ∧
    Integrable (g k) P ∧
    Integrable (fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2) P ∧
    Integrable (fun ω => ‖gradient f (x k ω)‖ ^ 2) P ∧
    Integrable (fun ω => ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ) P ∧
    MeasureTheory.condExp (history k) P (g k) =ᵐ[P] (fun ω => gradient f (x k ω)) ∧
    (∀ᵐ ω ∂P, MeasureTheory.condExp (history k) P
      (fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2) ω ≤ sigmaSq)

/-- A stochastic trajectory indexed by an increasing history filtration. -/
def IsStochasticGradientProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (x g : ℕ → Ω → Point n) (η : ℕ → ℝ) : Prop :=
  (∀ k, history k ≤ ‹MeasurableSpace Ω›) ∧
  (∀ k, history k ≤ history (k + 1)) ∧
  (∀ k, AEStronglyMeasurable[history k] (x k) P) ∧
  (∀ k ω, x (k + 1) ω = StochasticGradientUpdate (x k ω) (g k ω) (η k))

/-- The conditional variance bound integrates to the usual unconditional second-moment bound. -/
private theorem stochasticGradientNoiseVarianceIntegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (history : ℕ → MeasurableSpace Ω) (x g : ℕ → Ω → Point n)
    (f : Point n → ℝ) (sigmaSq : ℝ) (k : ℕ)
    (hfilter : history k ≤ ‹MeasurableSpace Ω›)
    (horacle : IsStochasticGradientOracle P history x g f sigmaSq) :
    ∫ ω, ‖g k ω - gradient f (x k ω)‖ ^ 2 ∂P ≤ sigmaSq := by
  rcases horacle k with ⟨_, _, hnoiseInt, _, _, _, hvariance⟩
  calc
    ∫ ω, ‖g k ω - gradient f (x k ω)‖ ^ 2 ∂P =
        ∫ ω, MeasureTheory.condExp (history k) P
          (fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2) ω ∂P := by
            exact (MeasureTheory.integral_condExp hfilter).symm
    _ ≤ ∫ _ω, sigmaSq ∂P :=
      MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp (integrable_const _) hvariance
    _ = sigmaSq := by simp

/-- The centered stochastic error is orthogonal in expectation to the adapted gradient. -/
private theorem stochasticGradientNoiseInnerIntegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (history : ℕ → MeasurableSpace Ω) (x g : ℕ → Ω → Point n)
    (f : Point n → ℝ) (sigmaSq : ℝ) (k : ℕ)
    (hfilter : history k ≤ ‹MeasurableSpace Ω›)
    (horacle : IsStochasticGradientOracle P history x g f sigmaSq) :
    ∫ ω, ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ ∂P = 0 := by
  rcases horacle k with ⟨hgradAdapted, hgInt, _, _, hcrossInt, hmean, _⟩
  let u : Ω → Point n := fun ω => gradient f (x k ω)
  let e : Ω → Point n := fun ω => g k ω - u ω
  let cross : Ω → ℝ := fun ω => ⟪u ω, e ω⟫_ℝ
  have hgradInt : Integrable u P := by
    have h : Integrable (MeasureTheory.condExp (history k) P (g k)) P :=
      MeasureTheory.integrable_condExp
    exact h.congr (by simpa [u] using hmean)
  have heInt : Integrable e P := by
    exact hgInt.sub hgradInt
  have hcondGrad : MeasureTheory.condExp (history k) P u =ᵐ[P] u := by
    exact MeasureTheory.condExp_of_aestronglyMeasurable' hfilter
      (by simpa [u] using hgradAdapted) hgradInt
  have hmean' : MeasureTheory.condExp (history k) P (g k) =ᵐ[P] u := by
    simpa [u] using hmean
  have hcondNoise : MeasureTheory.condExp (history k) P e =ᵐ[P] (fun _ => (0 : Point n)) := by
    have hsub : MeasureTheory.condExp (history k) P e =ᵐ[P]
        MeasureTheory.condExp (history k) P (g k) -
          MeasureTheory.condExp (history k) P u := by
      change MeasureTheory.condExp (history k) P (g k - u) =ᵐ[P]
        (MeasureTheory.condExp (history k) P (g k) -
          MeasureTheory.condExp (history k) P u)
      exact MeasureTheory.condExp_sub hgInt hgradInt (history k)
    have hdiff :
        (MeasureTheory.condExp (history k) P (g k) -
          MeasureTheory.condExp (history k) P u) =ᵐ[P] (u - u) :=
      hmean'.sub hcondGrad
    calc
      MeasureTheory.condExp (history k) P e =ᵐ[P]
          MeasureTheory.condExp (history k) P (g k) -
            MeasureTheory.condExp (history k) P u := hsub
      _ =ᵐ[P] (u - u) := hdiff
      _ =ᵐ[P] (fun _ => (0 : Point n)) := by
        filter_upwards with ω
        simp
  have hcondCross : MeasureTheory.condExp (history k) P cross =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hcrossInt' : Integrable (fun ω => (innerSL ℝ) (u ω) (e ω)) P := by
      simpa only [innerSL_apply_apply ℝ, u, e] using hcrossInt
    have hpull := MeasureTheory.condExp_bilin_of_aestronglyMeasurable_left
      (innerSL ℝ) (by simpa [u] using hgradAdapted) hcrossInt' heInt
    have hpull' : MeasureTheory.condExp (history k) P cross =ᵐ[P]
        (fun ω => ⟪u ω, MeasureTheory.condExp (history k) P e ω⟫_ℝ) := by
      simpa only [cross, innerSL_apply_apply ℝ] using hpull
    calc
      MeasureTheory.condExp (history k) P cross =ᵐ[P]
          (fun ω => ⟪u ω, MeasureTheory.condExp (history k) P e ω⟫_ℝ) := hpull'
      _ =ᵐ[P] (fun _ => (0 : ℝ)) := by
            filter_upwards [hcondNoise] with ω hω
            simp [hω]
  calc
    ∫ ω, ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ ∂P =
        ∫ ω, MeasureTheory.condExp (history k) P cross ω ∂P := by
          simpa only [cross, u, e, innerSL_apply_apply ℝ] using
            (MeasureTheory.integral_condExp hfilter).symm
    _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae hcondCross
    _ = 0 := by simp

/- The oracle's first two conditional moments bound the second moment of its sample. -/
set_option maxHeartbeats 1000000 in
private theorem stochasticGradientSecondMomentBound {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (history : ℕ → MeasurableSpace Ω) (x g : ℕ → Ω → Point n)
    (f : Point n → ℝ) (sigmaSq : ℝ) (k : ℕ)
    (hfilter : history k ≤ ‹MeasurableSpace Ω›)
    (horacle : IsStochasticGradientOracle P history x g f sigmaSq) :
    Integrable (fun ω => ‖g k ω‖ ^ 2) P ∧
      ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P + sigmaSq := by
  rcases horacle k with ⟨_, _, hnoiseInt, hgradSqInt, hcrossInt, _, _⟩
  let u : Ω → Point n := fun ω => gradient f (x k ω)
  let e : Ω → Point n := fun ω => g k ω - u ω
  let noiseSq : Ω → ℝ := fun ω => ‖e ω‖ ^ 2
  let gradSq : Ω → ℝ := fun ω => ‖u ω‖ ^ 2
  let cross : Ω → ℝ := fun ω => ⟪u ω, e ω⟫_ℝ
  let sampleSq : Ω → ℝ := fun ω => ‖g k ω‖ ^ 2
  have hnoiseInt' : Integrable noiseSq P := by simpa [noiseSq, e, u] using hnoiseInt
  have hgradSqInt' : Integrable gradSq P := by simpa [gradSq, u] using hgradSqInt
  have hcrossInt' : Integrable cross P := by simpa [cross, u, e] using hcrossInt
  have hnoiseBound : ∫ ω, noiseSq ω ∂P ≤ sigmaSq := by
    simpa [noiseSq, e, u] using stochasticGradientNoiseVarianceIntegral P history x g f sigmaSq k hfilter horacle
  have hcrossZero : ∫ ω, cross ω ∂P = 0 := by
    simpa [cross, u, e] using stochasticGradientNoiseInnerIntegral P history x g f sigmaSq k hfilter horacle
  have hnorm (ω : Ω) : sampleSq ω = noiseSq ω + gradSq ω + 2 * cross ω := by
    dsimp [sampleSq, noiseSq, gradSq, cross, e, u]
    calc
      ‖g k ω‖ ^ 2 = ‖(g k ω - gradient f (x k ω)) + gradient f (x k ω)‖ ^ 2 := by
        congr 1
        abel
      _ = ‖g k ω - gradient f (x k ω)‖ ^ 2 +
          ‖gradient f (x k ω)‖ ^ 2 +
          2 * ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ := by
        rw [norm_add_sq_real, real_inner_comm]
        ring
  have hbaseInt : Integrable (fun ω => (noiseSq ω + gradSq ω) + 2 * cross ω) P :=
    (hnoiseInt'.add hgradSqInt').add (hcrossInt'.const_mul 2)
  have hsampleInt : Integrable sampleSq P := by
    apply hbaseInt.congr
    exact ae_of_all P (fun ω => (hnorm ω).symm)
  have hintegral : ∫ ω, sampleSq ω ∂P =
      (∫ ω, noiseSq ω ∂P) + (∫ ω, gradSq ω ∂P) + 2 * (∫ ω, cross ω ∂P) := by
    calc
      ∫ ω, sampleSq ω ∂P =
          ∫ ω, (noiseSq ω + gradSq ω) + 2 * cross ω ∂P :=
        integral_congr_ae (ae_of_all P hnorm)
      _ = (∫ ω, noiseSq ω + gradSq ω ∂P) +
          (∫ ω, 2 * cross ω ∂P) := by
        exact integral_add (hnoiseInt'.add hgradSqInt') (hcrossInt'.const_mul 2)
      _ = _ := by rw [integral_add hnoiseInt' hgradSqInt', integral_const_mul]
  rw [hcrossZero, mul_zero, add_zero] at hintegral
  refine ⟨hsampleInt, ?_⟩
  calc
    ∫ ω, ‖g k ω‖ ^ 2 ∂P = ∫ ω, sampleSq ω ∂P := by rfl
    _ = (∫ ω, noiseSq ω ∂P) + (∫ ω, gradSq ω ∂P) := hintegral
    _ ≤ (∫ ω, gradSq ω ∂P) + sigmaSq := by nlinarith [hnoiseBound]
    _ = _ := by simp [gradSq, u]

/-- The expected one-step recurrence follows from descent and the conditional oracle moments. -/
private theorem stochasticGradientExpectedRecurrence {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (history : ℕ → MeasurableSpace Ω) (f : Point n → ℝ)
    (x g : ℕ → Ω → Point n) (xStar : Point n) (μ L : ℝ) (steps : ℕ → ℝ) (sigmaSq : ℝ)
    (hprocess : IsStochasticGradientProcess P history x g steps)
    (hsmooth : HasLipschitzGradient Set.univ f L) (hμ : 0 < μ)
    (hstrong : ∀ u v, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ + (μ / 2) * ‖v - u‖ ^ 2)
    (_hmin : ∀ z, f xStar ≤ f z)
    (horacle : IsStochasticGradientOracle P history x g f sigmaSq)
    (hηSchedule : ∀ j, 0 < steps j ∧ steps j ≤ 1 / L)
    (hobjective : ∀ k, Integrable (fun ω => f (x k ω)) P) (k : ℕ) :
    ∫ ω, f (x (k + 1) ω) - f xStar ∂P ≤
      (1 - μ * steps k) * (∫ ω, f (x k ω) - f xStar ∂P) +
        (L * (steps k) ^ 2 * sigmaSq) / 2 := by
  let η : ℝ := steps k
  have hη : 0 < η ∧ η ≤ 1 / L := by simpa [η] using hηSchedule k
  have hfilter : history k ≤ ‹MeasurableSpace Ω› := hprocess.1 k
  rcases horacle k with ⟨_, _, _, hgradSqInt, hcrossInt, _, _⟩
  let gap : ℕ → Ω → ℝ := fun j ω => f (x j ω) - f xStar
  let gradSq : Ω → ℝ := fun ω => ‖gradient f (x k ω)‖ ^ 2
  let sampleSq : Ω → ℝ := fun ω => ‖g k ω‖ ^ 2
  let innerNoise : Ω → ℝ := fun ω =>
    ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ
  let innerSample : Ω → ℝ := fun ω => ⟪gradient f (x k ω), g k ω⟫_ℝ
  let rhs : Ω → ℝ := fun ω => gap k ω - η * innerSample ω + (L * η ^ 2 / 2) * sampleSq ω
  have hgapInt (j : ℕ) : Integrable (gap j) P := by
    apply ((hobjective j).sub (integrable_const (f xStar))).congr
    filter_upwards with ω
    rfl
  have hgradSqInt' : Integrable gradSq P := by simpa [gradSq] using hgradSqInt
  have hsampleInfo := stochasticGradientSecondMomentBound P history x g f sigmaSq k hfilter horacle
  have hsampleInt : Integrable sampleSq P := by
    simpa [sampleSq] using hsampleInfo.1
  have hsampleBound : ∫ ω, sampleSq ω ∂P ≤ (∫ ω, gradSq ω ∂P) + sigmaSq := by
    simpa [sampleSq, gradSq] using hsampleInfo.2
  have hinnerNoiseInt : Integrable innerNoise P := by
    simpa [innerNoise] using hcrossInt
  have hinnerDecomp (ω : Ω) : innerSample ω = innerNoise ω + gradSq ω := by
    dsimp [innerSample, innerNoise, gradSq]
    calc
      ⟪gradient f (x k ω), g k ω⟫_ℝ =
          ⟪gradient f (x k ω), (g k ω - gradient f (x k ω)) + gradient f (x k ω)⟫_ℝ := by
        congr 1
        abel
      _ = ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ +
          ‖gradient f (x k ω)‖ ^ 2 := by
        rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hinnerInt : Integrable innerSample P := by
    apply (hinnerNoiseInt.add hgradSqInt').congr
    exact ae_of_all P (fun ω => (hinnerDecomp ω).symm)
  have hcrossZero := stochasticGradientNoiseInnerIntegral P history x g f sigmaSq k hfilter horacle
  have hinnerExpectation : ∫ ω, innerSample ω ∂P = ∫ ω, gradSq ω ∂P := by
    calc
      ∫ ω, innerSample ω ∂P = ∫ ω, innerNoise ω + gradSq ω ∂P :=
        integral_congr_ae (ae_of_all P hinnerDecomp)
      _ = _ := by rw [integral_add hinnerNoiseInt hgradSqInt', hcrossZero]; simp
  have hdescentPoint (ω : Ω) :
      f (x (k + 1) ω) ≤ f (x k ω) - η * innerSample ω +
        (L * η ^ 2 / 2) * sampleSq ω := by
    have hdescent := descentLemma (C := Set.univ) (f := f) (L := L)
      convex_univ hsmooth (x k ω) (x (k + 1) ω) (Set.mem_univ _) (Set.mem_univ _)
    rw [hprocess.2.2.2 k ω, StochasticGradientUpdate] at hdescent
    have hdiff : (x k ω - η • g k ω) - x k ω = -(η • g k ω) := by abel
    rw [hdiff] at hdescent
    have hinner : ⟪gradient f (x k ω), -(η • g k ω)⟫_ℝ =
        -η * innerSample ω := by
      dsimp [innerSample]
      rw [inner_neg_right, real_inner_smul_right]
      ring
    have hnorm : ‖-(η • g k ω)‖ ^ 2 = η ^ 2 * sampleSq ω := by
      dsimp [sampleSq]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη.1]
      ring
    calc
      f (x (k + 1) ω) = f (x k ω - η • g k ω) := by
        rw [hprocess.2.2.2 k ω, StochasticGradientUpdate]
      _ ≤ f (x k ω) + ⟪gradient f (x k ω), -(η • g k ω)⟫_ℝ +
          (L / 2) * ‖-(η • g k ω)‖ ^ 2 := hdescent
      _ = f (x k ω) - η * innerSample ω +
          (L * η ^ 2 / 2) * sampleSq ω := by
        rw [hinner, hnorm]
        ring
  have hgapDescent (ω : Ω) :
      gap (k + 1) ω ≤ rhs ω := by
    have h := hdescentPoint ω
    dsimp [gap, rhs]
    linarith
  have hRhsInt : Integrable rhs P := by
    dsimp [rhs]
    exact ((hgapInt k).sub (hinnerInt.const_mul η)).add
      (hsampleInt.const_mul (L * η ^ 2 / 2))
  have hIntegralDescent : ∫ ω, gap (k + 1) ω ∂P ≤ ∫ ω, rhs ω ∂P :=
    integral_mono_ae (hgapInt (k + 1)) hRhsInt (ae_of_all P hgapDescent)
  have hsampleIntegralScale :
      ∫ ω, (L * η ^ 2 / 2) * sampleSq ω ∂P =
        (L * η ^ 2 / 2) * (∫ ω, sampleSq ω ∂P) :=
    integral_const_mul (L * η ^ 2 / 2) sampleSq
  have hinnerIntegralScale :
      ∫ ω, η * innerSample ω ∂P = η * (∫ ω, innerSample ω ∂P) :=
    integral_const_mul η innerSample
  have hIntegralRhs : ∫ ω, rhs ω ∂P =
      (∫ ω, gap k ω ∂P) - η * (∫ ω, innerSample ω ∂P) +
        (L * η ^ 2 / 2) * (∫ ω, sampleSq ω ∂P) := by
    dsimp [rhs]
    calc
      ∫ ω, (gap k ω - η * innerSample ω) + (L * η ^ 2 / 2) * sampleSq ω ∂P =
          (∫ ω, gap k ω - η * innerSample ω ∂P) +
            (∫ ω, (L * η ^ 2 / 2) * sampleSq ω ∂P) :=
        integral_add ((hgapInt k).sub (hinnerInt.const_mul η))
          (hsampleInt.const_mul (L * η ^ 2 / 2))
      _ = _ := by
        rw [integral_sub (hgapInt k) (hinnerInt.const_mul η),
          hinnerIntegralScale, hsampleIntegralScale]
  have hbase : ∫ ω, gap (k + 1) ω ∂P ≤
      (∫ ω, gap k ω ∂P) - η * (∫ ω, gradSq ω ∂P) +
        (L * η ^ 2 / 2) * (∫ ω, sampleSq ω ∂P) := by
    calc
      _ ≤ ∫ ω, rhs ω ∂P := hIntegralDescent
      _ = _ := by rw [hIntegralRhs, hinnerExpectation]
  have hscale : 0 ≤ L * η ^ 2 / 2 :=
    div_nonneg (mul_nonneg (le_of_lt hsmooth.1) (sq_nonneg η)) (by norm_num)
  have hsampleScaled := mul_le_mul_of_nonneg_left hsampleBound hscale
  have hbase' : ∫ ω, gap (k + 1) ω ∂P ≤
      (∫ ω, gap k ω ∂P) - η * (∫ ω, gradSq ω ∂P) +
        (L * η ^ 2 / 2) * ((∫ ω, gradSq ω ∂P) + sigmaSq) := by
    nlinarith [hbase, hsampleScaled]
  have hLη : L * η ≤ 1 := by
    have h := (le_div_iff₀ hsmooth.1).mp hη.2
    nlinarith [h]
  have hfactor : η / 2 ≤ η * (1 - L * η / 2) := by
    have hnonneg : 0 ≤ 1 - L * η := by linarith
    have hmul : 0 ≤ η * (1 - L * η) := mul_nonneg (le_of_lt hη.1) hnonneg
    nlinarith [hmul]
  have hgradNonneg : 0 ≤ ∫ ω, gradSq ω ∂P :=
    integral_nonneg_of_ae (ae_of_all P (fun ω => sq_nonneg ‖gradient f (x k ω)‖))
  have hbase'' : ∫ ω, gap (k + 1) ω ∂P ≤
      (∫ ω, gap k ω ∂P) - η * (1 - L * η / 2) * (∫ ω, gradSq ω ∂P) +
        (L * η ^ 2 * sigmaSq) / 2 := by
    dsimp [gap] at *
    nlinarith [hbase']
  have hplPoint (ω : Ω) :
      2 * μ * gap k ω ≤ gradSq ω := by
    simpa [gap, gradSq] using stronglyConvexGradientPL f μ hμ hstrong (x k ω) xStar
  have hplIntegral : 2 * μ * (∫ ω, gap k ω ∂P) ≤ ∫ ω, gradSq ω ∂P := by
    have h := integral_mono_ae ((hgapInt k).const_mul (2 * μ)) hgradSqInt'
      (ae_of_all P hplPoint)
    simpa only [integral_const_mul] using h
  have hdecrease :
      (∫ ω, gap k ω ∂P) - η * (1 - L * η / 2) * (∫ ω, gradSq ω ∂P) ≤
        (∫ ω, gap k ω ∂P) - (η / 2) * (∫ ω, gradSq ω ∂P) := by
    have hmul := mul_nonneg (sub_nonneg.mpr hfactor) hgradNonneg
    nlinarith [hmul]
  have hplScale := mul_le_mul_of_nonneg_left hplIntegral
    (div_nonneg (le_of_lt hη.1) (by norm_num : (0 : ℝ) ≤ 2))
  have hplDecrease :
      (∫ ω, gap k ω ∂P) - (η / 2) * (∫ ω, gradSq ω ∂P) ≤
        (1 - μ * η) * (∫ ω, gap k ω ∂P) := by
    nlinarith [hplScale]
  dsimp [gap] at hbase'' ⊢
  calc
    ∫ ω, f (x (k + 1) ω) - f xStar ∂P ≤
        (∫ ω, f (x k ω) - f xStar ∂P) -
          η * (1 - L * η / 2) * (∫ ω, gradSq ω ∂P) + (L * η ^ 2 * sigmaSq) / 2 := hbase''
    _ ≤ (1 - μ * η) * (∫ ω, f (x k ω) - f xStar ∂P) +
          (L * η ^ 2 * sigmaSq) / 2 := by linarith [hdecrease, hplDecrease]

/-- The noise-floor recursion for a trajectory with integrable objective values. -/
theorem stochasticGradientNoiseFloorOfIntegrableTrajectory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar : Point n)
    (μ L η sigmaSq : ℝ)
    (hprocess : IsStochasticGradientProcess P history x g (fun _ => η))
    (hsmooth : HasLipschitzGradient Set.univ f L) (hμ : 0 < μ)
    (hstrong : ∀ u v, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ + (μ / 2) * ‖v - u‖ ^ 2)
    (hmin : ∀ z, f xStar ≤ f z)
    (horacle : IsStochasticGradientOracle P history x g f sigmaSq)
    (hη : 0 < η ∧ η ≤ 1 / L)
    (hobjective : ∀ k, Integrable (fun ω => f (x k ω)) P) :
    ∀ k : ℕ,
      ∫ ω, f (x k ω) - f xStar ∂P ≤
        (1 - μ * η) ^ k * (∫ ω, f (x 0 ω) - f xStar ∂P) +
          (L * η * sigmaSq) / (2 * μ) := by
  let expected : ℕ → ℝ := fun j => ∫ ω, f (x j ω) - f xStar ∂P
  let q : ℝ := 1 - μ * η
  let noiseFloor : ℝ := (L * η * sigmaSq) / (2 * μ)
  have hvariance0 := stochasticGradientNoiseVarianceIntegral P history x g f sigmaSq 0
    (hprocess.1 0) horacle
  have hnoiseNonneg : 0 ≤ ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ 2 ∂P :=
    integral_nonneg_of_ae (ae_of_all P (fun ω => sq_nonneg _))
  have hsigma : 0 ≤ sigmaSq := hnoiseNonneg.trans hvariance0
  have hfloorNonneg : 0 ≤ noiseFloor := by
    dsimp [noiseFloor]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt hsmooth.1) (le_of_lt hη.1)) hsigma)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hμ))
  intro k
  by_cases hn : 0 < n
  · let z : ℕ → Point n := fun j =>
      Nat.rec (0 : Point n) (fun _ y => y - (1 / L) • gradient f y) j
    have hz (j : ℕ) : z (j + 1) = z j - (1 / L) • gradient f (z j) := by
      simp [z]
    have hgd : GradientDescent f z (fun _ => 1 / L) := by
      refine ⟨?_, ?_, ?_⟩
      · intro y
        exact hsmooth.2.1 y (Set.mem_univ y)
      · intro j
        exact one_div_pos.mpr hsmooth.1
      · intro j
        exact hz j
    have hμL : μ ≤ L :=
      (strongConvexGradientDescentRate hn f z xStar μ L hsmooth hμ hstrong hmin hgd).1
    have hηscale : μ * η ≤ μ * (1 / L) :=
      mul_le_mul_of_nonneg_left hη.2 (le_of_lt hμ)
    have hratio : μ * (1 / L) ≤ 1 := by
      simpa [div_eq_mul_inv] using (div_le_one hsmooth.1).2 hμL
    have hμη : μ * η ≤ 1 := hηscale.trans hratio
    have hq : 0 ≤ q := by dsimp [q]; linarith
    let noiseAdd : ℝ := (L * η ^ 2 * sigmaSq) / 2
    have hbalance : q * noiseFloor + noiseAdd = noiseFloor := by
      dsimp [q, noiseFloor, noiseAdd]
      field_simp [ne_of_gt hμ] <;> ring
    have hrec (j : ℕ) : expected (j + 1) ≤ q * expected j + noiseAdd := by
      simpa [expected, q, noiseAdd] using
        stochasticGradientExpectedRecurrence P history f x g xStar μ L (fun _ => η) sigmaSq
          hprocess hsmooth hμ hstrong hmin horacle (fun _ => hη) hobjective j
    have hiter : ∀ j : ℕ, expected j ≤ q ^ j * expected 0 + noiseFloor := by
      intro j
      induction j with
      | zero =>
          simpa only [pow_zero, one_mul] using
            (le_add_of_nonneg_right hfloorNonneg : expected 0 ≤ expected 0 + noiseFloor)
      | succ j ih =>
          have hmul := mul_le_mul_of_nonneg_left ih hq
          calc
            expected (j + 1) ≤ q * expected j + noiseAdd := hrec j
            _ ≤ q * (q ^ j * expected 0 + noiseFloor) + noiseAdd := by nlinarith [hmul]
            _ = q ^ (j + 1) * expected 0 + noiseFloor := by
              rw [pow_succ]
              calc
                q * (q ^ j * expected 0 + noiseFloor) + noiseAdd =
                    q * (q ^ j * expected 0) + (q * noiseFloor + noiseAdd) := by ring
                _ = q * (q ^ j * expected 0) + noiseFloor := by rw [hbalance]
                _ = (q ^ j * q) * expected 0 + noiseFloor := by ring
    simpa [expected, q, noiseFloor] using hiter k
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hzeroGap (j : ℕ) : expected j = 0 := by
      dsimp [expected]
      calc
        ∫ ω, f (x j ω) - f xStar ∂P = ∫ _ω, (0 : ℝ) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          have hx : x j ω = xStar := Subsingleton.elim _ _
          simp [hx]
        _ = 0 := by simp
    have hgoal : expected k ≤ q ^ k * expected 0 + noiseFloor := by
      rw [hzeroGap k, hzeroGap 0]
      simpa using hfloorNonneg
    simpa [expected, q, noiseFloor] using hgoal

/-- A finite-variance oracle, before trajectory moments are derived. -/
def IsStochasticGradientNoiseOracle {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (x g : ℕ → Ω → Point n) (f : Point n → ℝ) (sigmaSq : ℝ) : Prop :=
  ∀ k, AEStronglyMeasurable (g k) P ∧
    Integrable (fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2) P ∧
    MeasureTheory.condExp (history k) P (g k) =ᵐ[P] (fun ω => gradient f (x k ω)) ∧
    (∀ᵐ ω ∂P, MeasureTheory.condExp (history k) P
      (fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2) ω ≤ sigmaSq)

private theorem stochasticGradientGradientAdapted {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (history : ℕ → MeasurableSpace Ω) (f : Point n → ℝ) (L : ℝ)
    (x : ℕ → Ω → Point n)
    (hx : ∀ k, AEStronglyMeasurable[history k] (x k) P)
    (hsmooth : HasLipschitzGradient Set.univ f L) (k : ℕ) :
    AEStronglyMeasurable[history k] (fun ω => gradient f (x k ω)) P := by
  have hgradLip : LipschitzOnWith L.toNNReal (gradient f) Set.univ := by
    apply (lipschitzOnWith_iff_dist_le_mul (K := L.toNNReal)).2
    intro a ha b hb
    simpa [dist_eq_norm, Real.coe_toNNReal L (le_of_lt hsmooth.1)] using
      hsmooth.2.2 a ha b hb
  have hgradCont : Continuous (gradient f) := continuousOn_univ.mp hgradLip.continuousOn
  exact hgradCont.comp_aestronglyMeasurable (hx k)

set_option maxHeartbeats 1000000 in
private theorem stochasticGradientStepMemLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar : Point n)
    (L : ℝ) (η : ℕ → ℝ)
    (hprocess : IsStochasticGradientProcess P history x g η)
    (hsmooth : HasLipschitzGradient Set.univ f L)
    (horacle : IsStochasticGradientNoiseOracle P history x g f sigmaSq)
    (k : ℕ) (hx : MemLp (fun ω => x k ω - xStar) 2 P) :
    MemLp (fun ω => gradient f (x k ω)) 2 P ∧
      MemLp (fun ω => g k ω - gradient f (x k ω)) 2 P ∧ MemLp (g k) 2 P := by
  let grad : Ω → Point n := fun ω => gradient f (x k ω)
  let noise : Ω → Point n := fun ω => g k ω - grad ω
  have hgradAdapted := stochasticGradientGradientAdapted P history f L x hprocess.2.2.1
    hsmooth k
  have hgradAEM : AEStronglyMeasurable grad P := hgradAdapted.mono (hprocess.1 k)
  have hgradBound (ω : Ω) : ‖grad ω‖ ≤ ‖gradient f xStar‖ + L • ‖x k ω - xStar‖ := by
    have hlip := hsmooth.2.2 (x k ω) (Set.mem_univ _) xStar (Set.mem_univ _)
    calc
      ‖grad ω‖ = ‖(gradient f (x k ω) - gradient f xStar) + gradient f xStar‖ := by
        congr 1
        dsimp [grad]
        abel
      _ ≤ ‖gradient f (x k ω) - gradient f xStar‖ + ‖gradient f xStar‖ := norm_add_le _ _
      _ ≤ L * ‖x k ω - xStar‖ + ‖gradient f xStar‖ := by
        gcongr
      _ = ‖gradient f xStar‖ + L • ‖x k ω - xStar‖ := by
        simp [smul_eq_mul, add_comm]
  have hmajor : MemLp (fun ω => ‖gradient f xStar‖ + L • ‖x k ω - xStar‖) 2 P := by
    exact (memLp_const (‖gradient f xStar‖ : ℝ) : MemLp (fun _ : Ω => ‖gradient f xStar‖) 2 P).add
      (hx.norm.const_smul L)
  have hgradMem : MemLp grad 2 P := by
    apply hmajor.mono' hgradAEM
    exact ae_of_all P (fun ω => hgradBound ω)
  have hnoiseAEM : AEStronglyMeasurable noise P := (horacle k).1.sub hgradAEM
  have hnoiseSq : Integrable (fun ω => ‖noise ω‖ ^ 2) P := by
    simpa [noise, grad] using (horacle k).2.1
  have hnoiseMem : MemLp noise 2 P := (memLp_two_iff_integrable_sq_norm hnoiseAEM).2 hnoiseSq
  have hsampleMem : MemLp (g k) 2 P := by
    have hsum : MemLp (fun ω => noise ω + grad ω) 2 P := hnoiseMem.add hgradMem
    apply hsum.congr_norm (horacle k).1
    filter_upwards with ω
    simp [noise, grad]
  exact ⟨by simpa [grad] using hgradMem, by simpa [noise, grad] using hnoiseMem, hsampleMem⟩

private theorem stochasticGradientTrajectoryMemLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar : Point n)
    (L : ℝ) (η : ℕ → ℝ) (sigmaSq : ℝ)
    (hprocess : IsStochasticGradientProcess P history x g η)
    (hsmooth : HasLipschitzGradient Set.univ f L)
    (horacle : IsStochasticGradientNoiseOracle P history x g f sigmaSq)
    (x0 : Point n) (hinit : x 0 = fun _ => x0) :
    ∀ k, MemLp (fun ω => x k ω - xStar) 2 P := by
  intro k
  induction k with
  | zero =>
      simpa [hinit] using (memLp_const (x0 - xStar) : MemLp (fun _ : Ω => x0 - xStar) 2 P)
  | succ k ih =>
      have hstep := stochasticGradientStepMemLp P history f x g xStar L η hprocess hsmooth
        horacle k ih
      have hnextEq : (fun ω => x (k + 1) ω - xStar) =
          (fun ω => (x k ω - xStar) - η k • g k ω) := by
        funext ω
        rw [hprocess.2.2.2 k ω, StochasticGradientUpdate]
        abel
      rw [hnextEq]
      exact ih.sub (hstep.2.2.const_smul (η k))

private theorem stochasticGradientNoiseOracleToStrong {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar : Point n)
    (L : ℝ) (η : ℕ → ℝ) (sigmaSq : ℝ)
    (hprocess : IsStochasticGradientProcess P history x g η)
    (hsmooth : HasLipschitzGradient Set.univ f L)
    (horacle : IsStochasticGradientNoiseOracle P history x g f sigmaSq)
    (htrajectory : ∀ k, MemLp (fun ω => x k ω - xStar) 2 P) :
    IsStochasticGradientOracle P history x g f sigmaSq := by
  intro k
  let grad : Ω → Point n := fun ω => gradient f (x k ω)
  let noise : Ω → Point n := fun ω => g k ω - grad ω
  have hgradAdapted := stochasticGradientGradientAdapted P history f L x hprocess.2.2.1
    hsmooth k
  have hgradAEM : AEStronglyMeasurable grad P := hgradAdapted.mono (hprocess.1 k)
  have hmoments := stochasticGradientStepMemLp P history f x g xStar L η hprocess hsmooth
    horacle k (htrajectory k)
  have hnoiseSq : Integrable (fun ω => ‖noise ω‖ ^ 2) P := by
    simpa [noise, grad] using (horacle k).2.1
  have hgradSq : Integrable (fun ω => ‖grad ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hgradAEM).1 hmoments.1
  have hgradInt : Integrable grad P := hmoments.1.integrable (by norm_num)
  have hnoiseInt : Integrable noise P := hmoments.2.1.integrable (by norm_num)
  have hsampleInt : Integrable (g k) P := hmoments.2.2.integrable (by norm_num)
  have hnoiseAEM : AEStronglyMeasurable noise P := hmoments.2.1.aestronglyMeasurable
  have hgradNormMem : MemLp (fun ω => ‖grad ω‖) 2 P := hmoments.1.norm
  have hnoiseNormMem : MemLp (fun ω => ‖noise ω‖) 2 P := hmoments.2.1.norm
  have hcrossBoundInt : Integrable (fun ω => ‖grad ω‖ * ‖noise ω‖) P :=
    hgradNormMem.integrable_mul hnoiseNormMem
  have hcrossAEM : AEStronglyMeasurable (fun ω => ⟪grad ω, noise ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable (hgradAEM.prodMk hnoiseAEM)
  have hcrossInt : Integrable (fun ω => ⟪gradient f (x k ω), g k ω - gradient f (x k ω)⟫_ℝ) P := by
    apply hcrossBoundInt.mono' hcrossAEM
    exact ae_of_all P (fun ω => norm_inner_le_norm (grad ω) (noise ω))
  exact ⟨hgradAdapted, hsampleInt, hnoiseSq, hgradSq, hcrossInt,
    (horacle k).2.2.1, (horacle k).2.2.2⟩

private theorem stochasticGradientObjectiveIntegrable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar : Point n)
    (L : ℝ) (η : ℕ → ℝ)
    (hprocess : IsStochasticGradientProcess P history x g η)
    (hsmooth : HasLipschitzGradient Set.univ f L) (hmin : ∀ z, f xStar ≤ f z)
    (htrajectory : ∀ k, MemLp (fun ω => x k ω - xStar) 2 P) :
    ∀ k, Integrable (fun ω => f (x k ω)) P := by
  have hfCont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (hsmooth.2.1 z (Set.mem_univ z)).continuousAt
  intro k
  let gap : Ω → ℝ := fun ω => f (x k ω) - f xStar
  have hxAEM : AEStronglyMeasurable (x k) P := (hprocess.2.2.1 k).mono (hprocess.1 k)
  have hgapAEM : AEStronglyMeasurable gap P := by
    exact (hfCont.comp_aestronglyMeasurable hxAEM).sub aestronglyMeasurable_const
  have hnormMem : MemLp (fun ω => ‖x k ω - xStar‖) 2 P := (htrajectory k).norm
  have hnormInt : Integrable (fun ω => ‖x k ω - xStar‖) P := hnormMem.integrable (by norm_num)
  have hnormSqInt : Integrable (fun ω => ‖x k ω - xStar‖ ^ 2) P :=
    (htrajectory k).integrable_norm_pow (by norm_num)
  have hmajorInt : Integrable (fun ω => ‖gradient f xStar‖ * ‖x k ω - xStar‖ +
      (L / 2) * ‖x k ω - xStar‖ ^ 2) P :=
    (hnormInt.const_mul ‖gradient f xStar‖).add (hnormSqInt.const_mul (L / 2))
  have hgapLower (ω : Ω) : 0 ≤ gap ω := by
    dsimp [gap]
    exact sub_nonneg.mpr (hmin (x k ω))
  have hgapUpper (ω : Ω) : gap ω ≤ ‖gradient f xStar‖ * ‖x k ω - xStar‖ +
      (L / 2) * ‖x k ω - xStar‖ ^ 2 := by
    have hdescent := descentLemma (C := Set.univ) (f := f) (L := L)
      convex_univ hsmooth xStar (x k ω) (Set.mem_univ _) (Set.mem_univ _)
    have hinner := real_inner_le_norm (gradient f xStar) (x k ω - xStar)
    dsimp [gap]
    nlinarith [hdescent, hinner]
  have hgapInt : Integrable gap P := by
    apply integrable_of_le_of_le hgapAEM (ae_of_all P hgapLower) (ae_of_all P hgapUpper)
      (integrable_const (0 : ℝ)) hmajorInt
  have hfxInt : Integrable (fun ω => f (x k ω)) P := by
    apply (hgapInt.add (integrable_const (f xStar))).congr
    filter_upwards with ω
    simp [gap]
  exact hfxInt

/-- Constant-step SGD obeys the strongly-convex noise-floor bound from a deterministic start. -/
@[book_ref "oc-u4-thm-sgd-floor"]
theorem stochasticGradientNoiseFloor {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar x0 : Point n)
    (μ L η sigmaSq : ℝ)
    (hprocess : IsStochasticGradientProcess P history x g (fun _ => η))
    (hsmooth : HasLipschitzGradient Set.univ f L) (hμ : 0 < μ)
    (hstrong : ∀ u v, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ + (μ / 2) * ‖v - u‖ ^ 2)
    (hmin : ∀ z, f xStar ≤ f z)
    (horacle : IsStochasticGradientNoiseOracle P history x g f sigmaSq)
    (hη : 0 < η ∧ η ≤ 1 / L) (hinit : x 0 = fun _ => x0) :
    ∀ k : ℕ, ∫ ω, f (x k ω) - f xStar ∂P ≤
      (1 - μ * η) ^ k * (f x0 - f xStar) + (L * η * sigmaSq) / (2 * μ) := by
  have htrajectory := stochasticGradientTrajectoryMemLp P history f x g xStar L (fun _ => η)
    sigmaSq hprocess hsmooth horacle x0 hinit
  have horacleStrong := stochasticGradientNoiseOracleToStrong P history f x g xStar L
    (fun _ => η) sigmaSq hprocess hsmooth horacle htrajectory
  have hobjective := stochasticGradientObjectiveIntegrable P history f x g xStar L (fun _ => η)
    hprocess hsmooth hmin htrajectory
  have hbound := stochasticGradientNoiseFloorOfIntegrableTrajectory P history f x g xStar
    μ L η sigmaSq hprocess hsmooth hμ hstrong hmin horacleStrong hη hobjective
  have hinitGap : (∫ ω, f (x 0 ω) - f xStar ∂P) = f x0 - f xStar := by
    simp [hinit]
  intro k
  simpa only [hinitGap] using hbound k

/-- The offset used by the strongly-convex diminishing-step schedule. -/
noncomputable def stochasticGradientDiminishingOffset (μ L : ℝ) : ℕ := ⌈2 * L / μ⌉₊

/-- The Robbins--Monro schedule used in the diminishing-step result. -/
noncomputable def stochasticGradientDiminishingStep (μ L : ℝ) (k : ℕ) : ℝ :=
  2 / (μ * ((k + stochasticGradientDiminishingOffset μ L : ℕ) : ℝ))

/-- The zero-dimensional space admits a constant smooth, strongly convex objective with μ > L,
so the chapter’s universal k₀ ≥ 2 claim fails without excluding n = 0. -/
theorem stochasticGradientDiminishingZeroDimensionAudit :
    let f : Point 0 → ℝ := fun _ => 0
    HasLipschitzGradient Set.univ f 1 ∧
      (∀ u v : Point 0, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ +
        ((3 : ℝ) / 2) * ‖v - u‖ ^ 2) ∧
      (∀ z, f 0 ≤ f z) ∧ ¬ ((3 : ℝ) ≤ 1) ∧
      (stochasticGradientDiminishingOffset 3 1 = 1 ∧
        ¬ (2 ≤ stochasticGradientDiminishingOffset 3 1)) ∧
      (stochasticGradientDiminishingStep 3 1 0 = (2 : ℝ) / 3 ∧
        0 < stochasticGradientDiminishingStep 3 1 0 ∧
        stochasticGradientDiminishingStep 3 1 0 ≤ 1) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold HasLipschitzGradient
    refine ⟨by norm_num, ?_, ?_⟩
    · intro y hy
      fun_prop
    · intro x hx y hy
      have hxy : x = y := Subsingleton.elim x y
      subst y
      simp
  · intro u v
    have huv : u = v := Subsingleton.elim u v
    subst v
    simp
  · intro z
    simp
  · norm_num
  · constructor
    · norm_num [stochasticGradientDiminishingOffset]
    · have hoff : stochasticGradientDiminishingOffset (3 : ℝ) 1 = 1 := by
        norm_num [stochasticGradientDiminishingOffset]
      rw [hoff]
      norm_num
  · norm_num [stochasticGradientDiminishingStep, stochasticGradientDiminishingOffset]

/-- A full zero-dimensional SGD instance satisfies the stochastic hypotheses as well: both a
constant-step and the proposed diminishing-step process are identically zero, while the stated
offset lower bound still fails. -/
theorem stochasticGradientDiminishingZeroDimensionFullAudit :
    let f : Point 0 → ℝ := fun _ => 0
    let x : ℕ → Unit → Point 0 := fun _ _ => 0
    let g : ℕ → Unit → Point 0 := fun _ _ => 0
    let history : ℕ → MeasurableSpace Unit := fun _ => ⊥
    IsStochasticGradientProcess (Measure.dirac ()) history x g
        (stochasticGradientDiminishingStep 3 1) ∧
      IsStochasticGradientProcess (Measure.dirac ()) history x g (fun _ => (1 : ℝ) / 3) ∧
      HasLipschitzGradient Set.univ f 1 ∧
      0 < (3 : ℝ) ∧
      (∀ u v : Point 0, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ +
        ((3 : ℝ) / 2) * ‖v - u‖ ^ 2) ∧
      (∀ z, f 0 ≤ f z) ∧
      IsStochasticGradientNoiseOracle (Measure.dirac ()) history x g f 0 ∧
      (x 0 = (fun _ => (0 : Point 0))) ∧
      (∀ k, 0 < stochasticGradientDiminishingStep 3 1 k ∧
        stochasticGradientDiminishingStep 3 1 k ≤ 1) ∧
      (stochasticGradientDiminishingOffset 3 1 = 1 ∧
        ¬ (2 ≤ stochasticGradientDiminishingOffset 3 1)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      exact bot_le
    · intro k
      exact le_rfl
    · intro k
      fun_prop
    · intro k ω
      simp [StochasticGradientUpdate]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      exact bot_le
    · intro k
      exact le_rfl
    · intro k
      fun_prop
    · intro k ω
      simp [StochasticGradientUpdate]
  · unfold HasLipschitzGradient
    refine ⟨by norm_num, ?_, ?_⟩
    · intro y hy
      fun_prop
    · intro u hu v hv
      have huv : u = v := Subsingleton.elim u v
      subst v
      simp
  · norm_num
  · intro u v
    have huv : u = v := Subsingleton.elim u v
    subst v
    simp
  · intro z
    simp
  · intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · fun_prop
    · simp
    · simp
    · filter_upwards with ω
      simp
  · rfl
  · intro k
    have hoff : stochasticGradientDiminishingOffset (3 : ℝ) 1 = 1 := by
      norm_num [stochasticGradientDiminishingOffset]
    constructor
    · rw [stochasticGradientDiminishingStep, hoff]
      positivity
    · rw [stochasticGradientDiminishingStep, hoff]
      have hkNat : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkNat
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * ((k + 1 : ℕ) : ℝ))).2
      norm_num
      nlinarith
  · have hoff : stochasticGradientDiminishingOffset (3 : ℝ) 1 = 1 := by
      norm_num [stochasticGradientDiminishingOffset]
    constructor
    · exact hoff
    · rw [hoff]
      norm_num

set_option maxHeartbeats 1000000 in
/-- Diminishing-step `O(1/k)` convergence for strongly convex stochastic gradient on `ℝ^n` (`n ≥ 1`). -/
@[book_ref "oc-u4-prop-sgd-diminishing"]
theorem stochasticGradientDiminishingStepRate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (history : ℕ → MeasurableSpace Ω)
    (f : Point n → ℝ) (x g : ℕ → Ω → Point n) (xStar x0 : Point n)
    (μ L sigmaSq : ℝ) (hn : 0 < n)
    (hprocess : IsStochasticGradientProcess P history x g (stochasticGradientDiminishingStep μ L))
    (hsmooth : HasLipschitzGradient Set.univ f L) (hμ : 0 < μ)
    (hstrong : ∀ u v, f v ≥ f u + ⟪gradient f u, v - u⟫_ℝ + (μ / 2) * ‖v - u‖ ^ 2)
    (hmin : ∀ z, f xStar ≤ f z)
    (horacle : IsStochasticGradientNoiseOracle P history x g f sigmaSq)
    (hinit : x 0 = fun _ => x0) :
    2 ≤ stochasticGradientDiminishingOffset μ L ∧
    (∀ k, 0 < stochasticGradientDiminishingStep μ L k ∧
      stochasticGradientDiminishingStep μ L k ≤ 1 / L) ∧
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, stochasticGradientDiminishingStep μ L k)
      Filter.atTop Filter.atTop ∧
    Summable (fun k : ℕ => (stochasticGradientDiminishingStep μ L k) ^ 2) ∧
    ∀ k : ℕ, ∫ ω, f (x k ω) - f xStar ∂P ≤
      (max ((stochasticGradientDiminishingOffset μ L : ℝ) * (f x0 - f xStar))
        ((2 * L * sigmaSq) / μ ^ 2)) /
        ((k + stochasticGradientDiminishingOffset μ L : ℕ) : ℝ) := by
  let k0 : ℕ := stochasticGradientDiminishingOffset μ L
  let steps : ℕ → ℝ := stochasticGradientDiminishingStep μ L
  let denom : ℕ → ℝ := fun k => ((k + k0 : ℕ) : ℝ)
  let nu : ℝ := max ((k0 : ℝ) * (f x0 - f xStar)) ((2 * L * sigmaSq) / μ ^ 2)
  have hμL : μ ≤ L := by
    let z : ℕ → Point n := fun j =>
      Nat.rec (0 : Point n) (fun _ y => y - (1 / L) • gradient f y) j
    have hz (j : ℕ) : z (j + 1) = z j - (1 / L) • gradient f (z j) := by simp [z]
    have hgd : GradientDescent f z (fun _ => 1 / L) := by
      refine ⟨?_, ?_, ?_⟩
      · intro y
        exact hsmooth.2.1 y (Set.mem_univ y)
      · intro j
        exact one_div_pos.mpr hsmooth.1
      · intro j
        exact hz j
    exact (strongConvexGradientDescentRate hn f z xStar μ L hsmooth hμ hstrong hmin hgd).1
  have hceil : 2 * L / μ ≤ (k0 : ℝ) := by
    simpa [k0, stochasticGradientDiminishingOffset] using (Nat.le_ceil (2 * L / μ))
  have hratio : (2 : ℝ) ≤ 2 * L / μ := by
    apply (le_div_iff₀ hμ).2
    nlinarith [hμL]
  have hk0Real : (2 : ℝ) ≤ (k0 : ℝ) := hratio.trans hceil
  have hk0 : 2 ≤ k0 := by exact_mod_cast hk0Real
  have hk0Pos : 0 < k0 := by omega
  have hμk0 : 2 * L ≤ μ * (k0 : ℝ) := by
    calc
      2 * L = μ * (2 * L / μ) := by field_simp [ne_of_gt hμ]
      _ ≤ μ * (k0 : ℝ) := mul_le_mul_of_nonneg_left hceil (le_of_lt hμ)
  have hsteps : ∀ k, 0 < steps k ∧ steps k ≤ 1 / L := by
    intro k
    have hkSum : 0 < k + k0 := by omega
    have hdenPos : 0 < μ * ((k + k0 : ℕ) : ℝ) :=
      mul_pos hμ (by exact_mod_cast hkSum)
    have hdenLower : 2 * L ≤ μ * ((k + k0 : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      have hkNonneg : 0 ≤ (k : ℝ) := by positivity
      nlinarith [hμk0, mul_nonneg (le_of_lt hμ) hkNonneg]
    refine ⟨?_, ?_⟩
    · change 0 < 2 / (μ * ((k + k0 : ℕ) : ℝ))
      exact div_pos (by norm_num) hdenPos
    · change 2 / (μ * ((k + k0 : ℕ) : ℝ)) ≤ 1 / L
      apply (div_le_iff₀ hdenPos).2
      have hdivide : (2 : ℝ) ≤ (μ * ((k + k0 : ℕ) : ℝ)) / L :=
        (le_div_iff₀ hsmooth.1).2 hdenLower
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdivide
  have hnotShift : ¬ Summable (fun j : ℕ => 1 / ((j + k0 : ℕ) : ℝ)) := by
    have hnotBase : ¬ Summable (fun j : ℕ => 1 / (j : ℝ)) := Real.not_summable_one_div_natCast
    exact mt (summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ)) k0).1 hnotBase
  have hstepsNotSummable : ¬ Summable steps := by
    intro hsum
    have hscaled : Summable (fun j => (μ / 2) * steps j) := hsum.mul_left (μ / 2)
    have heq : (fun j : ℕ => (μ / 2) * steps j) =
        (fun j => 1 / ((j + k0 : ℕ) : ℝ)) := by
      funext j
      change (μ / 2) * (2 / (μ * ((j + k0 : ℕ) : ℝ))) = _
      have hjPos : 0 < ((j + k0 : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt hμ, ne_of_gt hjPos]
    rw [heq] at hscaled
    exact hnotShift hscaled
  have hstepsDivergent : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, steps j)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => (hsteps j).1.le)).1 hstepsNotSummable
  have hbaseSq : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hshiftSq : Summable (fun j : ℕ => 1 / ((j + k0 : ℕ) : ℝ) ^ 2) := by
    simpa [Nat.cast_add] using
      (summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ) ^ 2) k0).2 hbaseSq
  have hscaledSq : Summable (fun j : ℕ => (4 / μ ^ 2) * (1 / ((j + k0 : ℕ) : ℝ) ^ 2)) :=
    hshiftSq.mul_left (4 / μ ^ 2)
  have hstepSqEq (j : ℕ) : steps j ^ 2 =
      (4 / μ ^ 2) * (1 / ((j + k0 : ℕ) : ℝ) ^ 2) := by
    change (2 / (μ * ((j + k0 : ℕ) : ℝ))) ^ 2 = _
    have hjPos : 0 < ((j + k0 : ℕ) : ℝ) := by positivity
    field_simp [ne_of_gt hμ, ne_of_gt hjPos]
    ring
  have hstepsSq : Summable (fun j : ℕ => steps j ^ 2) := by
    have heq : (fun j : ℕ => steps j ^ 2) =
        (fun j => (4 / μ ^ 2) * (1 / ((j + k0 : ℕ) : ℝ) ^ 2)) := by
      funext j
      exact hstepSqEq j
    rw [heq]
    exact hscaledSq
  have htrajectory := stochasticGradientTrajectoryMemLp P history f x g xStar L steps
    sigmaSq hprocess hsmooth horacle x0 hinit
  have horacleStrong := stochasticGradientNoiseOracleToStrong P history f x g xStar L steps
    sigmaSq hprocess hsmooth horacle htrajectory
  have hobjective := stochasticGradientObjectiveIntegrable P history f x g xStar L steps
    hprocess hsmooth hmin htrajectory
  have hvariance0 := stochasticGradientNoiseVarianceIntegral P history x g f sigmaSq 0
    (hprocess.1 0) horacleStrong
  have hnoiseNonneg : 0 ≤ ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ 2 ∂P :=
    integral_nonneg_of_ae (ae_of_all P (fun ω => sq_nonneg _))
  have hsigma : 0 ≤ sigmaSq := hnoiseNonneg.trans hvariance0
  have hnoiseConstNonneg : 0 ≤ (2 * L * sigmaSq) / μ ^ 2 := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hsmooth.1)) hsigma
    · positivity
  have hnuNonneg : 0 ≤ nu := hnoiseConstNonneg.trans (le_max_right _ _)
  let a : ℕ → ℝ := fun k => ∫ ω, f (x k ω) - f xStar ∂P
  have hrec (k : ℕ) : a (k + 1) ≤ (1 - μ * steps k) * a k +
      (L * (steps k) ^ 2 * sigmaSq) / 2 := by
    simpa [a] using stochasticGradientExpectedRecurrence P history f x g xStar μ L steps
      sigmaSq hprocess hsmooth hμ hstrong hmin horacleStrong hsteps hobjective k
  have ha0 : a 0 = f x0 - f xStar := by
    dsimp [a]
    simp [hinit]
  have hstart : a 0 ≤ nu / (k0 : ℝ) := by
    rw [ha0]
    apply (le_div_iff₀ (show 0 < (k0 : ℝ) by exact_mod_cast hk0Pos)).2
    have hinitNu : (k0 : ℝ) * (f x0 - f xStar) ≤ nu := le_max_left _ _
    nlinarith [hinitNu]
  have hnoiseConstLe : (2 * L * sigmaSq) / μ ^ 2 ≤ nu := le_max_right _ _
  have hrate : ∀ k, a k ≤ nu / denom k := by
    intro k
    induction k with
    | zero =>
        simpa [denom] using hstart
    | succ k ih =>
        let m : ℝ := denom k
        have hmLower : 2 ≤ m := by
          dsimp [m, denom]
          rw [Nat.cast_add]
          have hk0Cast : (2 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0
          have hkNonneg : 0 ≤ (k : ℝ) := by positivity
          nlinarith [hk0Cast, hkNonneg]
        have hmPos : 0 < m := lt_of_lt_of_le (by norm_num) hmLower
        have hdenSucc : denom (k + 1) = m + 1 := by
          dsimp [m, denom]
          push_cast
          ring
        have hcoef : 1 - μ * steps k = (m - 2) / m := by
          change 1 - μ * (2 / (μ * ((k + k0 : ℕ) : ℝ))) = _
          dsimp [m, denom]
          rw [Nat.cast_add]
          field_simp [ne_of_gt hμ, ne_of_gt hmPos]
        have hnoiseStep : (L * (steps k) ^ 2 * sigmaSq) / 2 =
            ((2 * L * sigmaSq) / μ ^ 2) / m ^ 2 := by
          change (L * (2 / (μ * ((k + k0 : ℕ) : ℝ))) ^ 2 * sigmaSq) / 2 = _
          dsimp [m, denom]
          rw [Nat.cast_add]
          field_simp [ne_of_gt hμ, ne_of_gt hmPos]
        have hrec' : a (k + 1) ≤ ((m - 2) / m) * a k +
            ((2 * L * sigmaSq) / μ ^ 2) / m ^ 2 := by
          calc
            a (k + 1) ≤ (1 - μ * steps k) * a k + (L * (steps k) ^ 2 * sigmaSq) / 2 := hrec k
            _ = _ := by rw [hcoef, hnoiseStep]
        have hcoefNonneg : 0 ≤ (m - 2) / m := div_nonneg (by linarith) (le_of_lt hmPos)
        have hscale := mul_le_mul_of_nonneg_left (show a k ≤ nu / m by simpa [m, denom] using ih)
          hcoefNonneg
        have hnoiseScale := div_le_div_of_nonneg_right hnoiseConstLe (sq_nonneg m)
        have hupper : a (k + 1) ≤ ((m - 2) / m) * (nu / m) + nu / m ^ 2 := by
          calc
            a (k + 1) ≤ ((m - 2) / m) * a k +
                ((2 * L * sigmaSq) / μ ^ 2) / m ^ 2 := hrec'
            _ ≤ ((m - 2) / m) * (nu / m) + nu / m ^ 2 := add_le_add hscale hnoiseScale
        have hsimple : ((m - 2) / m) * (nu / m) + nu / m ^ 2 = ((m - 1) / m ^ 2) * nu := by
          field_simp [ne_of_gt hmPos]
          ring
        have hlast : ((m - 1) / m ^ 2) * nu ≤ nu / (m + 1) := by
          have hm2pos : 0 < m ^ 2 := by positivity
          have hm1pos : 0 < m + 1 := by linarith
          rw [show ((m - 1) / m ^ 2) * nu = ((m - 1) * nu) / m ^ 2 by ring]
          rw [div_le_div_iff₀ hm2pos hm1pos]
          nlinarith [hnuNonneg, hmLower]
        rw [hdenSucc]
        calc
          a (k + 1) ≤ ((m - 2) / m) * (nu / m) + nu / m ^ 2 := hupper
          _ = ((m - 1) / m ^ 2) * nu := hsimple
          _ ≤ nu / (m + 1) := hlast
  refine ⟨hk0, hsteps, hstepsDivergent, hstepsSq, ?_⟩
  intro k
  simpa [a, nu, denom, k0] using hrate k

/-- The Hessian as the derivative of the gradient, where that derivative exists. -/
noncomputable def hessian (f : Point n → ℝ) (x : Point n) : Point n →L[ℝ] Point n :=
  fderiv ℝ (gradient f) x

/-- A `C²` objective has a symmetric Hessian at each point of twice differentiability. -/
theorem hessian_isSymmetric_of_contDiffAt {n : ℕ} (f : Point n → ℝ) (x : Point n)
    (hf : ContDiffAt ℝ 2 f x) : (hessian f x).toLinearMap.IsSymmetric := by
  have hfdC1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hfdDiff : DifferentiableAt ℝ (fderiv ℝ f) x := hfdC1.differentiableAt (by norm_num)
  let D2 : Point n →L[ℝ] StrongDual ℝ (Point n) := fderiv ℝ (fderiv ℝ f) x
  let Riesz : StrongDual ℝ (Point n) →L[ℝ] Point n :=
    (InnerProductSpace.toDual ℝ (Point n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgradEq : gradient f = fun y =>
      Riesz (fderiv ℝ f y) := rfl
  have hcomp : fderiv ℝ (gradient f) x = Riesz.comp D2 := by
    rw [hgradEq]
    change fderiv ℝ ((⇑Riesz) ∘ (fderiv ℝ f)) x = _
    rw [fderiv_comp (f := fderiv ℝ f) (x := x) (g := ⇑Riesz)
      Riesz.differentiableAt hfdDiff]
    simp [D2]
  have hH : hessian f x = Riesz.comp D2 := by
    change fderiv ℝ (gradient f) x = _
    exact hcomp
  have hD2symm := hf.isSymmSndFDerivAt (by norm_num)
  intro v w
  change ⟪hessian f x v, w⟫_ℝ = ⟪v, hessian f x w⟫_ℝ
  calc
    ⟪hessian f x v, w⟫_ℝ = D2 v w := by
      rw [hH]
      simp [D2, Riesz, InnerProductSpace.toDual_symm_apply]
    _ = D2 w v := hD2symm.eq v w
    _ = ⟪hessian f x w, v⟫_ℝ := by
      rw [hH]
      simp [D2, Riesz, InnerProductSpace.toDual_symm_apply]
    _ = ⟪v, hessian f x w⟫_ℝ := real_inner_comm _ _

/-- Twice differentiability of an objective makes its gradient differentiable at the point. -/
theorem optimizationNewtonGradientDifferentiableAt {n : ℕ} (f : Point n → ℝ) (x : Point n)
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (gradient f) x := by
  have hfdC1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hfdDiff : DifferentiableAt ℝ (fderiv ℝ f) x := hfdC1.differentiableAt (by norm_num)
  let Riesz : StrongDual ℝ (Point n) →L[ℝ] Point n :=
    (InnerProductSpace.toDual ℝ (Point n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgradEq : gradient f = fun y => Riesz (fderiv ℝ f y) := rfl
  have hRieszDiff : DifferentiableAt ℝ (⇑Riesz) (fderiv ℝ f x) := Riesz.differentiableAt
  rw [hgradEq]
  change DifferentiableAt ℝ ((⇑Riesz) ∘ (fderiv ℝ f)) x
  exact DifferentiableAt.comp x hRieszDiff hfdDiff

/-- Positive definiteness of the Hessian quadratic form. -/
noncomputable def HessianPositiveDefinite (f : Point n → ℝ) (x : Point n) : Prop :=
  ∀ v, v ≠ 0 → 0 < ⟪v, hessian f x v⟫_ℝ

/-- A pure Newton trajectory uses the full Newton direction at every iterate. -/
@[book_ref "oc-u4-def-newton"]
def PureNewtonMethod {n : ℕ} (f : Point n → ℝ)
    (x d : ℕ → Point n) : Prop :=
  ∀ k, DifferentiableAt ℝ (gradient f) (x k) ∧ HessianPositiveDefinite f (x k) ∧
    hessian f (x k) (d k) = -gradient f (x k) ∧ x (k + 1) = x k + d k

/-- A scalar quadratic objective used to verify sharpness of the descent model. -/
noncomputable def scalarQuadratic (L x : ℝ) : ℝ := (L / 2) * x ^ 2

/-- The actual one-dimensional derivative of the scalar quadratic. -/
@[book_ref "oc-u4-ex-descent-sharp"]
theorem deriv_scalarQuadratic (L x : ℝ) : deriv (scalarQuadratic L) x = L * x := by
  change deriv (fun y : ℝ => (L / 2) * y ^ 2) x = L * x
  rw [deriv_const_mul_field (u := L / 2)]
  simp only [deriv_pow_field]
  ring

/-- Its gradient is exactly `L x`, so the quadratic descent model is attained with equality. -/
@[book_ref "oc-u4-ex-descent-sharp"]
theorem scalarQuadratic_descent_equality (L x y : ℝ) :
    scalarQuadratic L y = scalarQuadratic L x + deriv (scalarQuadratic L) x * (y - x) +
      (L / 2) * (y - x) ^ 2 := by
  rw [deriv_scalarQuadratic]
  unfold scalarQuadratic
  ring

/-- The gradient of the scalar quadratic has Lipschitz constant `L` when `L` is positive. -/
@[book_ref "oc-u4-ex-descent-sharp"]
theorem scalarQuadratic_gradient_lipschitz (L : ℝ) (hL : 0 < L) (x y : ℝ) :
    |deriv (scalarQuadratic L) x - deriv (scalarQuadratic L) y| = L * |x - y| := by
  rw [deriv_scalarQuadratic, deriv_scalarQuadratic]
  rw [← mul_sub, abs_mul, abs_of_pos hL]

/-- The derivative used in the unit-quadratic exercise. -/
@[book_ref "oc-u4-exer-descent"]
theorem unitQuadratic_derivative (x : ℝ) : deriv (scalarQuadratic 1) x = x := by
  simpa using deriv_scalarQuadratic 1 x

/-- The derivative of the unit quadratic has global Lipschitz constant one. -/
@[book_ref "oc-u4-exer-descent"]
theorem unitQuadratic_gradient_lipschitz (x y : ℝ) :
    |deriv (scalarQuadratic 1) x - deriv (scalarQuadratic 1) y| = |x - y| := by
  rw [unitQuadratic_derivative, unitQuadratic_derivative]

/-- No smaller constant can be a global Lipschitz constant for the unit-quadratic derivative. -/
@[book_ref "oc-u4-exer-descent"]
theorem unitQuadratic_lipschitz_constant_minimal (K : ℝ)
    (hK : ∀ x y, |deriv (scalarQuadratic 1) x - deriv (scalarQuadratic 1) y| ≤ K * |x - y|) :
    1 ≤ K := by
  have h := hK 1 0
  rw [unitQuadratic_derivative, unitQuadratic_derivative] at h
  norm_num at h
  exact h

/-- The descent model for the unit quadratic is attained, in particular at every pair of points. -/
@[book_ref "oc-u4-exer-descent"]
theorem unitQuadratic_descent_equality (x y : ℝ) :
    scalarQuadratic 1 y = scalarQuadratic 1 x + deriv (scalarQuadratic 1) x * (y - x) +
      (1 / 2) * (y - x) ^ 2 := by
  simpa using scalarQuadratic_descent_equality 1 x y

/-- A unit-quadratic step with `η > 2` strictly increases the objective away from the minimizer. -/
@[book_ref "oc-u4-exer-descent"]
theorem unitQuadratic_step_increases (η x : ℝ) (hη : 2 < η) (hx : x ≠ 0) :
    scalarQuadratic 1 x < scalarQuadratic 1 (x - η * deriv (scalarQuadratic 1) x) := by
  rw [unitQuadratic_derivative]
  have hfactor : 0 < (1 - η) ^ 2 - 1 := by nlinarith [sq_nonneg (η - 2)]
  have hprod := mul_pos hfactor (sq_pos_of_ne_zero hx)
  unfold scalarQuadratic
  rw [show x - η * x = (1 - η) * x by ring]
  nlinarith

/-- The proximal minimizer on the half-line is the Euclidean projection `max z 0`. -/
noncomputable def halfLineObjective (τ z x : ℝ) : ℝ := (x - z) ^ 2 / (2 * τ)

/-- A point minimizes the proximal quadratic over the half-line. -/
def IsHalfLineProxPoint (τ z p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ x, 0 ≤ x → halfLineObjective τ z p ≤ halfLineObjective τ z x

/-- The Euclidean projection of `z` onto the closed half-line. -/
noncomputable def halfLineProx (z : ℝ) : ℝ := max z 0

/-- The projection onto the half-line is the unique minimizer of the proximal subproblem. -/
@[book_ref "oc-u4-exer-prox"]
theorem halfLineProx_exact (τ z : ℝ) (hτ : 0 < τ) :
    ∀ p, IsHalfLineProxPoint τ z p ↔ p = halfLineProx z := by
  intro p
  constructor
  · rintro ⟨hp, hmin⟩
    have hden : 0 < 2 * τ := by positivity
    by_cases hz : z ≤ 0
    · have hnum := (div_le_div_iff_of_pos_right hden).1 (hmin 0 (by positivity))
      have hpzero : p = 0 := by
        nlinarith [sq_nonneg p, mul_nonneg hp (show 0 ≤ p - 2 * z by linarith)]
      rw [hpzero, halfLineProx, max_eq_right hz]
    · have hnum := (div_le_div_iff_of_pos_right hden).1 (hmin z (le_of_not_ge hz))
      have hpz : p = z := by
        have hpz_nonneg : 0 ≤ p := hp
        have hzpos : 0 < z := lt_of_not_ge hz
        nlinarith [sq_nonneg (p - z)]
      rw [hpz, halfLineProx, max_eq_left (le_of_not_ge hz)]
  · intro hp
    rw [hp, halfLineProx]
    constructor
    · exact le_max_right z 0
    · intro x hx
      have hden : 0 < 2 * τ := by positivity
      apply (div_le_div_iff_of_pos_right hden).2
      by_cases hz : z ≤ 0
      · rw [max_eq_right hz]
        nlinarith [mul_nonneg hx (show 0 ≤ x - 2 * z by linarith)]
      · rw [max_eq_left (le_of_not_ge hz)]
        nlinarith [sq_nonneg (x - z)]

/-- A gradient step on the scalar quadratic multiplies the objective by the squared update factor. -/
@[book_ref "oc-u4-ex-descent-sharp"]
theorem scalarQuadratic_step_value (L η x : ℝ) :
    scalarQuadratic L (x - η * deriv (scalarQuadratic L) x) =
      (1 - η * L) ^ 2 * scalarQuadratic L x := by
  rw [deriv_scalarQuadratic]
  unfold scalarQuadratic
  ring

/-- The standard step `1/L` reaches the minimizer of the scalar quadratic in one iteration. -/
@[book_ref "oc-u4-ex-descent-sharp"]
theorem scalarQuadratic_step_one_over_L (L x : ℝ) (hL : L ≠ 0) :
    x - (1 / L) * deriv (scalarQuadratic L) x = 0 := by
  rw [deriv_scalarQuadratic]
  field_simp
  ring

/-- For the ill-conditioned quadratic, the `1/100` step kills the steep coordinate and contracts the other by `99/100`. -/
@[book_ref "oc-u4-ex-zigzag"]
theorem illConditioned_quadratic_gradient_step (x₁ x₂ : ℝ) :
    (x₁ - (1 / 100) * x₁, x₂ - (1 / 100) * (100 * x₂)) = (99 / 100 * x₁, 0) := by
  ext <;> ring

/-- Exact-line-search iterates for the two-dimensional quadratic from `(100,1)`. -/
noncomputable def zigzagIterate (k : ℕ) : ℝ × ℝ := ((99 / 101 : ℝ) ^ k * 100, (-99 / 101 : ℝ) ^ k)

/-- The exact-line-search formula obeys the two coordinate update factors. -/
@[book_ref "oc-u4-ex-zigzag"]
theorem zigzagIterate_recurrence (k : ℕ) :
    zigzagIterate (k + 1) =
      ((1 - 2 / 101) * (zigzagIterate k).1, (1 - 200 / 101) * (zigzagIterate k).2) := by
  simp [zigzagIterate, pow_succ]
  constructor <;> ring

/-- The strong-rate exercise's one-dimensional quadratic iterates have the exact geometric form. -/
noncomputable def strongQuadraticIterate (μ L x₀ : ℝ) (k : ℕ) : ℝ := (1 - μ / L) ^ k * x₀

/-- The exact quadratic objective gap is the square of the iterate contraction factor. -/
@[book_ref "oc-u4-exer-strong-rate"]
theorem strongQuadratic_gap_exact (μ L x₀ : ℝ) (k : ℕ) :
    (μ / 2) * (strongQuadraticIterate μ L x₀ k) ^ 2 =
      (1 - μ / L) ^ (2 * k) * ((μ / 2) * x₀ ^ 2) := by
  unfold strongQuadraticIterate
  rw [show 2 * k = k * 2 by omega, pow_mul]
  ring

/-- The closed form for the strong-rate exercise satisfies the exact gradient update. -/
@[book_ref "oc-u4-exer-strong-rate"]
theorem strongQuadraticIterate_recurrence (μ L x₀ : ℝ) (k : ℕ) :
    strongQuadraticIterate μ L x₀ (k + 1) =
      (1 - μ / L) * strongQuadraticIterate μ L x₀ k := by
  simp [strongQuadraticIterate, pow_succ]
  ring

/-- The scalar quartic used in the Newton exercise. -/
noncomputable def quarticObjective (x : ℝ) : ℝ := (1 / 4) * x ^ 4

/-- The derivative of the scalar quartic is `x^3`. -/
@[book_ref "oc-u4-exer-newton"]
theorem deriv_quarticObjective (x : ℝ) : deriv quarticObjective x = x ^ 3 := by
  change deriv (fun y : ℝ => (1 / 4) * y ^ 4) x = x ^ 3
  rw [deriv_const_mul_field (u := (1 / 4 : ℝ))]
  simp only [deriv_pow_field]
  ring

/-- The Hessian of the scalar quartic is `3x^2`. -/
@[book_ref "oc-u4-exer-newton"]
theorem deriv_deriv_quarticObjective (x : ℝ) : deriv (deriv quarticObjective) x = 3 * x ^ 2 := by
  have h : deriv quarticObjective = fun y => y ^ 3 := by
    funext y
    exact deriv_quarticObjective y
  rw [h]
  simp

/-- Newton's method on `x^4/4` is defined away from zero and has the step `2x/3`. -/
@[book_ref "oc-u4-exer-newton"]
theorem quartic_newton_step (x : ℝ) (hx : x ≠ 0) :
    x - deriv quarticObjective x / deriv (deriv quarticObjective) x = (2 / 3) * x := by
  rw [deriv_quarticObjective, deriv_deriv_quarticObjective]
  field_simp [hx]
  ring

/-- The exact Newton recurrence on the quartic is geometric. -/
noncomputable def quarticNewtonIterate (x₀ : ℝ) (k : ℕ) : ℝ := (2 / 3 : ℝ) ^ k * x₀

@[book_ref "oc-u4-exer-newton"]
theorem quarticNewtonIterate_recurrence (x₀ : ℝ) (k : ℕ) :
    quarticNewtonIterate x₀ (k + 1) = (2 / 3) * quarticNewtonIterate x₀ k := by
  simp [quarticNewtonIterate, pow_succ]
  ring

/-- The quartic Hessian vanishes at its minimizer, so the nondegenerate Newton hypothesis fails there. -/
@[book_ref "oc-u4-exer-newton"]
theorem quartic_hessian_degenerate_at_zero : deriv (deriv quarticObjective) 0 = 0 := by
  rw [deriv_deriv_quarticObjective]
  norm_num

/-- The scalar strongly-convex SGD bound from the exercise, kept as its exact displayed expression. -/
noncomputable def sgdErrorBound (μ L variance η initialGap : ℝ) (k : ℕ) : ℝ :=
  (1 - μ * η) ^ k * initialGap + (L * η * variance) / (2 * μ)

/-- The second-moment sequence for the scalar quadratic with persistent additive noise. -/
noncomputable def noisyQuadraticMoment (η variance initialMoment : ℝ) (k : ℕ) : ℝ :=
  ((1 - η) ^ 2) ^ k * (initialMoment - η * variance / (2 - η)) +
    η * variance / (2 - η)

/-- The moment sequence obeys the exact scalar noisy-quadratic recursion. -/
@[book_ref "oc-u4-ex-sgd-quadratic"]
theorem noisyQuadraticMoment_recurrence (η variance initialMoment : ℝ) (k : ℕ)
    (hη : η < 2) :
    noisyQuadraticMoment η variance initialMoment (k + 1) =
      (1 - η) ^ 2 * noisyQuadraticMoment η variance initialMoment k + η ^ 2 * variance := by
  unfold noisyQuadraticMoment
  rw [pow_succ]
  have hden : 2 - η ≠ 0 := ne_of_gt (sub_pos.mpr hη)
  field_simp [hden]
  ring

/-- For a stable step, the persistent-noise moment converges to its positive variance floor. -/
@[book_ref "oc-u4-ex-sgd-quadratic"]
theorem noisyQuadraticMoment_tendsto (η variance initialMoment : ℝ)
    (hη : 0 < η) (hη₂ : η < 2) (hvariance : 0 < variance) :
    Filter.Tendsto (fun k => noisyQuadraticMoment η variance initialMoment k) Filter.atTop
      (nhds (η * variance / (2 - η))) ∧ 0 < η * variance / (2 - η) := by
  constructor
  ·
    have hq₀ : 0 ≤ (1 - η) ^ 2 := sq_nonneg (1 - η)
    have hq₁ : (1 - η) ^ 2 < 1 := by
      have hprod : 0 < η * (2 - η) := mul_pos hη (sub_pos.mpr hη₂)
      nlinarith
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
    simpa [noisyQuadraticMoment] using
      (hp.mul_const (initialMoment - η * variance / (2 - η))).add_const (η * variance / (2 - η))
  · positivity

/-- Setting the step size to zero leaves the initial gap unchanged in the stated upper bound. -/
@[book_ref "oc-u4-exer-sgd"]
theorem sgdErrorBound_zero_step (μ L variance initialGap : ℝ) (k : ℕ) :
    sgdErrorBound μ L variance 0 initialGap k = initialGap := by
  simp [sgdErrorBound]

/-- The total Newton direction, using the ring inverse of the Hessian when it is invertible. -/
noncomputable def optimizationNewtonDirection {n : ℕ} (f : Point n → ℝ) (x : Point n) :
    Point n := Ring.inverse (hessian f x) (-gradient f x)

/-- The exact Newton equation holds whenever the Hessian is a unit. -/
theorem optimizationNewtonDirection_spec {n : ℕ} (f : Point n → ℝ) (x : Point n)
    (hA : IsUnit (hessian f x)) :
    hessian f x (optimizationNewtonDirection f x) = -gradient f x := by
  have hmul : hessian f x * Ring.inverse (hessian f x) = (1 : Point n →L[ℝ] Point n) :=
    Ring.mul_inverse_cancel (hessian f x) hA
  have h := congrArg (fun A : Point n →L[ℝ] Point n => A (-gradient f x)) hmul
  simpa [optimizationNewtonDirection] using h

/-- The recursively defined total orbit of exact optimization-Newton updates. -/
noncomputable def optimizationNewtonOrbit {n : ℕ} (f : Point n → ℝ) (x₀ : Point n) :
    ℕ → Point n
  | 0 => x₀
  | k + 1 => optimizationNewtonOrbit f x₀ k +
      optimizationNewtonDirection f (optimizationNewtonOrbit f x₀ k)

@[simp] theorem optimizationNewtonOrbit_zero {n : ℕ} (f : Point n → ℝ) (x₀ : Point n) :
    optimizationNewtonOrbit f x₀ 0 = x₀ := rfl

@[simp] theorem optimizationNewtonOrbit_succ {n : ℕ} (f : Point n → ℝ) (x₀ : Point n)
    (k : ℕ) :
    optimizationNewtonOrbit f x₀ (k + 1) = optimizationNewtonOrbit f x₀ k +
      optimizationNewtonDirection f (optimizationNewtonOrbit f x₀ k) := rfl

/-- Actual Hessian existence plus its Lipschitz bound makes the gradient `C¹` on the ball. -/
theorem optimizationNewtonGradientContDiffOn {n : ℕ} (f : Point n → ℝ) (xStar : Point n)
    (r M : ℝ) (hM : 0 < M)
    (hgradDiff : ∀ x ∈ Metric.ball xStar r, DifferentiableAt ℝ (gradient f) x)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖) :
    ContDiffOn ℝ 1 (gradient f) (Metric.ball xStar r) := by
  have hgradDiffOn : DifferentiableOn ℝ (gradient f) (Metric.ball xStar r) :=
    fun x hx => (hgradDiff x hx).differentiableWithinAt
  have hHlipNN : LipschitzOnWith M.toNNReal (hessian f) (Metric.ball xStar r) := by
    apply (lipschitzOnWith_iff_dist_le_mul (K := M.toNNReal)).2
    intro a ha b hb
    simpa [dist_eq_norm, Real.coe_toNNReal M hM.le] using hHlip a ha b hb
  have hHcont : ContinuousOn (hessian f) (Metric.ball xStar r) := hHlipNN.continuousOn
  have hFderivCont : ContinuousOn (fderiv ℝ (gradient f)) (Metric.ball xStar r) := by
    change ContinuousOn (hessian f) (Metric.ball xStar r)
    exact hHcont
  have hFderivC0 : ContDiffOn ℝ 0 (fderiv ℝ (gradient f)) (Metric.ball xStar r) :=
    contDiffOn_zero.mpr hFderivCont
  change ContDiffOn ℝ (0 + 1) (gradient f) (Metric.ball xStar r)
  rw [contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) Metric.isOpen_ball]
  exact ⟨hgradDiffOn, by norm_num, hFderivC0⟩

/-- A Hessian eigenvalue is least if it is no larger than every other eigenvalue. -/
def IsHessianLeastEigenvalue {n : ℕ} (f : Point n → ℝ) (xStar : Point n) (m : ℝ) : Prop :=
  Module.End.HasEigenvalue (hessian f xStar).toLinearMap m ∧
    ∀ μ, Module.End.HasEigenvalue (hessian f xStar).toLinearMap μ → m ≤ μ

/-- The Rayleigh infimum is the least eigenvalue of a positive definite symmetric Hessian. -/
noncomputable def optimizationNewtonLeastEigenvalue {n : ℕ} (f : Point n → ℝ)
    (xStar : Point n) : ℝ :=
  ⨅ v : {v : Point n // v ≠ 0},
    RCLike.re ⟪(hessian f xStar).toLinearMap v, v⟫_ℝ / ‖(v : Point n)‖ ^ 2

/-- The Rayleigh infimum is a positive least eigenvalue and bounds every quadratic form. -/
theorem optimizationNewtonLeastEigenvalue_spec {n : ℕ} [Nontrivial (Point n)]
    (f : Point n → ℝ) (xStar : Point n) (hf : ContDiffAt ℝ 2 f xStar)
    (hpos : HessianPositiveDefinite f xStar) :
    0 < optimizationNewtonLeastEigenvalue f xStar ∧
      IsHessianLeastEigenvalue f xStar (optimizationNewtonLeastEigenvalue f xStar) ∧
      (∀ v, optimizationNewtonLeastEigenvalue f xStar * ‖v‖ ^ 2 ≤
        ⟪v, hessian f xStar v⟫_ℝ) := by
  let H : Point n →L[ℝ] Point n := hessian f xStar
  let rayleigh : {v : Point n // v ≠ 0} → ℝ :=
    fun v => RCLike.re ⟪H.toLinearMap v, v⟫_ℝ / ‖(v : Point n)‖ ^ 2
  have hsymm : H.toLinearMap.IsSymmetric := by
    simpa [H] using hessian_isSymmetric_of_contDiffAt f xStar hf
  have hEigen : Module.End.HasEigenvalue H.toLinearMap
      (optimizationNewtonLeastEigenvalue f xStar) := by
    simpa [optimizationNewtonLeastEigenvalue, H] using
      hsymm.hasEigenvalue_iInf_of_finiteDimensional
  have hRayleighBdd : BddBelow (Set.range rayleigh) := by
    refine ⟨0, ?_⟩
    rintro q ⟨v, rfl⟩
    have hnum : 0 < RCLike.re ⟪H.toLinearMap v.1, v.1⟫_ℝ := by
      simpa [H, real_inner_comm] using hpos v.1 v.2
    have hden : 0 < ‖(v : Point n)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr v.2)
    exact div_nonneg hnum.le hden.le
  have hm : 0 < optimizationNewtonLeastEigenvalue f xStar :=
    eigenvalue_pos_of_pos hEigen (by
      intro v hv
      simpa [H, real_inner_comm] using hpos v hv)
  have hRayleighLower : ∀ v, optimizationNewtonLeastEigenvalue f xStar * ‖v‖ ^ 2 ≤
      ⟪v, hessian f xStar v⟫_ℝ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hquot : optimizationNewtonLeastEigenvalue f xStar ≤ rayleigh ⟨v, hv⟩ := by
      simpa [optimizationNewtonLeastEigenvalue, H, rayleigh] using
        (ciInf_le hRayleighBdd (⟨v, hv⟩ : {v : Point n // v ≠ 0}))
    have hden : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hquot' : optimizationNewtonLeastEigenvalue f xStar ≤
        ⟪v, hessian f xStar v⟫_ℝ / ‖v‖ ^ 2 := by
      simpa [H, rayleigh, real_inner_comm] using hquot
    exact (le_div_iff₀ hden).mp hquot'
  have hleastOther : ∀ μ, Module.End.HasEigenvalue H.toLinearMap μ →
      optimizationNewtonLeastEigenvalue f xStar ≤ μ := by
    intro μ hμ
    obtain ⟨v, hv, hvne⟩ := hμ.exists_hasEigenvector
    have heig : H.toLinearMap v = μ • v := by
      simpa only [Module.End.mem_genEigenspace_one] using hv
    have hinner : ⟪v, H.toLinearMap v⟫_ℝ = μ * ‖v‖ ^ 2 :=
      inner_product_apply_eigenvector heig
    have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
    have hbound : optimizationNewtonLeastEigenvalue f xStar * ‖v‖ ^ 2 ≤
        ⟪v, H.toLinearMap v⟫_ℝ := by
      simpa [H] using hRayleighLower v
    rw [hinner] at hbound
    nlinarith [hbound, hnorm]
  refine ⟨hm, ?_, hRayleighLower⟩
  constructor
  · simpa [H, IsHessianLeastEigenvalue] using hEigen
  · intro μ hμ
    exact hleastOther μ (by simpa [H] using hμ)

/-- A positive spectral lower bound at the minimizer persists locally under a Lipschitz Hessian. -/
theorem optimizationNewtonHessianLowerBounds {n : ℕ} (f : Point n → ℝ)
    (xStar x : Point n) (r M m : ℝ) (hr : 0 < r) (hM : 0 < M) (hm : 0 < m)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖)
    (hHstar : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, hessian f xStar v⟫_ℝ)
    (hx : ‖x - xStar‖ < min r (m / (2 * M))) :
    (∀ v, (m / 2) * ‖v‖ ≤ ‖hessian f x v‖) ∧
      (∀ v, (m / 2) * ‖v‖ ^ 2 ≤ ⟪v, hessian f x v⟫_ℝ) := by
  let e : Point n := x - xStar
  let A : Point n →L[ℝ] Point n := hessian f x
  let Hstar : Point n →L[ℝ] Point n := hessian f xStar
  have heR : ‖e‖ < r := by
    dsimp [e]
    exact lt_of_lt_of_le hx (min_le_left r (m / (2 * M)))
  have heM : ‖e‖ < m / (2 * M) := by
    dsimp [e] at hx ⊢
    exact lt_of_lt_of_le hx (min_le_right r (m / (2 * M)))
  have hxb : x ∈ Metric.ball xStar r := by
    simpa [Metric.mem_ball, dist_eq_norm, e] using heR
  have hstarb : xStar ∈ Metric.ball xStar r := by
    simp [Metric.mem_ball, hr]
  have hHlipAt : ‖A - Hstar‖ ≤ M * ‖e‖ := by
    simpa [A, Hstar, e, dist_eq_norm] using hHlip x hxb xStar hstarb
  have hMnorm : M * ‖e‖ < m / 2 := by
    calc
      M * ‖e‖ < M * (m / (2 * M)) := mul_lt_mul_of_pos_left heM hM
      _ = m / 2 := by field_simp [ne_of_gt hM]
  have hbaseNorm (v : Point n) : m * ‖v‖ ≤ ‖Hstar v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmul : m * ‖v‖ ^ 2 ≤ ‖v‖ * ‖Hstar v‖ := by
      exact (hHstar v).trans (real_inner_le_norm v (Hstar v))
    have hdiv := (div_le_div_iff_of_pos_right hvpos).2 hmul
    have hleft : (m * ‖v‖ ^ 2) / ‖v‖ = m * ‖v‖ := by
      field_simp [ne_of_gt hvpos]
    have hright : (‖v‖ * ‖Hstar v‖) / ‖v‖ = ‖Hstar v‖ := by
      field_simp [ne_of_gt hvpos]
    rw [hleft, hright] at hdiv
    exact hdiv
  have hlocalNorm (v : Point n) : (m / 2) * ‖v‖ ≤ ‖A v‖ := by
    have hpert : ‖(A - Hstar) v‖ ≤ (M * ‖e‖) * ‖v‖ := by
      calc
        ‖(A - Hstar) v‖ ≤ ‖A - Hstar‖ * ‖v‖ := (A - Hstar).le_opNorm v
        _ ≤ (M * ‖e‖) * ‖v‖ := mul_le_mul_of_nonneg_right hHlipAt (norm_nonneg v)
    have htriangle : ‖Hstar v‖ ≤ ‖A v‖ + ‖(A - Hstar) v‖ := by
      have hrepr : Hstar v = A v - (A - Hstar) v := by simp [map_sub]
      rw [hrepr]
      exact norm_sub_le _ _
    have hpert' : ‖(A - Hstar) v‖ ≤ (m / 2) * ‖v‖ :=
      hpert.trans (mul_le_mul_of_nonneg_right hMnorm.le (norm_nonneg v))
    have hbase := hbaseNorm v
    dsimp [A, Hstar] at hbase htriangle ⊢
    nlinarith [hbase, htriangle, hpert']
  have hlocalQuad (v : Point n) : (m / 2) * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := by
    have hpert : ‖(A - Hstar) v‖ ≤ (M * ‖e‖) * ‖v‖ := by
      calc
        ‖(A - Hstar) v‖ ≤ ‖A - Hstar‖ * ‖v‖ := (A - Hstar).le_opNorm v
        _ ≤ (M * ‖e‖) * ‖v‖ := mul_le_mul_of_nonneg_right hHlipAt (norm_nonneg v)
    have hinnerAbs : |⟪v, (A - Hstar) v⟫_ℝ| ≤ (M * ‖e‖) * ‖v‖ ^ 2 := by
      calc
        |⟪v, (A - Hstar) v⟫_ℝ| ≤ ‖v‖ * ‖(A - Hstar) v‖ := abs_real_inner_le_norm v _
        _ ≤ ‖v‖ * ((M * ‖e‖) * ‖v‖) := mul_le_mul_of_nonneg_left hpert (norm_nonneg v)
        _ = (M * ‖e‖) * ‖v‖ ^ 2 := by ring
    have hinnerLower : -((M * ‖e‖) * ‖v‖ ^ 2) ≤ ⟪v, (A - Hstar) v⟫_ℝ :=
      neg_le_of_abs_le hinnerAbs
    have hcoeff : (M * ‖e‖) * ‖v‖ ^ 2 ≤ (m / 2) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hMnorm.le (sq_nonneg _)
    have hdecomp : A v = Hstar v + (A - Hstar) v := by simp [map_sub]
    have hinnerEq : ⟪v, A v⟫_ℝ = ⟪v, Hstar v⟫_ℝ + ⟪v, (A - Hstar) v⟫_ℝ := by
      rw [hdecomp, inner_add_right]
    have hbase : m * ‖v‖ ^ 2 ≤ ⟪v, Hstar v⟫_ℝ := by simpa [Hstar] using hHstar v
    rw [hinnerEq]
    nlinarith [hbase, hinnerLower, hcoeff]
  refine ⟨?_, ?_⟩
  · intro v
    simpa [A] using hlocalNorm v
  · intro v
    simpa [A] using hlocalQuad v

/-- The locally coercive Hessian is invertible in finite dimension. -/
theorem optimizationNewtonHessianIsUnit {n : ℕ} (f : Point n → ℝ)
    (xStar x : Point n) (r M m : ℝ) (hr : 0 < r) (hM : 0 < M) (hm : 0 < m)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖)
    (hHstar : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, hessian f xStar v⟫_ℝ)
    (hx : ‖x - xStar‖ < min r (m / (2 * M))) : IsUnit (hessian f x) := by
  have hlocal := (optimizationNewtonHessianLowerBounds f xStar x r M m hr hM hm hHlip hHstar hx).1
  have hinj : Function.Injective (hessian f x) := by
    intro u v huv
    have hz : hessian f x (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hbound := hlocal (u - v)
    rw [hz] at hbound
    have hzero : ‖u - v‖ = 0 := by
      by_contra hne
      have hvec : u - v ≠ 0 := by
        intro hvec0
        apply hne
        simp [hvec0]
      have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr hvec
      have hcoeff : 0 < m / 2 := by positivity
      have hprod := mul_pos hcoeff hpos
      have hbound' : (m / 2) * ‖u - v‖ ≤ 0 := by simpa using hbound
      exact (not_lt_of_ge hbound') hprod
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hinjL : Function.Injective (hessian f x).toLinearMap := by simpa using hinj
  have hsurjL : Function.Surjective (hessian f x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinjL
  have hsurj : Function.Surjective (hessian f x) := by
    intro w
    obtain ⟨v, hv⟩ := hsurjL w
    exact ⟨v, hv⟩
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

/-- A centered Hessian integral gives the sharp quadratic Newton error bound. -/
theorem optimizationNewtonOneStepError {n : ℕ} (f : Point n → ℝ) (xStar x d : Point n)
    (r M m : ℝ) (hr : 0 < r) (hM : 0 < M) (hm : 0 < m)
    (hgradC1 : ContDiffOn ℝ 1 (gradient f) (Metric.ball xStar r))
    (hgradStar : gradient f xStar = 0)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖)
    (hHstar : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, hessian f xStar v⟫_ℝ)
    (hx : ‖x - xStar‖ < min r (m / (2 * M)))
    (hd : hessian f x d = -gradient f x) :
    ‖x + d - xStar‖ ≤ (M / m) * ‖x - xStar‖ ^ 2 := by
  let e : Point n := x - xStar
  let p : ℝ → Point n := fun t => xStar + t • e
  let A : Point n →L[ℝ] Point n := hessian f x
  let F : ℝ → Point n := fun t => A e - hessian f (p t) e
  let g : ℝ → ℝ := fun t => M * (1 - t) * ‖e‖ ^ 2
  have heR : ‖e‖ < r := by
    dsimp [e]
    exact lt_of_lt_of_le hx (min_le_left r (m / (2 * M)))
  have hxb : x ∈ Metric.ball xStar r := by
    simpa [Metric.mem_ball, dist_eq_norm, e] using heR
  have hlocal : ∀ v, (m / 2) * ‖v‖ ≤ ‖A v‖ := by
    simpa [A] using (optimizationNewtonHessianLowerBounds f xStar x r M m hr hM hm
      hHlip hHstar hx).1
  have hpcont : Continuous p := by
    dsimp [p]
    fun_prop
  have hp_mem (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : p t ∈ Metric.ball xStar r := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
    have hpnorm : ‖p t - xStar‖ = t * ‖e‖ := by
      simp [p, norm_smul, abs_of_nonneg ht'.1]
    have hpnorm_le : ‖p t - xStar‖ ≤ ‖e‖ := by
      rw [hpnorm]
      calc
        t * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg e)
        _ = ‖e‖ := one_mul _
    have hpnorm_lt : ‖p t - xStar‖ < r := lt_of_le_of_lt hpnorm_le heR
    simpa [Metric.mem_ball, dist_eq_norm] using hpnorm_lt
  have hpathHcont : ContinuousOn (fun t => hessian f (p t)) (Set.uIcc (0 : ℝ) 1) := by
    have hHlipNN : LipschitzOnWith M.toNNReal (hessian f) (Metric.ball xStar r) := by
      apply (lipschitzOnWith_iff_dist_le_mul (K := M.toNNReal)).2
      intro a ha b hb
      simpa [dist_eq_norm, Real.coe_toNNReal M hM.le] using hHlip a ha b hb
    exact hHlipNN.continuousOn.comp hpcont.continuousOn hp_mem
  have hpathCont : ContinuousOn (fun t => hessian f (p t) e) (Set.uIcc (0 : ℝ) 1) :=
    hpathHcont.clm_apply continuousOn_const
  have hpathInt : IntervalIntegrable (fun t => hessian f (p t) e)
      MeasureTheory.volume 0 1 := hpathCont.intervalIntegrable
  have hconstInt : IntervalIntegrable (fun _ : ℝ => A e) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hFInt : IntervalIntegrable F MeasureTheory.volume 0 1 := hconstInt.sub hpathInt
  have hline (t : ℝ) : HasDerivAt p e t := by
    dsimp [p]
    simpa using (hasDerivAt_id t).smul_const e |>.const_add xStar
  have hgradDiff : DifferentiableOn ℝ (gradient f) (Metric.ball xStar r) :=
    hgradC1.differentiableOn (by norm_num)
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => gradient f (p s)) (hessian f (p t) e) t := by
    have hgradAt : DifferentiableAt ℝ (gradient f) (p t) :=
      (hgradDiff (p t) (hp_mem t ht)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hp_mem t ht))
    have hgradHas := hgradAt.hasFDerivAt
    simpa [Function.comp_def, hessian] using
      HasFDerivAt.comp_hasDerivAt t hgradHas (hline t)
  have hFTC : (∫ t in (0 : ℝ)..1, hessian f (p t) e) = gradient f x - gradient f xStar := by
    simpa [p, e] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpathInt
  have hFintEq : (∫ t in (0 : ℝ)..1, F t) = A e - gradient f x := by
    calc
      (∫ t in (0 : ℝ)..1, F t) =
          (∫ t in (0 : ℝ)..1, (fun _ : ℝ => A e) t) -
            ∫ t in (0 : ℝ)..1, hessian f (p t) e := by
              rw [intervalIntegral.integral_sub hconstInt hpathInt]
      _ = A e - gradient f x := by rw [intervalIntegral.integral_const, hFTC, hgradStar]; simp
  have hFbound (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖F t‖ ≤ g t := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
    have hdist : ‖x - p t‖ = (1 - t) * ‖e‖ := by
      have hxrewrite : x = xStar + e := by dsimp [e]; abel
      rw [hxrewrite]
      dsimp [p]
      have hv : xStar + e - (xStar + t • e) = (1 - t) • e := by
        rw [add_sub_add_left_eq_sub, sub_smul, one_smul]
      rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    have hlip := hHlip x hxb (p t) (hp_mem t ht)
    have hmap : (A e - hessian f (p t) e) = (A - hessian f (p t)) e := by
      simp [A, map_sub]
    rw [show F t = (A - hessian f (p t)) e by exact hmap]
    calc
      ‖(A - hessian f (p t)) e‖ ≤ ‖A - hessian f (p t)‖ * ‖e‖ :=
        (A - hessian f (p t)).le_opNorm e
      _ ≤ (M * ‖x - p t‖) * ‖e‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg e)
      _ = M * (1 - t) * ‖e‖ ^ 2 := by rw [hdist]; ring
      _ = g t := by rfl
  have hgae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1), ‖F t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htIoc : t ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa [Set.uIoc, min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htIoc.1, htIoc.2⟩
    exact hFbound t (by simpa using htIcc)
  have hgInt : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    have hgCont : Continuous g := by fun_prop
    exact Continuous.intervalIntegrable (μ := MeasureTheory.volume) hgCont 0 1
  have hFnorm : ‖∫ t in (0 : ℝ)..1, F t‖ ≤ (M / 2) * ‖e‖ ^ 2 := by
    calc
      ‖∫ t in (0 : ℝ)..1, F t‖ ≤ |∫ t in (0 : ℝ)..1, g t| :=
        intervalIntegral.norm_integral_le_abs_of_norm_le hgae hgInt
      _ = (M / 2) * ‖e‖ ^ 2 := by
        have hprim (t : ℝ) : HasDerivAt (id - id ^ 2 / 2) (1 - t) t := by
          have hsq : HasDerivAt (id ^ 2) (2 * t) t := by
            simpa using (hasDerivAt_id t).pow 2
          have hsub := (hasDerivAt_id t).sub (hsq.div_const (2 : ℝ))
          have hderiv : 1 - t = 1 - (2 * t) / 2 := by ring
          rw [hderiv]
          exact hsub
        have hid : (∫ t in (0 : ℝ)..1, (1 - t)) = (1 : ℝ) / 2 := by
          calc
            (∫ t in (0 : ℝ)..1, (1 - t)) = 1 - (1 : ℝ) / 2 := by
              simpa [Function.id_def] using intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun t _ => hprim t)
                (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
            _ = (1 : ℝ) / 2 := by ring
        have hg : (∫ t in (0 : ℝ)..1, g t) = (M / 2) * ‖e‖ ^ 2 := by
          dsimp [g]
          calc
            (∫ t in (0 : ℝ)..1, M * (1 - t) * ‖e‖ ^ 2) =
                (∫ t in (0 : ℝ)..1, (1 - t)) * (M * ‖e‖ ^ 2) := by
                  rw [show (fun t : ℝ => M * (1 - t) * ‖e‖ ^ 2) =
                    (fun t : ℝ => (1 - t) * (M * ‖e‖ ^ 2)) by funext t; ring]
                  rw [intervalIntegral.integral_mul_const]
            _ = (M / 2) * ‖e‖ ^ 2 := by rw [hid]; ring
        rw [hg, abs_of_nonneg (mul_nonneg (div_nonneg hM.le (by norm_num)) (sq_nonneg _))]
  have hres : A (x + d - xStar) = ∫ t in (0 : ℝ)..1, F t := by
    have heq : x + d - xStar = e + d := by dsimp [e]; abel
    rw [heq, map_add, hd, hFintEq]
    dsimp [A, e]
    abel
  have hlocalNext := hlocal (x + d - xStar)
  rw [hres] at hlocalNext
  have hfinal : (m / 2) * ‖x + d - xStar‖ ≤ (M / 2) * ‖e‖ ^ 2 := hlocalNext.trans hFnorm
  have hmul : ‖x + d - xStar‖ * m ≤ M * ‖e‖ ^ 2 := by nlinarith [hfinal]
  have hdiv : ‖x + d - xStar‖ ≤ (M * ‖e‖ ^ 2) / m := (le_div_iff₀ hm).2 (by nlinarith [hmul])
  calc
    ‖x + d - xStar‖ ≤ (M * ‖e‖ ^ 2) / m := hdiv
    _ = (M / m) * ‖x - xStar‖ ^ 2 := by dsimp [e]; field_simp

/-- The total Newton orbit stays local and satisfies the sharp quadratic rate. -/
theorem optimizationNewtonLocalOrbit {n : ℕ} (f : Point n → ℝ) (xStar x₀ : Point n)
    (r M m : ℝ) (hr : 0 < r) (hM : 0 < M) (hm : 0 < m)
    (hgradDiff : ∀ y ∈ Metric.ball xStar r, DifferentiableAt ℝ (gradient f) y)
    (hgradStar : gradient f xStar = 0)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖)
    (hHstar : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, hessian f xStar v⟫_ℝ)
    (hx₀ : ‖x₀ - xStar‖ < min r (m / (2 * M))) :
    let x : ℕ → Point n := optimizationNewtonOrbit f x₀
    let d : ℕ → Point n := fun k => optimizationNewtonDirection f (x k)
    PureNewtonMethod f x d ∧
      ∀ k, ‖x k - xStar‖ < min r (m / (2 * M)) ∧
        x k ∈ Metric.ball xStar r ∧
        ‖x (k + 1) - xStar‖ ≤ (M / m) * ‖x k - xStar‖ ^ 2 := by
  let x : ℕ → Point n := optimizationNewtonOrbit f x₀
  let d : ℕ → Point n := fun k => optimizationNewtonDirection f (x k)
  have hgradC1 : ContDiffOn ℝ 1 (gradient f) (Metric.ball xStar r) :=
    optimizationNewtonGradientContDiffOn f xStar r M hM hgradDiff hHlip
  have hrho : 0 < min r (m / (2 * M)) := lt_min hr (by positivity)
  have hrec (k : ℕ) : x (k + 1) = x k + d k := by simp [x, d]
  have hlocal : ∀ k, ‖x k - xStar‖ < min r (m / (2 * M)) := by
    intro k
    induction k with
    | zero => simpa [x] using hx₀
    | succ k ih =>
        have hunit := optimizationNewtonHessianIsUnit f xStar (x k) r M m hr hM hm
          hHlip hHstar ih
        have hdir : hessian f (x k) (d k) = -gradient f (x k) := by
          simpa [d] using optimizationNewtonDirection_spec f (x k) hunit
        have herror : ‖x (k + 1) - xStar‖ ≤ (M / m) * ‖x k - xStar‖ ^ 2 := by
          rw [hrec k]
          exact optimizationNewtonOneStepError f xStar (x k) (d k) r M m hr hM hm
            hgradC1 hgradStar hHlip hHstar ih hdir
        have hnormBound : ‖x k - xStar‖ ≤ m / (2 * M) :=
          le_trans (le_of_lt ih) (min_le_right r (m / (2 * M)))
        have hcoeff : (M / m) * ‖x k - xStar‖ ≤ 1 / 2 := by
          calc
            (M / m) * ‖x k - xStar‖ ≤ (M / m) * (m / (2 * M)) :=
              mul_le_mul_of_nonneg_left hnormBound (by positivity)
            _ = 1 / 2 := by field_simp [ne_of_gt hm, ne_of_gt hM]
        have hcontract : (M / m) * ‖x k - xStar‖ ^ 2 ≤
            (1 / 2) * ‖x k - xStar‖ := by
          calc
            (M / m) * ‖x k - xStar‖ ^ 2 =
                ((M / m) * ‖x k - xStar‖) * ‖x k - xStar‖ := by ring
            _ ≤ (1 / 2) * ‖x k - xStar‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
        have hhalf : (1 / 2) * ‖x k - xStar‖ ≤ ‖x k - xStar‖ := by
          calc
            (1 / 2) * ‖x k - xStar‖ ≤ 1 * ‖x k - xStar‖ :=
              mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
            _ = ‖x k - xStar‖ := one_mul _
        calc
          ‖x (k + 1) - xStar‖ ≤ (M / m) * ‖x k - xStar‖ ^ 2 := herror
          _ ≤ (1 / 2) * ‖x k - xStar‖ := hcontract
          _ ≤ ‖x k - xStar‖ := hhalf
          _ < min r (m / (2 * M)) := ih
  have hball (k : ℕ) : x k ∈ Metric.ball xStar r := by
    have hxR : ‖x k - xStar‖ < r := lt_of_lt_of_le (hlocal k) (min_le_left r (m / (2 * M)))
    simpa [Metric.mem_ball, dist_eq_norm] using hxR
  have hunit (k : ℕ) : IsUnit (hessian f (x k)) :=
    optimizationNewtonHessianIsUnit f xStar (x k) r M m hr hM hm hHlip hHstar (hlocal k)
  have hdir (k : ℕ) : hessian f (x k) (d k) = -gradient f (x k) := by
    simpa [d] using optimizationNewtonDirection_spec f (x k) (hunit k)
  have hgradDiff : DifferentiableOn ℝ (gradient f) (Metric.ball xStar r) :=
    hgradC1.differentiableOn (by norm_num)
  have hgradAt (k : ℕ) : DifferentiableAt ℝ (gradient f) (x k) :=
    (hgradDiff (x k) (hball k)).differentiableAt (Metric.isOpen_ball.mem_nhds (hball k))
  have hHpos (k : ℕ) : HessianPositiveDefinite f (x k) := by
    intro v hv
    have hquad := (optimizationNewtonHessianLowerBounds f xStar (x k) r M m hr hM hm
      hHlip hHstar (hlocal k)).2 v
    have hnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hprod : 0 < (m / 2) * ‖v‖ ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hnormpos)
    exact lt_of_lt_of_le hprod hquad
  have hPure : PureNewtonMethod f x d := by
    intro k
    exact ⟨hgradAt k, hHpos k, hdir k, hrec k⟩
  have herror (k : ℕ) : ‖x (k + 1) - xStar‖ ≤ (M / m) * ‖x k - xStar‖ ^ 2 := by
    rw [hrec k]
    exact optimizationNewtonOneStepError f xStar (x k) (d k) r M m hr hM hm
      hgradC1 hgradStar hHlip hHstar (hlocal k) (hdir k)
  exact ⟨hPure, fun k => ⟨hlocal k, hball k, herror k⟩⟩

/-- Any admissible pure Newton sequence agrees with the locally valid total Newton orbit. -/
theorem optimizationNewtonPureSequence_eq_orbit {n : ℕ} (f : Point n → ℝ)
    (xStar x₀ : Point n) (r M m : ℝ) (hr : 0 < r) (hM : 0 < M) (hm : 0 < m)
    (hgradDiff : ∀ y ∈ Metric.ball xStar r, DifferentiableAt ℝ (gradient f) y)
    (hgradStar : gradient f xStar = 0)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖)
    (hHstar : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, hessian f xStar v⟫_ℝ)
    (hx₀ : ‖x₀ - xStar‖ < min r (m / (2 * M)))
    (x d : ℕ → Point n) (hPure : PureNewtonMethod f x d) (hinit : x 0 = x₀) :
    ∀ k, x k = optimizationNewtonOrbit f x₀ k := by
  have hcanonical := optimizationNewtonLocalOrbit f xStar x₀ r M m hr hM hm
    hgradDiff hgradStar hHlip hHstar hx₀
  change PureNewtonMethod f (optimizationNewtonOrbit f x₀)
      (fun k => optimizationNewtonDirection f (optimizationNewtonOrbit f x₀ k)) ∧
    (∀ k, ‖optimizationNewtonOrbit f x₀ k - xStar‖ < min r (m / (2 * M)) ∧
      optimizationNewtonOrbit f x₀ k ∈ Metric.ball xStar r ∧
      ‖optimizationNewtonOrbit f x₀ (k + 1) - xStar‖ ≤
        (M / m) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ ^ 2) at hcanonical
  rcases hcanonical with ⟨_, hcanonicalBounds⟩
  intro k
  induction k with
  | zero => simpa [hinit]
  | succ k ih =>
      let y := optimizationNewtonOrbit f x₀ k
      have hyLocal : ‖y - xStar‖ < min r (m / (2 * M)) := by
        simpa [y] using (hcanonicalBounds k).1
      have hunit := optimizationNewtonHessianIsUnit f xStar y r M m hr hM hm
        hHlip hHstar hyLocal
      have hinjective : Function.Injective (hessian f y) :=
        (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
      have hcanonicalDirection : hessian f y (optimizationNewtonDirection f y) =
          -gradient f y := optimizationNewtonDirection_spec f y hunit
      have hdirection : hessian f y (d k) = -gradient f y := by
        simpa [ih, y] using (hPure k).2.2.1
      have hdirectionEq : d k = optimizationNewtonDirection f y :=
        hinjective (by rw [hdirection, hcanonicalDirection])
      calc
        x (k + 1) = x k + d k := (hPure k).2.2.2
        _ = optimizationNewtonOrbit f x₀ k +
              optimizationNewtonDirection f (optimizationNewtonOrbit f x₀ k) := by
            simp [ih, hdirectionEq, y]
        _ = optimizationNewtonOrbit f x₀ (k + 1) := by simp

/-- Local quadratic convergence and convergence for every pure Newton sequence. -/
@[book_ref "oc-u4-thm-newton-local"]
theorem optimizationNewtonLocalConvergence {n : ℕ} (f : Point n → ℝ)
    (xStar x₀ : Point n) (r M m : ℝ) (hr : 0 < r) (hM : 0 < M)
    (hC2Star : ContDiffAt ℝ 2 f xStar)
    (hgradDiff : ∀ y ∈ Metric.ball xStar r, DifferentiableAt ℝ (gradient f) y)
    (hgradStar : gradient f xStar = 0)
    (hHpos : HessianPositiveDefinite f xStar)
    (hHlip : ∀ y ∈ Metric.ball xStar r, ∀ z ∈ Metric.ball xStar r,
      ‖hessian f y - hessian f z‖ ≤ M * ‖y - z‖)
    (hleast : IsHessianLeastEigenvalue f xStar m)
    (hx₀ : ‖x₀ - xStar‖ < min r (m / (2 * M))) :
    (∃ x d, PureNewtonMethod f x d ∧ x 0 = x₀) ∧
      ∀ x d, PureNewtonMethod f x d → x 0 = x₀ →
        (∀ k, IsUnit (hessian f (x k)) ∧ x k ∈ Metric.ball xStar r ∧
          ‖x (k + 1) - xStar‖ ≤ (M / m) * ‖x k - xStar‖ ^ 2) ∧
        (∀ k, ‖x k - xStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖) ∧
        Filter.Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨v, _, hvne⟩ := hleast.1.exists_hasEigenvector
  letI : Nontrivial (Point n) :=
    (nontrivial_iff_exists_ne (0 : Point n)).2 ⟨v, hvne⟩
  have hμ := optimizationNewtonLeastEigenvalue_spec f xStar hC2Star hHpos
  have hm : 0 < m := eigenvalue_pos_of_pos hleast.1 (by
    intro z hz
    simpa [real_inner_comm] using hHpos z hz)
  have hμmin : m ≤ optimizationNewtonLeastEigenvalue f xStar :=
    hleast.2 _ hμ.2.1.1
  have hHstar : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪z, hessian f xStar z⟫_ℝ := by
    intro z
    calc
      m * ‖z‖ ^ 2 ≤ optimizationNewtonLeastEigenvalue f xStar * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hμmin (sq_nonneg _)
      _ ≤ ⟪z, hessian f xStar z⟫_ℝ := hμ.2.2 z
  have hcanonical := optimizationNewtonLocalOrbit f xStar x₀ r M m hr hM hm
    hgradDiff hgradStar hHlip hHstar hx₀
  change PureNewtonMethod f (optimizationNewtonOrbit f x₀)
      (fun k => optimizationNewtonDirection f (optimizationNewtonOrbit f x₀ k)) ∧
    (∀ k, ‖optimizationNewtonOrbit f x₀ k - xStar‖ < min r (m / (2 * M)) ∧
      optimizationNewtonOrbit f x₀ k ∈ Metric.ball xStar r ∧
      ‖optimizationNewtonOrbit f x₀ (k + 1) - xStar‖ ≤
        (M / m) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ ^ 2) at hcanonical
  have hhalf (k : ℕ) :
      ‖optimizationNewtonOrbit f x₀ (k + 1) - xStar‖ ≤
        (1 / 2 : ℝ) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ := by
    have hnormBound : ‖optimizationNewtonOrbit f x₀ k - xStar‖ ≤ m / (2 * M) :=
      le_trans (le_of_lt (hcanonical.2 k).1) (min_le_right r (m / (2 * M)))
    have hcoef : (M / m) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ ≤ 1 / 2 := by
      calc
        (M / m) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ ≤
            (M / m) * (m / (2 * M)) := mul_le_mul_of_nonneg_left hnormBound (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hm, ne_of_gt hM]
    calc
      ‖optimizationNewtonOrbit f x₀ (k + 1) - xStar‖ ≤
          (M / m) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ ^ 2 := (hcanonical.2 k).2.2
      _ = ((M / m) * ‖optimizationNewtonOrbit f x₀ k - xStar‖) *
          ‖optimizationNewtonOrbit f x₀ k - xStar‖ := by ring
      _ ≤ (1 / 2) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ :=
          mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hgeometric (k : ℕ) :
      ‖optimizationNewtonOrbit f x₀ k - xStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          ‖optimizationNewtonOrbit f x₀ (k + 1) - xStar‖ ≤
              (1 / 2 : ℝ) * ‖optimizationNewtonOrbit f x₀ k - xStar‖ := hhalf k
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x₀ - xStar‖ := by rw [pow_succ]; ring
  have hpowTendsto : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hgeometricTendsto : Filter.Tendsto
      (fun k : ℕ => (1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖) atTop (𝓝 0) := by
    simpa using hpowTendsto.mul_const ‖x₀ - xStar‖
  refine ⟨?_, ?_⟩
  · exact ⟨optimizationNewtonOrbit f x₀,
      (fun k => optimizationNewtonDirection f (optimizationNewtonOrbit f x₀ k)),
      hcanonical.1, by simp⟩
  · intro x d hPure hinit
    have heq := optimizationNewtonPureSequence_eq_orbit f xStar x₀ r M m hr hM hm
      hgradDiff hgradStar hHlip hHstar hx₀ x d hPure hinit
    have hstep : ∀ k, IsUnit (hessian f (x k)) ∧ x k ∈ Metric.ball xStar r ∧
        ‖x (k + 1) - xStar‖ ≤ (M / m) * ‖x k - xStar‖ ^ 2 := by
      intro k
      have hunit : IsUnit (hessian f (x k)) := by
        rw [heq k]
        exact optimizationNewtonHessianIsUnit f xStar (optimizationNewtonOrbit f x₀ k)
          r M m hr hM hm hHlip hHstar (hcanonical.2 k).1
      refine ⟨hunit, ?_, ?_⟩
      · rw [heq k]
        exact (hcanonical.2 k).2.1
      · rw [heq (k + 1), heq k]
        exact (hcanonical.2 k).2.2
    have hgeometricSeq : ∀ k, ‖x k - xStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - xStar‖ := by
      intro k
      rw [heq k]
      exact hgeometric k
    have htendsto : Filter.Tendsto x atTop (𝓝 xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) hgeometricSeq hgeometricTendsto
    exact ⟨hstep, hgeometricSeq, htendsto⟩

end Optimization.OptimizationAlgorithms
