module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.NumericalOdes

open Polynomial
open Filter Set
open scoped BigOperators
open scoped Topology
noncomputable section

/-- The increment map used by a one-step method. -/
@[book_ref "na-def-one-step"]
def OneStepMethod (E : Type*) [Add E] := ℝ → ℝ → E → E

/-- The exact-solution defect made by one step of a one-step method. -/
@[book_ref "na-def-one-step"]
def oneStepDefect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : OneStepMethod E) (y : ℝ → E) (t h : ℝ) : E :=
  y (t + h) - Φ h t (y t)

/-- The local truncation error is the one-step defect divided by the step size. -/
@[book_ref "na-def-one-step"]
def localTruncationError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : OneStepMethod E) (y : ℝ → E) (t h : ℝ) : E :=
  h⁻¹ • oneStepDefect Φ y t h

/-- The global error at a grid point. -/
@[book_ref "na-def-one-step"]
def globalError {E : Type*} [Sub E] (exact numerical : ℝ → E) (t : ℝ) : E :=
  exact t - numerical t

/-- A smooth exact trajectory of the differential equation on a finite interval. -/
def IsSmoothSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (y : ℝ → E) (t₀ T : ℝ) : Prop :=
  ContDiff ℝ ⊤ y ∧ ∀ t : ℝ, t₀ ≤ t → t ≤ T → HasDerivAt y (f t (y t)) t

/-- Uniform order-p consistency across smooth solutions on a finite interval. -/
@[book_ref "na-def-one-step"]
def ConsistentOfOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : OneStepMethod E) (f : ℝ → E → E) (t₀ T : ℝ) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ y : ℝ → E, IsSmoothSolution f y t₀ T →
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ n : ℕ, t₀ + (n : ℝ) * h + h ≤ T →
        ‖localTruncationError Φ y (t₀ + (n : ℝ) * h) h‖ ≤ C * h ^ p

/-- The forward Euler increment map. -/
def forwardEuler (f : ℝ → ℝ → ℝ) : OneStepMethod ℝ :=
  fun h t y => y + h * f t y

/-- The iterates of forward Euler on the grid `t₀ + n h`. -/
def forwardEulerApproximation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n + 1 => forwardEulerApproximation f t₀ h y₀ n +
      h • f (t₀ + (n : ℝ) * h) (forwardEulerApproximation f t₀ h y₀ n)

/-- A second-derivative bound controls one forward-Euler defect by Taylor's integral remainder. -/
private theorem forwardEuler_local_error_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (y : ℝ → E) (f : ℝ → E → E)
    {a b M₂ : ℝ} (hab : a ≤ b) (hablt : a < b)
    (hsmooth : ∀ t, a ≤ t → t ≤ b → ContDiffAt ℝ 2 y t)
    (hode : HasDerivAt y (f a (y a)) a)
    (hcurv : ∀ t, a ≤ t → t ≤ b → ‖iteratedDeriv 2 y t‖ ≤ M₂) :
    ‖y b - (y a + (b - a) • f a (y a))‖ ≤ M₂ * (b - a) ^ 2 / 2 := by
  let s : Set ℝ := Set.uIcc a b
  have hsmoothOn : ContDiffOn ℝ 2 y s := by
    intro u hu
    have hu' : u ∈ Set.Icc a b := by
      change u ∈ Set.uIcc a b at hu
      rw [Set.uIcc_of_le hab] at hu
      exact hu
    exact (hsmooth u hu'.1 hu'.2).contDiffWithinAt
  have hTaylor : y b - taylorWithinEval y 1 s a b =
      ∫ u in a..b, (b - u) • iteratedDerivWithin 2 y s u := by
    simpa [s] using (taylor_integral_remainder (f := y) (x := b) (x₀ := a) (n := 1)
      (hsmoothOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 2)))
  have haS : a ∈ s := by
    change a ∈ Set.uIcc a b
    rw [Set.uIcc_of_le hab]
    exact ⟨le_rfl, hab⟩
  have hDwithin : iteratedDerivWithin 1 y s a = f a (y a) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (ne_of_lt hablt))
      ((hsmooth a le_rfl hab).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) haS,
      iteratedDeriv_one, hode.deriv]
  have hTaylorLin : taylorWithinEval y 1 s a b = y a + (b - a) • f a (y a) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp [hDwithin]
  have hcurvWithin : ∀ u ∈ s, ‖iteratedDerivWithin 2 y s u‖ ≤ M₂ := by
    intro u hu
    have hu' : u ∈ Set.Icc a b := by
      change u ∈ Set.uIcc a b at hu
      rw [Set.uIcc_of_le hab] at hu
      exact hu
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (ne_of_lt hablt))
      ((hsmooth u hu'.1 hu'.2).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 2)) hu]
    exact hcurv u hu'.1 hu'.2
  have hprimitive (u : ℝ) :
      HasDerivAt (fun v : ℝ => - (b - v) ^ 2 / 2) (b - u) u := by
    have hlinear : HasDerivAt (fun v : ℝ => b - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub b
    convert (hlinear.pow 2).neg.div_const 2 using 1; ring
  have hlinearIntegrable : IntervalIntegrable (fun u : ℝ => b - u) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    fun_prop
  have hlinearIntegral : ∫ u in a..b, (b - u) = (b - a) ^ 2 / 2 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b) (f := fun u : ℝ => - (b - u) ^ 2 / 2)
      (f' := fun u : ℝ => b - u) (fun u _ => hprimitive u) hlinearIntegrable
    calc
      ∫ u in a..b, (b - u) = (-(b - b) ^ 2 / 2) - (-(b - a) ^ 2 / 2) := hFTC
      _ = (b - a) ^ 2 / 2 := by ring
  have hpoint : ∀ u ∈ Set.Ioc a b,
      ‖(b - u) • iteratedDerivWithin 2 y s u‖ ≤ M₂ * (b - u) := by
    intro u hu
    have huS : u ∈ s := by
      change u ∈ Set.uIcc a b
      rw [Set.uIcc_of_le hab]
      exact ⟨le_of_lt hu.1, hu.2⟩
    have hcoef : 0 ≤ b - u := sub_nonneg.mpr hu.2
    calc
      ‖(b - u) • iteratedDerivWithin 2 y s u‖ =
          (b - u) * ‖iteratedDerivWithin 2 y s u‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
      _ ≤ (b - u) * M₂ := mul_le_mul_of_nonneg_left (hcurvWithin u huS) hcoef
      _ = M₂ * (b - u) := by ring
  have hboundIntegral :
      ‖∫ u in a..b, (b - u) • iteratedDerivWithin 2 y s u‖ ≤
        M₂ * (b - a) ^ 2 / 2 := by
    calc
      ‖∫ u in a..b, (b - u) • iteratedDerivWithin 2 y s u‖ ≤
          ∫ u in a..b, M₂ * (b - u) := by
        apply intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := a) (b := b)
          (f := fun u => (b - u) • iteratedDerivWithin 2 y s u)
          (g := fun u => M₂ * (b - u)) hab
        · exact Filter.Eventually.of_forall (fun u hu => hpoint u hu)
        · apply ContinuousOn.intervalIntegrable_of_Icc hab
          fun_prop
      _ = M₂ * (b - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, hlinearIntegral]
        ring
  rw [← hTaylorLin, hTaylor]
  exact hboundIntegral

/-- Euler's local defect and global error bounds on a finite interval. -/
@[book_ref "na-thm-euler"]
theorem forwardEuler_convergence_on_finite_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E → E) (y : ℝ → E)
    (t₀ T L M₂ h : ℝ) (ht₀T : t₀ ≤ T) (hL : 0 < L) (hh : 0 < h)
    (hLip : ∀ t x z, ‖f t x - f t z‖ ≤ L * ‖x - z‖)
    (hsmooth : ∀ t, t₀ ≤ t → t ≤ T → ContDiffAt ℝ 2 y t)
    (hode : ∀ t, t₀ ≤ t → t ≤ T → HasDerivAt y (f t (y t)) t)
    (hcurv : ∀ t, t₀ ≤ t → t ≤ T → ‖iteratedDeriv 2 y t‖ ≤ M₂) :
    (∀ n : ℕ, t₀ + (n : ℝ) * h + h ≤ T →
      ‖y (t₀ + (n : ℝ) * h + h) -
        (y (t₀ + (n : ℝ) * h) + h • f (t₀ + (n : ℝ) * h) (y (t₀ + (n : ℝ) * h)))‖ ≤
          M₂ * h ^ 2 / 2) ∧
    (∀ n : ℕ, t₀ + (n : ℝ) * h ≤ T →
      ‖y (t₀ + (n : ℝ) * h) - forwardEulerApproximation f t₀ h (y t₀) n‖ ≤
        (M₂ / (2 * L)) * (Real.exp (L * (T - t₀)) - 1) * h) := by
  let grid (n : ℕ) : ℝ := t₀ + (n : ℝ) * h
  have hM₂ : 0 ≤ M₂ := le_trans (norm_nonneg (iteratedDeriv 2 y t₀)) (hcurv t₀ le_rfl ht₀T)
  constructor
  · intro n hnext
    have ha : t₀ ≤ grid n := by
      dsimp [grid]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hh.le)
    have hb : grid n + h ≤ T := by
      simpa [grid] using hnext
    have hcurvLocal : ∀ u, grid n ≤ u → u ≤ grid n + h →
        ‖iteratedDeriv 2 y u‖ ≤ M₂ := by
      intro u hau hub
      exact hcurv u (le_trans ha hau) (le_trans hub hb)
    have hsmoothLocal : ∀ u, grid n ≤ u → u ≤ grid n + h → ContDiffAt ℝ 2 y u := by
      intro u hau hub
      exact hsmooth u (le_trans ha hau) (le_trans hub hb)
    have hlt : grid n < grid n + h := by linarith
    have hlocal := forwardEuler_local_error_bound y f (le_of_lt hlt) hlt hsmoothLocal
      (hode (grid n) ha (le_trans (le_add_of_nonneg_right hh.le) hb)) hcurvLocal
    have hlocal' : ‖y (grid n + h) - (y (grid n) + h • f (grid n) (y (grid n)))‖ ≤
        M₂ * h ^ 2 / 2 := by
      simpa using hlocal
    simpa [grid] using hlocal'
  · intro n hn
    let q : ℝ := 1 + L * h
    let B : ℕ → ℝ := fun k => (M₂ / (2 * L)) * h * (q ^ k - 1)
    have hq : 0 ≤ q := by
      dsimp [q]
      positivity
    have hBrec (k : ℕ) : B (k + 1) = q * B k + M₂ * h ^ 2 / 2 := by
      dsimp [B, q]
      rw [pow_succ]
      field_simp [ne_of_gt hL]
      ring
    have hdiscrete : ∀ k : ℕ, grid k ≤ T →
        ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ ≤ B k := by
      intro k
      induction k with
      | zero =>
          intro hk
          simp [grid, B, q, forwardEulerApproximation]
      | succ k ih =>
          intro hk
          have hgridSucc : grid (k + 1) = grid k + h := by
            dsimp [grid]
            rw [Nat.cast_succ]
            ring
          have hmono : grid k ≤ grid (k + 1) := by
            rw [hgridSucc]
            linarith [hh]
          have hkprev : grid k ≤ T := hmono.trans hk
          have ha : t₀ ≤ grid k := by
            dsimp [grid]
            exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh.le)
          have hlocalCurv : ∀ u, grid k ≤ u → u ≤ grid (k + 1) →
              ‖iteratedDeriv 2 y u‖ ≤ M₂ := by
            intro u hau hub
            exact hcurv u (le_trans ha hau) (le_trans hub hk)
          have hsmoothLocal : ∀ u, grid k ≤ u → u ≤ grid (k + 1) → ContDiffAt ℝ 2 y u := by
            intro u hau hub
            exact hsmooth u (le_trans ha hau) (le_trans hub hk)
          have hlt : grid k < grid (k + 1) := by
            rw [hgridSucc]
            linarith [hh]
          have hlocal := forwardEuler_local_error_bound y f hmono hlt hsmoothLocal
            (hode (grid k) ha hkprev) hlocalCurv
          have hlocal' : ‖y (grid (k + 1)) - (y (grid k) + h • f (grid k) (y (grid k)))‖ ≤
              M₂ * h ^ 2 / 2 := by
            rw [hgridSucc]
            rw [hgridSucc] at hlocal
            simpa using hlocal
          have happrox : forwardEulerApproximation f t₀ h (y t₀) (k + 1) =
              forwardEulerApproximation f t₀ h (y t₀) k +
                h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k) := by
            simp [forwardEulerApproximation, grid]
          have hupdate :
              (y (grid k) + h • f (grid k) (y (grid k))) -
                (forwardEulerApproximation f t₀ h (y t₀) k +
                  h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k)) =
                (y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k) +
                  h • (f (grid k) (y (grid k)) -
                    f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k)) := by
            calc
              _ = (y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k) +
                    (h • f (grid k) (y (grid k)) -
                      h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k)) := by abel
              _ = _ := by rw [smul_sub]
          have hupdateNorm :
              ‖(y (grid k) + h • f (grid k) (y (grid k))) -
                (forwardEulerApproximation f t₀ h (y t₀) k +
                  h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k))‖ ≤
                q * ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ := by
            rw [hupdate]
            calc
              _ ≤ ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ +
                    ‖h • (f (grid k) (y (grid k)) -
                      f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k))‖ := norm_add_le _ _
              _ = ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ +
                    h * ‖f (grid k) (y (grid k)) -
                      f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k)‖ := by
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
              _ = h * ‖f (grid k) (y (grid k)) -
                    f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k)‖ +
                    ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ := by ring
              _ ≤ h * (L * ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖) +
                    ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ :=
                    add_le_add
                      (mul_le_mul_of_nonneg_left
                        (hLip (grid k) (y (grid k)) (forwardEulerApproximation f t₀ h (y t₀) k)) hh.le) le_rfl
              _ = ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ +
                    h * (L * ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖) := by ring
              _ = q * ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ := by
                    dsimp [q]
                    ring
          have hdecomp : y (grid (k + 1)) - forwardEulerApproximation f t₀ h (y t₀) (k + 1) =
              (y (grid (k + 1)) - (y (grid k) + h • f (grid k) (y (grid k)))) +
                ((y (grid k) + h • f (grid k) (y (grid k))) -
                  (forwardEulerApproximation f t₀ h (y t₀) k +
                    h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k))) := by
            rw [happrox]
            abel
          have hrec : ‖y (grid (k + 1)) - forwardEulerApproximation f t₀ h (y t₀) (k + 1)‖ ≤
              q * ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ + M₂ * h ^ 2 / 2 := by
            calc
              _ = ‖(y (grid (k + 1)) - (y (grid k) + h • f (grid k) (y (grid k)))) +
                    ((y (grid k) + h • f (grid k) (y (grid k))) -
                      (forwardEulerApproximation f t₀ h (y t₀) k +
                        h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k)))‖ := by rw [hdecomp]
              _ ≤ ‖y (grid (k + 1)) - (y (grid k) + h • f (grid k) (y (grid k)))‖ +
                    ‖(y (grid k) + h • f (grid k) (y (grid k))) -
                      (forwardEulerApproximation f t₀ h (y t₀) k +
                        h • f (grid k) (forwardEulerApproximation f t₀ h (y t₀) k))‖ := norm_add_le _ _
              _ ≤ M₂ * h ^ 2 / 2 + q *
                    ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ := add_le_add hlocal' hupdateNorm
              _ = _ := by ring
          calc
            ‖y (grid (k + 1)) - forwardEulerApproximation f t₀ h (y t₀) (k + 1)‖ ≤
                q * ‖y (grid k) - forwardEulerApproximation f t₀ h (y t₀) k‖ + M₂ * h ^ 2 / 2 := hrec
            _ ≤ q * B k + M₂ * h ^ 2 / 2 :=
                add_le_add (mul_le_mul_of_nonneg_left (ih hkprev) hq) le_rfl
            _ = B (k + 1) := (hBrec k).symm
    have hnGrid : grid n ≤ T := by simpa [grid] using hn
    have hgridBound : (n : ℝ) * h ≤ T - t₀ := by
      dsimp [grid] at hnGrid
      linarith
    have hqexp : q ≤ Real.exp (L * h) := by
      dsimp [q]
      simpa [add_comm] using Real.add_one_le_exp (L * h)
    have hpowExp : q ^ n ≤ Real.exp (L * ((n : ℝ) * h)) := by
      calc
        q ^ n ≤ (Real.exp (L * h)) ^ n := pow_le_pow_left₀ hq hqexp n
        _ = Real.exp (L * ((n : ℝ) * h)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    have harg : L * ((n : ℝ) * h) ≤ L * (T - t₀) :=
      mul_le_mul_of_nonneg_left hgridBound hL.le
    have hpowBound : q ^ n ≤ Real.exp (L * (T - t₀)) :=
      hpowExp.trans (Real.exp_le_exp.mpr harg)
    have hfactor : 0 ≤ (M₂ / (2 * L)) * h := by positivity
    have hdiff := sub_le_sub_right hpowBound 1
    have hglobal := hdiscrete n hnGrid
    calc
      ‖y (grid n) - forwardEulerApproximation f t₀ h (y t₀) n‖ ≤ B n := hglobal
      _ = (M₂ / (2 * L)) * h * (q ^ n - 1) := rfl
      _ ≤ (M₂ / (2 * L)) * h * (Real.exp (L * (T - t₀)) - 1) :=
          mul_le_mul_of_nonneg_left hdiff hfactor
      _ = (M₂ / (2 * L)) * (Real.exp (L * (T - t₀)) - 1) * h := by ring

/-- The exact forward and backward Euler one-step values for y' = y, y(0) = 1. -/
def backwardEulerForIdentity (h y : ℝ) : ℝ := y / (1 - h)

@[book_ref "na-ex-euler-lte"]
theorem euler_exponential_one_step_values (h : ℝ) (hh : h ≠ 1) :
    forwardEuler (fun _ y => y) h 0 1 = 1 + h ∧
      backwardEulerForIdentity h 1 = 1 / (1 - h) ∧
      backwardEulerForIdentity h 1 = 1 + h * backwardEulerForIdentity h 1 := by
  refine ⟨by simp [forwardEuler], rfl, ?_⟩
  dsimp [backwardEulerForIdentity]
  field_simp [hh]
  ring

/-- The exact one-step defects for forward and backward Euler on the exponential solution. -/
@[book_ref "na-ex-euler-lte"]
theorem euler_exponential_defect_formulas (h : ℝ) (hh : h ≠ 1) :
    Real.exp h - forwardEuler (fun _ y => y) h 0 1 = Real.exp h - (1 + h) ∧
      Real.exp h - backwardEulerForIdentity h 1 = Real.exp h - 1 / (1 - h) := by
  obtain ⟨hf, hb, _⟩ := euler_exponential_one_step_values h hh
  constructor
  · rw [hf]
  · rw [hb]

/-- One forward-Euler step for the initial data in Exercise 8.1. -/
@[book_ref "na-ex-8-1"]
theorem exercise_8_1_euler_step (h : ℝ) :
    forwardEuler (fun _ y => y) h 0 1 = 1 + h := by
  simp [forwardEuler]

private theorem exp_taylorPolynomial_two (h : ℝ) :
    taylorWithinEval Real.exp 2 univ 0 h = 1 + h + h ^ 2 / 2 := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp]
  ring

/-- The exponential's degree-two Taylor polynomial leaves a remainder o(h²). -/
@[book_ref "na-ex-8-1" "na-ex-euler-lte"]
theorem exp_taylor_remainder_order_two :
    Tendsto (fun h : ℝ => (Real.exp h - (1 + h + h ^ 2 / 2)) / h ^ 2) (𝓝 0) (𝓝 0) := by
  have hTaylor := Real.taylor_tendsto (s := univ) (x₀ := 0) (n := 2) convex_univ
    (by simp) Real.contDiff_exp.contDiffOn
  simpa only [exp_taylorPolynomial_two, sub_zero, nhdsWithin_univ] using hTaylor

/-- Forward Euler's one-step error has leading coefficient 1/2. -/
@[book_ref "na-ex-8-1" "na-ex-euler-lte"]
theorem forwardEuler_error_leading_coefficient :
    Tendsto (fun h : ℝ => (Real.exp h - (1 + h)) / h ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hrem := exp_taylor_remainder_order_two
  have hrem' : Tendsto (fun h : ℝ => (Real.exp h - (1 + h + h ^ 2 / 2)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 0) := hrem.mono_left nhdsWithin_le_nhds
  have heq : (fun h : ℝ => (Real.exp h - (1 + h)) / h ^ 2) =ᶠ[𝓝[≠] 0]
      (fun h => 1 / 2 + (Real.exp h - (1 + h + h ^ 2 / 2)) / h ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := by simpa using hh
    field_simp [hh0]
    ring
  have hconst : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds
  simpa using Tendsto.congr' heq.symm (hconst.add hrem')

/-- The real-axis absolute-stability condition for forward Euler. -/
@[book_ref "na-ex-8-2"]
theorem forwardEuler_real_stability_interval {lam h : ℝ} (hlam : lam < 0) (hh : 0 < h) :
    |1 + h * lam| ≤ 1 ↔ -2 ≤ h * lam := by
  rw [abs_le]
  constructor
  · rintro ⟨_, hupper⟩
    linarith
  · intro hlower
    have hprod : h * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hlam.le
    constructor <;> linarith

/-- At λ = -1000, the forward-Euler stability interval is 0 < h ≤ 0.002. -/
@[book_ref "na-ex-euler-stiff" "na-ex-8-2"]
theorem forwardEuler_stability_at_minus_1000 {h : ℝ} (hh : 0 < h) :
    |1 - 1000 * h| ≤ 1 ↔ h ≤ 1 / 500 := by
  rw [show 1 - 1000 * h = 1 + h * (-1000) by ring]
  rw [forwardEuler_real_stability_interval (lam := -1000) (by norm_num) hh]
  constructor <;> intro hh' <;> norm_num at hh' ⊢ <;> nlinarith

/-- Forward Euler amplifies the mode by -2 at h = 0.003 for λ = -1000. -/
@[book_ref "na-ex-euler-stiff"]
theorem forwardEuler_unstable_step_three_thousandths :
    1 + (3 / 1000 : ℝ) * (-1000) = -2 ∧ |(-2 : ℝ)| > 1 := by
  norm_num

/-- An s-stage Runge–Kutta method with its Butcher coefficients. -/
@[book_ref "na-def-rk"]
structure RungeKuttaMethod (s : ℕ) where
  a : Fin s → Fin s → ℝ
  b : Fin s → ℝ
  c : Fin s → ℝ

/-- Stage derivatives satisfy the Runge–Kutta stage equations. -/
@[book_ref "na-def-rk"]
def RungeKuttaStages {s : ℕ} (M : RungeKuttaMethod s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E → E) (t h : ℝ) (y : E)
    (k : Fin s → E) : Prop :=
  ∀ i, k i = f (t + M.c i * h) (y + h • ∑ j, M.a i j • k j)

/-- The Runge–Kutta update after the stage equations are solved. -/
@[book_ref "na-def-rk"]
def RungeKuttaUpdate {s : ℕ} (M : RungeKuttaMethod s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℝ) (y : E) (k : Fin s → E) : E :=
  y + h • ∑ i, M.b i • k i

/-- A Runge–Kutta tableau is explicit precisely when its matrix is strictly lower triangular. -/
@[book_ref "na-def-rk"]
def RungeKuttaMethod.IsExplicit {s : ℕ} (M : RungeKuttaMethod s) : Prop :=
  ∀ i j, i.val ≤ j.val → M.a i j = 0

/-- The stability polynomial of stage `i` for the scalar test equation. -/
def rungeKuttaStagePolynomial {s : ℕ} (M : RungeKuttaMethod s) (i : Fin s) : Polynomial ℝ :=
  Polynomial.C 1 + Polynomial.X * ∑ j : Fin s,
    if _h : j.val < i.val then Polynomial.C (M.a i j) * rungeKuttaStagePolynomial M j else 0
termination_by i.val
decreasing_by omega

/-- The stability polynomial encoded by the explicit stage recurrences. -/
def rungeKuttaStabilityPolynomial {s : ℕ} (M : RungeKuttaMethod s) : Polynomial ℝ :=
  Polynomial.C 1 + Polynomial.X * ∑ i : Fin s,
    Polynomial.C (M.b i) * rungeKuttaStagePolynomial M i

/-- The complex stability function associated with a Runge-Kutta stability polynomial. -/
def rungeKuttaStabilityFunction {s : ℕ} (M : RungeKuttaMethod s) : ℂ → ℂ :=
  fun z => ((rungeKuttaStabilityPolynomial M).map (algebraMap ℝ ℂ)).eval z

/-- Consistency of an RK tableau, expressed by the derivative of its stability function. -/
def rungeKuttaIsConsistent {s : ℕ} (M : RungeKuttaMethod s) : Prop :=
  (rungeKuttaStabilityPolynomial M).derivative.eval 0 = 1

/-- Evaluation of the stage polynomial satisfies the explicit scalar test equation. -/
theorem rungeKuttaStagePolynomial_eval_eq {s : ℕ} (M : RungeKuttaMethod s)
    (hExplicit : M.IsExplicit) (z : ℝ) (i : Fin s) :
    (rungeKuttaStagePolynomial M i).eval z =
      1 + z * ∑ j : Fin s, M.a i j * (rungeKuttaStagePolynomial M j).eval z := by
  have hsum :
      (∑ j : Fin s, (if hj : j.val < i.val then
        Polynomial.C (M.a i j) * rungeKuttaStagePolynomial M j else 0).eval z) =
        ∑ j : Fin s, M.a i j * (rungeKuttaStagePolynomial M j).eval z := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j.val < i.val
    · simp [hji]
    · have hzero : M.a i j = 0 := hExplicit i j (Nat.le_of_not_gt hji)
      simp [hji, hzero]
  rw [rungeKuttaStagePolynomial]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum]
  rw [hsum]

/-- The explicit scalar test equation has the stage values encoded by its stage polynomials. -/
theorem rungeKutta_scalar_test_stages {s : ℕ} (M : RungeKuttaMethod s)
    (hExplicit : M.IsExplicit) (t h lam y z : ℝ) (hz : z = h * lam) :
    RungeKuttaStages M (fun _ v : ℝ => lam * v) t h y
      (fun i => lam * y * (rungeKuttaStagePolynomial M i).eval z) := by
  intro i
  change lam * y * (rungeKuttaStagePolynomial M i).eval z =
    lam * (y + h * ∑ j : Fin s, M.a i j *
      (lam * y * (rungeKuttaStagePolynomial M j).eval z))
  calc
    lam * y * (rungeKuttaStagePolynomial M i).eval z =
        lam * y * (1 + z * ∑ j : Fin s, M.a i j * (rungeKuttaStagePolynomial M j).eval z) := by
      rw [rungeKuttaStagePolynomial_eval_eq M hExplicit z i]
    _ = lam * (y + h * ∑ j : Fin s, M.a i j *
        (lam * y * (rungeKuttaStagePolynomial M j).eval z)) := by
      have hsum :
          ∑ j : Fin s, M.a i j * (lam * y * (rungeKuttaStagePolynomial M j).eval z) =
            (lam * y) * ∑ j : Fin s, M.a i j * (rungeKuttaStagePolynomial M j).eval z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hsum]
      rw [hz]
      ring

/-- The resulting Runge-Kutta update is multiplication by its stability polynomial. -/
theorem rungeKutta_scalar_test_update {s : ℕ} (M : RungeKuttaMethod s)
    (h lam y z : ℝ) (hz : z = h * lam) :
    RungeKuttaUpdate M h y (fun i => lam * y *
      (rungeKuttaStagePolynomial M i).eval z) =
        y * (rungeKuttaStabilityPolynomial M).eval z := by
  have hsum :
      ∑ i : Fin s, M.b i * (lam * y * (rungeKuttaStagePolynomial M i).eval z) =
        (lam * y) * ∑ i : Fin s, M.b i * (rungeKuttaStagePolynomial M i).eval z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hpoly : (rungeKuttaStabilityPolynomial M).eval z =
      1 + z * ∑ i : Fin s, M.b i * (rungeKuttaStagePolynomial M i).eval z := by
    simp [rungeKuttaStabilityPolynomial, Polynomial.eval_finsetSum]
  change y + h * ∑ i : Fin s, M.b i *
      (lam * y * (rungeKuttaStagePolynomial M i).eval z) = _
  rw [hsum, hpoly, hz]
  ring

theorem rungeKuttaStagePolynomial_eval_zero {s : ℕ} (M : RungeKuttaMethod s)
    (i : Fin s) : (rungeKuttaStagePolynomial M i).eval 0 = 1 := by
  rw [rungeKuttaStagePolynomial]
  simp

theorem rungeKuttaStabilityPolynomial_derivative_eval_zero {s : ℕ}
    (M : RungeKuttaMethod s) :
    (rungeKuttaStabilityPolynomial M).derivative.eval 0 = ∑ i : Fin s, M.b i := by
  simp [rungeKuttaStabilityPolynomial, Polynomial.derivative_add, Polynomial.derivative_mul]
  rw [Polynomial.eval_finsetSum]
  simp [rungeKuttaStagePolynomial_eval_zero]

theorem rungeKuttaStagePolynomial_natDegree_le {s : ℕ} (M : RungeKuttaMethod s)
    (i : Fin s) : (rungeKuttaStagePolynomial M i).natDegree ≤ i.val := by
  suffices h : ∀ n : ℕ, ∀ j : Fin s, j.val = n →
      (rungeKuttaStagePolynomial M j).natDegree ≤ n by
    exact h i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro i hi
      let pSum : Polynomial ℝ := ∑ j : Fin s,
        if hj : j.val < i.val then Polynomial.C (M.a i j) * rungeKuttaStagePolynomial M j else 0
      have hstage : rungeKuttaStagePolynomial M i = Polynomial.C 1 + Polynomial.X * pSum := by
        rw [rungeKuttaStagePolynomial]
      by_cases hi0 : i.val = 0
      · have hsum0 : pSum = 0 := by
          dsimp [pSum]
          apply Finset.sum_eq_zero
          intro j hj
          have hnot : ¬ j.val < i.val := by omega
          simp [hnot]
        rw [hstage, hsum0]
        simp
      · have hiPos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hterm : ∀ j ∈ Finset.univ,
            (if hj : j.val < i.val then
              Polynomial.C (M.a i j) * rungeKuttaStagePolynomial M j else 0).natDegree ≤ i.val - 1 := by
          intro j hj
          by_cases hij : j.val < i.val
          · have hjn : j.val < n := by omega
            have hrec : (rungeKuttaStagePolynomial M j).natDegree ≤ j.val := ih j.val hjn j rfl
            have hmul : (Polynomial.C (M.a i j) * rungeKuttaStagePolynomial M j).natDegree ≤ j.val :=
              (Polynomial.natDegree_C_mul_le _ _).trans hrec
            rw [dite_eq_left hij]
            exact hmul.trans (by omega)
          · rw [dite_eq_right hij]
            simp only [Polynomial.natDegree_zero]
            omega
        have hsum : pSum.natDegree ≤ i.val - 1 := by
          dsimp [pSum]
          exact Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ hterm
        have hmul : (Polynomial.X * pSum).natDegree ≤ i.val := by
          calc
            (Polynomial.X * pSum).natDegree ≤ Polynomial.X.natDegree + pSum.natDegree :=
              Polynomial.natDegree_mul_le
            _ = 1 + pSum.natDegree := by simp
            _ ≤ 1 + (i.val - 1) := Nat.add_le_add_left hsum _
            _ ≤ i.val := by omega
        have hresult : (Polynomial.C 1 + Polynomial.X * pSum).natDegree ≤ i.val :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hmul)
        rw [hstage]
        exact hresult.trans (by omega)

theorem rungeKuttaStabilityPolynomial_natDegree_le {s : ℕ} (M : RungeKuttaMethod s) :
    (rungeKuttaStabilityPolynomial M).natDegree ≤ s := by
  by_cases hs : s = 0
  · subst s
    simp [rungeKuttaStabilityPolynomial]
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    let pSum : Polynomial ℝ := ∑ i : Fin s,
      Polynomial.C (M.b i) * rungeKuttaStagePolynomial M i
    have hterm : ∀ i ∈ Finset.univ,
        (Polynomial.C (M.b i) * rungeKuttaStagePolynomial M i).natDegree ≤ s - 1 := by
      intro i hi
      have hstage := rungeKuttaStagePolynomial_natDegree_le M i
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hstage.trans (by omega))
    have hsum : pSum.natDegree ≤ s - 1 := by
      dsimp [pSum]
      exact Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ hterm
    have hmul : (Polynomial.X * pSum).natDegree ≤ s := by
      calc
        (Polynomial.X * pSum).natDegree ≤ Polynomial.X.natDegree + pSum.natDegree :=
          Polynomial.natDegree_mul_le
        _ = 1 + pSum.natDegree := by simp
        _ ≤ 1 + (s - 1) := Nat.add_le_add_left hsum _
        _ ≤ s := by omega
    have hresult : (Polynomial.C 1 + Polynomial.X * pSum).natDegree ≤ s :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hmul)
    have hpoly : rungeKuttaStabilityPolynomial M = Polynomial.C 1 + Polynomial.X * pSum := by
      rw [rungeKuttaStabilityPolynomial]
    rw [hpoly]
    exact hresult

theorem rungeKuttaStabilityPolynomial_degree_le {s : ℕ} (M : RungeKuttaMethod s) :
    (rungeKuttaStabilityPolynomial M).degree ≤ s :=
  Polynomial.degree_le_of_natDegree_le (rungeKuttaStabilityPolynomial_natDegree_le M)
/-- A Runge-Kutta method is implicit when its stages are coupled rather than explicit. -/
@[book_ref "na-def-rk"]
def RungeKuttaMethod.IsImplicit {s : ℕ} (M : RungeKuttaMethod s) : Prop :=
  ¬ M.IsExplicit

/-- Classical RK4 first stage. -/
@[book_ref "na-alg-rk4"]
def rk4Stage1 (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := f t y

/-- Classical RK4 second stage. -/
@[book_ref "na-alg-rk4"]
def rk4Stage2 (f : ℝ → ℝ → ℝ) (t h y : ℝ) : ℝ :=
  f (t + h / 2) (y + h * rk4Stage1 f t y / 2)

/-- Classical RK4 third stage. -/
@[book_ref "na-alg-rk4"]
def rk4Stage3 (f : ℝ → ℝ → ℝ) (t h y : ℝ) : ℝ :=
  f (t + h / 2) (y + h * rk4Stage2 f t h y / 2)

/-- Classical RK4 fourth stage. -/
@[book_ref "na-alg-rk4"]
def rk4Stage4 (f : ℝ → ℝ → ℝ) (t h y : ℝ) : ℝ :=
  f (t + h) (y + h * rk4Stage3 f t h y)

/-- Classical fourth-order Runge–Kutta update formula. -/
@[book_ref "na-alg-rk4"]
def classicalRK4Step (f : ℝ → ℝ → ℝ) (t h y : ℝ) : ℝ :=
  y + h * (rk4Stage1 f t y + 2 * rk4Stage2 f t h y +
    2 * rk4Stage3 f t h y + rk4Stage4 f t h y) / 6

/-- An eigenvector with eigenvalue outside the unit disk rules out a uniform bound on
all powers of a continuous linear operator. -/
theorem not_powerBounded_of_eigenvector_norm_gt_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (r : ℂ) (x : E) (hx : x ≠ 0) (heigen : T x = r • x) (hr : 1 < ‖r‖) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C := by
  intro hbound
  obtain ⟨C, hC⟩ := hbound
  have hpower : ∀ n : ℕ, (T ^ n) x = r ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ContinuousLinearMap.mul_apply, heigen, map_smul, ih]
        simp [pow_succ, mul_smul, mul_comm]
  have hlower : ∀ n : ℕ, ‖r‖ ^ n ≤ ‖T ^ n‖ := by
    intro n
    have h := (T ^ n).le_opNorm x
    rw [hpower n, norm_smul, norm_pow] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)
  have htend : Tendsto (fun n : ℕ => ‖r‖ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have hlarge : ∀ᶠ n : ℕ in atTop, C < ‖r‖ ^ n :=
    htend.eventually (Ioi_mem_atTop C)
  obtain ⟨n, hn⟩ := hlarge.exists
  have := (hlower n).trans (hC n)
  linarith

/-- A length-two generalized eigenvector chain at a unit-modulus eigenvalue forces
unbounded powers of a continuous linear operator. -/
theorem not_powerBounded_of_unit_generalized_chain {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (z : ℂ) (v w : E) (hz : ‖z‖ = 1) (hw : w ≠ 0)
    (hv : T v = z • v + w) (hw_eigen : T w = z • w) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C := by
  intro hbound
  obtain ⟨C, hC⟩ := hbound
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz
    norm_num at hz
  let u : E := z⁻¹ • w
  have hu_norm : ‖u‖ = ‖w‖ := by
    simp [u, norm_smul, norm_inv, hz]
  have hu_ne : u ≠ 0 := by
    intro hu
    have hn : ‖w‖ = 0 := by
      simpa [hu_norm] using congrArg norm hu
    exact hw (norm_eq_zero.mp hn)
  have hwu : w = z • u := by
    dsimp [u]
    calc
      w = (1 : ℂ) • w := by simp
      _ = (z * z⁻¹) • w := by rw [mul_inv_cancel₀ hz0]
      _ = z • (z⁻¹ • w) := by rw [smul_smul]
  have hu_eigen : T u = z • u := by
    simp [u, map_smul, hw_eigen, smul_smul, mul_comm]
  have horbit : ∀ n : ℕ, (T ^ n) v = z ^ n • v + ((n : ℂ) * z ^ n) • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_add, map_smul, map_smul,
          hv, hu_eigen, hwu]
        simp only [smul_add, smul_smul, pow_succ]
        module
  have hfirst : ∀ n : ℕ, ‖z ^ n • v‖ = ‖v‖ := by
    intro n
    rw [norm_smul, norm_pow, hz]
    norm_num
  have hsecond : ∀ n : ℕ, ‖((n : ℂ) * z ^ n) • u‖ = (n : ℝ) * ‖w‖ := by
    intro n
    rw [norm_smul, norm_mul, norm_natCast, norm_pow, hz, hu_norm]
    norm_num
  have htriangle : ∀ n : ℕ,
      ‖((n : ℂ) * z ^ n) • u‖ ≤ ‖(T ^ n) v‖ + ‖z ^ n • v‖ := by
    intro n
    have hdiff : ((n : ℂ) * z ^ n) • u = (T ^ n) v - z ^ n • v := by
      rw [horbit n]
      abel
    rw [hdiff]
    exact norm_sub_le _ _
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have htend : Tendsto (fun n : ℕ => (n : ℝ) * ‖w‖) atTop atTop :=
    Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := htend.eventually_gt_atTop (C * ‖v‖ + ‖v‖) |>.exists
  have hlow : (n : ℝ) * ‖w‖ ≤ ‖(T ^ n) v‖ + ‖v‖ := by
    calc
      (n : ℝ) * ‖w‖ = ‖((n : ℂ) * z ^ n) • u‖ := (hsecond n).symm
      _ ≤ ‖(T ^ n) v‖ + ‖z ^ n • v‖ := htriangle n
      _ = ‖(T ^ n) v‖ + ‖v‖ := by rw [hfirst n]
  have hup : ‖(T ^ n) v‖ ≤ C * ‖v‖ := by
    calc
      ‖(T ^ n) v‖ ≤ ‖T ^ n‖ * ‖v‖ := (T ^ n).le_opNorm v
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
  linarith

/-- For fixed `j` and `0 ≤ r < 1`, the binomial-geometric coefficient sequence is bounded. -/
theorem exists_binomial_geometric_bound (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ C : ℝ, ∀ n : ℕ, (n.choose j : ℝ) * r ^ (n - j) ≤ C := by
  let g : ℕ → ℝ := fun m => ((m + j).choose j : ℝ) * r ^ m
  have hrnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr
  have hg : Summable g := by
    exact summable_choose_mul_geometric_of_norm_lt_one j hrnorm
  let C : ℝ := ∑' m, g m
  have hC : 0 ≤ C := tsum_nonneg fun m =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  refine ⟨C, fun n => ?_⟩
  by_cases hj : j ≤ n
  · let m : ℕ := n - j
    have hmn : m + j = n := Nat.sub_add_cancel hj
    have hterm : (n.choose j : ℝ) * r ^ (n - j) = g m := by
      rw [← hmn]
      simp [g, m]
    rw [hterm]
    have hsum := hg.sum_le_tsum ({m} : Finset ℕ)
      (fun i hi => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
    simpa [C] using hsum
  · have hzero : n.choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
    simp [hzero, hC]

/-- A vector annihilated by a power of the nilpotent shift of a strict interior eigenvalue has a
bounded orbit under the operator. -/
theorem exists_powerOrbit_bound_of_nilpotent_shift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) (z : ℂ) (v : E) (m : ℕ)
    (hnil : ((T - z • ContinuousLinearMap.id ℂ E) ^ m) v = 0) (hz : ‖z‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) v‖ ≤ C := by
  by_cases hz0 : z = 0
  · subst z
    have hnil' : (T ^ m) v = 0 := by simpa using hnil
    let C : ℝ := ∑ j ∈ Finset.range m, ‖(T ^ j) v‖
    have hC : 0 ≤ C := by
      dsimp [C]
      exact Finset.sum_nonneg fun j hj => norm_nonneg _
    refine ⟨C, fun n => ?_⟩
    by_cases hn : n < m
    · have hmem : n ∈ Finset.range m := Finset.mem_range.mpr hn
      exact Finset.single_le_sum (f := fun j => ‖(T ^ j) v‖)
        (fun j hj => norm_nonneg _) hmem
    · have hmle : m ≤ n := Nat.le_of_not_lt hn
      have hzero : (T ^ n) v = 0 := by
        have hnEq : n = (n - m) + m := (Nat.sub_add_cancel hmle).symm
        rw [hnEq, pow_add, mul_apply_eq_comp, hnil', map_zero]
      simpa [C, hzero] using hC
  · let N : E →L[ℂ] E := T - z • ContinuousLinearMap.id ℂ E
    let S : E →L[ℂ] E := z • (1 : E →L[ℂ] E)
    have hnilN : (N ^ m) v = 0 := by simpa [N] using hnil
    have hdecomp : T = N + S := by
      ext u
      simp [N, S]
    have hcomm : Commute N S := by
      dsimp [N, S]
      simpa [Algebra.algebraMap_eq_smul_one] using
        (Algebra.commute_algebraMap_right z (T - z • ContinuousLinearMap.id ℂ E))
    have hS (q : ℕ) (u : E) : (S ^ q) u = z ^ q • u := by
      induction q with
      | zero => simp [S]
      | succ q ih =>
          rw [pow_succ', mul_apply_eq_comp, ih]
          calc
            S (z ^ q • u) = z • (z ^ q • u) := by
              simp [S, smul_smul, mul_comm]
            _ = (z ^ q * z) • u := by module
            _ = z ^ (q + 1) • u := by rw [pow_succ]
    have hNpow (j : ℕ) (hj : m ≤ j) : (N ^ j) v = 0 := by
      have hj' : j = (j - m) + m := (Nat.sub_add_cancel hj).symm
      rw [hj', pow_add, mul_apply_eq_comp, hnilN, map_zero]
    have hbinom (n : ℕ) :
        (T ^ n) v = ∑ j ∈ Finset.range (n + 1),
          z ^ (n - j) • ((n.choose j : ℂ) • (N ^ j) v) := by
      calc
        (T ^ n) v = ((N + S) ^ n) v := by rw [hdecomp]
        _ = (∑ j ∈ Finset.range (n + 1),
            N ^ j * S ^ (n - j) * (n.choose j : E →L[ℂ] E)) v :=
              congrArg (fun F : E →L[ℂ] E => F v) (hcomm.add_pow n)
        _ = ∑ j ∈ Finset.range (n + 1),
            z ^ (n - j) • ((n.choose j : ℂ) • (N ^ j) v) := by
              rw [sum_apply]
              apply Finset.sum_congr rfl
              intro j hj
              rw [mul_apply_eq_comp, mul_apply_eq_comp]
              have hcast : ((n.choose j : E →L[ℂ] E) v) = (n.choose j : ℂ) • v := by
                rw [ContinuousLinearMap.natCast_apply, ← Nat.cast_smul_eq_nsmul ℂ]
              rw [hcast, map_smul, hS, map_smul, map_smul]
              module
    let B : ℕ → ℝ := fun j => Classical.choose
      (exists_binomial_geometric_bound j (norm_nonneg z) hz)
    have hB (j n : ℕ) : (n.choose j : ℝ) * ‖z‖ ^ (n - j) ≤ B j :=
      Classical.choose_spec (exists_binomial_geometric_bound j (norm_nonneg z) hz) n
    have hB0 (j : ℕ) : 0 ≤ B j := by
      have h := hB j j
      have hone : (j.choose j : ℝ) * ‖z‖ ^ (j - j) = 1 := by simp
      rw [hone] at h
      linarith
    let f : ℕ → ℝ := fun j => if j < m then B j * ‖(N ^ j) v‖ else 0
    have hterm (n j : ℕ) :
        ‖z ^ (n - j) • ((n.choose j : ℂ) • (N ^ j) v)‖ ≤ f j := by
      by_cases hj : j < m
      · simp only [f, if_pos hj]
        rw [norm_smul, norm_smul, norm_natCast, norm_pow]
        calc
          ‖z‖ ^ (n - j) * ((n.choose j : ℝ) * ‖(N ^ j) v‖) =
              ((n.choose j : ℝ) * ‖z‖ ^ (n - j)) * ‖(N ^ j) v‖ := by ring
          _ ≤ B j * ‖(N ^ j) v‖ :=
            mul_le_mul_of_nonneg_right (hB j n) (norm_nonneg _)
      · have hzero : (N ^ j) v = 0 := hNpow j (Nat.le_of_not_gt hj)
        simp [f, hj, hzero]
    have hfnn (j : ℕ) : 0 ≤ f j := by
      simp only [f]
      split_ifs with hj
      · exact mul_nonneg (hB0 j) (norm_nonneg _)
      · exact le_rfl
    let C : ℝ := ∑ j ∈ Finset.range m, f j
    refine ⟨C, fun n => ?_⟩
    rw [hbinom n]
    calc
      ‖∑ j ∈ Finset.range (n + 1),
          z ^ (n - j) • ((n.choose j : ℂ) • (N ^ j) v)‖ ≤
        ∑ j ∈ Finset.range (n + 1),
          ‖z ^ (n - j) • ((n.choose j : ℂ) • (N ^ j) v)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), f j :=
        Finset.sum_le_sum fun j hj => hterm n j
      _ ≤ C := by
        dsimp [C]
        by_cases hnm : n + 1 ≤ m
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr hnm) (fun j hj hjnot => hfnn j)
        · have hmle : m ≤ n + 1 := Nat.le_of_not_ge hnm
          have hsum :
              (∑ j ∈ Finset.range (n + 1), f j) =
                ∑ j ∈ Finset.range m, f j := by
            have hsubset := Finset.range_subset_range.mpr hmle
            have hsub : ∀ j ∈ Finset.range (n + 1), j ∉ Finset.range m → f j = 0 := by
              intro j hj hjnot
              have hjm : ¬ j < m := fun hlt => hjnot (Finset.mem_range.mpr hlt)
              simp [f, hjm]
            exact (Finset.sum_subset hsubset hsub).symm
          rw [hsum]

/-- A repeated root in a monic polynomial yields a nonzero length-two generalized
eigenvector representative in its AdjoinRoot quotient. -/
theorem exists_factor_and_nonzero_adjoinRoot_chainVector {p : Polynomial ℂ}
    (hp : p.Monic) (z : ℂ) (hm : 2 ≤ p.rootMultiplicity z) :
    ∃ q : Polynomial ℂ, p = (Polynomial.X - Polynomial.C z) ^ 2 * q ∧
      AdjoinRoot.mk p ((Polynomial.X - Polynomial.C z) * q) ≠ 0 := by
  let d : Polynomial ℂ := Polynomial.X - Polynomial.C z
  have hd_monic : d.Monic := by simpa [d] using Polynomial.monic_X_sub_C z
  have hd_ne : d ≠ 0 := Polynomial.X_sub_C_ne_zero z
  have hd_natDegree : d.natDegree = 1 := by simp [d]
  have hdiv : d ^ 2 ∣ p := by
    simpa [d] using (Polynomial.le_rootMultiplicity_iff hp.ne_zero (a := z) (n := 2)).mp hm
  have hdiv_monic : (d ^ 2).Monic := hd_monic.pow 2
  have hmod : p %ₘ d ^ 2 = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hdiv_monic).2 hdiv
  let q : Polynomial ℂ := p /ₘ d ^ 2
  have hfactor : p = d ^ 2 * q := by
    dsimp [q]
    have h := Polynomial.modByMonic_add_div p (d ^ 2)
    rw [hmod, zero_add] at h
    exact h.symm
  have hq_ne : q ≠ 0 := by
    intro hq
    have hp0 : p = 0 := by rw [hfactor, hq]; simp
    exact hp.ne_zero hp0
  have hd2_natDegree : (d ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, hd_natDegree]
  have hq_natDegree : q.natDegree = p.natDegree - 2 := by
    dsimp [q]
    rw [Polynomial.natDegree_divByMonic p hdiv_monic, hd2_natDegree]
  have hp_natDegree : 2 ≤ p.natDegree := by
    rw [hfactor, Polynomial.natDegree_mul (pow_ne_zero 2 hd_ne) hq_ne, hd2_natDegree]
    omega
  have hy_ne : d * q ≠ 0 := mul_ne_zero hd_ne hq_ne
  have hy_natDegree : (d * q).natDegree = (p.natDegree - 2) + 1 := by
    rw [Polynomial.natDegree_mul hd_ne hq_ne, hd_natDegree, hq_natDegree]
    omega
  have hy_lt : (d * q).natDegree < p.natDegree := by
    rw [hy_natDegree]
    omega
  have hmk : AdjoinRoot.mk p (d * q) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt hp hy_ne hy_lt
  exact ⟨q, hfactor, by simpa [d] using hmk⟩

/-- A repeated root creates a nonzero length-two generalized eigenvector chain in the
AdjoinRoot quotient. -/
theorem adjoinRoot_generalizedChain_of_repeated_root {p : Polynomial ℂ}
    (hp : p.Monic) (z : ℂ) (hm : 2 ≤ p.rootMultiplicity z) :
    ∃ x y : AdjoinRoot p, y ≠ 0 ∧
      AdjoinRoot.root p * x = z • x + y ∧
      AdjoinRoot.root p * y = z • y := by
  obtain ⟨q, hfactor, hy⟩ := exists_factor_and_nonzero_adjoinRoot_chainVector hp z hm
  let d : Polynomial ℂ := Polynomial.X - Polynomial.C z
  have hy' : AdjoinRoot.mk p (d * q) ≠ 0 := by simpa [d] using hy
  refine ⟨AdjoinRoot.mk p q, AdjoinRoot.mk p (d * q), hy', ?_, ?_⟩
  · calc
      AdjoinRoot.root p * AdjoinRoot.mk p q = AdjoinRoot.mk p (Polynomial.X * q) := by
        rw [← AdjoinRoot.mk_X, ← map_mul]
      _ = AdjoinRoot.mk p (Polynomial.C z * q + d * q) := by
        congr 1
        dsimp [d]
        ring
      _ = AdjoinRoot.mk p (Polynomial.C z * q) + AdjoinRoot.mk p (d * q) := by
        rw [map_add]
      _ = z • AdjoinRoot.mk p q + AdjoinRoot.mk p (d * q) := by
        rw [map_mul]
        simp [Algebra.smul_def]
  · calc
      AdjoinRoot.root p * AdjoinRoot.mk p (d * q) = AdjoinRoot.mk p (Polynomial.X * (d * q)) := by
        rw [← AdjoinRoot.mk_X, ← map_mul]
      _ = AdjoinRoot.mk p (Polynomial.C z * (d * q) + d ^ 2 * q) := by
        congr 1
        dsimp [d]
        ring
      _ = AdjoinRoot.mk p (Polynomial.C z * (d * q)) + AdjoinRoot.mk p (d ^ 2 * q) := by
        rw [map_add]
      _ = z • AdjoinRoot.mk p (d * q) := by
        rw [← hfactor, AdjoinRoot.mk_self, map_mul]
        simp [Algebra.smul_def]

/-- The characteristic polynomial formed from a finite coefficient sequence. -/
def characteristicPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (k + 1), Polynomial.C (a i) * Polynomial.X ^ i.val

/-- The coefficient of `X ^ i` in a characteristic polynomial is the corresponding
coefficient in its defining finite sequence. -/
theorem characteristicPolynomial_coeff {k : ℕ} (a : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) :
    (characteristicPolynomial a).coeff i.val = a i := by
  classical
  have hval : ∀ x : Fin (k + 1), i.val = x.val ↔ i = x := fun x => Fin.ext_iff.symm
  simp [characteristicPolynomial, hval]

/-- A polynomial root with nonzero derivative has multiplicity one. -/
theorem polynomial_rootMultiplicity_eq_one_of_simple_root {p : Polynomial ℂ} {z : ℂ}
    (hroot : Polynomial.IsRoot p z) (hderiv : (p.derivative).eval z ≠ 0) :
    p.rootMultiplicity z = 1 := by
  have hpne : p ≠ 0 := by
    intro hpzero
    apply hderiv
    simp [hpzero]
  have hder : (p.derivative).rootMultiplicity z = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    intro hroot'
    apply hderiv
    simpa [Polynomial.IsRoot] using hroot'
  have hderivMult := Polynomial.derivative_rootMultiplicity_of_root hroot
  have hpos : 0 < p.rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hpne).2 hroot
  rw [hderivMult] at hder
  omega

/-- A nonzero last coefficient makes the characteristic polynomial have exact degree `k`. -/
theorem characteristicPolynomial_natDegree {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (characteristicPolynomial a).natDegree = k := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [characteristicPolynomial]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    by_cases hzero : a i = 0
    · simp [hzero]
    · rw [Polynomial.natDegree_C_mul_X_pow i.val (a i) hzero]
      exact Nat.le_of_lt_succ i.isLt
  · change (characteristicPolynomial a).coeff
      (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val ≠ 0
    rw [characteristicPolynomial_coeff]
    exact hlast

/-- The last coefficient is the leading coefficient when it is nonzero. -/
theorem characteristicPolynomial_leadingCoeff {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (characteristicPolynomial a).leadingCoeff = a ⟨k, Nat.lt_succ_self k⟩ := by
  rw [Polynomial.leadingCoeff, characteristicPolynomial_natDegree a hlast]
  exact characteristicPolynomial_coeff a ⟨k, Nat.lt_succ_self k⟩

/-- Normalize a characteristic polynomial to be monic without changing its roots. -/
def monicCharacteristicPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) : Polynomial ℝ :=
  Polynomial.C (a ⟨k, Nat.lt_succ_self k⟩)⁻¹ * characteristicPolynomial a

/-- The normalized characteristic polynomial is monic when the last coefficient is nonzero. -/
theorem monic_monicCharacteristicPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (monicCharacteristicPolynomial a).Monic := by
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [characteristicPolynomial_leadingCoeff a hlast]
  exact inv_mul_cancel₀ hlast

/-- Monic normalization preserves the exact degree of a characteristic polynomial. -/
theorem monicCharacteristicPolynomial_natDegree {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (monicCharacteristicPolynomial a).natDegree = k := by
  have hscalar : Polynomial.C (a ⟨k, Nat.lt_succ_self k⟩)⁻¹ ≠ 0 := by
    simp [hlast]
  have hpoly : characteristicPolynomial a ≠ 0 := by
    intro hzero
    have hcoeff := characteristicPolynomial_coeff a ⟨k, Nat.lt_succ_self k⟩
    rw [hzero] at hcoeff
    exact hlast hcoeff.symm
  rw [monicCharacteristicPolynomial, Polynomial.natDegree_mul hscalar hpoly]
  simp [characteristicPolynomial_natDegree a hlast]

/-- The normalized real characteristic polynomial viewed over `ℂ`. -/
def complexMonicCharacteristicPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) : Polynomial ℂ :=
  (monicCharacteristicPolynomial a).map (algebraMap ℝ ℂ)

/-- Normalizing by the nonzero leading coefficient preserves the complex roots. -/
theorem complexMonicCharacteristicPolynomial_isRoot_iff {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) (z : ℂ) :
    Polynomial.IsRoot (complexMonicCharacteristicPolynomial a) z ↔
      Polynomial.IsRoot ((characteristicPolynomial a).map (algebraMap ℝ ℂ)) z := by
  change ((complexMonicCharacteristicPolynomial a).eval z = 0) ↔
    (((characteristicPolynomial a).map (algebraMap ℝ ℂ)).eval z = 0)
  rw [complexMonicCharacteristicPolynomial, monicCharacteristicPolynomial,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]
  have hscale : (algebraMap ℝ ℂ) (a ⟨k, Nat.lt_succ_self k⟩)⁻¹ ≠ 0 := by
    simp [hlast]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hscale
  · intro h
    rw [h, mul_zero]

/-- Evaluation of the normalized derivative differs only by the nonzero leading-coefficient scale. -/
theorem complexMonicCharacteristicPolynomial_derivative_eval {k : ℕ}
    (a : Fin (k + 1) → ℝ) (z : ℂ) :
    (Polynomial.derivative (complexMonicCharacteristicPolynomial a)).eval z =
      (algebraMap ℝ ℂ (a ⟨k, Nat.lt_succ_self k⟩)⁻¹) *
        (Polynomial.derivative ((characteristicPolynomial a).map (algebraMap ℝ ℂ))).eval z := by
  rw [complexMonicCharacteristicPolynomial, monicCharacteristicPolynomial,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- Mapping the normalized characteristic polynomial to `ℂ` preserves its degree. -/
theorem complexMonicCharacteristicPolynomial_natDegree {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (complexMonicCharacteristicPolynomial a).natDegree = k := by
  rw [complexMonicCharacteristicPolynomial,
    (monic_monicCharacteristicPolynomial a hlast).natDegree_map (algebraMap ℝ ℂ),
    monicCharacteristicPolynomial_natDegree a hlast]

/-- The monic polynomial defining the power-basis companion is monic over `ℂ`. -/
theorem complexMonicCharacteristicPolynomial_monic {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (complexMonicCharacteristicPolynomial a).Monic := by
  exact (monic_monicCharacteristicPolynomial a hlast).map (algebraMap ℝ ℂ)

/-- The cyclic power-basis model for multiplication by a normalized characteristic root. -/
noncomputable def characteristicPowerBasis {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    PowerBasis ℂ (AdjoinRoot (complexMonicCharacteristicPolynomial a)) :=
  AdjoinRoot.powerBasis' (complexMonicCharacteristicPolynomial_monic a hlast)

/- The adjoined generator satisfies the normalized scalar recurrence encoded by the LMM
characteristic coefficients. -/
theorem characteristicPowerBasis_gen_pow_relation {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (characteristicPowerBasis a hlast).gen ^ k =
      - ∑ i : Fin k, ((a (Fin.castSucc i) : ℂ) /
        (a (Fin.last k) : ℂ)) • (characteristicPowerBasis a hlast).gen ^ i.val := by
  let p := complexMonicCharacteristicPolynomial a
  let z : AdjoinRoot p := AdjoinRoot.root p
  have hlastC : (a (Fin.last k) : ℂ) ≠ 0 := by exact_mod_cast hlast
  have hself : AdjoinRoot.mk p p = (0 : AdjoinRoot p) := AdjoinRoot.mk_self
  have hscaled : AdjoinRoot.mk p
      (Polynomial.C ((a ⟨k, Nat.lt_succ_self k⟩ : ℂ)⁻¹) *
        ∑ j : Fin (k + 1), Polynomial.C (a j : ℂ) * Polynomial.X ^ j.val) = 0 := by
    simpa [p, complexMonicCharacteristicPolynomial, monicCharacteristicPolynomial,
      characteristicPolynomial, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow] using hself
  have hsum : ∑ j : Fin (k + 1),
      ((a j : ℂ) / (a (Fin.last k) : ℂ)) • z ^ j.val = 0 := by
    have h := hscaled
    simp only [map_mul, map_sum, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    change algebraMap ℂ (AdjoinRoot p) ((a ⟨k, Nat.lt_succ_self k⟩ : ℂ)⁻¹) *
      (∑ j : Fin (k + 1), algebraMap ℂ (AdjoinRoot p) (a j : ℂ) * z ^ j.val) = 0 at h
    rw [← Algebra.smul_def, Finset.smul_sum] at h
    simp only [← Algebra.smul_def, smul_smul] at h
    simpa [Fin.last, div_eq_mul_inv, mul_comm] using h
  have hsplit :
      (∑ i : Fin k, ((a (Fin.castSucc i) : ℂ) / (a (Fin.last k) : ℂ)) • z ^ i.val) +
        z ^ k = 0 := by
    simpa [Fin.sum_univ_castSucc, div_self hlastC] using hsum
  have hrel : z ^ k =
      - ∑ i : Fin k, ((a (Fin.castSucc i) : ℂ) /
        (a (Fin.last k) : ℂ)) • z ^ i.val := by
    linear_combination hsplit
  simpa [characteristicPowerBasis, AdjoinRoot.powerBasis', p, z] using hrel

/-- The canonical power basis has dimension equal to the LMM step number. -/
theorem characteristicPowerBasis_dim {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (characteristicPowerBasis a hlast).dim = k := by
  change (complexMonicCharacteristicPolynomial a).natDegree = k
  exact complexMonicCharacteristicPolynomial_natDegree a hlast

/-- The characteristic polynomial of the cyclic companion is exactly the normalized LMM
characteristic polynomial. -/
theorem characteristicPowerBasis_charpoly {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (Algebra.leftMulMatrix (characteristicPowerBasis a hlast).basis
      (characteristicPowerBasis a hlast).gen).charpoly = complexMonicCharacteristicPolynomial a := by
  rw [charpoly_leftMulMatrix]
  change minpoly ℂ (AdjoinRoot.root (complexMonicCharacteristicPolynomial a)) = _
  rw [AdjoinRoot.minpoly_root (complexMonicCharacteristicPolynomial_monic a hlast).ne_zero]
  rw [(complexMonicCharacteristicPolynomial_monic a hlast).leadingCoeff]
  simp

/-- The cyclic companion matrix represented as a linear endomorphism on power-basis coordinates. -/
noncomputable def characteristicCompanionMap {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    Module.End ℂ (Fin (characteristicPowerBasis a hlast).dim → ℂ) :=
  (Algebra.leftMulMatrix (characteristicPowerBasis a hlast).basis
    (characteristicPowerBasis a hlast).gen).toLin'

/-- The companion endomorphism as a continuous linear map on its finite-dimensional state space. -/
noncomputable def characteristicCompanionOperator {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (Fin (characteristicPowerBasis a hlast).dim → ℂ) →L[ℂ]
      (Fin (characteristicPowerBasis a hlast).dim → ℂ) :=
  LinearMap.toContinuousLinearMap (characteristicCompanionMap a hlast)

/-- Multiplication by the adjoined root is the power-basis coordinate companion action. -/
theorem characteristicCompanionOperator_repr_mul {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (u : AdjoinRoot (complexMonicCharacteristicPolynomial a)) :
    characteristicCompanionOperator a hlast
        ((characteristicPowerBasis a hlast).basis.repr u) =
      (characteristicPowerBasis a hlast).basis.repr
        (AdjoinRoot.root (complexMonicCharacteristicPolynomial a) * u) := by
  let b := characteristicPowerBasis a hlast
  change characteristicCompanionMap a hlast (b.basis.repr u) = _
  rw [characteristicCompanionMap, Matrix.toLin'_apply]
  exact Algebra.leftMulMatrix_mulVec_repr b.basis
    (AdjoinRoot.root (complexMonicCharacteristicPolynomial a)) u

/-- The canonical power-basis coordinate representation of each basis vector. -/
theorem characteristicPowerBasis_repr_basis {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (j : Fin (characteristicPowerBasis a hlast).dim) :
    ((characteristicPowerBasis a hlast).basis.repr
      ((characteristicPowerBasis a hlast).basis j) :
        Fin (characteristicPowerBasis a hlast).dim → ℂ) = Pi.single j 1 := by
  let b := characteristicPowerBasis a hlast
  ext l
  rw [b.basis.repr_self]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Before the last power-basis coordinate, multiplication by the root shifts a coordinate basis
vector forward by one slot. -/
theorem characteristicCompanionOperator_basis_shift {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (i : Fin (characteristicPowerBasis a hlast).dim)
    (hi : i.val + 1 < (characteristicPowerBasis a hlast).dim) :
    characteristicCompanionOperator a hlast (Pi.single i 1) =
      Pi.single ⟨i.val + 1, hi⟩ 1 := by
  let b := characteristicPowerBasis a hlast
  let p := complexMonicCharacteristicPolynomial a
  let i' : Fin b.dim := ⟨i.val + 1, hi⟩
  have hmul : AdjoinRoot.root p * b.basis i = b.basis i' := by
    calc
      AdjoinRoot.root p * b.basis i = b.gen * b.gen ^ i.val := by
        rw [b.basis_eq_pow i]
        rfl
      _ = b.gen ^ (i.val + 1) := by rw [← pow_succ']
      _ = b.basis i' := by rw [b.basis_eq_pow i']
  calc
    characteristicCompanionOperator a hlast (Pi.single i 1) =
        characteristicCompanionOperator a hlast (b.basis.repr (b.basis i)) := by
          rw [characteristicPowerBasis_repr_basis a hlast i]
    _ = b.basis.repr (AdjoinRoot.root p * b.basis i) :=
      characteristicCompanionOperator_repr_mul a hlast (b.basis i)
    _ = b.basis.repr (b.basis i') := by rw [hmul]
    _ = Pi.single i' 1 := characteristicPowerBasis_repr_basis a hlast i'

/-- The last power-basis vector maps to the recurrence coefficients in the cyclic companion. -/
theorem characteristicCompanionOperator_last_basis {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (i : Fin (characteristicPowerBasis a hlast).dim)
    (hi : i.val + 1 = (characteristicPowerBasis a hlast).dim) :
    characteristicCompanionOperator a hlast (Pi.single i 1) =
      -∑ j : Fin k, ((a (Fin.castSucc j) : ℂ) / (a (Fin.last k) : ℂ)) •
        Pi.single (Fin.cast (characteristicPowerBasis_dim a hlast).symm j) 1 := by
  let b := characteristicPowerBasis a hlast
  let p := complexMonicCharacteristicPolynomial a
  have hdim : b.dim = k := characteristicPowerBasis_dim a hlast
  have hiVal : i.val + 1 = k := by
    calc
      i.val + 1 = b.dim := hi
      _ = k := hdim
  have hmul : AdjoinRoot.root p * b.basis i = b.gen ^ k := by
    calc
      AdjoinRoot.root p * b.basis i = b.gen * b.gen ^ i.val := by
        rw [b.basis_eq_pow i]
        rfl
      _ = b.gen ^ (i.val + 1) := by rw [← pow_succ']
      _ = b.gen ^ k := by rw [hiVal]
  have hpowrepr (j : Fin k) :
      (b.basis.repr (b.gen ^ j.val) : Fin b.dim → ℂ) =
      Pi.single (Fin.cast hdim.symm j) 1 := by
    simpa [← b.basis_eq_pow (Fin.cast hdim.symm j)] using
      characteristicPowerBasis_repr_basis a hlast (Fin.cast hdim.symm j)
  calc
    characteristicCompanionOperator a hlast (Pi.single i 1) =
        characteristicCompanionOperator a hlast (b.basis.repr (b.basis i)) := by
          rw [characteristicPowerBasis_repr_basis a hlast i]
    _ = b.basis.repr (AdjoinRoot.root p * b.basis i) :=
      characteristicCompanionOperator_repr_mul a hlast (b.basis i)
    _ = b.basis.repr (b.gen ^ k) := by rw [hmul]
    _ = b.basis.repr (-∑ j : Fin k, ((a (Fin.castSucc j) : ℂ) /
          (a (Fin.last k) : ℂ)) • b.gen ^ j.val) := by
            rw [characteristicPowerBasis_gen_pow_relation]
    _ = -∑ j : Fin k, ((a (Fin.castSucc j) : ℂ) /
          (a (Fin.last k) : ℂ)) • Pi.single (Fin.cast hdim.symm j) 1 := by
            simp only [map_neg, map_sum, map_smul]
            ext l
            simp [Finsupp.coe_neg, Finsupp.coe_smul, hpowrepr]

/-- A repeated unit-modulus root of the normalized characteristic polynomial makes the cyclic
companion's powers unbounded. -/
theorem not_powerBounded_companion_of_repeated_unit_root {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) (z : ℂ)
    (hm : 2 ≤ (complexMonicCharacteristicPolynomial a).rootMultiplicity z)
    (hunit : ‖z‖ = 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      ‖(characteristicCompanionOperator a hlast) ^ n‖ ≤ C := by
  let p := complexMonicCharacteristicPolynomial a
  let b := characteristicPowerBasis a hlast
  obtain ⟨x, y, hy, hx, hy_eigen⟩ :=
    adjoinRoot_generalizedChain_of_repeated_root
      (complexMonicCharacteristicPolynomial_monic a hlast) z hm
  let v : Fin b.dim → ℂ := b.basis.repr x
  let w : Fin b.dim → ℂ := b.basis.repr y
  have hw : w ≠ 0 := by
    intro hw
    have hrepr : b.basis.repr y = 0 := by
      ext i
      have hi := congrFun hw i
      simpa [w] using hi
    exact hy (b.basis.repr.injective (by simpa using hrepr))
  have hx' : AdjoinRoot.root p * x = z • x + y := by
    simpa [p] using hx
  have hy_eigen' : AdjoinRoot.root p * y = z • y := by
    simpa [p] using hy_eigen
  have hmul (u : AdjoinRoot p) :
      characteristicCompanionOperator a hlast (b.basis.repr u) =
        b.basis.repr (AdjoinRoot.root p * u) := by
    change characteristicCompanionMap a hlast (b.basis.repr u) = _
    rw [characteristicCompanionMap, Matrix.toLin'_apply]
    exact Algebra.leftMulMatrix_mulVec_repr b.basis (AdjoinRoot.root p) u
  have hv : characteristicCompanionOperator a hlast v = z • v + w := by
    calc
      characteristicCompanionOperator a hlast v =
          b.basis.repr (AdjoinRoot.root p * x) := hmul x
      _ = b.basis.repr (z • x + y) := by
        exact congrArg (fun u => (b.basis.repr u : Fin b.dim → ℂ)) hx'
      _ = z • v + w := by simp [v, w]
  have hw_eigen : characteristicCompanionOperator a hlast w = z • w := by
    calc
      characteristicCompanionOperator a hlast w =
          b.basis.repr (AdjoinRoot.root p * y) := hmul y
      _ = b.basis.repr (z • y) := by
        exact congrArg (fun u => (b.basis.repr u : Fin b.dim → ℂ)) hy_eigen'
      _ = z • w := by simp [w]
  exact not_powerBounded_of_unit_generalized_chain
    (E := Fin b.dim → ℂ) (characteristicCompanionOperator a hlast) z v w hunit hw hv hw_eigen

/-- The endomorphism and matrix models of the companion have the same characteristic polynomial. -/
theorem characteristicCompanionMap_charpoly {k : ℕ} (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    (characteristicCompanionMap a hlast).charpoly =
      complexMonicCharacteristicPolynomial a := by
  rw [characteristicCompanionMap, Matrix.charpoly_toLin']
  exact characteristicPowerBasis_charpoly a hlast

/-- The roots of the normalized LMM polynomial are precisely the spectral values of its
cyclic companion matrix. -/
theorem characteristicPowerBasis_spectrum_iff_isRoot {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) (z : ℂ) :
    z ∈ spectrum ℂ
      (Algebra.leftMulMatrix (characteristicPowerBasis a hlast).basis
        (characteristicPowerBasis a hlast).gen) ↔
      Polynomial.IsRoot ((characteristicPolynomial a).map (algebraMap ℝ ℂ)) z := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, characteristicPowerBasis_charpoly,
    complexMonicCharacteristicPolynomial_isRoot_iff a hlast z]

/-- A k-step linear multistep method, its coefficients, and its characteristic polynomials. -/
@[book_ref "na-def-lmm"]
structure LinearMultistepMethod (k : ℕ) where
  alpha : Fin (k + 1) → ℝ
  beta : Fin (k + 1) → ℝ
  alpha_last_ne_zero : alpha ⟨k, Nat.lt_succ_self k⟩ ≠ 0

namespace LinearMultistepMethod

/-! The coefficient relation defining the method on a block of k+1 grid values. -/

@[book_ref "na-def-lmm"]
def SatisfiesStepEquation {k : ℕ} (M : LinearMultistepMethod k) {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E) (h : ℝ)
    (t : Fin (k + 1) → ℝ) (y : Fin (k + 1) → E) : Prop :=
  ∑ j, M.alpha j • y j = h • ∑ j, M.beta j • f (t j) (y j)

/-- Residual in a single linear-multistep step equation; exact solution values yield its local
defect. -/
def StepEquationResidual {k : ℕ} (M : LinearMultistepMethod k) {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E) (h : ℝ)
    (t : Fin (k + 1) → ℝ) (y : Fin (k + 1) → E) : E :=
  ∑ j, M.alpha j • y j - h • ∑ j, M.beta j • f (t j) (y j)

/- Lower coefficients of the monic, normalized characteristic recurrence. -/
def normalizedAlphaCoefficient {k : ℕ} (M : LinearMultistepMethod k) (i : Fin k) : ℝ :=
  M.alpha (Fin.castSucc i) / M.alpha (Fin.last k)

/-- Dividing a coefficient block by the nonzero final coefficient gives the normalized
characteristic recurrence, with the last value isolated. -/
theorem normalizedAlpha_residual {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (y : Fin (k + 1) → E) :
    (M.alpha (Fin.last k))⁻¹ • ∑ j, M.alpha j • y j =
      y (Fin.last k) + ∑ i : Fin k, M.normalizedAlphaCoefficient i • y (Fin.castSucc i) := by
  have hlast : M.alpha (Fin.last k) ≠ 0 := M.alpha_last_ne_zero
  rw [Fin.sum_univ_castSucc, smul_add, Finset.smul_sum]
  simp [normalizedAlphaCoefficient, div_eq_mul_inv, smul_smul, mul_comm, hlast]
  abel

theorem satisfiesStepEquation_iff_residual_eq_zero {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ) (t : Fin (k + 1) → ℝ) (y : Fin (k + 1) → E) :
    M.SatisfiesStepEquation f h t y ↔ M.StepEquationResidual f h t y = 0 := by
  simp [SatisfiesStepEquation, StepEquationResidual, sub_eq_zero]
/-- The last LMM state is the fixed-point equation for its implicit update map. -/
def implicitFinalValueMap {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ) (t : Fin (k + 1) → ℝ)
    (x : Fin k → E) (z : E) : E :=
  (M.alpha (Fin.last k))⁻¹ •
    (-(∑ i : Fin k, M.alpha (Fin.castSucc i) • x i) +
      h • ((∑ i : Fin k, M.beta (Fin.castSucc i) •
        f (t (Fin.castSucc i)) (x i)) +
        M.beta (Fin.last k) • f (t (Fin.last k)) z))

theorem satisfiesStepEquation_snoc_iff_implicitFinalValueMap_fixedPoint {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ) (t : Fin (k + 1) → ℝ) (x : Fin k → E) (z : E) :
    M.SatisfiesStepEquation f h t (Fin.snoc x z) ↔
      implicitFinalValueMap M f h t x z = z := by
  let a : ℝ := M.alpha (Fin.last k)
  let A : E := ∑ i : Fin k, M.alpha (Fin.castSucc i) • x i
  let R : E := h • ((∑ i : Fin k, M.beta (Fin.castSucc i) •
    f (t (Fin.castSucc i)) (x i)) + M.beta (Fin.last k) • f (t (Fin.last k)) z)
  have hstepForm : M.SatisfiesStepEquation f h t (Fin.snoc x z) ↔
      A + a • z = R := by
    simp only [SatisfiesStepEquation, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    change (A + a • z = R) ↔ (A + a • z = R)
    rfl
  rw [hstepForm]
  change A + a • z = R ↔ a⁻¹ • (-A + R) = z
  have ha : a ≠ 0 := by dsimp [a]; exact M.alpha_last_ne_zero
  constructor
  · intro hstep
    have hcancel : -A + R = a • z := by
      calc
        -A + R = -A + (A + a • z) := by rw [← hstep]
        _ = a • z := by abel
    rw [hcancel, smul_smul]
    simp [ha]
  · intro hfixed
    have hmul : a • (a⁻¹ • (-A + R)) = a • z := congrArg (fun w : E => a • w) hfixed
    have hcancel : -A + R = a • z := by
      simpa [smul_smul, ha] using hmul
    calc
      A + a • z = A + (-A + R) := by rw [← hcancel]
      _ = R := by abel
/-- Banach's fixed-point theorem solves an implicit LMM final value whenever the final `beta` feedback is a contraction. -/
theorem existsUnique_satisfiesStepEquation_snoc_of_contraction {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (h : ℝ) (t : Fin (k + 1) → ℝ) (x : Fin k → E)
    (L : ℝ) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hLip : ∀ s u v, ‖f s u - f s v‖ ≤ L * ‖u - v‖)
    (hcontract : ‖(M.alpha (Fin.last k))⁻¹‖ * h * ‖M.beta (Fin.last k)‖ * L < 1) :
    ∃! z : E, M.SatisfiesStepEquation f h t (Fin.snoc x z) := by
  let a : ℝ := M.alpha (Fin.last k)
  let b : ℝ := M.beta (Fin.last k)
  let A : E := ∑ i : Fin k, M.alpha (Fin.castSucc i) • x i
  let B : E := ∑ i : Fin k, M.beta (Fin.castSucc i) •
    f (t (Fin.castSucc i)) (x i)
  let F : E → E := fun z => -A + h • (B + b • f (t (Fin.last k)) z)
  let Φ : E → E := fun z => a⁻¹ • F z
  let κ : ℝ := ‖a⁻¹‖ * h * ‖b‖ * L
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hFdiff (u v : E) : F u - F v = h • (b • (f (t (Fin.last k)) u - f (t (Fin.last k)) v)) := by
    dsimp [F]
    module
  have hΦdiff (u v : E) : Φ u - Φ v = (a⁻¹ * h * b) •
      (f (t (Fin.last k)) u - f (t (Fin.last k)) v) := by
    calc
      Φ u - Φ v = a⁻¹ • (F u - F v) := by dsimp [Φ]; rw [← smul_sub]
      _ = a⁻¹ • (h • (b • (f (t (Fin.last k)) u - f (t (Fin.last k)) v))) := by rw [hFdiff]
      _ = (a⁻¹ * h * b) • (f (t (Fin.last k)) u - f (t (Fin.last k)) v) := by
        rw [smul_smul, smul_smul]
  have hnormh : ‖h‖ = h := by rw [Real.norm_eq_abs, abs_of_nonneg hh]
  have hnormCoeff : ‖a⁻¹ * h * b‖ = ‖a⁻¹‖ * h * ‖b‖ := by
    calc
      ‖a⁻¹ * h * b‖ = ‖a⁻¹‖ * ‖h‖ * ‖b‖ := by rw [norm_mul, norm_mul]
      _ = ‖a⁻¹‖ * h * ‖b‖ := by rw [hnormh]
  have hΦbound (u v : E) : ‖Φ u - Φ v‖ ≤ κ * ‖u - v‖ := by
    rw [hΦdiff, norm_smul, hnormCoeff]
    calc
      ‖a⁻¹‖ * h * ‖b‖ * ‖f (t (Fin.last k)) u - f (t (Fin.last k)) v‖ ≤
          ‖a⁻¹‖ * h * ‖b‖ * (L * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hLip _ u v) (by positivity)
      _ = κ * ‖u - v‖ := by dsimp [κ]; ring
  let K : NNReal := ⟨κ, hκ⟩
  have hLipschitz : LipschitzWith K Φ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    change ‖Φ u - Φ v‖ ≤ κ * ‖u - v‖
    exact hΦbound u v
  have hContract : ContractingWith K Φ := by
    refine ⟨?_, hLipschitz⟩
    exact_mod_cast hcontract
  have hiff (z : E) : M.SatisfiesStepEquation f h t (Fin.snoc x z) ↔ Φ z = z := by
    simpa [Φ, F, A, B, a, b, implicitFinalValueMap] using
      satisfiesStepEquation_snoc_iff_implicitFinalValueMap_fixedPoint M f h t x z
  let z : E := hContract.fixedPoint Φ
  have hfixed : Φ z = z := by
    exact hContract.fixedPoint_isFixedPt
  refine ⟨z, (hiff z).2 hfixed, ?_⟩
  intro y hy
  have hfixedY : Φ y = y := (hiff y).1 hy
  have hyEq : y = hContract.fixedPoint Φ := hContract.fixedPoint_unique hfixedY
  simpa [z] using hyEq
/-- A globally Lipschitz right-hand side gives a unique implicit LMM update for every sufficiently small positive step, uniformly in the grid times and old values. -/
theorem existsUnique_satisfiesStepEquation_snoc_of_small_step {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E → E)
    (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ s u v, ‖f s u - f s v‖ ≤ L * ‖u - v‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ → ∀ t (x : Fin k → E),
      ∃! z : E, M.SatisfiesStepEquation f h t (Fin.snoc x z) := by
  let c : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖ * L
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcplus : 0 < c + 1 := by linarith
  refine ⟨1 / (c + 1), by positivity, ?_⟩
  intro h hh hsmall t x
  have hratio : h * (c + 1) < 1 := (lt_div_iff₀ hcplus).mp hsmall
  have hprod : c * h ≤ h * (c + 1) := by nlinarith [hc, hh.le]
  apply existsUnique_satisfiesStepEquation_snoc_of_contraction M f h t x L hL hh.le hLip
  calc
    ‖(M.alpha (Fin.last k))⁻¹‖ * h * ‖M.beta (Fin.last k)‖ * L = c * h := by
      dsimp [c]; ring
    _ ≤ h * (c + 1) := hprod
    _ < 1 := hratio

/-- Along any positive step family tending to zero, every implicit LMM update is eventually uniquely solvable, regardless of its time block or old values. -/
theorem eventually_existsUnique_satisfiesStepEquation_snoc {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E → E)
    (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ s u v, ‖f s u - f s v‖ ≤ L * ‖u - v‖)
    (h : ℕ → ℝ) (hh : ∀ m, 0 < h m)
    (hzero : Tendsto h atTop (nhds 0)) :
    ∃ m₀, ∀ m, m₀ ≤ m → ∀ t (x : Fin k → E),
      ∃! z : E, M.SatisfiesStepEquation f (h m) t (Fin.snoc x z) := by
  obtain ⟨δ, hδ, hstep⟩ := existsUnique_satisfiesStepEquation_snoc_of_small_step
    M f L hL hLip
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hzero δ hδ
  refine ⟨m₀, fun m hm t x => hstep (h m) (hh m) ?_ t x⟩
  have hdist := hm₀ m hm
  simpa [Real.dist_eq, abs_of_pos (hh m)] using hdist

/-- Uniformly solvable implicit updates extend any starting block to an infinite LMM trajectory. -/
theorem exists_lmmTrajectory_of_uniqueSteps {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (h t₀ : ℝ) (x : Fin k → E)
    (hstep : ∀ t : Fin (k + 1) → ℝ, ∀ x : Fin k → E,
      ∃! z : E, M.SatisfiesStepEquation f h t (Fin.snoc x z)) :
    ∃ y : ℕ → E, (∀ j : Fin k, y j.val = x j) ∧ ∀ n,
      M.SatisfiesStepEquation f h
        (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h)
        (fun j => y (n + j.val)) := by
  classical
  have hstepExists (n : ℕ) (u : ℕ → E) : ∃ z : E,
      M.SatisfiesStepEquation f h
        (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h)
        (Fin.snoc (fun i => u (n + i.val)) z) := by
    exact (hstep (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h)
      (fun i => u (n + i.val))).exists
  let zStep : ℕ → (ℕ → E) → E := fun n u => Classical.choose (hstepExists n u)
  have hzStep (n : ℕ) (u : ℕ → E) :
      M.SatisfiesStepEquation f h
        (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h)
        (Fin.snoc (fun i => u (n + i.val)) (zStep n u)) :=
    Classical.choose_spec (hstepExists n u)
  let start : ℕ → E := fun q => if hq : q < k then x ⟨q, hq⟩ else 0
  let state : ℕ → (ℕ → E) := fun m =>
    Nat.rec start (fun n prev => Function.update prev (n + k) (zStep n prev)) m
  have hstate (n : ℕ) : state (n + 1) =
      Function.update (state n) (n + k) (zStep n (state n)) := rfl
  have hstable (n q : ℕ) (hq : q < n + k) : ∀ m, n ≤ m → state m q = state n q := by
    intro m hnm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm
    subst m
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : n + (d + 1) = (n + d) + 1 := by omega
      rw [hsucc, hstate (n + d)]
      have hneq : q ≠ n + d + k := by omega
      simp [Function.update, hneq, ih]
  let y : ℕ → E := fun q => state (q + 1) q
  have hstart (j : Fin k) : y j.val = x j := by
    dsimp [y]
    have hst := hstable 0 j.val (by simpa using j.isLt) (j.val + 1) (by omega)
    calc
      state (j.val + 1) j.val = state 0 j.val := hst
      _ = x j := by simp [state, start, j.isLt]
  have htrajectoryStep (n : ℕ) :
      M.SatisfiesStepEquation f h
        (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h)
        (fun j => y (n + j.val)) := by
    let xold : Fin k → E := fun i => state n (n + i.val)
    let z := zStep n (state n)
    have hwindow : (fun j : Fin (k + 1) => y (n + j.val)) = Fin.snoc xold z := by
      funext j
      by_cases hj : j.val < k
      · let i : Fin k := ⟨j.val, hj⟩
        have hji : j = Fin.castSucc i := Fin.ext rfl
        rw [hji, Fin.snoc_castSucc]
        have hst := hstable n (n + i.val) (by omega) (n + i.val + 1) (by omega)
        simpa [y, xold] using hst
      · have hjval : j.val = k := by omega
        have hlast : j = Fin.last k := by
          apply Fin.ext
          simpa using hjval
        rw [hlast, Fin.snoc_last]
        simp only [Fin.val_last]
        have htime : n + k + 1 = (n + 1) + k := by omega
        dsimp [y, z]
        rw [htime]
        have hst := hstable (n + 1) (n + k) (by omega) ((n + 1) + k) (by omega)
        rw [hst, hstate n]
        simp [Function.update]
    rw [hwindow]
    simpa [xold, z] using hzStep n (state n)
  exact ⟨y, hstart, htrajectoryStep⟩

/-- Every positive mesh family tending to zero admits a trajectory family from arbitrary starts; for all sufficiently fine meshes it satisfies every grid step. -/
theorem exists_eventually_lmmGridTrajectory {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E → E) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ s u v, ‖f s u - f s v‖ ≤ L * ‖u - v‖)
    (h : ℕ → ℝ) (hh : ∀ m, 0 < h m) (hzero : Tendsto h atTop (nhds 0))
    (t₀ T : ℝ) (starts : ℕ → Fin k → E) :
    ∃ yNumerical : ℕ → ℕ → E,
      (∀ᶠ m : ℕ in atTop, ∀ j : Fin k, yNumerical m j.val = starts m j) ∧
      (∀ᶠ m : ℕ in atTop, ∀ n, t₀ + ((n + k : ℕ) : ℝ) * h m ≤ T →
        M.SatisfiesStepEquation f (h m)
          (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
          (fun j => yNumerical m (n + j.val))) := by
  obtain ⟨m₀, hunique⟩ := eventually_existsUnique_satisfiesStepEquation_snoc
    M f L hL hLip h hh hzero
  let trajectoryExists (m : ℕ) (hm : m₀ ≤ m) : ∃ y : ℕ → E,
      (∀ j : Fin k, y j.val = starts m j) ∧ ∀ n,
        M.SatisfiesStepEquation f (h m)
          (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
          (fun j => y (n + j.val)) :=
    exists_lmmTrajectory_of_uniqueSteps M f (h m) t₀ (starts m) (hunique m hm)
  let yNumerical : ℕ → ℕ → E := fun m q =>
    if hm : m₀ ≤ m then Classical.choose (trajectoryExists m hm) q else 0
  have hevent : ∀ᶠ m : ℕ in atTop, m₀ ≤ m :=
    Filter.eventually_atTop.2 ⟨m₀, fun _ hm => hm⟩
  refine ⟨yNumerical, ?_, ?_⟩
  · filter_upwards [hevent] with m hm
    intro j
    have hchosen := (Classical.choose_spec (trajectoryExists m hm)).1 j
    simpa [yNumerical, hm] using hchosen
  · change ∀ᶠ m : ℕ in atTop, ∀ n,
      t₀ + ((n + k : ℕ) : ℝ) * h m ≤ T →
        M.SatisfiesStepEquation f (h m)
          (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
          (fun j => yNumerical m (n + j.val))
    filter_upwards [hevent] with m hm
    intro n hgrid
    have hchosen := (Classical.choose_spec (trajectoryExists m hm)).2 n
    simpa [yNumerical, hm] using hchosen



/-- Subtracting a numerical LMM step from the exact step leaves the local defect plus the
right-hand-side difference in the error equation. -/
theorem errorStep_residual_identity {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ) (t : Fin (k + 1) → ℝ)
    (yExact yNumerical : Fin (k + 1) → E)
    (hnumerical : M.SatisfiesStepEquation f h t yNumerical) :
    ∑ j, M.alpha j • (yExact j - yNumerical j) =
      M.StepEquationResidual f h t yExact +
        h • ∑ j, M.beta j • (f (t j) (yExact j) - f (t j) (yNumerical j)) := by
  have hnum := hnumerical
  change ∑ j, M.alpha j • yNumerical j =
      h • ∑ j, M.beta j • f (t j) (yNumerical j) at hnum
  calc
    ∑ j, M.alpha j • (yExact j - yNumerical j) =
        (∑ j, M.alpha j • yExact j) - (∑ j, M.alpha j • yNumerical j) := by
          simp only [smul_sub, Finset.sum_sub_distrib]
    _ = (∑ j, M.alpha j • yExact j) -
        h • ∑ j, M.beta j • f (t j) (yNumerical j) := by rw [hnum]
    _ = M.StepEquationResidual f h t yExact +
        h • ∑ j, M.beta j • (f (t j) (yExact j) - f (t j) (yNumerical j)) := by
          simp only [StepEquationResidual, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
          abel

/-- The isolated final error in a normalized LMM equation equals the normalized local defect
plus the normalized right-hand-side difference. -/
theorem normalizedErrorStep_residual_identity {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ) (t : Fin (k + 1) → ℝ)
    (yExact yNumerical : Fin (k + 1) → E)
    (hnumerical : M.SatisfiesStepEquation f h t yNumerical) :
    (yExact (Fin.last k) - yNumerical (Fin.last k)) +
        ∑ i : Fin k, M.normalizedAlphaCoefficient i •
          (yExact (Fin.castSucc i) - yNumerical (Fin.castSucc i)) =
      (M.alpha (Fin.last k))⁻¹ •
        (M.StepEquationResidual f h t yExact +
          h • ∑ j, M.beta j •
            (f (t j) (yExact j) - f (t j) (yNumerical j))) := by
  rw [← normalizedAlpha_residual M (fun j => yExact j - yNumerical j)]
  rw [errorStep_residual_identity M f h t yExact yNumerical hnumerical]

/-- The normalized forcing induced by exact-step residual and numerical right-hand-side error. -/
def normalizedStepForcing {k : ℕ} (M : LinearMultistepMethod k)
    (f : ℝ → ℂ → ℂ) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → ℂ) (n : ℕ) : ℂ :=
  (M.alpha (Fin.last k))⁻¹ •
    (M.StepEquationResidual f h (t n) (yExact n) +
      h • ∑ j, M.beta j •
        (f (t n j) (yExact n j) - f (t n j) (yNumerical n j)))

/-- The normalized forcing in a real vector-valued LMM error recurrence. -/
def normalizedStepForcingVector {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → E) (n : ℕ) : E :=
  (M.alpha (Fin.last k))⁻¹ •
    (M.StepEquationResidual f h (t n) (yExact n) +
      h • ∑ j, M.beta j • (f (t n j) (yExact n j) - f (t n j) (yNumerical n j)))

/-- The residual identity gives the normalized scalar-coefficient recurrence in any real state.
Applying a continuous real-linear coordinate then yields the complex scalar recurrence used by
the companion window estimates. -/
theorem normalizedErrorSequence_recurrence_vector {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → E) (e : ℕ → E)
    (hnumerical : ∀ n, M.SatisfiesStepEquation f h (t n) (yNumerical n))
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val)) (n : ℕ) :
    e (n + k) = -∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val) +
      M.normalizedStepForcingVector f h t yExact yNumerical n := by
  have hstep := normalizedErrorStep_residual_identity M f h (t n)
    (yExact n) (yNumerical n) (hnumerical n)
  have hsum : e (n + k) + ∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val) =
      M.normalizedStepForcingVector f h t yExact yNumerical n := by
    simpa [normalizedStepForcingVector, herror, Fin.last] using hstep
  calc
    e (n + k) = e (n + k) + (∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) -
        (∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) := by abel
    _ = M.normalizedStepForcingVector f h t yExact yNumerical n -
        (∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) := by rw [hsum]
    _ = -(∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) +
        M.normalizedStepForcingVector f h t yExact yNumerical n := by abel

/-- One admissible step yields the normalized vector-error recurrence without assumptions on later
meshes or cells. -/
theorem normalizedErrorSequence_recurrence_vector_step {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → E) (e : ℕ → E)
    (n : ℕ) (hnumerical : M.SatisfiesStepEquation f h (t n) (yNumerical n))
    (herror : ∀ m j, yExact m j - yNumerical m j = e (m + j.val)) :
    e (n + k) = -∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val) +
      M.normalizedStepForcingVector f h t yExact yNumerical n := by
  have hstep := normalizedErrorStep_residual_identity M f h (t n)
    (yExact n) (yNumerical n) hnumerical
  have hsum : e (n + k) + ∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val) =
      M.normalizedStepForcingVector f h t yExact yNumerical n := by
    simpa [normalizedStepForcingVector, herror, Fin.last] using hstep
  calc
    e (n + k) = e (n + k) + (∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) -
        (∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) := by abel
    _ = M.normalizedStepForcingVector f h t yExact yNumerical n -
        (∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) := by rw [hsum]
    _ = -(∑ j : Fin k, M.normalizedAlphaCoefficient j • e (n + j.val)) +
        M.normalizedStepForcingVector f h t yExact yNumerical n := by abel

/-- A finite-dimensional real normed state has continuous coordinates in a finite sup-norm space. -/
noncomputable def finiteDimensionalRealCoordinateEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := by
  let B := Module.finBasis ℝ E
  exact B.equivFun.toContinuousLinearEquivOfContinuous B.continuous_coe_repr
/-- Blockwise LMM equations and exact-step residuals induce the normalized scalar error
recurrence, with forcing precisely `normalizedStepForcing`. -/
theorem normalizedErrorSequence_recurrence {k : ℕ} (M : LinearMultistepMethod k)
    (f : ℝ → ℂ → ℂ) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → ℂ) (e : ℕ → ℂ)
    (hnumerical : ∀ n, M.SatisfiesStepEquation f h (t n) (yNumerical n))
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val)) (n : ℕ) :
    e (n + k) =
      -∑ j : Fin k, ((M.alpha (Fin.castSucc j) : ℂ) /
        (M.alpha (Fin.last k) : ℂ)) • e (n + j.val) +
      M.normalizedStepForcing f h t yExact yNumerical n := by
  have hstep := normalizedErrorStep_residual_identity M f h (t n)
    (yExact n) (yNumerical n) (hnumerical n)
  have hsum : e (n + k) +
      ∑ j : Fin k, ((M.alpha (Fin.castSucc j) : ℂ) /
        (M.alpha (Fin.last k) : ℂ)) • e (n + j.val) =
      M.normalizedStepForcing f h t yExact yNumerical n := by
    simpa [normalizedStepForcing, normalizedAlphaCoefficient, Fin.last, herror,
      div_eq_mul_inv] using hstep
  linear_combination hsum

def rho {k : ℕ} (M : LinearMultistepMethod k) : Polynomial ℝ := characteristicPolynomial M.alpha
def sigma {k : ℕ} (M : LinearMultistepMethod k) : Polynomial ℝ := characteristicPolynomial M.beta

/-- The two first-order consistency conditions for a linear multistep method. -/
@[book_ref "na-def-lmm"]
def IsConsistent {k : ℕ} (M : LinearMultistepMethod k) : Prop :=
  M.rho.eval 1 = 0 ∧ (Polynomial.derivative M.rho).eval 1 = M.sigma.eval 1

/-- Evaluation of a characteristic polynomial at one is the sum of its coefficients. -/
theorem characteristicPolynomial_eval_one {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (characteristicPolynomial a).eval 1 = ∑ i : Fin (k + 1), a i := by
  simp only [characteristicPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp

/-- The derivative of a characteristic polynomial at one is its first coefficient moment. -/
theorem characteristicPolynomial_derivative_eval_one {k : ℕ}
    (a : Fin (k + 1) → ℝ) :
    (Polynomial.derivative (characteristicPolynomial a)).eval 1 =
      ∑ i : Fin (k + 1), (i.val : ℝ) * a i := by
  simp [characteristicPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.derivative_X_pow]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Evaluation of the complexified characteristic polynomial is the coefficient power sum. -/
theorem characteristicPolynomial_map_eval {k : ℕ} (a : Fin (k + 1) → ℝ) (z : ℂ) :
    ((characteristicPolynomial a).map (algebraMap ℝ ℂ)).eval z =
      ∑ i : Fin (k + 1), (a i : ℂ) * z ^ i.val := by
  simp [characteristicPolynomial]

/-- The derivative evaluation of the complexified characteristic polynomial is its weighted power sum. -/
theorem characteristicPolynomial_map_derivative_eval {k : ℕ}
    (a : Fin (k + 1) → ℝ) (z : ℂ) :
    (Polynomial.derivative ((characteristicPolynomial a).map (algebraMap ℝ ℂ))).eval z =
      ∑ i : Fin (k + 1), (i.val : ℂ) * (a i : ℂ) * z ^ (i.val - 1) := by
  simp [characteristicPolynomial, Polynomial.derivative_X_pow]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The polynomial definition of LMM consistency is equivalent to its two coefficient moment conditions. -/
theorem isConsistent_iff_momentConditions {k : ℕ} (M : LinearMultistepMethod k) :
    M.IsConsistent ↔
      (∑ i : Fin (k + 1), M.alpha i = 0 ∧
        ∑ i : Fin (k + 1), (i.val : ℝ) * M.alpha i =
          ∑ i : Fin (k + 1), M.beta i) := by
  simp [IsConsistent, rho, sigma, characteristicPolynomial_eval_one,
    characteristicPolynomial_derivative_eval_one]

/-- The consistency moments cancel the constant and linear pieces of an exact LMM residual; only increments of the solution and its derivative remain. -/
theorem coefficientResidual_moment_decomposition {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (y g : Fin (k + 1) → E)
    (hAlpha0 : ∑ i : Fin (k + 1), M.alpha i = 0)
    (hMoment : ∑ i : Fin (k + 1), (i.val : ℝ) * M.alpha i =
      ∑ i : Fin (k + 1), M.beta i) :
    ∑ i : Fin (k + 1), M.alpha i • y i - h •
        ∑ i : Fin (k + 1), M.beta i • g i =
      ∑ i : Fin (k + 1), M.alpha i •
          (y i - y 0 - ((i.val : ℝ) * h) • g 0) -
        h • ∑ i : Fin (k + 1), M.beta i • (g i - g 0) := by
  have hAlphaVec : ∑ i : Fin (k + 1), M.alpha i • y 0 = 0 := by
    calc
      ∑ i : Fin (k + 1), M.alpha i • y 0 =
          (∑ i : Fin (k + 1), M.alpha i) • y 0 := Finset.sum_smul.symm
      _ = 0 := by simp [hAlpha0]
  have hsumCoeff :
      ∑ i : Fin (k + 1), (i.val : ℝ) * h * M.alpha i =
        h * ∑ i : Fin (k + 1), (i.val : ℝ) * M.alpha i := by
    calc
      ∑ i : Fin (k + 1), (i.val : ℝ) * h * M.alpha i =
          ∑ i : Fin (k + 1), h * ((i.val : ℝ) * M.alpha i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = h * ∑ i : Fin (k + 1), (i.val : ℝ) * M.alpha i := by rw [Finset.mul_sum]
  have hCoeff :
      ∑ i : Fin (k + 1), M.alpha i • (((i.val : ℝ) * h) • g 0) =
        h • ∑ i : Fin (k + 1), M.beta i • g 0 := by
    calc
      ∑ i : Fin (k + 1), M.alpha i • (((i.val : ℝ) * h) • g 0) =
          (∑ i : Fin (k + 1), ((i.val : ℝ) * h) * M.alpha i) • g 0 := by
            calc
              ∑ i : Fin (k + 1), M.alpha i • (((i.val : ℝ) * h) • g 0) =
                  ∑ i : Fin (k + 1), (((i.val : ℝ) * h) * M.alpha i) • g 0 := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [smul_smul]
                    congr 1
                    ring
              _ = (∑ i : Fin (k + 1), ((i.val : ℝ) * h) * M.alpha i) • g 0 :=
                    Finset.sum_smul.symm
      _ = (h * ∑ i : Fin (k + 1), (i.val : ℝ) * M.alpha i) • g 0 := by rw [hsumCoeff]
      _ = (h * ∑ i : Fin (k + 1), M.beta i) • g 0 := by rw [hMoment]
      _ = h • ((∑ i : Fin (k + 1), M.beta i) • g 0) := by rw [smul_smul]
      _ = h • ∑ i : Fin (k + 1), M.beta i • g 0 := by
        congr 1
        exact Finset.sum_smul
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hAlphaVec, hCoeff]
  abel

/-- A uniform derivative modulus controls the first-order Taylor remainder on a real interval. -/
private theorem firstOrderRemainder_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y g : ℝ → E) {a b ε : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t, t ∈ Set.Icc a b → HasDerivAt y (g t) t)
    (hmodulus : ∀ t, t ∈ Set.Icc a b → ‖g t - g a‖ ≤ ε) :
    ‖y b - y a - (b - a) • g a‖ ≤ (b - a) * ε := by
  let r : ℝ → E := fun t => y t - (t - a) • g a
  have hrderiv : ∀ t, t ∈ Set.Icc a b → HasDerivAt r (g t - g a) t := by
    intro t ht
    have hlinear : HasDerivAt (fun s : ℝ => (s - a) • g a) (g a) t := by
      convert ((hasDerivAt_id t).sub_const a).smul_const (g a) using 1 <;> simp
    change HasDerivAt (fun s : ℝ => y s - (s - a) • g a) (g t - g a) t
    exact (hderiv t ht).sub hlinear
  have hdiff : ∀ t, t ∈ Set.Icc a b → DifferentiableAt ℝ r t :=
    fun t ht => (hrderiv t ht).differentiableAt
  have hbound : ∀ t, t ∈ Set.Icc a b → ‖deriv r t‖ ≤ ε := by
    intro t ht
    rw [(hrderiv t ht).deriv]
    exact hmodulus t ht
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hbound
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  calc
    ‖y b - y a - (b - a) • g a‖ = ‖y b - (b - a) • g a - y a‖ := by
      congr 1
      abel
    _ ≤ ε * (b - a) := by
      simpa [r, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmv
    _ = (b - a) * ε := by ring

/-- Uniform first-order Taylor remainders and derivative increments bound the LMM defect by `h` times their common modulus, with a constant determined by coefficient moments. -/
theorem consistentStepResidual_norm_bound_from_derivative_modulus {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : LinearMultistepMethod k) (h ε : ℝ) (y g : Fin (k + 1) → E)
    (hh : 0 ≤ h)
    (hAlpha0 : ∑ i : Fin (k + 1), M.alpha i = 0)
    (hMoment : ∑ i : Fin (k + 1), (i.val : ℝ) * M.alpha i =
      ∑ i : Fin (k + 1), M.beta i)
    (hTaylor : ∀ i, ‖y i - y 0 - ((i.val : ℝ) * h) • g 0‖ ≤ ((i.val : ℝ) * h) * ε)
    (hderiv : ∀ i, ‖g i - g 0‖ ≤ ε) :
    ‖∑ i : Fin (k + 1), M.alpha i • y i -
        h • ∑ i : Fin (k + 1), M.beta i • g i‖ ≤
      h * ε * ((∑ i : Fin (k + 1), ‖M.alpha i‖ * (i.val : ℝ)) +
        ∑ i : Fin (k + 1), ‖M.beta i‖) := by
  have hsumAlpha :
      ‖∑ i : Fin (k + 1), M.alpha i •
          (y i - y 0 - ((i.val : ℝ) * h) • g 0)‖ ≤
        ∑ i : Fin (k + 1), ‖M.alpha i‖ * ((i.val : ℝ) * h * ε) := by
    calc
      ‖∑ i : Fin (k + 1), M.alpha i •
          (y i - y 0 - ((i.val : ℝ) * h) • g 0)‖ ≤
        ∑ i : Fin (k + 1), ‖M.alpha i •
          (y i - y 0 - ((i.val : ℝ) * h) • g 0)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (k + 1), ‖M.alpha i‖ * ((i.val : ℝ) * h * ε) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hTaylor i) (norm_nonneg _)
  have hsumBeta :
      ‖∑ i : Fin (k + 1), M.beta i • (g i - g 0)‖ ≤
        ∑ i : Fin (k + 1), ‖M.beta i‖ * ε := by
    calc
      ‖∑ i : Fin (k + 1), M.beta i • (g i - g 0)‖ ≤
        ∑ i : Fin (k + 1), ‖M.beta i • (g i - g 0)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (k + 1), ‖M.beta i‖ * ε := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hderiv i) (norm_nonneg _)
  have hfactorAlpha :
      ∑ i : Fin (k + 1), ‖M.alpha i‖ * ((i.val : ℝ) * h * ε) =
        (h * ε) * ∑ i : Fin (k + 1), ‖M.alpha i‖ * (i.val : ℝ) := by
    calc
      ∑ i : Fin (k + 1), ‖M.alpha i‖ * ((i.val : ℝ) * h * ε) =
          ∑ i : Fin (k + 1), (h * ε) * (‖M.alpha i‖ * (i.val : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (h * ε) * ∑ i : Fin (k + 1), ‖M.alpha i‖ * (i.val : ℝ) := by rw [Finset.mul_sum]
  have hfactorBeta : h * (∑ i : Fin (k + 1), ‖M.beta i‖ * ε) =
      (h * ε) * ∑ i : Fin (k + 1), ‖M.beta i‖ := by
    calc
      h * (∑ i : Fin (k + 1), ‖M.beta i‖ * ε) =
          ∑ i : Fin (k + 1), (h * ε) * ‖M.beta i‖ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (h * ε) * ∑ i : Fin (k + 1), ‖M.beta i‖ := by rw [Finset.mul_sum]
  have hreal : ‖(h : ℝ)‖ = h := by rw [Real.norm_eq_abs, abs_of_nonneg hh]
  rw [coefficientResidual_moment_decomposition M h y g hAlpha0 hMoment]
  calc
    ‖(∑ i : Fin (k + 1), M.alpha i •
          (y i - y 0 - ((i.val : ℝ) * h) • g 0)) -
        h • ∑ i : Fin (k + 1), M.beta i • (g i - g 0)‖ ≤
      ‖∑ i : Fin (k + 1), M.alpha i •
          (y i - y 0 - ((i.val : ℝ) * h) • g 0)‖ +
        ‖h • ∑ i : Fin (k + 1), M.beta i • (g i - g 0)‖ := norm_sub_le _ _
    _ ≤ (∑ i : Fin (k + 1), ‖M.alpha i‖ * ((i.val : ℝ) * h * ε)) +
        h * (∑ i : Fin (k + 1), ‖M.beta i‖ * ε) := by
          rw [norm_smul, hreal]
          exact add_le_add hsumAlpha (mul_le_mul_of_nonneg_left hsumBeta hh)
    _ = h * ε * ((∑ i : Fin (k + 1), ‖M.alpha i‖ * (i.val : ℝ)) +
          ∑ i : Fin (k + 1), ‖M.beta i‖) := by rw [hfactorAlpha, hfactorBeta]; ring
/-- Smooth exact solutions have a uniformly small LMM defect per step on a fixed compact interval. The modulus depends only on uniform continuity of the derivative and the consistency moments. -/
theorem consistentStepResidual_smoothUniform {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : LinearMultistepMethod k) (hconsistent : M.IsConsistent)
    (f : ℝ → E → E) (y : ℝ → E) (t₀ T η : ℝ)
    (ht₀T : t₀ ≤ T) (hsmooth : IsSmoothSolution f y t₀ T) (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ,
      t₀ + ((n + k : ℕ) : ℝ) * h ≤ T →
      ‖M.StepEquationResidual f h
        (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h)
        (fun j => y (t₀ + ((n + j.val : ℕ) : ℝ) * h))‖ ≤ η * h := by
  let g : ℝ → E := fun t => deriv y t
  let K : ℝ :=
    (∑ i : Fin (k + 1), ‖M.alpha i‖ * (i.val : ℝ)) +
      ∑ i : Fin (k + 1), ‖M.beta i‖
  let ε : ℝ := η / (K + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hgcont : Continuous g := by
    dsimp [g]
    exact (hsmooth.1.of_le (by simp)).continuous_deriv_one
  have hgUC : UniformContinuousOn g (Set.Icc t₀ T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hgcont.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hgUC ε hε
  refine ⟨δ / ((k : ℝ) + 1), div_pos hδ (by positivity), ?_⟩
  intro h hh hsmall n hstep
  have hkden : 0 < (k : ℝ) + 1 := by positivity
  have hkfrac : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
    apply (div_lt_iff₀ hkden).2
    linarith
  have hkdist : (k : ℝ) * h < δ := by
    calc
      (k : ℝ) * h ≤ (k : ℝ) * (δ / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = ((k : ℝ) / ((k : ℝ) + 1)) * δ := by ring
      _ < 1 * δ := mul_lt_mul_of_pos_right hkfrac hδ
      _ = δ := by ring
  let tbase : ℝ := t₀ + (n : ℝ) * h
  let tpoint : Fin (k + 1) → ℝ := fun j =>
    t₀ + ((n + j.val : ℕ) : ℝ) * h
  let yblock : Fin (k + 1) → E := fun j => y (tpoint j)
  let gblock : Fin (k + 1) → E := fun j => f (tpoint j) (y (tpoint j))
  have hbase_mem : tbase ∈ Set.Icc t₀ T := by
    constructor
    · dsimp [tbase]
      have hn0 : 0 ≤ (n : ℝ) * h := mul_nonneg (by positivity) hh.le
      linarith
    · have hncast : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right n k)
      have htime : (n : ℝ) * h ≤ ((n + k : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right hncast hh.le
      dsimp [tbase]
      linarith
  have hpoint_mem (j : Fin (k + 1)) : tpoint j ∈ Set.Icc t₀ T := by
    constructor
    · dsimp [tpoint]
      have hnj : 0 ≤ ((n + j.val : ℕ) : ℝ) * h := by positivity
      linarith
    · have hjle : (n + j.val : ℕ) ≤ n + k :=
        Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) n
      have hjcast : ((n + j.val : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast hjle
      have htime : ((n + j.val : ℕ) : ℝ) * h ≤ ((n + k : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right hjcast hh.le
      dsimp [tpoint]
      linarith
  have hpoint_order (j : Fin (k + 1)) : tbase ≤ tpoint j := by
    have hnj : (n : ℝ) ≤ ((n + j.val : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right n j.val)
    have htime : (n : ℝ) * h ≤ ((n + j.val : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right hnj hh.le
    dsimp [tbase, tpoint]
    linarith
  have htime_diff (j : Fin (k + 1)) : tpoint j - tbase = (j.val : ℝ) * h := by
    dsimp [tpoint, tbase]
    push_cast
    ring
  have hpoint_zero : tpoint 0 = tbase := by
    simp [tpoint, tbase]
  have hg_eq (s : ℝ) (hs : s ∈ Set.Icc t₀ T) : g s = f s (y s) := by
    dsimp [g]
    exact (hsmooth.2 s hs.1 hs.2).deriv
  have hderiv (j : Fin (k + 1)) :
      ∀ s, s ∈ Set.Icc tbase (tpoint j) → HasDerivAt y (g s) s := by
    intro s hs
    have hsI : s ∈ Set.Icc t₀ T := ⟨le_trans hbase_mem.1 hs.1, le_trans hs.2 (hpoint_mem j).2⟩
    rw [hg_eq s hsI]
    exact hsmooth.2 s hsI.1 hsI.2
  have hmodulus (j : Fin (k + 1)) :
      ∀ s, s ∈ Set.Icc tbase (tpoint j) → ‖g s - g tbase‖ ≤ ε := by
    intro s hs
    have hsI : s ∈ Set.Icc t₀ T := ⟨le_trans hbase_mem.1 hs.1, le_trans hs.2 (hpoint_mem j).2⟩
    have hdist : dist s tbase < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      calc
        s - tbase ≤ tpoint j - tbase := sub_le_sub_right hs.2 tbase
        _ = (j.val : ℝ) * h := htime_diff j
        _ ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.le_of_lt_succ j.isLt)) hh.le
        _ < δ := hkdist
    have hclose' := hclose s hsI tbase hbase_mem hdist
    simpa only [dist_eq_norm] using (le_of_lt hclose')
  have hTaylor : ∀ j : Fin (k + 1),
      ‖yblock j - yblock 0 - ((j.val : ℝ) * h) • gblock 0‖ ≤
        ((j.val : ℝ) * h) * ε := by
    intro j
    have hrem := firstOrderRemainder_norm_bound y g (hpoint_order j)
      (hderiv j) (hmodulus j)
    have hg0 : gblock 0 = g tbase := by
      dsimp [gblock]
      rw [hpoint_zero, (hg_eq tbase hbase_mem).symm]
    calc
      ‖yblock j - yblock 0 - ((j.val : ℝ) * h) • gblock 0‖ =
          ‖y (tpoint j) - y tbase - (tpoint j - tbase) • g tbase‖ := by
            simp [yblock, hpoint_zero, hg0, htime_diff j]
      _ ≤ (tpoint j - tbase) * ε := hrem
      _ = ((j.val : ℝ) * h) * ε := by rw [htime_diff j]
  have hderivBlock : ∀ j : Fin (k + 1), ‖gblock j - gblock 0‖ ≤ ε := by
    intro j
    have hclose' := hclose (tpoint j) (hpoint_mem j) tbase hbase_mem
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hpoint_order j)), htime_diff j];
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt_succ j.isLt)) hh.le).trans_lt hkdist)
    have hg0 : gblock 0 = g tbase := by
      dsimp [gblock]
      rw [hpoint_zero, (hg_eq tbase hbase_mem).symm]
    have hgj : gblock j = g (tpoint j) := (hg_eq (tpoint j) (hpoint_mem j)).symm
    simpa [hgj, hg0, dist_eq_norm] using (le_of_lt hclose')
  obtain ⟨hAlpha0, hMoment⟩ := (isConsistent_iff_momentConditions M).mp hconsistent
  have hres := consistentStepResidual_norm_bound_from_derivative_modulus
    M h ε yblock gblock hh.le hAlpha0 hMoment hTaylor hderivBlock
  have hcoeff : ε * K ≤ η := by
    dsimp [ε]
    have hden : 0 < K + 1 := by linarith
    have hratio : K / (K + 1) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
    calc
      η / (K + 1) * K = η * (K / (K + 1)) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hratio (le_of_lt hη)
      _ = η := by ring
  calc
    ‖M.StepEquationResidual f h tpoint yblock‖ ≤ h * ε * K := by
      simpa [StepEquationResidual, K, gblock] using hres
    _ = h * (ε * K) := by ring
    _ ≤ h * η := mul_le_mul_of_nonneg_left hcoeff (le_of_lt hh)
    _ = η * h := by ring

/-- The root condition: roots lie in the closed unit disk and unit roots are simple. -/
@[book_ref "na-def-lmm"]
def SatisfiesRootCondition {k : ℕ} (M : LinearMultistepMethod k) : Prop :=
  let ρ : Polynomial ℂ := M.rho.map (algebraMap ℝ ℂ)
  ∀ z : ℂ, ρ.eval z = 0 → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → (Polynomial.derivative ρ).eval z ≠ 0)

/-! The following predicates give the fixed-interval convergence claim its sequential meaning. -/

/-- The initial block approaches exact values along a positive mesh family. Quantifying each
coordinate is equivalent to convergence of the finite maximum in Dahlquist's statement. -/
def LMMStartingValuesTendToExact {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℕ → ℝ) (yExact : ℝ → E)
    (yNumerical : ℕ → ℕ → E) (t₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ j : Fin k,
    ‖yNumerical m j - yExact (t₀ + (j.val : ℝ) * h m)‖ < ε

/-- The numerical trajectory converges uniformly over the admissible grid points of a fixed
interval along a mesh family. -/
def LMMGridErrorTendstoZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → ℝ) (yExact : ℝ → E) (yNumerical : ℕ → ℕ → E) (t₀ T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ n : ℕ,
    t₀ + (n : ℝ) * h m ≤ T →
      ‖yNumerical m n - yExact (t₀ + (n : ℝ) * h m)‖ < ε

/-- A trajectory family obeys every LMM block whose final point lies in the fixed interval. -/
def SatisfiesLMMGridSteps {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E)
    (h : ℕ → ℝ) (yNumerical : ℕ → ℕ → E) (t₀ T : ℝ) : Prop :=
  ∀ m n, t₀ + ((n + k : ℕ) : ℝ) * h m ≤ T →
    M.SatisfiesStepEquation f (h m)
      (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
      (fun j => yNumerical m (n + j.val))

/-- A mesh family is valid on every sufficiently fine grid; coarse-prefix solvability is not part of a convergence limit. -/
def SatisfiesLMMGridStepsEventually {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E)
    (h : ℕ → ℝ) (yNumerical : ℕ → ℕ → E) (t₀ T : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ n, t₀ + ((n + k : ℕ) : ℝ) * h m ≤ T →
    M.SatisfiesStepEquation f (h m)
      (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
      (fun j => yNumerical m (n + j.val))


/-- Dahlquist convergence on a fixed interval: for every positive step family tending to zero,
every exact-start-approximating family of LMM trajectories converges uniformly on its grid. -/
def LMMConvergesOnFixedInterval {k : ℕ} (M : LinearMultistepMethod k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (yExact : ℝ → E) (t₀ T : ℝ) : Prop :=
  ∀ (h : ℕ → ℝ) (yNumerical : ℕ → ℕ → E),
    (∀ m, 0 < h m) → Tendsto h atTop (nhds 0) →
     M.SatisfiesLMMGridStepsEventually f h yNumerical t₀ T →
    LMMStartingValuesTendToExact (k := k) h yExact yNumerical t₀ →
    LMMGridErrorTendstoZero h yExact yNumerical t₀ T

/-- The right-hand side has one Lipschitz constant in the state variable, uniform in time. -/
def UniformlyLipschitzInState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖

/-- One state-Lipschitz constant is required only at times in the IVP interval. -/
def UniformlyLipschitzInStateOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t₀ T : ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t, t₀ ≤ t → t ≤ T → ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖

theorem uniformlyLipschitzInStateOn_of_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t₀ T : ℝ) (h : UniformlyLipschitzInState f) :
    UniformlyLipschitzInStateOn f t₀ T := by
  obtain ⟨L, hL, hLip⟩ := h
  exact ⟨L, hL, fun t _ _ x y => hLip t x y⟩
/-- Project a time onto the fixed interval by clamping it to both endpoints. -/
def clampTimeToIcc (t₀ T t : ℝ) : ℝ := max t₀ (min T t)

theorem clampTimeToIcc_mem {t₀ T t : ℝ} (ht₀T : t₀ ≤ T) :
    clampTimeToIcc t₀ T t ∈ Set.Icc t₀ T := by
  constructor
  · exact le_max_left _ _
  · apply max_le_iff.mpr
    exact ⟨ht₀T, min_le_left _ _⟩

theorem clampTimeToIcc_eq_self {t₀ T t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    clampTimeToIcc t₀ T t = t := by
  rcases ht with ⟨ht₀, htT⟩
  simp [clampTimeToIcc, min_eq_right htT, max_eq_right ht₀]

/-- Extend an interval-defined RHS to all times without changing it on the fixed interval. -/
def clampRHSOnIcc {E : Type*} (f : ℝ → E → E) (t₀ T : ℝ) : ℝ → E → E :=
  fun t x => f (clampTimeToIcc t₀ T t) x

theorem isSmoothSolution_clampRHSOnIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (y : ℝ → E) (t₀ T : ℝ) (hsmooth : IsSmoothSolution f y t₀ T) :
    IsSmoothSolution (clampRHSOnIcc f t₀ T) y t₀ T := by
  refine ⟨hsmooth.1, ?_⟩
  intro t ht₀ htT
  have ht : t ∈ Set.Icc t₀ T := ⟨ht₀, htT⟩
  rw [clampRHSOnIcc, clampTimeToIcc_eq_self ht]
  exact hsmooth.2 t ht₀ htT

theorem uniformlyLipschitzInState_clampRHSOnIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t₀ T : ℝ) (ht₀T : t₀ ≤ T)
    (hLip : UniformlyLipschitzInStateOn f t₀ T) :
    UniformlyLipschitzInState (clampRHSOnIcc f t₀ T) := by
  obtain ⟨L, hL, hLip⟩ := hLip
  refine ⟨L, hL, ?_⟩
  intro t x y
  have ht := clampTimeToIcc_mem ht₀T (t := t)
  exact hLip (clampTimeToIcc t₀ T t) ht.1 ht.2 x y

theorem lmmGridTime_mem_Icc {k : ℕ} {t₀ T h : ℝ} (ht₀T : t₀ ≤ T) (hh : 0 < h)
    (n : ℕ) (hcell : t₀ + ((n + k : ℕ) : ℝ) * h ≤ T) (j : Fin (k + 1)) :
    t₀ + ((n + j.val : ℕ) : ℝ) * h ∈ Set.Icc t₀ T := by
  constructor
  · have hnonneg : 0 ≤ ((n + j.val : ℕ) : ℝ) * h := mul_nonneg (by positivity) hh.le
    linarith
  · have hjle : (n + j.val : ℕ) ≤ n + k :=
      Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) n
    have hjcast : ((n + j.val : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast hjle
    have htime := mul_le_mul_of_nonneg_right hjcast hh.le
    linarith



/-- The source-style convergence property ranges over smooth finite-dimensional IVPs with a
right-hand side continuous on the fixed time interval and uniformly state-Lipschitz there. -/
def LMMConvergesForAllSmoothIVPs {k : ℕ} (M : LinearMultistepMethod k) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (yExact : ℝ → E) (t₀ T : ℝ),
    IsSmoothSolution f yExact t₀ T →
    ContinuousOn (Function.uncurry f) (Set.Icc t₀ T ×ˢ Set.univ) →
    UniformlyLipschitzInStateOn f t₀ T → M.LMMConvergesOnFixedInterval f yExact t₀ T

/-- A failed root condition has either an exterior root or a repeated unit root. -/
theorem exists_bad_root_of_not_satisfiesRootCondition {k : ℕ}
    (M : LinearMultistepMethod k) (hnot : ¬ M.SatisfiesRootCondition) :
    ∃ z : ℂ, (M.rho.map (algebraMap ℝ ℂ)).eval z = 0 ∧
      (1 < ‖z‖ ∨ (‖z‖ = 1 ∧
        (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z = 0)) := by
  change ¬ ∀ z : ℂ, (M.rho.map (algebraMap ℝ ℂ)).eval z = 0 →
    ‖z‖ ≤ 1 ∧ (‖z‖ = 1 →
      (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z ≠ 0) at hnot
  by_contra hno
  apply hnot
  intro z hz
  have hnotbad : ¬ (1 < ‖z‖ ∨ (‖z‖ = 1 ∧
      (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z = 0)) :=
    fun hbad => hno ⟨z, hz, hbad⟩
  constructor
  · by_contra hn
    exact hnotbad (Or.inl (lt_of_not_ge hn))
  · intro hunit
    by_contra hderiv
    exact hnotbad (Or.inr ⟨hunit, hderiv⟩)

/-- Bernoulli's inequality for a real base at least one. -/
private theorem one_add_mul_sub_le_pow {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    1 + (n : ℝ) * (a - 1) ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        1 + ((n + 1 : ℕ) : ℝ) * (a - 1) ≤ a ^ n + (a - 1) := by
          push_cast
          nlinarith [ih]
        _ ≤ a ^ n + a ^ n * (a - 1) := by
          apply add_le_add_right
          simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ ha) (sub_nonneg.mpr ha)
        _ = a ^ n * a := by ring
        _ = a ^ (n + 1) := by rw [pow_succ]

/-- The root condition transfers to the spectral points of the cyclic companion matrix. -/
theorem rootCondition_on_companion_spectrum {k : ℕ} (M : LinearMultistepMethod k)
    (hroot : M.SatisfiesRootCondition) (z : ℂ)
    (hz : z ∈ spectrum ℂ
      (Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen)) :
    ‖z‖ ≤ 1 ∧ (‖z‖ = 1 →
      (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z ≠ 0) := by
  have hisroot := (characteristicPowerBasis_spectrum_iff_isRoot M.alpha
    M.alpha_last_ne_zero z).mp hz
  exact hroot z (by simpa [rho] using hisroot)

/-- A root outside the unit disk gives an eigenvector whose orbit proves the cyclic companion
is not power bounded. -/
theorem not_powerBounded_companion_of_root_outside {k : ℕ}
    (M : LinearMultistepMethod k) (z : ℂ)
    (hroot : Polynomial.IsRoot (M.rho.map (algebraMap ℝ ℂ)) z) (hlarge : 1 < ‖z‖) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ n‖ ≤ C := by
  have hmatrix := (characteristicPowerBasis_spectrum_iff_isRoot M.alpha
    M.alpha_last_ne_zero z).mpr (by simpa [rho] using hroot)
  have hlinear : z ∈ spectrum ℂ (characteristicCompanionMap M.alpha M.alpha_last_ne_zero) := by
    change z ∈ spectrum ℂ
      ((Algebra.leftMulMatrix
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen).toLin')
    rw [Matrix.spectrum_toLin']
    exact hmatrix
  have heigenvalue :
      (characteristicCompanionMap M.alpha M.alpha_last_ne_zero).HasEigenvalue z :=
    (Module.End.hasEigenvalue_iff_mem_spectrum).2 hlinear
  obtain ⟨v, hv⟩ := heigenvalue.exists_hasEigenvector
  have hvne : v ≠ 0 := (Module.End.hasEigenvector_iff).mp hv |>.2
  have heigen :
      characteristicCompanionOperator M.alpha M.alpha_last_ne_zero v = z • v := by
    change characteristicCompanionMap M.alpha M.alpha_last_ne_zero v = z • v
    exact hv.apply_eq_smul
  exact not_powerBounded_of_eigenvector_norm_gt_one
    (characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) z v hvne heigen hlarge

/-- Failure of the root condition prevents uniform power boundedness of the cyclic companion. -/
theorem not_powerBounded_companion_of_not_rootCondition {k : ℕ}
    (M : LinearMultistepMethod k) (hnot : ¬ M.SatisfiesRootCondition) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ n‖ ≤ C := by
  change ¬ ∀ z : ℂ, (M.rho.map (algebraMap ℝ ℂ)).eval z = 0 →
    ‖z‖ ≤ 1 ∧ (‖z‖ = 1 →
      (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z ≠ 0) at hnot
  have hexists : ∃ z : ℂ, (M.rho.map (algebraMap ℝ ℂ)).eval z = 0 ∧
      (1 < ‖z‖ ∨ (‖z‖ = 1 ∧
        (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z = 0)) := by
    by_contra hno
    apply hnot
    intro z hz
    have hnotbad : ¬ (1 < ‖z‖ ∨ (‖z‖ = 1 ∧
        (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z = 0)) :=
      fun hbad => hno ⟨z, hz, hbad⟩
    constructor
    · by_contra hn
      exact hnotbad (Or.inl (lt_of_not_ge hn))
    · intro hunit
      by_contra hderiv
      exact hnotbad (Or.inr ⟨hunit, hderiv⟩)
  obtain ⟨z, hzroot, hbad⟩ := hexists
  rcases hbad with houtside | ⟨hunit, hderiv⟩
  · exact (not_powerBounded_companion_of_root_outside M z
      (by simpa [Polynomial.IsRoot] using hzroot) houtside)
  · have hnormalizedRoot :
        Polynomial.IsRoot (complexMonicCharacteristicPolynomial M.alpha) z :=
      (complexMonicCharacteristicPolynomial_isRoot_iff M.alpha
        M.alpha_last_ne_zero z).2 (by simpa [rho, Polynomial.IsRoot] using hzroot)
    have hnormalizedDerivative :
        (Polynomial.derivative (complexMonicCharacteristicPolynomial M.alpha)).eval z = 0 := by
      rw [complexMonicCharacteristicPolynomial_derivative_eval]
      rw [mul_eq_zero]
      right
      simpa [rho] using hderiv
    have hm : 2 ≤ (complexMonicCharacteristicPolynomial M.alpha).rootMultiplicity z := by
      have hm' : 1 < (complexMonicCharacteristicPolynomial M.alpha).rootMultiplicity z :=
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot
          (complexMonicCharacteristicPolynomial_monic M.alpha M.alpha_last_ne_zero).ne_zero).2
            ⟨hnormalizedRoot, hnormalizedDerivative⟩
      omega
    exact (not_powerBounded_companion_of_repeated_unit_root M.alpha
      M.alpha_last_ne_zero z hm hunit)

/-- The scalar homogeneous trajectory attached to a root outside the unit disk, normalized to start at zero. -/
def dahlquistExteriorRootMode (z : ℂ) (n : ℕ) : ℂ := z ^ n - 1

/-- A repeated-root scalar homogeneous trajectory with zero initial value. -/
def dahlquistRepeatedRootMode (z : ℂ) (n : ℕ) : ℂ := (n : ℂ) * z ^ n

/-- Consistency and an exterior root make `z^n - 1` satisfy the homogeneous LMM recurrence. -/
theorem dahlquistExteriorRootMode_step {k : ℕ} (M : LinearMultistepMethod k)
    (hconsistent : M.IsConsistent) (z : ℂ)
    (hz : (M.rho.map (algebraMap ℝ ℂ)).eval z = 0) (n : ℕ) :
    ∑ i : Fin (k + 1), M.alpha i • dahlquistExteriorRootMode z (n + i.val) = 0 := by
  have hAlpha0 : ∑ i : Fin (k + 1), M.alpha i = 0 :=
    (isConsistent_iff_momentConditions M).mp hconsistent |>.1
  have hAlpha0Complex : ∑ i : Fin (k + 1), (M.alpha i : ℂ) = 0 := by exact_mod_cast hAlpha0
  have hpoly : ((characteristicPolynomial M.alpha).map (algebraMap ℝ ℂ)).eval z = 0 := by
    simpa [rho] using hz
  have hzsum : ∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ i.val = 0 := by
    rw [characteristicPolynomial_map_eval] at hpoly
    exact hpoly
  calc
    ∑ i : Fin (k + 1), M.alpha i • dahlquistExteriorRootMode z (n + i.val) =
        (∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ (n + i.val)) -
          ∑ i : Fin (k + 1), (M.alpha i : ℂ) := by
            simp [dahlquistExteriorRootMode, mul_sub, Finset.sum_sub_distrib]
    _ = z ^ n * (∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ i.val) -
          ∑ i : Fin (k + 1), (M.alpha i : ℂ) := by
            congr 1
            calc
              ∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ (n + i.val) =
                  ∑ i : Fin (k + 1), z ^ n * ((M.alpha i : ℂ) * z ^ i.val) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [pow_add]
                    ring
              _ = z ^ n * ∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ i.val := by
                    rw [Finset.mul_sum]
    _ = 0 := by rw [hzsum, hAlpha0Complex]; simp

/-- A repeated root and zero derivative make `n z^n` satisfy the homogeneous LMM recurrence. -/
theorem dahlquistRepeatedRootMode_step {k : ℕ} (M : LinearMultistepMethod k)
    (z : ℂ) (hz : (M.rho.map (algebraMap ℝ ℂ)).eval z = 0)
    (hderiv : (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z = 0)
    (n : ℕ) :
    ∑ i : Fin (k + 1), M.alpha i • dahlquistRepeatedRootMode z (n + i.val) = 0 := by
  have hpoly : ((characteristicPolynomial M.alpha).map (algebraMap ℝ ℂ)).eval z = 0 := by
    simpa [rho] using hz
  have hzsum : ∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ i.val = 0 := by
    rw [characteristicPolynomial_map_eval] at hpoly
    exact hpoly
  have hderivPoly :
      (Polynomial.derivative ((characteristicPolynomial M.alpha).map (algebraMap ℝ ℂ))).eval z = 0 := by
    simpa [rho] using hderiv
  have hderivSum :
      ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ (i.val - 1) = 0 := by
    rw [characteristicPolynomial_map_derivative_eval] at hderivPoly
    exact hderivPoly
  have hweighted : ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val = 0 := by
    calc
      ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val =
          z * ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ (i.val - 1) := by
            calc
              ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val =
                  ∑ i : Fin (k + 1), z * ((i.val : ℂ) * (M.alpha i : ℂ) * z ^ (i.val - 1)) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    by_cases hi0 : i.val = 0
                    · simp [hi0]
                    · have hiPos : 0 < i.val := Nat.pos_of_ne_zero hi0
                      have hpow : z ^ i.val = z * z ^ (i.val - 1) := by
                        calc
                           z ^ i.val = z ^ (i.val - 1 + 1) := by congr 1; omega
                          _ = z ^ (i.val - 1) * z := by rw [pow_succ]
                          _ = z * z ^ (i.val - 1) := by ring
                      rw [hpow]
                      ring
               _ = z * ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ (i.val - 1) :=
                     (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hderivSum]; simp
  have hsumSplit :
      ∑ i : Fin (k + 1), (M.alpha i : ℂ) * ((n + i.val : ℕ) : ℂ) * z ^ (n + i.val) =
        z ^ n * ((n : ℂ) * (∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ i.val) +
          ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val) := by
    calc
      ∑ i : Fin (k + 1), (M.alpha i : ℂ) * ((n + i.val : ℕ) : ℂ) * z ^ (n + i.val) =
          ∑ i : Fin (k + 1),
            ((z ^ n * (n : ℂ)) * ((M.alpha i : ℂ) * z ^ i.val) +
              z ^ n * ((i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val)) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Nat.cast_add, pow_add]
                ring
      _ = (∑ i : Fin (k + 1), (z ^ n * (n : ℂ)) * ((M.alpha i : ℂ) * z ^ i.val)) +
          ∑ i : Fin (k + 1), z ^ n * ((i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val) := by
            rw [Finset.sum_add_distrib]
      _ = z ^ n * ((n : ℂ) * (∑ i : Fin (k + 1), (M.alpha i : ℂ) * z ^ i.val) +
          ∑ i : Fin (k + 1), (i.val : ℂ) * (M.alpha i : ℂ) * z ^ i.val) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
  calc
    ∑ i : Fin (k + 1), M.alpha i • dahlquistRepeatedRootMode z (n + i.val) =
        ∑ i : Fin (k + 1), (M.alpha i : ℂ) * ((n + i.val : ℕ) : ℂ) * z ^ (n + i.val) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [dahlquistRepeatedRootMode]
            ring
    _ = 0 := by rw [hsumSplit, hzsum, hweighted]; simp

/-- The zero IVP is an admissible smooth, continuous, globally Lipschitz problem. -/
def dahlquistZeroRHS : ℝ → ℂ → ℂ := fun _ _ => 0
def dahlquistZeroSolution : ℝ → ℂ := fun _ => 0

private theorem dahlquistZeroIVP_smooth :
    IsSmoothSolution dahlquistZeroRHS dahlquistZeroSolution 0 1 := by
  constructor
  · change ContDiff ℝ ⊤ (fun _ : ℝ => (0 : ℂ))
    fun_prop
  · intro t ht0 ht1
    change HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t
    exact hasDerivAt_const t (0 : ℂ)

private theorem dahlquistZeroRHS_continuous :
    Continuous (Function.uncurry dahlquistZeroRHS) := by
  change Continuous (fun _ : ℝ × ℂ => (0 : ℂ))
  fun_prop

private theorem dahlquistZeroRHS_lipschitz :
    UniformlyLipschitzInState dahlquistZeroRHS := by
  refine ⟨0, le_rfl, ?_⟩
  intro t x y
  simp [dahlquistZeroRHS]

/-- Reciprocal step sizes reach the endpoint one and tend to zero. -/
private def dahlquistCounterexampleStep (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 1)

/-- Bernoulli's inequality makes an exterior-root trajectory stay bounded away from zero after
scaling its initial block by `1/(m+1)`. -/
theorem not_LMMConvergesOnFixedInterval_of_exteriorRoot {k : ℕ}
    (M : LinearMultistepMethod k) (hconsistent : M.IsConsistent) (z : ℂ)
    (hz : (M.rho.map (algebraMap ℝ ℂ)).eval z = 0) (hlarge : 1 < ‖z‖) :
    ¬ M.LMMConvergesOnFixedInterval dahlquistZeroRHS dahlquistZeroSolution 0 1 := by
  intro hconverges
  let h : ℕ → ℝ := dahlquistCounterexampleStep
  have hhpos : ∀ m, 0 < h m := by
    intro m
    dsimp [h, dahlquistCounterexampleStep]
    positivity
  have hhl : Tendsto h atTop (nhds 0) := by
    dsimp [h, dahlquistCounterexampleStep]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let a : ℝ := ‖z‖
  have ha : 1 ≤ a := le_of_lt hlarge
  let B : ℝ := a ^ k + 1
  have hBpos : 0 < B := by dsimp [B, a]; positivity
  have hstartLimit : Tendsto (fun m => h m * B) atTop (nhds 0) := by
    simpa using hhl.mul_const B
  let yNumerical (m n : ℕ) : ℂ := h m • dahlquistExteriorRootMode z n
  have hsteps : M.SatisfiesLMMGridSteps dahlquistZeroRHS h yNumerical 0 1 := by
    intro m n hn
    change (∑ j : Fin (k + 1), M.alpha j •
        (h m • dahlquistExteriorRootMode z (n + j.val))) =
      (h m) • ∑ j : Fin (k + 1), M.beta j • (0 : ℂ)
    simp only [smul_zero, Finset.sum_const_zero]
    calc
      ∑ j : Fin (k + 1), M.alpha j •
          (h m • dahlquistExteriorRootMode z (n + j.val)) =
        ∑ j : Fin (k + 1), h m •
          (M.alpha j • dahlquistExteriorRootMode z (n + j.val)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [smul_smul, smul_smul, mul_comm]
      _ = h m • ∑ j : Fin (k + 1),
          M.alpha j • dahlquistExteriorRootMode z (n + j.val) := by
            rw [Finset.smul_sum]
      _ = 0 := by
            rw [dahlquistExteriorRootMode_step M hconsistent z hz n]
            simp
  have hstarts : LMMStartingValuesTendToExact (k := k) h
      dahlquistZeroSolution yNumerical 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstartLimit ε hε
    refine ⟨N, fun m hm j => ?_⟩
    have hmode : ‖dahlquistExteriorRootMode z j.val‖ ≤ B := by
      dsimp [dahlquistExteriorRootMode, a, B]
      calc
        ‖z ^ j.val - 1‖ ≤ ‖z ^ j.val‖ + 1 := by simpa using norm_sub_le (z ^ j.val) (1 : ℂ)
        _ = ‖z‖ ^ j.val + 1 := by simp [norm_pow]
        _ ≤ ‖z‖ ^ k + 1 := by
          exact add_le_add_left
            (pow_le_pow_right₀ (le_of_lt hlarge) (Nat.le_of_lt j.isLt)) 1
    have hbound : ‖yNumerical m j.val - dahlquistZeroSolution
        (0 + (j.val : ℝ) * h m)‖ ≤ h m * B := by
      dsimp [yNumerical, dahlquistZeroSolution]
      rw [sub_zero]
      calc
        ‖h m • dahlquistExteriorRootMode z j.val‖ = h m *
            ‖dahlquistExteriorRootMode z j.val‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hhpos m)]
        _ ≤ h m * B := mul_le_mul_of_nonneg_left hmode (le_of_lt (hhpos m))
    have hcoeff : 0 ≤ h m * B := mul_nonneg (le_of_lt (hhpos m)) (le_of_lt hBpos)
    have hsmall : h m * B < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hcoeff] using hN m hm
    exact lt_of_le_of_lt hbound hsmall
  have herror := hconverges h yNumerical hhpos hhl (Filter.Eventually.of_forall hsteps) hstarts
  let δ : ℝ := a - 1
  have hδpos : 0 < δ := by dsimp [δ, a]; linarith
  obtain ⟨N, hN⟩ := herror (δ / 2) (by linarith)
  have hterminalTime (m : ℕ) : 0 + ((m + 1 : ℕ) : ℝ) * h m ≤ 1 := by
    dsimp [h, dahlquistCounterexampleStep]
    push_cast
    have hmpos : 0 < (m : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hmpos]
    norm_num
  have hpowerLower (m : ℕ) :
      ((m + 1 : ℕ) : ℝ) * (a - 1) ≤ a ^ (m + 1) - 1 := by
    have hbern := one_add_mul_sub_le_pow ha (m + 1)
    push_cast at hbern ⊢
    linarith
  have hmodeLower (m : ℕ) :
      a ^ (m + 1) - 1 ≤ ‖dahlquistExteriorRootMode z (m + 1)‖ := by
    have hsubnonneg : 0 ≤ a ^ (m + 1) - 1 := by
      have hpow : 1 ≤ a ^ (m + 1) := one_le_pow₀ ha
      linarith
    have htriangle : |a ^ (m + 1) - 1| ≤
        ‖z ^ (m + 1) - (1 : ℂ)‖ := by
      simpa [a, norm_pow] using abs_norm_sub_norm_le (z ^ (m + 1)) (1 : ℂ)
    simpa [dahlquistExteriorRootMode, abs_of_nonneg hsubnonneg] using htriangle
  have hscale (m : ℕ) : h m * ((m + 1 : ℕ) : ℝ) = 1 := by
    dsimp [h, dahlquistCounterexampleStep]
    push_cast
    field_simp
  have hterminalLower (m : ℕ) : δ ≤ ‖yNumerical m (m + 1)‖ := by
    dsimp [yNumerical]
    calc
      δ = h m * (((m + 1 : ℕ) : ℝ) * (a - 1)) := by
        dsimp [δ]
        rw [← mul_assoc, hscale, one_mul]
      _ ≤ h m * (a ^ (m + 1) - 1) :=
        mul_le_mul_of_nonneg_left (hpowerLower m) (le_of_lt (hhpos m))
      _ ≤ h m * ‖dahlquistExteriorRootMode z (m + 1)‖ :=
        mul_le_mul_of_nonneg_left (hmodeLower m) (le_of_lt (hhpos m))
      _ = ‖h m • dahlquistExteriorRootMode z (m + 1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hhpos m)]
  have hupper (m : ℕ) (hm : N ≤ m) :
      ‖yNumerical m (m + 1)‖ < δ / 2 := by
    simpa [dahlquistZeroSolution] using hN m hm (m + 1) (hterminalTime m)
  have := hterminalLower N
  have := hupper N le_rfl
  dsimp [δ] at *
  linarith

/-- A repeated unit root gives a numerical trajectory with vanishing starts and unit endpoint
error on the zero IVP. -/
theorem not_LMMConvergesOnFixedInterval_of_repeatedUnitRoot {k : ℕ}
    (M : LinearMultistepMethod k) (z : ℂ)
    (hz : (M.rho.map (algebraMap ℝ ℂ)).eval z = 0)
    (hderiv : (Polynomial.derivative (M.rho.map (algebraMap ℝ ℂ))).eval z = 0)
    (hunit : ‖z‖ = 1) :
    ¬ M.LMMConvergesOnFixedInterval dahlquistZeroRHS dahlquistZeroSolution 0 1 := by
  intro hconverges
  let h : ℕ → ℝ := dahlquistCounterexampleStep
  have hhpos : ∀ m, 0 < h m := by
    intro m
    dsimp [h, dahlquistCounterexampleStep]
    positivity
  have hhl : Tendsto h atTop (nhds 0) := by
    dsimp [h, dahlquistCounterexampleStep]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let yNumerical (m n : ℕ) : ℂ := h m • dahlquistRepeatedRootMode z n
  have hsteps : M.SatisfiesLMMGridSteps dahlquistZeroRHS h yNumerical 0 1 := by
    intro m n hn
    change (∑ j : Fin (k + 1), M.alpha j •
        (h m • dahlquistRepeatedRootMode z (n + j.val))) =
      (h m) • ∑ j : Fin (k + 1), M.beta j • (0 : ℂ)
    simp only [smul_zero, Finset.sum_const_zero]
    calc
      ∑ j : Fin (k + 1), M.alpha j •
          (h m • dahlquistRepeatedRootMode z (n + j.val)) =
        ∑ j : Fin (k + 1), h m •
          (M.alpha j • dahlquistRepeatedRootMode z (n + j.val)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [smul_smul, smul_smul, mul_comm]
      _ = h m • ∑ j : Fin (k + 1),
          M.alpha j • dahlquistRepeatedRootMode z (n + j.val) := by
            rw [Finset.smul_sum]
      _ = 0 := by
            rw [dahlquistRepeatedRootMode_step M z hz hderiv n]
            simp
  have hstartLimit : Tendsto (fun m => h m * (k : ℝ)) atTop (nhds 0) := by
    simpa using hhl.mul_const (k : ℝ)
  have hstarts : LMMStartingValuesTendToExact (k := k) h
      dahlquistZeroSolution yNumerical 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstartLimit ε hε
    refine ⟨N, fun m hm j => ?_⟩
    have hmode : ‖dahlquistRepeatedRootMode z j.val‖ = (j.val : ℝ) := by
      simp [dahlquistRepeatedRootMode, hunit]
    have hjle : (j.val : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.le_of_lt j.isLt)
    have hbound : ‖yNumerical m j.val - dahlquistZeroSolution
        (0 + (j.val : ℝ) * h m)‖ ≤ h m * (k : ℝ) := by
      dsimp [yNumerical, dahlquistZeroSolution]
      rw [sub_zero]
      calc
        ‖h m • dahlquistRepeatedRootMode z j.val‖ = h m *
            ‖dahlquistRepeatedRootMode z j.val‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hhpos m)]
        _ = h m * (j.val : ℝ) := by rw [hmode]
        _ ≤ h m * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hjle (le_of_lt (hhpos m))
    have hcoeff : 0 ≤ h m * (k : ℝ) := mul_nonneg (le_of_lt (hhpos m)) (by positivity)
    have hsmall : h m * (k : ℝ) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hcoeff] using hN m hm
    exact lt_of_le_of_lt hbound hsmall
  have herror := hconverges h yNumerical hhpos hhl (Filter.Eventually.of_forall hsteps) hstarts
  obtain ⟨N, hN⟩ := herror (1 / 2) (by norm_num)
  have hterminalTime (m : ℕ) : 0 + ((m + 1 : ℕ) : ℝ) * h m ≤ 1 := by
    dsimp [h, dahlquistCounterexampleStep]
    push_cast
    have hmpos : 0 < (m : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hmpos]
    norm_num
  have hscale (m : ℕ) : h m * ((m + 1 : ℕ) : ℝ) = 1 := by
    dsimp [h, dahlquistCounterexampleStep]
    push_cast
    have hmpos : 0 < (m : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hmpos]
  have hmodeNorm (m : ℕ) :
      ‖dahlquistRepeatedRootMode z (m + 1)‖ = ((m + 1 : ℕ) : ℝ) := by
    rw [dahlquistRepeatedRootMode, norm_mul, norm_natCast, norm_pow, hunit]
    norm_num
  have hterminalNorm (m : ℕ) : ‖yNumerical m (m + 1)‖ = 1 := by
    dsimp [yNumerical]
    calc
      ‖h m • dahlquistRepeatedRootMode z (m + 1)‖ = h m *
          ‖dahlquistRepeatedRootMode z (m + 1)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hhpos m)]
      _ = h m * ((m + 1 : ℕ) : ℝ) := by rw [hmodeNorm]
      _ = 1 := hscale m
  have hupper (m : ℕ) (hm : N ≤ m) :
      ‖yNumerical m (m + 1)‖ < 1 / 2 := by
    simpa [dahlquistZeroSolution] using hN m hm (m + 1) (hterminalTime m)
  have := hterminalNorm N
  have := hupper N le_rfl
  linarith

/-- If every smooth finite-dimensional IVP converges from merely convergent starts, then a
consistent LMM must satisfy the root condition. The contrapositive is witnessed by the zero IVP. -/
theorem dahlquist_rootCondition_of_convergesForAllSmoothIVPs {k : ℕ}
    (M : LinearMultistepMethod k) (hconsistent : M.IsConsistent)
    (hconverges : M.LMMConvergesForAllSmoothIVPs) : M.SatisfiesRootCondition := by
  have hconvZero : M.LMMConvergesOnFixedInterval
      dahlquistZeroRHS dahlquistZeroSolution 0 1 :=
    hconverges ℂ dahlquistZeroRHS dahlquistZeroSolution 0 1
      dahlquistZeroIVP_smooth dahlquistZeroRHS_continuous.continuousOn
      (uniformlyLipschitzInStateOn_of_global dahlquistZeroRHS 0 1 dahlquistZeroRHS_lipschitz)
  by_contra hnot
  obtain ⟨z, hz, hbad⟩ := exists_bad_root_of_not_satisfiesRootCondition M hnot
  rcases hbad with houtside | ⟨hunit, hderiv⟩
  · exact (not_LMMConvergesOnFixedInterval_of_exteriorRoot
      M hconsistent z hz houtside) hconvZero
  · exact (not_LMMConvergesOnFixedInterval_of_repeatedUnitRoot
      M z hz hderiv hunit) hconvZero

/-- Peripheral roots of a root-condition-satisfying LMM have multiplicity one in the normalized
characteristic polynomial used by the companion. -/
theorem rootCondition_companion_unit_rootMultiplicity {k : ℕ}
    (M : LinearMultistepMethod k) (hroot : M.SatisfiesRootCondition) (z : ℂ)
    (hz : z ∈ spectrum ℂ
      (Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen))
    (hunit : ‖z‖ = 1) :
    (complexMonicCharacteristicPolynomial M.alpha).rootMultiplicity z = 1 := by
  have hρ := (characteristicPowerBasis_spectrum_iff_isRoot M.alpha
    M.alpha_last_ne_zero z).mp hz
  have hderρ := (hroot z (by simpa [rho] using hρ)).2 hunit
  have hnormalizedRoot := (complexMonicCharacteristicPolynomial_isRoot_iff
    M.alpha M.alpha_last_ne_zero z).2 hρ
  have hscale :
      (algebraMap ℝ ℂ (M.alpha ⟨k, Nat.lt_succ_self k⟩)⁻¹) ≠ 0 := by
    simp [M.alpha_last_ne_zero]
  have hderNormalized :
      (Polynomial.derivative (complexMonicCharacteristicPolynomial M.alpha)).eval z ≠ 0 := by
    rw [complexMonicCharacteristicPolynomial_derivative_eval]
    exact mul_ne_zero hscale hderρ
  exact polynomial_rootMultiplicity_eq_one_of_simple_root
    hnormalizedRoot hderNormalized

/-- A simple peripheral companion root has a one-dimensional maximal generalized
eigenspace, ruling out a nontrivial Jordan block at that root. -/
theorem rootCondition_companion_unit_generalizedEigenspace_finrank {k : ℕ}
    (M : LinearMultistepMethod k) (hroot : M.SatisfiesRootCondition) (z : ℂ)
    (hz : z ∈ spectrum ℂ
      (Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen))
    (hunit : ‖z‖ = 1) :
    Module.finrank ℂ (Module.End.maxGenEigenspace
      ((Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen).toLin') z) = 1 := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin',
    characteristicPowerBasis_charpoly]
  exact rootCondition_companion_unit_rootMultiplicity M hroot z hz hunit

/-- The maximal generalized eigenspaces of the cyclic companion span its finite-dimensional
complex state space. -/
theorem characteristicCompanion_generalizedEigenspaces_span {k : ℕ}
    (M : LinearMultistepMethod k) :
    ⨆ z : ℂ, Module.End.maxGenEigenspace
      ((Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen).toLin') z = ⊤ := by
  exact Module.End.iSup_maxGenEigenspace_eq_top _

/-- Under the root condition, every vector in a companion generalized eigenspace has a bounded
power orbit: interior blocks are bounded by the nilpotent-shift binomial estimate, and simple
peripheral blocks are scalar. -/
theorem rootCondition_companion_generalizedEigenspace_orbitBound {k : ℕ}
    (M : LinearMultistepMethod k) (hroot : M.SatisfiesRootCondition) (z : ℂ)
    (v : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ)
    (hv : v ∈ Module.End.maxGenEigenspace
      ((Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
        (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen).toLin') z) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖((characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ n) v‖ ≤ C := by
  let f : Module.End ℂ (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) :=
    characteristicCompanionMap M.alpha M.alpha_last_ne_zero
  let V : Submodule ℂ (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) :=
    f.maxGenEigenspace z
  have hvV : v ∈ V := by
    simpa [V, f, characteristicCompanionMap] using hv
  by_cases hv0 : v = 0
  · exact ⟨0, by intro n; simp [hv0]⟩
  · obtain ⟨m, hnil⟩ := (Module.End.mem_maxGenEigenspace f z v).mp hvV
    have hm : 0 < m := by
      by_contra hm
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      have hzero : v = 0 := by simpa [hm0] using hnil
      exact hv0 hzero
    have hgenSpace_ne : f.genEigenspace z m ≠ ⊥ := by
      intro hbot
      have hmem : v ∈ f.genEigenspace z m := by
        rw [Module.End.mem_genEigenspace_nat]
        exact LinearMap.mem_ker.mpr hnil
      rw [hbot] at hmem
      exact hv0 (by simpa using hmem)
    have hgen : f.HasGenEigenvalue z m :=
      (Module.End.hasGenEigenvalue_iff).2 hgenSpace_ne
    have heigenvalue : f.HasEigenvalue z :=
      Module.End.hasEigenvalue_of_hasGenEigenvalue hgen
    have hspectrum : z ∈ spectrum ℂ f :=
      (Module.End.hasEigenvalue_iff_mem_spectrum).mp heigenvalue
    have hmatrixSpectrum : z ∈ spectrum ℂ
        (Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
          (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen) := by
      change z ∈ spectrum ℂ (characteristicCompanionMap M.alpha M.alpha_last_ne_zero) at hspectrum
      change z ∈ spectrum ℂ
        ((Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
          (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen).toLin') at hspectrum
      rw [Matrix.spectrum_toLin'] at hspectrum
      exact hspectrum
    have hrootSpectrum := rootCondition_on_companion_spectrum M hroot z hmatrixSpectrum
    by_cases hunit : ‖z‖ = 1
    · have hdim : Module.finrank ℂ V = 1 := by
        change Module.finrank ℂ (Module.End.maxGenEigenspace
          ((Algebra.leftMulMatrix (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).basis
            (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).gen).toLin') z) = 1
        exact rootCondition_companion_unit_generalizedEigenspace_finrank
          M hroot z hmatrixSpectrum hunit
      obtain ⟨w, hw⟩ := heigenvalue.exists_hasEigenvector
      have hw_ne : w ≠ 0 := (Module.End.hasEigenvector_iff).mp hw |>.2
      have hw_eigen : f w = z • w := hw.apply_eq_smul
      have hwV : w ∈ V := by
        apply Module.End.eigenspace_le_maxGenEigenspace
        rw [Module.End.mem_eigenspace_iff]
        exact hw_eigen
      let w' : V := ⟨w, hwV⟩
      let v' : V := ⟨v, hvV⟩
      have hw'_ne : w' ≠ 0 := by
        intro h
        exact hw_ne (congrArg Subtype.val h)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hw'_ne v'
      have hcv : c • w = v := congrArg Subtype.val hc
      have hv_eigen : f v = z • v := by
        calc
          f v = f (c • w) := by rw [hcv]
          _ = c • f w := by rw [map_smul]
          _ = c • (z • w) := by rw [hw_eigen]
          _ = z • (c • w) := by rw [smul_smul, smul_smul, mul_comm]
          _ = z • v := by rw [hcv]
      have hv_eigen_operator :
          characteristicCompanionOperator M.alpha M.alpha_last_ne_zero v = z • v :=
        hv_eigen
      have horbit : ∀ n : ℕ,
          (characteristicCompanionOperator M.alpha M.alpha_last_ne_zero ^ n) v = z ^ n • v := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_eigen_operator]
            calc
              z ^ n • (z • v) = (z ^ n * z) • v := by rw [smul_smul]
              _ = z ^ (n + 1) • v := by rw [pow_succ]
      refine ⟨‖v‖, fun n => ?_⟩
      rw [horbit n, norm_smul, norm_pow, hunit]
      norm_num
    · have hz : ‖z‖ < 1 := lt_of_le_of_ne hrootSpectrum.1 hunit
      let A : (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) →L[ℂ]
          (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) :=
        characteristicCompanionOperator M.alpha M.alpha_last_ne_zero -
          z • ContinuousLinearMap.id ℂ _
      let B : Module.End ℂ (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) :=
        f - z • 1
      have hAB (x : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) :
          A x = B x := by
        simp [A, B, characteristicCompanionOperator, f, characteristicCompanionMap]
      have hpow (n : ℕ) (x : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) :
          (A ^ n) x = (B ^ n) x := by
        induction n with
        | zero => simp
        | succ n ih =>
            calc
              (A ^ (n + 1)) x = A ((A ^ n) x) := by rw [pow_succ', mul_apply_eq_comp]
              _ = A ((B ^ n) x) := by rw [ih]
              _ = B ((B ^ n) x) := hAB _
              _ = (B ^ (n + 1)) x := by rw [pow_succ', Module.End.mul_apply]
      have hnilOperator : (A ^ m) v = 0 := by
        rw [hpow m v]
        exact hnil
      exact exists_powerOrbit_bound_of_nilpotent_shift
        (characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) z v m hnilOperator hz

/-- Vectors with bounded forward orbits form a submodule. -/
def powerBoundedVectors {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) : Submodule 𝕜 E where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  smul_mem' := by
    rintro a x ⟨C, hC⟩
    refine ⟨‖a‖ * C, fun n => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg a)

/-- Pointwise orbit bounds on subspaces spanning a Banach space assemble into a uniform operator
power bound by Banach–Steinhaus. -/
theorem powerNormBound_of_iSup {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {ι : Sort*}
    (T : E →L[𝕜] E) (V : ι → Submodule 𝕜 E) (hspan : ⨆ i, V i = ⊤)
    (hbounded : ∀ i, V i ≤ powerBoundedVectors T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C := by
  have hle : ⊤ ≤ powerBoundedVectors T := hspan ▸ iSup_le hbounded
  have hpointwise : ∀ x : E, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C :=
    fun x => hle (Submodule.mem_top : x ∈ (⊤ : Submodule 𝕜 E))
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n : ℕ => T ^ n) hpointwise
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _),
    fun n => (hC n).trans (le_max_right _ _)⟩

/-- Precomposition by a continuous linear endomorphism acts continuously on the continuous dual. -/
noncomputable def dualPrecomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ E E ℂ).flip A

@[simp] theorem dualPrecomp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (φ : E →L[ℂ] ℂ) : dualPrecomp A φ = φ.comp A := by
  simp [dualPrecomp]

/-- Iterating precomposition by `A` is precomposition by the corresponding power of `A`. -/
theorem dualPrecomp_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (n : ℕ) (φ : E →L[ℂ] ℂ) :
    (((dualPrecomp A).toLinearMap) ^ n) φ = φ.comp (A ^ n) := by
  revert φ
  induction n with
  | zero =>
      intro φ
      ext x
      simp
  | succ n ih =>
      intro φ
      rw [pow_succ, Module.End.mul_apply, ih]
      ext x
      change (dualPrecomp A φ) ((A ^ n) x) = φ ((A ^ (n + 1)) x)
      rw [dualPrecomp_apply, pow_succ', mul_apply_eq_comp]
      simp

/-- A uniform power bound for `A` transfers to its dual precomposition operator. -/
theorem dualPrecomp_powerBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ n : ℕ, ‖A ^ n‖ ≤ C) :
    ∀ n : ℕ, ‖(dualPrecomp A) ^ n‖ ≤ C := by
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro φ
  have hpow : (dualPrecomp A ^ n) φ = φ.comp (A ^ n) := by
    change (((dualPrecomp A ^ n).toLinearMap) φ) = _
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact dualPrecomp_pow_apply A n φ
  rw [hpow]
  calc
    ‖φ.comp (A ^ n)‖ ≤ ‖φ‖ * ‖A ^ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖φ‖ * C := mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _)
    _ = C * ‖φ‖ := by ring

/-- Encode a finite scalar window as a continuous functional on its coordinate space. -/
noncomputable def finiteWindowFunctional {n : ℕ} (u : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ i, u i • ContinuousLinearMap.proj i

@[simp] theorem finiteWindowFunctional_apply {n : ℕ} (u x : Fin n → ℂ) :
    finiteWindowFunctional u x = ∑ i, u i * x i := by
  simp [finiteWindowFunctional]
/-- The operator norm of a finite window functional is bounded by the sum of the coefficient norms. -/
theorem finiteWindowFunctional_norm_le_sum {n : ℕ} (u : Fin n → ℂ) :
    ‖finiteWindowFunctional u‖ ≤ ∑ i : Fin n, ‖u i‖ := by
  have hproj (i : Fin n) :
      ‖(ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    calc
      ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      _ = 1 * ‖x‖ := by ring
  calc
    ‖finiteWindowFunctional u‖ = ‖∑ i : Fin n, u i • ContinuousLinearMap.proj i‖ := rfl
    _ ≤ ∑ i : Fin n, ‖u i • ContinuousLinearMap.proj i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖u i‖ := Finset.sum_le_sum fun i hi => by
      rw [norm_smul]
      calc
        ‖u i‖ * ‖(ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)‖ ≤ ‖u i‖ * 1 :=
          mul_le_mul_of_nonneg_left (hproj i) (norm_nonneg _)
        _ = ‖u i‖ := by ring


/-- Read the coordinates of a dual state by evaluating on the coordinate basis. -/
def finiteWindowCoordinates {n : ℕ} (φ : (Fin n → ℂ) →L[ℂ] ℂ) : Fin n → ℂ :=
  fun i => φ (Pi.single i 1)

/-- Every coordinate of a continuous dual state is bounded by its operator norm, since the
coordinate basis vector has sup norm one. -/
theorem finiteWindowCoordinates_norm_le {n : ℕ}
    (φ : (Fin n → ℂ) →L[ℂ] ℂ) (i : Fin n) :
    ‖finiteWindowCoordinates φ i‖ ≤ ‖φ‖ := by
  rw [finiteWindowCoordinates]
  have hsingle : ‖(Pi.single i (1 : ℂ) : Fin n → ℂ)‖ = 1 := by
    simp [Pi.norm_single]
  have hle : ‖φ (Pi.single i (1 : ℂ))‖ ≤
      ‖φ‖ * ‖(Pi.single i (1 : ℂ) : Fin n → ℂ)‖ :=
    φ.le_opNorm (Pi.single i (1 : ℂ))
  rw [hsingle] at hle
  simpa using hle

@[simp] theorem finiteWindowCoordinates_finiteWindowFunctional {n : ℕ}
    (u : Fin n → ℂ) : finiteWindowCoordinates (finiteWindowFunctional u) = u := by
  funext i
  simp [finiteWindowCoordinates, finiteWindowFunctional, Pi.single_apply]

/-- Continuous functionals on a finite coordinate space are determined by their values on the
coordinate basis. -/
theorem finiteWindowFunctional_ext {n : ℕ}
    (φ ψ : (Fin n → ℂ) →L[ℂ] ℂ)
    (h : finiteWindowCoordinates φ = finiteWindowCoordinates ψ) : φ = ψ := by
  ext x
  have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  calc
    φ x = φ (∑ i : Fin n, x i • Pi.single i 1) := congrArg φ hx
    _ = ∑ i : Fin n, x i * finiteWindowCoordinates φ i := by
      simp [finiteWindowCoordinates]
    _ = ∑ i : Fin n, x i * finiteWindowCoordinates ψ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [congrFun h i]
    _ = ψ (∑ i : Fin n, x i • Pi.single i 1) := by
      simp [finiteWindowCoordinates]
    _ = ψ x := congrArg ψ hx.symm

/-- Coordinates respect addition and scalar multiplication of functionals. -/
@[simp] theorem finiteWindowCoordinates_add {n : ℕ}
    (φ ψ : (Fin n → ℂ) →L[ℂ] ℂ) :
    finiteWindowCoordinates (φ + ψ) = finiteWindowCoordinates φ + finiteWindowCoordinates ψ := by
  funext i
  simp [finiteWindowCoordinates]

@[simp] theorem finiteWindowCoordinates_smul {n : ℕ}
    (c : ℂ) (φ : (Fin n → ℂ) →L[ℂ] ℂ) :
    finiteWindowCoordinates (c • φ) = c • finiteWindowCoordinates φ := by
  funext i
  simp [finiteWindowCoordinates]

/-- The coordinates of a precomposed dual state are obtained by applying the original
functional to the endomorphism's coordinate basis images. -/
@[simp] theorem finiteWindowCoordinates_dualPrecomp {n : ℕ}
    (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (φ : (Fin n → ℂ) →L[ℂ] ℂ) (i : Fin n) :
    finiteWindowCoordinates (dualPrecomp A φ) i = φ (A (Pi.single i 1)) := by
  simp [finiteWindowCoordinates, dualPrecomp_apply]

/-- Away from the final companion coordinate, dual precomposition shifts a scalar window
forward by one index. -/
theorem characteristicCompanion_dualWindow_shift {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (u : Fin (characteristicPowerBasis a hlast).dim → ℂ)
    (i : Fin (characteristicPowerBasis a hlast).dim)
    (hi : i.val + 1 < (characteristicPowerBasis a hlast).dim) :
    finiteWindowCoordinates
        (dualPrecomp (characteristicCompanionOperator a hlast) (finiteWindowFunctional u)) i =
      u ⟨i.val + 1, hi⟩ := by
  rw [finiteWindowCoordinates_dualPrecomp]
  rw [characteristicCompanionOperator_basis_shift a hlast i hi]
  simp [finiteWindowFunctional, Pi.single_apply]

/-- The last coordinate of a dual-precomposed window is exactly the homogeneous normalized
LMM recurrence value. -/
theorem characteristicCompanion_dualWindow_last {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (u : Fin (characteristicPowerBasis a hlast).dim → ℂ)
    (i : Fin (characteristicPowerBasis a hlast).dim)
    (hi : i.val + 1 = (characteristicPowerBasis a hlast).dim) :
    finiteWindowCoordinates
        (dualPrecomp (characteristicCompanionOperator a hlast) (finiteWindowFunctional u)) i =
      -∑ j : Fin k, ((a (Fin.castSucc j) : ℂ) / (a (Fin.last k) : ℂ)) •
        u (Fin.cast (characteristicPowerBasis_dim a hlast).symm j) := by
  rw [finiteWindowCoordinates_dualPrecomp]
  rw [characteristicCompanionOperator_last_basis a hlast i hi]
  simp only [map_neg, map_sum, map_smul]
  simp [finiteWindowFunctional, Pi.single_apply]

/-- The dual companion advances the consecutive-error window, with normalized local defect
entering only at its final coordinate. -/
noncomputable def characteristicDualWindow {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (e : ℕ → ℂ) (n : ℕ) :
    (Fin (characteristicPowerBasis a hlast).dim → ℂ) →L[ℂ] ℂ :=
  finiteWindowFunctional (fun i => e (n + i.val))

/-- Each scalar error in a sliding window is controlled by the norm of its dual-window state. -/
theorem characteristicDualWindow_error_norm_le {k : ℕ}
    (a : Fin (k + 1) → ℝ)
    (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0) (e : ℕ → ℂ) (n : ℕ)
    (i : Fin (characteristicPowerBasis a hlast).dim) :
    ‖e (n + i.val)‖ ≤ ‖characteristicDualWindow a hlast e n‖ := by
  have hcoord := finiteWindowCoordinates_norm_le
    (characteristicDualWindow a hlast e n) i
  simpa [characteristicDualWindow] using hcoord


/-- Coordinatewise complex dual windows for a real finite-dimensional vector error sequence. -/
noncomputable def finiteDimensionalRealCoordinateErrorWindow {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℕ → E) (n : ℕ) :
    Fin (Module.finrank ℝ E) →
      (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) →L[ℂ] ℂ :=
  fun q => characteristicDualWindow M.alpha M.alpha_last_ne_zero
    (fun m => ((finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap (e m) q : ℂ)) n

/-- A coordinate dual window controls the corresponding real-vector error through the inverse
finite-dimensional coordinate equivalence. -/
theorem finiteDimensionalRealCoordinateErrorWindow_controls_error {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℕ → E) (n : ℕ)
    (i : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim) :
    ‖e (n + i.val)‖ ≤
      ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖ *
        ‖finiteDimensionalRealCoordinateErrorWindow M e n‖ := by
  let ξ := finiteDimensionalRealCoordinateEquiv (E := E)
  let u := finiteDimensionalRealCoordinateErrorWindow M e n
  have hcoord (q : Fin (Module.finrank ℝ E)) :
      ‖ξ.toContinuousLinearMap (e (n + i.val)) q‖ ≤ ‖u q‖ := by
    have h := characteristicDualWindow_error_norm_le M.alpha M.alpha_last_ne_zero
      (fun m => (ξ.toContinuousLinearMap (e m) q : ℂ)) n i
    simpa [u, finiteDimensionalRealCoordinateErrorWindow, ξ, Complex.norm_real] using h
  have hpi : ‖ξ.toContinuousLinearMap (e (n + i.val))‖ ≤ ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    exact (hcoord q).trans (norm_le_pi_norm u q)
  calc
    ‖e (n + i.val)‖ = ‖ξ.symm (ξ (e (n + i.val)))‖ := by
      rw [ξ.symm_apply_apply]
    _ = ‖ξ.symm.toContinuousLinearMap (ξ.toContinuousLinearMap (e (n + i.val)))‖ := rfl
    _ ≤ ‖ξ.symm.toContinuousLinearMap‖ * ‖ξ.toContinuousLinearMap (e (n + i.val))‖ :=
      ξ.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖ξ.symm.toContinuousLinearMap‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_left hpi (norm_nonneg _)
/-- Starting errors control the norm of the finite-dimensional vector dual-window state. -/
theorem finiteDimensionalRealCoordinateErrorWindow_norm_le_of_startError {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℕ → E) (ε : ℝ)
    (hε : 0 ≤ ε) (hstart : ∀ j : Fin k, ‖e j.val‖ ≤ ε) :
    ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ ≤
      (k : ℝ) * ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * ε := by
  let ξ := finiteDimensionalRealCoordinateEquiv (E := E)
  let d := Module.finrank ℝ E
  let B : ℝ := ‖ξ.toContinuousLinearMap‖
  let m := characteristicPowerBasis M.alpha M.alpha_last_ne_zero
  have hdim : m.dim = k := characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero
  have hcoord (q : Fin d) (i : Fin m.dim) :
      ‖((ξ.toContinuousLinearMap (e i.val) q : ℝ) : ℂ)‖ ≤ B * ε := by
    rw [Complex.norm_real]
    calc
      ‖ξ.toContinuousLinearMap (e i.val) q‖ ≤ ‖ξ.toContinuousLinearMap (e i.val)‖ := norm_le_pi_norm _ _
      _ ≤ B * ‖e i.val‖ := ξ.toContinuousLinearMap.le_opNorm _
      _ ≤ B * ε := by
        apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa using hstart (Fin.cast hdim i)
  have hwindow (q : Fin d) :
      ‖finiteDimensionalRealCoordinateErrorWindow M e 0 q‖ ≤ (k : ℝ) * (B * ε) := by
    calc
      ‖finiteDimensionalRealCoordinateErrorWindow M e 0 q‖ =
          ‖finiteWindowFunctional (fun i : Fin m.dim => ((ξ.toContinuousLinearMap (e i.val) q : ℝ) : ℂ))‖ := by
            simp [finiteDimensionalRealCoordinateErrorWindow, characteristicDualWindow, ξ, m]
      _ ≤ ∑ i : Fin m.dim, ‖((ξ.toContinuousLinearMap (e i.val) q : ℝ) : ℂ)‖ :=
        finiteWindowFunctional_norm_le_sum _
      _ ≤ ∑ i : Fin m.dim, B * ε := Finset.sum_le_sum fun i hi => hcoord q i
      _ = (k : ℝ) * (B * ε) := by
        simp [Finset.sum_const, hdim]
  calc
    ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ ≤ (k : ℝ) * (B * ε) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro q
      exact hwindow q
    _ = (k : ℝ) * ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * ε := by
      simp [B, ξ]
      ring

/-- The LMM error block separates into the old state coordinates and the newly computed final
coordinate, which belongs to the next state. -/
theorem characteristicDualWindow_lmm_error_bounds {k : ℕ}
    (M : LinearMultistepMethod k) (e : ℕ → ℂ)
    (yExact yNumerical : ℕ → Fin (k + 1) → ℂ)
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 =
      (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim) :
    (∀ n, ∀ i : Fin k,
      ‖yExact n (Fin.castSucc i) - yNumerical n (Fin.castSucc i)‖ ≤
        ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖) ∧
    (∀ n,
      ‖yExact n (Fin.last k) - yNumerical n (Fin.last k)‖ ≤
        ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by
  constructor
  · intro n i
    have hcoord := characteristicDualWindow_error_norm_le M.alpha
      M.alpha_last_ne_zero e n
      (Fin.cast (characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero).symm i)
    calc
      ‖yExact n (Fin.castSucc i) - yNumerical n (Fin.castSucc i)‖ =
          ‖e (n + i.val)‖ := by rw [herror n (Fin.castSucc i)]; simp
      _ ≤ ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ := by
        simpa using hcoord
  · intro n
    have hcoord := characteristicDualWindow_error_norm_le M.alpha
      M.alpha_last_ne_zero e (n + 1) iLast
    have htime : n + k = (n + 1) + iLast.val := by
      have hdim := characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero
      omega
    calc
      ‖yExact n (Fin.last k) - yNumerical n (Fin.last k)‖ = ‖e (n + k)‖ := by
        rw [herror n (Fin.last k)]
        simp [Fin.last]
      _ = ‖e ((n + 1) + iLast.val)‖ := by rw [htime]
      _ ≤ ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖ := hcoord

theorem characteristicDualWindow_forced_step {k : ℕ}
    (a : Fin (k + 1) → ℝ) (hlast : a ⟨k, Nat.lt_succ_self k⟩ ≠ 0)
    (e τ : ℕ → ℂ)
     (iLast : Fin (characteristicPowerBasis a hlast).dim)
     (hiLast : iLast.val + 1 = (characteristicPowerBasis a hlast).dim)
     (n : ℕ)
     (hrec : e (n + k) =
       -∑ j : Fin k, ((a (Fin.castSucc j) : ℂ) / (a (Fin.last k) : ℂ)) • e (n + j.val) + τ n) :
    characteristicDualWindow a hlast e (n + 1) =
      dualPrecomp (characteristicCompanionOperator a hlast)
        (characteristicDualWindow a hlast e n) +
        τ n • ContinuousLinearMap.proj iLast := by
  let hdim := characteristicPowerBasis_dim a hlast
  let u : Fin (characteristicPowerBasis a hlast).dim → ℂ := fun i => e (n + i.val)
  apply finiteWindowFunctional_ext
  funext i
  simp only [characteristicDualWindow, finiteWindowCoordinates_finiteWindowFunctional,
    finiteWindowCoordinates_add, finiteWindowCoordinates_smul]
  simp only [Pi.add_apply, Pi.smul_apply]
  by_cases hi : i.val + 1 < (characteristicPowerBasis a hlast).dim
  · rw [characteristicCompanion_dualWindow_shift a hlast u i hi]
    have hne : i ≠ iLast := by
      intro heq
      subst i
      omega
    simp [u, finiteWindowCoordinates, hne]
    congr 1
    omega
  · have hiEq : i.val + 1 = (characteristicPowerBasis a hlast).dim := by omega
    have hieq : i = iLast := Fin.ext (by omega)
    subst i
    have hkval : iLast.val + 1 = k := by
      calc
        iLast.val + 1 = (characteristicPowerBasis a hlast).dim := hiLast
        _ = k := hdim
    have htime : (n + 1) + iLast.val = n + k := by omega
    rw [characteristicCompanion_dualWindow_last a hlast u iLast hiLast, htime, hrec]
    simp [u, finiteWindowCoordinates]

/-- A Lipschitz right-hand side makes normalized LMM forcing depend on the old and new error
windows, with the new window appearing only through the final `beta` coefficient. -/
theorem normalizedStepForcing_window_bound {k : ℕ}
    (M : LinearMultistepMethod k) (f : ℝ → ℂ → ℂ) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ) (yExact yNumerical : ℕ → Fin (k + 1) → ℂ)
    (e : ℕ → ℂ)
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 =
      (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (L δ : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hdefect : ∀ n, ‖M.StepEquationResidual f h (t n) (yExact n)‖ ≤ δ)
    (n : ℕ) :
    ‖M.normalizedStepForcing f h t yExact yNumerical n‖ ≤
      ‖(M.alpha (Fin.last k))⁻¹‖ * δ + h * L *
        ((‖(M.alpha (Fin.last k))⁻¹‖ *
            (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) *
            ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
          (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) *
            ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by
  obtain ⟨hcoordLower, hcoordLast⟩ := characteristicDualWindow_lmm_error_bounds
    M e yExact yNumerical herror iLast hiLast
  have hterm (j : Fin (k + 1)) :
      ‖M.beta j • (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ ≤
        ‖M.beta j‖ * L * ‖yExact n j - yNumerical n j‖ := by
    rw [norm_smul]
    calc
      ‖M.beta j‖ * ‖f (t n j) (yExact n j) - f (t n j) (yNumerical n j)‖ ≤
          ‖M.beta j‖ * (L * ‖yExact n j - yNumerical n j‖) :=
            mul_le_mul_of_nonneg_left (hLip (t n j) (yExact n j) (yNumerical n j))
              (norm_nonneg _)
      _ = ‖M.beta j‖ * L * ‖yExact n j - yNumerical n j‖ := by ring
  have hsumTerms :
      ‖∑ j : Fin (k + 1), M.beta j •
          (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ ≤
        ∑ j : Fin (k + 1), ‖M.beta j‖ * L * ‖yExact n j - yNumerical n j‖ := by
    calc
      ‖∑ j : Fin (k + 1), M.beta j •
          (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ ≤
        ∑ j : Fin (k + 1), ‖M.beta j •
          (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (k + 1), ‖M.beta j‖ * L * ‖yExact n j - yNumerical n j‖ :=
        Finset.sum_le_sum fun j hj => hterm j
  have hlowerFactor :
      (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * L *
          ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖) =
        (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) * L *
          ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ := by
    calc
      (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * L *
          ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖) =
        ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ *
          (L * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
          (L * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖) := by
            rw [← Finset.sum_mul]
      _ = (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) * L *
          ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ := by ring
  have hweighted :
      ∑ j : Fin (k + 1), ‖M.beta j‖ * L * ‖yExact n j - yNumerical n j‖ ≤
        L * ((∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
            ‖M.beta (Fin.last k)‖ *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by
    rw [Fin.sum_univ_castSucc]
    calc
      (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * L *
          ‖yExact n (Fin.castSucc i) - yNumerical n (Fin.castSucc i)‖) +
        ‖M.beta (Fin.last k)‖ * L *
          ‖yExact n (Fin.last k) - yNumerical n (Fin.last k)‖ ≤
        (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * L *
          ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖) +
        ‖M.beta (Fin.last k)‖ * L *
          ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖ := by
            apply add_le_add
            · apply Finset.sum_le_sum
              intro i hi
              have hcoord := hcoordLower n i
              calc
                ‖M.beta (Fin.castSucc i)‖ * L *
                    ‖yExact n (Fin.castSucc i) - yNumerical n (Fin.castSucc i)‖ =
                  (‖M.beta (Fin.castSucc i)‖ * L) *
                    ‖yExact n (Fin.castSucc i) - yNumerical n (Fin.castSucc i)‖ := by ring
                _ ≤ (‖M.beta (Fin.castSucc i)‖ * L) *
                    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ :=
                  mul_le_mul_of_nonneg_left hcoord
                    (mul_nonneg (norm_nonneg _) hL)
                _ = ‖M.beta (Fin.castSucc i)‖ * L *
                    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ := by ring
            · have hcoord := hcoordLast n
              calc
                ‖M.beta (Fin.last k)‖ * L *
                    ‖yExact n (Fin.last k) - yNumerical n (Fin.last k)‖ =
                  (‖M.beta (Fin.last k)‖ * L) *
                    ‖yExact n (Fin.last k) - yNumerical n (Fin.last k)‖ := by ring
                _ ≤ (‖M.beta (Fin.last k)‖ * L) *
                    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖ :=
                  mul_le_mul_of_nonneg_left hcoord
                    (mul_nonneg (norm_nonneg _) hL)
                _ = ‖M.beta (Fin.last k)‖ * L *
                    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖ := by ring
      _ = L * ((∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
            ‖M.beta (Fin.last k)‖ *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by
            rw [hlowerFactor]
            ring
  have hsum :
      ‖∑ j : Fin (k + 1), M.beta j •
          (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ ≤
        L * ((∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
            ‖M.beta (Fin.last k)‖ *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) :=
    hsumTerms.trans hweighted
  have hreal : ‖(h : ℝ)‖ = h := by
    rw [Real.norm_eq_abs, abs_of_nonneg hh]
  have hinside :
      ‖M.StepEquationResidual f h (t n) (yExact n) +
          h • ∑ j : Fin (k + 1), M.beta j •
            (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ ≤
        δ + h * L *
          ((∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
            ‖M.beta (Fin.last k)‖ *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by
    calc
      ‖M.StepEquationResidual f h (t n) (yExact n) +
          h • ∑ j : Fin (k + 1), M.beta j •
            (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ ≤
        ‖M.StepEquationResidual f h (t n) (yExact n)‖ +
          ‖h • ∑ j : Fin (k + 1), M.beta j •
            (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ := norm_add_le _ _
      _ ≤ δ + h * ‖∑ j : Fin (k + 1), M.beta j •
            (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ := by
          rw [norm_smul, hreal]
          exact add_le_add (hdefect n) le_rfl
      _ ≤ δ + h * L *
          ((∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
            ‖M.beta (Fin.last k)‖ *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by
          have hmul := mul_le_mul_of_nonneg_left hsum hh
          nlinarith [hmul]
  rw [normalizedStepForcing]
  calc
    ‖(M.alpha (Fin.last k))⁻¹ •
        (M.StepEquationResidual f h (t n) (yExact n) +
          h • ∑ j : Fin (k + 1), M.beta j •
            (f (t n j) (yExact n j) - f (t n j) (yNumerical n j)))‖ =
      ‖(M.alpha (Fin.last k))⁻¹‖ *
        ‖M.StepEquationResidual f h (t n) (yExact n) +
          h • ∑ j : Fin (k + 1), M.beta j •
            (f (t n j) (yExact n j) - f (t n j) (yNumerical n j))‖ := by
          rw [norm_smul]
    _ ≤ ‖(M.alpha (Fin.last k))⁻¹‖ *
        (δ + h * L *
          ((∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖) *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
            ‖M.beta (Fin.last k)‖ *
              ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖)) :=
        mul_le_mul_of_nonneg_left hinside (norm_nonneg _)
    _ = ‖(M.alpha (Fin.last k))⁻¹‖ * δ + h * L *
        ((‖(M.alpha (Fin.last k))⁻¹‖ *
            (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) *
            ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ +
          (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) *
            ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e (n + 1)‖) := by ring

/-- Variation of constants for a forced linear recurrence. -/
theorem forced_recurrence_unroll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E)
    (hrec : ∀ n : ℕ, u (n + 1) = A (u n) + r n) :
    ∀ n : ℕ, u n = (A ^ n) (u 0) +
      ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        u (n + 1) = A (u n) + r n := hrec n
        _ = A ((A ^ n) (u 0) +
              ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)) + r n := by rw [ih]
        _ = A ((A ^ n) (u 0)) +
              ∑ j ∈ Finset.range n, A ((A ^ (n - 1 - j)) (r j)) + r n := by rw [map_add, map_sum]
        _ = (A ^ (n + 1)) (u 0) +
              ∑ j ∈ Finset.range n, (A ^ (n - j)) (r j) + r n := by
                have hstart : A ((A ^ n) (u 0)) = (A ^ (n + 1)) (u 0) := by
                  rw [pow_succ', mul_apply_eq_comp]
                have hsum :
                    (∑ j ∈ Finset.range n, A ((A ^ (n - 1 - j)) (r j))) =
                      ∑ j ∈ Finset.range n, (A ^ (n - j)) (r j) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  have hj' : j < n := Finset.mem_range.mp hj
                  have hpow : n - 1 - j + 1 = n - j := by omega
                  rw [← hpow, pow_succ', mul_apply_eq_comp]
                rw [hstart, hsum]
        _ = (A ^ (n + 1)) (u 0) +
              ∑ j ∈ Finset.range (n + 1), (A ^ (n - j)) (r j) := by
                rw [Finset.sum_range_succ]
                simp [pow_zero, add_assoc]

/-- Finite-horizon variation of constants needs the recurrence only before the endpoint. -/
theorem forced_recurrence_unroll_horizon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E) (N : ℕ)
    (hrec : ∀ n : ℕ, n < N → u (n + 1) = A (u n) + r n)
    (n : ℕ) (hn : n ≤ N) :
    u n = (A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn' : n ≤ N := by omega
      have hlt : n < N := by omega
      calc
        u (n + 1) = A (u n) + r n := hrec n hlt
        _ = A ((A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)) + r n := by
          rw [ih hn']
        _ = A ((A ^ n) (u 0)) + ∑ j ∈ Finset.range n, A ((A ^ (n - 1 - j)) (r j)) + r n := by
          rw [map_add, map_sum]
        _ = (A ^ (n + 1)) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - j)) (r j) + r n := by
          have hstart : A ((A ^ n) (u 0)) = (A ^ (n + 1)) (u 0) := by
            rw [pow_succ', mul_apply_eq_comp]
          have hsum : ∑ j ∈ Finset.range n, A ((A ^ (n - 1 - j)) (r j)) =
              ∑ j ∈ Finset.range n, (A ^ (n - j)) (r j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj' : j < n := Finset.mem_range.mp hj
            have hpow : n - 1 - j + 1 = n - j := by omega
            rw [← hpow, pow_succ', mul_apply_eq_comp]
          rw [hstart, hsum]
        _ = (A ^ (n + 1)) (u 0) + ∑ j ∈ Finset.range (n + 1), (A ^ (n - j)) (r j) := by
          rw [Finset.sum_range_succ]
          simp [pow_zero, add_assoc]

/-- Variation of constants bounds a forced recurrence by the sum of forcing norms. -/
theorem forced_recurrence_variation_norm_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E) (C : ℝ)
    (hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    (hrec : ∀ n : ℕ, u (n + 1) = A (u n) + r n) (n : ℕ) :
    ‖u n‖ ≤ C * ‖u 0‖ + C * ∑ j ∈ Finset.range n, ‖r j‖ := by
  rw [forced_recurrence_unroll A u r hrec n]
  have hfirst : ‖(A ^ n) (u 0)‖ ≤ C * ‖u 0‖ := by
    calc
      ‖(A ^ n) (u 0)‖ ≤ ‖A ^ n‖ * ‖u 0‖ := (A ^ n).le_opNorm _
      _ ≤ C * ‖u 0‖ := mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg _)
  have hterm (j : ℕ) :
      ‖(A ^ (n - 1 - j)) (r j)‖ ≤ C * ‖r j‖ := by
    calc
      ‖(A ^ (n - 1 - j)) (r j)‖ ≤ ‖A ^ (n - 1 - j)‖ * ‖r j‖ :=
        (A ^ (n - 1 - j)).le_opNorm _
      _ ≤ C * ‖r j‖ := mul_le_mul_of_nonneg_right (hpow _) (norm_nonneg _)
  calc
    ‖(A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ ≤
        ‖(A ^ n) (u 0)‖ + ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ := by
          calc
            ‖(A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ ≤
                ‖(A ^ n) (u 0)‖ + ‖∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ := norm_add_le _ _
            _ ≤ ‖(A ^ n) (u 0)‖ +
                ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ :=
              add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ C * ‖u 0‖ + ∑ j ∈ Finset.range n, C * ‖r j‖ := by
      apply add_le_add hfirst
      exact Finset.sum_le_sum fun j hj => hterm j
    _ = C * ‖u 0‖ + C * ∑ j ∈ Finset.range n, ‖r j‖ := by
      rw [← Finset.mul_sum]
/-- Finite-horizon variation bounds require recurrence steps only through the requested endpoint. -/
theorem forced_recurrence_variation_norm_bound_horizon {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E) (C : ℝ)
    (hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ C) (N : ℕ)
    (hrec : ∀ n : ℕ, n < N → u (n + 1) = A (u n) + r n)
    (n : ℕ) (hn : n ≤ N) :
    ‖u n‖ ≤ C * ‖u 0‖ + C * ∑ j ∈ Finset.range n, ‖r j‖ := by
  rw [forced_recurrence_unroll_horizon A u r N hrec n hn]
  have hfirst : ‖(A ^ n) (u 0)‖ ≤ C * ‖u 0‖ := by
    calc
      ‖(A ^ n) (u 0)‖ ≤ ‖A ^ n‖ * ‖u 0‖ := (A ^ n).le_opNorm _
      _ ≤ C * ‖u 0‖ := mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg _)
  have hterm (j : ℕ) : ‖(A ^ (n - 1 - j)) (r j)‖ ≤ C * ‖r j‖ := by
    calc
      ‖(A ^ (n - 1 - j)) (r j)‖ ≤ ‖A ^ (n - 1 - j)‖ * ‖r j‖ :=
        (A ^ (n - 1 - j)).le_opNorm _
      _ ≤ C * ‖r j‖ := mul_le_mul_of_nonneg_right (hpow _) (norm_nonneg _)
  calc
    ‖(A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ ≤
        ‖(A ^ n) (u 0)‖ + ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ := by
      calc
        ‖(A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ ≤
            ‖(A ^ n) (u 0)‖ + ‖∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ := norm_add_le _ _
        _ ≤ ‖(A ^ n) (u 0)‖ + ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ :=
          add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ C * ‖u 0‖ + ∑ j ∈ Finset.range n, C * ‖r j‖ := by
      apply add_le_add hfirst
      exact Finset.sum_le_sum fun j hj => hterm j
    _ = C * ‖u 0‖ + C * ∑ j ∈ Finset.range n, ‖r j‖ := by
      rw [← Finset.mul_sum]


/-- A left shift of a nonnegative sequence's finite sum is bounded by the old sum plus its
final element. -/
theorem sum_range_succ_le_sum_range_add_last {x : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (n : ℕ) :
    ∑ j ∈ Finset.range n, x (j + 1) ≤
      ∑ j ∈ Finset.range n, x j + x n := by
  induction n with
  | zero => simp [hx 0]
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith

/-- An implicit current-step forcing term can be absorbed under a small-step power-bound
condition; the remaining influence is a partial sum of earlier states. -/
theorem forced_recurrence_implicit_current_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E)
    (C D h L C₁ C₂ : ℝ)
    (hC : 0 < C) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hC₂ : 0 ≤ C₂)
    (hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
     (N : ℕ)
     (hrec : ∀ n : ℕ, n < N → u (n + 1) = A (u n) + r n)
     (hforce : ∀ n, n < N → ‖r n‖ ≤ D + h * L * (C₁ * ‖u n‖ + C₂ * ‖u (n + 1)‖))
     (habsorb : C * h * L * C₂ ≤ 1 / 2) (n : ℕ) (hn : n ≤ N) :
     ‖u n‖ ≤ 2 * C * ‖u 0‖ + 2 * C * (n : ℝ) * D +
       2 * C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, ‖u j‖ := by
  let x : ℕ → ℝ := fun j => ‖u j‖
  have hxnonneg : ∀ j, 0 ≤ x j := fun j => norm_nonneg (u j)
  have hshift := sum_range_succ_le_sum_range_add_last hxnonneg n
  have hsumInner :
      ∑ j ∈ Finset.range n, h * L * (C₁ * x j + C₂ * x (j + 1)) =
        h * L * (C₁ * (∑ j ∈ Finset.range n, x j) +
          C₂ * (∑ j ∈ Finset.range n, x (j + 1))) := by
    calc
      ∑ j ∈ Finset.range n, h * L * (C₁ * x j + C₂ * x (j + 1)) =
          ∑ j ∈ Finset.range n, (h * L * C₁ * x j + h * L * C₂ * x (j + 1)) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j ∈ Finset.range n, h * L * C₁ * x j) +
          ∑ j ∈ Finset.range n, h * L * C₂ * x (j + 1) := Finset.sum_add_distrib
      _ = h * L * C₁ * (∑ j ∈ Finset.range n, x j) +
          h * L * C₂ * (∑ j ∈ Finset.range n, x (j + 1)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = h * L * (C₁ * (∑ j ∈ Finset.range n, x j) +
          C₂ * (∑ j ∈ Finset.range n, x (j + 1))) := by ring
  have hsumForce :
      ∑ j ∈ Finset.range n, ‖r j‖ ≤
        (n : ℝ) * D + h * L *
          (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1)) := by
    calc
      ∑ j ∈ Finset.range n, ‖r j‖ ≤
          ∑ j ∈ Finset.range n, (D + h * L * (C₁ * x j + C₂ * x (j + 1))) := by
            apply Finset.sum_le_sum
            intro j hj
            exact hforce j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hn)
      _ = (n : ℝ) * D + h * L *
          (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1)) := by
            rw [Finset.sum_add_distrib, hsumInner]
            simp
  have hvar := forced_recurrence_variation_norm_bound_horizon A u r C hpow N hrec n hn
  have hforceSum := mul_le_mul_of_nonneg_left hsumForce (le_of_lt hC)
  have hshiftMul : C * h * L * C₂ * (∑ j ∈ Finset.range n, x (j + 1)) ≤
      C * h * L * C₂ * ((∑ j ∈ Finset.range n, x j) + x n) :=
    mul_le_mul_of_nonneg_left hshift (by positivity)
  have hmain : ‖u n‖ ≤
      (C * ‖u 0‖ + C * (n : ℝ) * D +
        C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, x j) +
        (C * h * L * C₂) * ‖u n‖ := by
    calc
      ‖u n‖ ≤ C * ‖u 0‖ + C * ∑ j ∈ Finset.range n, ‖r j‖ := hvar
      _ ≤ C * ‖u 0‖ + C * ((n : ℝ) * D + h * L *
            (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1))) :=
          add_le_add le_rfl hforceSum
      _ ≤ (C * ‖u 0‖ + C * (n : ℝ) * D +
            C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, x j) +
            (C * h * L * C₂) * ‖u n‖ := by
          have hcoeff :
              C * ((n : ℝ) * D + h * L *
                (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1))) ≤
              C * (n : ℝ) * D + C * h * L * (C₁ + C₂) *
                ∑ j ∈ Finset.range n, x j + (C * h * L * C₂) * x n := by
            calc
              C * ((n : ℝ) * D + h * L *
                  (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1))) =
                C * (n : ℝ) * D + C * h * L * C₁ *
                    ∑ j ∈ Finset.range n, x j + C * h * L * C₂ *
                    ∑ j ∈ Finset.range n, x (j + 1) := by ring
              _ ≤ C * (n : ℝ) * D + C * h * L * C₁ *
                    ∑ j ∈ Finset.range n, x j + C * h * L * C₂ *
                    ((∑ j ∈ Finset.range n, x j) + x n) := by
                  nlinarith [hshiftMul]
              _ = C * (n : ℝ) * D + C * h * L * (C₁ + C₂) *
                    ∑ j ∈ Finset.range n, x j + (C * h * L * C₂) * x n := by ring
          calc
            C * ‖u 0‖ + C * ((n : ℝ) * D + h * L *
                (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1)))
                = C * ‖u 0‖ + C * ((n : ℝ) * D + h * L *
                    (C₁ * ∑ j ∈ Finset.range n, x j + C₂ * ∑ j ∈ Finset.range n, x (j + 1))) := rfl
            _ ≤ C * ‖u 0‖ +
                (C * (n : ℝ) * D + C * h * L * (C₁ + C₂) *
                  ∑ j ∈ Finset.range n, x j + (C * h * L * C₂) * x n) :=
              by nlinarith [hcoeff]
            _ = (C * ‖u 0‖ + C * (n : ℝ) * D +
                  C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, x j) +
                  (C * h * L * C₂) * ‖u n‖ := by ring
  have hθx : (C * h * L * C₂) * ‖u n‖ ≤ (1 / 2) * ‖u n‖ :=
    mul_le_mul_of_nonneg_right habsorb (norm_nonneg _)
  have hresult : ‖u n‖ ≤
      2 * (C * ‖u 0‖ + C * (n : ℝ) * D +
        C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, x j) := by
    linarith
  calc
    ‖u n‖ ≤ 2 * (C * ‖u 0‖ + C * (n : ℝ) * D +
        C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, x j) := hresult
    _ = 2 * C * ‖u 0‖ + 2 * C * (n : ℝ) * D +
        2 * C * h * L * (C₁ + C₂) * ∑ j ∈ Finset.range n, x j := by ring

/-- Uniformly power-bounded propagation controls a finite forced recurrence by its start and
per-step forcing. -/
theorem forced_recurrence_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E) (M τ : ℝ)
    (hM : 0 < M) (hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ M)
    (hrec : ∀ n : ℕ, u (n + 1) = A (u n) + r n)
    (hr : ∀ n : ℕ, ‖r n‖ ≤ τ) (n : ℕ) :
    ‖u n‖ ≤ M * ‖u 0‖ + (n : ℝ) * M * τ := by
  have hfirst : ‖(A ^ n) (u 0)‖ ≤ M * ‖u 0‖ := by
    calc
      ‖(A ^ n) (u 0)‖ ≤ ‖A ^ n‖ * ‖u 0‖ := (A ^ n).le_opNorm _
      _ ≤ M * ‖u 0‖ := mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg _)
  have hterm (j : ℕ) :
      ‖(A ^ (n - 1 - j)) (r j)‖ ≤ M * τ := by
    calc
      ‖(A ^ (n - 1 - j)) (r j)‖ ≤ ‖A ^ (n - 1 - j)‖ * ‖r j‖ :=
        (A ^ (n - 1 - j)).le_opNorm _
      _ ≤ M * ‖r j‖ := mul_le_mul_of_nonneg_right (hpow _) (norm_nonneg _)
      _ ≤ M * τ := mul_le_mul_of_nonneg_left (hr j) (le_of_lt hM)
  have hsum :
      ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ ≤ (n : ℝ) * (M * τ) := by
    calc
      ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ ≤
          ∑ j ∈ Finset.range n, M * τ :=
        Finset.sum_le_sum fun j hj => hterm j
      _ = (n : ℝ) * (M * τ) := by simp
  rw [forced_recurrence_unroll A u r hrec n]
  calc
    ‖(A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ ≤
        ‖(A ^ n) (u 0)‖ +
          ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ := by
            calc
              ‖(A ^ n) (u 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ ≤
                  ‖(A ^ n) (u 0)‖ +
                    ‖∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (r j)‖ := norm_add_le _ _
              _ ≤ ‖(A ^ n) (u 0)‖ +
                    ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (r j)‖ :=
                add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ M * ‖u 0‖ + (n : ℝ) * (M * τ) := add_le_add hfirst hsum
    _ = M * ‖u 0‖ + (n : ℝ) * M * τ := by ring

/-- Discrete Gronwall: a sequence controlled by its preceding partial sums grows at most
geometrically. -/
theorem discreteGronwall_partialSum_bound {u : ℕ → ℝ} {A B : ℝ}
    (hB : 0 ≤ B)
    (hu : ∀ n, u n ≤ A + B * ∑ j ∈ Finset.range n, u j) :
    ∀ n, u n ≤ A * (1 + B) ^ n := by
  by_cases hBzero : B = 0
  · intro n
    simpa [hBzero] using hu n
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBzero)
    have hgeom (n : ℕ) :
        (∑ j ∈ Finset.range n, (1 + B) ^ j) = ((1 + B) ^ n - 1) / B := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          field_simp [hBzero]
          ring
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        have hsum :
            ∑ j ∈ Finset.range n, u j ≤
              ∑ j ∈ Finset.range n, A * (1 + B) ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          exact ih j (Finset.mem_range.mp hj)
        calc
          u n ≤ A + B * ∑ j ∈ Finset.range n, u j := hu n
          _ ≤ A + B * ∑ j ∈ Finset.range n, A * (1 + B) ^ j :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB)
          _ = A + B * (A * ∑ j ∈ Finset.range n, (1 + B) ^ j) := by
            rw [← Finset.mul_sum]
          _ = A + B * (A * (((1 + B) ^ n - 1) / B)) := by rw [hgeom n]
          _ = A * (1 + B) ^ n := by
            field_simp [hBzero]
            ring

/-- A power-bounded forced recurrence with an implicit current-step contribution obeys a
finite-horizon discrete Gronwall estimate. The truncation keeps the partial-sum hypothesis local
to the requested horizon without assuming anything about later terms. -/
theorem forced_recurrence_implicit_horizon_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (u r : ℕ → E)
    (C D h L C₁ C₂ : ℝ)
    (hC : 0 < C) (hh : 0 ≤ h) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
     (hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ C) (N : ℕ)
     (hrec : ∀ n : ℕ, n < N → u (n + 1) = A (u n) + r n)
     (hforce : ∀ n, n < N → ‖r n‖ ≤ D + h * L * (C₁ * ‖u n‖ + C₂ * ‖u (n + 1)‖))
     (habsorb : C * h * L * C₂ ≤ 1 / 2)
     (n : ℕ) (hn : n ≤ N) :
    ‖u n‖ ≤
      (2 * C * ‖u 0‖ + 2 * C * (N : ℝ) * D) *
        (1 + 2 * C * h * L * (C₁ + C₂)) ^ n := by
  let x : ℕ → ℝ := fun j => ‖u j‖
  let A₀ : ℝ := 2 * C * ‖u 0‖ + 2 * C * (N : ℝ) * D
  let B₀ : ℝ := 2 * C * h * L * (C₁ + C₂)
  let v : ℕ → ℝ := fun m => if m ≤ N then x m else 0
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    positivity
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]
    positivity
  have hv_nonneg : ∀ m, 0 ≤ v m := by
    intro m
    by_cases hm : m ≤ N <;> simp [v, hm, x, norm_nonneg]
  have hv_control : ∀ m, v m ≤ A₀ + B₀ * ∑ j ∈ Finset.range m, v j := by
    intro m
    by_cases hm : m ≤ N
    · have hsum : ∑ j ∈ Finset.range m, v j = ∑ j ∈ Finset.range m, x j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjN : j ≤ N := le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hm
        simp [v, hjN]
      have himplicit := forced_recurrence_implicit_current_bound
         A u r C D h L C₁ C₂ hC hh hL hC₂ hpow N hrec hforce habsorb m hm
      have hstep : x m ≤ 2 * C * ‖u 0‖ + 2 * C * (m : ℝ) * D +
          B₀ * ∑ j ∈ Finset.range m, x j := by
        simpa [x, B₀] using himplicit
      have hmcast : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      have hDstep : 2 * C * (m : ℝ) * D ≤ 2 * C * (N : ℝ) * D := by
        have := mul_le_mul_of_nonneg_right hmcast hD
        nlinarith [this]
      have hvm : v m = x m := by simp [v, hm]
      rw [hvm, hsum]
      calc
        x m ≤ 2 * C * ‖u 0‖ + 2 * C * (m : ℝ) * D +
            B₀ * ∑ j ∈ Finset.range m, x j := hstep
        _ ≤ A₀ + B₀ * ∑ j ∈ Finset.range m, x j := by
          dsimp [A₀]
          nlinarith [hDstep]
    · have hvm : v m = 0 := by simp [v, hm]
      rw [hvm]
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range m, v j :=
        Finset.sum_nonneg fun j hj => hv_nonneg j
      exact add_nonneg hA₀ (mul_nonneg hB₀ hsum_nonneg)
  have hgronwall := discreteGronwall_partialSum_bound
    (u := v) (A := A₀) (B := B₀) hB₀ hv_control
  simpa [v, x, A₀, B₀, hn] using hgronwall n

/-- A Lipschitz LMM error window obeys the absorbed finite-horizon estimate whenever the
homogeneous companion is power bounded and the implicit final `beta` contribution is small enough. -/
theorem lmm_error_window_horizon_bound {k : ℕ}
    (M : LinearMultistepMethod k) (f : ℝ → ℂ → ℂ) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ) (yExact yNumerical : ℕ → Fin (k + 1) → ℂ)
    (e : ℕ → ℂ)
    (hnumerical : ∀ n, M.SatisfiesStepEquation f h (t n) (yNumerical n))
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 =
      (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (C δ L : ℝ) (hC : 0 < C) (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hpower : ∀ m,
      ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ m‖ ≤ C)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hdefect : ∀ n, ‖M.StepEquationResidual f h (t n) (yExact n)‖ ≤ δ)
    (habsorb : C * h * L *
      (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2)
    (N n : ℕ) (hn : n ≤ N) :
    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
      (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
        2 * C * (N : ℝ) * (‖(M.alpha (Fin.last k))⁻¹‖ * δ)) *
        (1 + 2 * C * h * L *
          ((‖(M.alpha (Fin.last k))⁻¹‖ *
              (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
            (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖))) ^ n := by
  let V := Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ
  let E := V →L[ℂ] ℂ
  let T : V →L[ℂ] V :=
    characteristicCompanionOperator M.alpha M.alpha_last_ne_zero
  let Tdual : E →L[ℂ] E := dualPrecomp T
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let D : ℝ := αinv * δ
  let C₁ : ℝ := αinv * βearly
  let C₂ : ℝ := αinv * ‖M.beta (Fin.last k)‖
  let τ : ℕ → ℂ := M.normalizedStepForcing f h t yExact yNumerical
  let u : ℕ → E := fun m => characteristicDualWindow M.alpha M.alpha_last_ne_zero e m
  let r : ℕ → E := fun m => τ m • ContinuousLinearMap.proj iLast
  have hD : 0 ≤ D := by dsimp [D, αinv]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, αinv, βearly]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, αinv]; positivity
  have hT : ∀ m : ℕ, ‖T ^ m‖ ≤ C := by
    intro m
    simpa [T] using hpower m
  have hTdual : ∀ m : ℕ, ‖Tdual ^ m‖ ≤ C := by
    intro m
    have h := dualPrecomp_powerBound T C (le_of_lt hC) hT m
    simpa [Tdual] using h
  have hproj : ‖(ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa using (norm_le_pi_norm x iLast)
  have hscalar : ∀ m, e (m + k) =
      -∑ j : Fin k, ((M.alpha (Fin.castSucc j) : ℂ) /
        (M.alpha (Fin.last k) : ℂ)) • e (m + j.val) + τ m := by
    intro m
    simpa [τ] using normalizedErrorSequence_recurrence M f h t
      yExact yNumerical e hnumerical herror m
  have hstate : ∀ m, u (m + 1) = Tdual (u m) + r m := by
    intro m
    change characteristicDualWindow M.alpha M.alpha_last_ne_zero e (m + 1) =
      dualPrecomp (characteristicCompanionOperator M.alpha M.alpha_last_ne_zero)
        (characteristicDualWindow M.alpha M.alpha_last_ne_zero e m) +
          M.normalizedStepForcing f h t yExact yNumerical m •
            ContinuousLinearMap.proj iLast
    exact characteristicDualWindow_forced_step M.alpha M.alpha_last_ne_zero e τ
      iLast hiLast m (hscalar m)
  have hforce : ∀ m, ‖r m‖ ≤ D + h * L *
      (C₁ * ‖u m‖ + C₂ * ‖u (m + 1)‖) := by
    intro m
    have hτ := normalizedStepForcing_window_bound M f h t yExact yNumerical e
      herror iLast hiLast L δ hh hL hLip hdefect m
    have hprojforce : ‖τ m • (ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤
        ‖τ m‖ := by
      rw [norm_smul]
      calc
        ‖τ m‖ * ‖(ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤ ‖τ m‖ * 1 :=
          mul_le_mul_of_nonneg_left hproj (norm_nonneg _)
        _ = ‖τ m‖ := by ring
    calc
      ‖r m‖ = ‖τ m • (ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ := rfl
      _ ≤ ‖τ m‖ := hprojforce
      _ ≤ D + h * L * (C₁ * ‖u m‖ + C₂ * ‖u (m + 1)‖) := by
        simpa [τ, u, D, C₁, C₂, αinv, βearly] using hτ
  have hbound := forced_recurrence_implicit_horizon_bound Tdual u r C D h L C₁ C₂
    hC hh hL hD hC₁ hC₂ hTdual N (fun m _ => hstate m) (fun m _ => hforce m)
    habsorb n hn
  simpa [u, D, C₁, C₂, αinv, βearly] using hbound

/-- Order-`p + 1` exact-step defects and order-`p` initial error windows give order-`p` error on a fixed time horizon, provided the implicit final-step contribution is absorbed. -/
theorem lmm_error_window_order_bound_of_power_bound {k : ℕ}
    (M : LinearMultistepMethod k) (f : ℝ → ℂ → ℂ) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ) (yExact yNumerical : ℕ → Fin (k + 1) → ℂ)
    (e : ℕ → ℂ)
    (hnumerical : ∀ n, M.SatisfiesStepEquation f h (t n) (yNumerical n))
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 =
      (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (C K K₀ L T : ℝ) (p N n : ℕ)
    (hC : 0 < C) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hh : 0 < h)
    (hpower : ∀ m,
      ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ m‖ ≤ C)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hdefect : ∀ m, ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ K * h ^ (p + 1))
    (hstart : ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ ≤ K₀ * h ^ p)
    (habsorb : C * h * L *
      (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2)
    (hn : n ≤ N) (hN : (N : ℝ) * h ≤ T) :
    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
      (2 * C * (K₀ + T * (‖(M.alpha (Fin.last k))⁻¹‖ * K)) *
        Real.exp (2 * C * L *
          ((‖(M.alpha (Fin.last k))⁻¹‖ *
              (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
            (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖)) * T)) * h ^ p := by
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let C₁ : ℝ := αinv * βearly
  let C₂ : ℝ := αinv * ‖M.beta (Fin.last k)‖
  let δ : ℝ := K * h ^ (p + 1)
  let q : ℝ := 1 + 2 * C * h * L * (C₁ + C₂)
  let Q : ℝ := 2 * C * L * (C₁ + C₂)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, αinv, βearly]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, αinv]; positivity
  have hwindow := lmm_error_window_horizon_bound M f h t yExact yNumerical e
    hnumerical herror iLast hiLast C δ L hC hδ hh.le hL hpower hLip hdefect habsorb N n hn
  have hstart' : 2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ ≤
      2 * C * (K₀ * h ^ p) := mul_le_mul_of_nonneg_left hstart (by positivity)
  have hpowh : 0 ≤ h ^ p := pow_nonneg hh.le p
  have hcoef : 0 ≤ αinv * K := mul_nonneg (norm_nonneg _) hK
  have hstep : (N : ℝ) * (αinv * (K * h ^ (p + 1))) ≤ (T * αinv * K) * h ^ p := by
    calc
      (N : ℝ) * (αinv * (K * h ^ (p + 1))) = (αinv * K) * ((N : ℝ) * h) * h ^ p := by rw [pow_succ]; ring
      _ ≤ (αinv * K) * T * h ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hcoef) hpowh
      _ = (T * αinv * K) * h ^ p := by ring
  have hdefect' : 2 * C * (N : ℝ) * (αinv * δ) ≤ 2 * C * ((T * αinv * K) * h ^ p) := by
    calc
      2 * C * (N : ℝ) * (αinv * δ) =
          (2 * C) * ((N : ℝ) * (αinv * (K * h ^ (p + 1)))) := by simp [δ]; ring
      _ ≤ (2 * C) * ((T * αinv * K) * h ^ p) := mul_le_mul_of_nonneg_left hstep (by positivity)
  have hbase :
      2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
        2 * C * (N : ℝ) * (αinv * δ) ≤ 2 * C * (K₀ + T * αinv * K) * h ^ p := by
    calc
      _ ≤ 2 * C * (K₀ * h ^ p) + 2 * C * ((T * αinv * K) * h ^ p) := add_le_add hstart' hdefect'
      _ = 2 * C * (K₀ + T * αinv * K) * h ^ p := by ring
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hqNonneg : 0 ≤ q := by dsimp [q]; positivity
  have hfactor : q ≤ Real.exp (Q * h) := by
    have hqEq : q = 1 + Q * h := by dsimp [q, Q]; ring
    rw [hqEq]
    simpa [add_comm] using Real.add_one_le_exp (Q * h)
  have hhorizon : (n : ℝ) * h ≤ T := by
    calc
      (n : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le
      _ ≤ T := hN
  have hpowExp : q ^ n ≤ Real.exp (Q * ((n : ℝ) * h)) := by
    calc
      q ^ n ≤ (Real.exp (Q * h)) ^ n := pow_le_pow_left₀ hqNonneg hfactor n
      _ = Real.exp (Q * ((n : ℝ) * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpowBound : q ^ n ≤ Real.exp (Q * T) :=
    hpowExp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhorizon hQ))
  have hwindow' :
      ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
        (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          2 * C * (N : ℝ) * (αinv * δ)) * q ^ n := by
    simpa [q, δ, C₁, C₂, αinv, βearly] using hwindow
  calc
    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
        (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          2 * C * (N : ℝ) * (αinv * δ)) * q ^ n := hwindow'
    _ ≤ (2 * C * (K₀ + T * αinv * K) * h ^ p) * Real.exp (Q * T) := by
      calc
        _ ≤ (2 * C * (K₀ + T * αinv * K) * h ^ p) * q ^ n :=
          mul_le_mul_of_nonneg_right hbase (pow_nonneg hqNonneg n)
        _ ≤ (2 * C * (K₀ + T * αinv * K) * h ^ p) * Real.exp (Q * T) :=
          mul_le_mul_of_nonneg_left hpowBound (by positivity)
    _ = (2 * C * (K₀ + T * (αinv * K)) * Real.exp (Q * T)) * h ^ p := by ring

/-- A local residual bounded by `η h` gives a rate-free finite-interval error estimate: convergence follows when both the initial window and `η` tend to zero. -/
theorem lmm_error_window_convergence_bound_of_power_bound {k : ℕ}
    (M : LinearMultistepMethod k) (f : ℝ → ℂ → ℂ) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ) (yExact yNumerical : ℕ → Fin (k + 1) → ℂ)
    (e : ℕ → ℂ)
    (hnumerical : ∀ n, M.SatisfiesStepEquation f h (t n) (yNumerical n))
    (herror : ∀ n j, yExact n j - yNumerical n j = e (n + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 =
      (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (C η L T : ℝ) (N n : ℕ)
    (hC : 0 < C) (hη : 0 ≤ η) (hL : 0 ≤ L) (hT : 0 ≤ T) (hh : 0 < h)
    (hpower : ∀ m,
      ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ m‖ ≤ C)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hdefect : ∀ m, ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ η * h)
    (habsorb : C * h * L *
      (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2)
    (hn : n ≤ N) (hN : (N : ℝ) * h ≤ T) :
    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
      (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
        2 * C * T * (‖(M.alpha (Fin.last k))⁻¹‖ * η)) *
        Real.exp (2 * C * L *
          ((‖(M.alpha (Fin.last k))⁻¹‖ *
              (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
            (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖)) * T) := by
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let C₁ : ℝ := αinv * βearly
  let C₂ : ℝ := αinv * ‖M.beta (Fin.last k)‖
  let δ : ℝ := η * h
  let q : ℝ := 1 + 2 * C * h * L * (C₁ + C₂)
  let Q : ℝ := 2 * C * L * (C₁ + C₂)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, αinv, βearly]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, αinv]; positivity
  have hwindow := lmm_error_window_horizon_bound M f h t yExact yNumerical e
    hnumerical herror iLast hiLast C δ L hC hδ hh.le hL hpower hLip hdefect habsorb N n hn
  have hcoef : 0 ≤ αinv * η := mul_nonneg (norm_nonneg _) hη
  have hstep : (N : ℝ) * (αinv * (η * h)) ≤ T * αinv * η := by
    calc
      (N : ℝ) * (αinv * (η * h)) = (αinv * η) * ((N : ℝ) * h) := by ring
      _ ≤ (αinv * η) * T :=
        mul_le_mul_of_nonneg_left hN hcoef
      _ = T * αinv * η := by ring
  have hbase :
      2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
        2 * C * (N : ℝ) * (αinv * δ) ≤
      2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
        2 * C * T * (αinv * η) := by
    apply add_le_add le_rfl
    calc
      2 * C * (N : ℝ) * (αinv * δ) = (2 * C) * ((N : ℝ) * (αinv * (η * h))) := by simp [δ]; ring
      _ ≤ (2 * C) * (T * αinv * η) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 * C * T * (αinv * η) := by ring
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hqNonneg : 0 ≤ q := by dsimp [q]; positivity
  have hqEq : q = 1 + Q * h := by dsimp [q, Q]; ring
  have hfactor : q ≤ Real.exp (Q * h) := by
    rw [hqEq]
    simpa [add_comm] using Real.add_one_le_exp (Q * h)
  have hhorizon : (n : ℝ) * h ≤ T := by
    calc
      (n : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le
      _ ≤ T := hN
  have hpowExp : q ^ n ≤ Real.exp (Q * ((n : ℝ) * h)) := by
    calc
      q ^ n ≤ (Real.exp (Q * h)) ^ n := pow_le_pow_left₀ hqNonneg hfactor n
      _ = Real.exp (Q * ((n : ℝ) * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpowBound : q ^ n ≤ Real.exp (Q * T) :=
    hpowExp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhorizon hQ))
  have hwindow' :
      ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
        (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          2 * C * (N : ℝ) * (αinv * δ)) * q ^ n := by
    simpa [q, δ, C₁, C₂, αinv, βearly] using hwindow
  calc
    ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
        (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          2 * C * (N : ℝ) * (αinv * δ)) * q ^ n := hwindow'
    _ ≤ (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          2 * C * T * (αinv * η)) * Real.exp (Q * T) := by
      calc
        _ ≤ (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
              2 * C * T * (αinv * η)) * q ^ n :=
          mul_le_mul_of_nonneg_right hbase (pow_nonneg hqNonneg n)
        _ ≤ (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
              2 * C * T * (αinv * η)) * Real.exp (Q * T) :=
          mul_le_mul_of_nonneg_left hpowBound (by positivity)
    _ = (2 * C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          2 * C * T * (αinv * η)) * Real.exp (Q * T) := rfl

/-- The root condition gives a uniform power bound for the cyclic LMM companion. -/
theorem rootCondition_companion_powerBound {k : ℕ}
    (M : LinearMultistepMethod k) (hroot : M.SatisfiesRootCondition) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ n‖ ≤ C := by
  let E := Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ
  let T : E →L[ℂ] E := characteristicCompanionOperator M.alpha M.alpha_last_ne_zero
  let V : ℂ → Submodule ℂ E := fun z => Module.End.maxGenEigenspace
    (characteristicCompanionMap M.alpha M.alpha_last_ne_zero) z
  have hspan : ⨆ z : ℂ, V z = ⊤ := by
    simpa [V, characteristicCompanionMap] using characteristicCompanion_generalizedEigenspaces_span M
  have hbounded : ∀ z : ℂ, V z ≤ powerBoundedVectors T := by
    intro z v hv
    simpa [powerBoundedVectors, V, T, characteristicCompanionMap] using
      rootCondition_companion_generalizedEigenspace_orbitBound M hroot z v
        (by simpa [V, characteristicCompanionMap] using hv)
  simpa [T] using powerNormBound_of_iSup T V hspan hbounded

/-- For a root-stable LMM, sufficiently small nonnegative steps absorb the nonlinear contribution from the final implicit coefficient. -/
theorem rootCondition_smallStepAbsorption {k : ℕ}
    (M : LinearMultistepMethod k) (hroot : M.SatisfiesRootCondition)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C h₀ : ℝ, 0 < C ∧
      (∀ n : ℕ, ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ n‖ ≤ C) ∧
      0 < h₀ ∧ ∀ h : ℝ, h ≤ h₀ →
        C * h * L * (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2 := by
  obtain ⟨C, hC, hpower⟩ := rootCondition_companion_powerBound M hroot
  let C₂ : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖
  let q : ℝ := C * L * C₂
  let h₀ : ℝ := 1 / (2 * (q + 1))
  have hq : 0 ≤ q := by dsimp [q, C₂]; positivity
  have hden : 0 < 2 * (q + 1) := by positivity
  refine ⟨C, h₀, hC, hpower, ?_, ?_⟩
  · dsimp [h₀]
    positivity
  · intro h hh₀
    calc
      C * h * L * (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) = q * h := by
        dsimp [q, C₂]
        ring
      _ ≤ q * h₀ := mul_le_mul_of_nonneg_left hh₀ hq
      _ = q / (2 * (q + 1)) := by dsimp [h₀]; ring
      _ ≤ 1 / 2 := (div_le_iff₀ hden).2 (by nlinarith [hq])

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A Lipschitz LMM error recurrence on a finite-dimensional real state is controlled by the
coordinatewise complex dual windows. The norm-equivalence constants account for coupled vector
right-hand sides; no coordinatewise decoupling of `f` is assumed. -/
theorem lmm_error_window_real_finiteDimensional_horizon_bound {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → E) (e : ℕ → E)
     (N : ℕ)
     (hnumerical : ∀ m, m < N → M.SatisfiesStepEquation f h (t m) (yNumerical m))
    (herror : ∀ m j, yExact m j - yNumerical m j = e (m + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 = (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (C δ L : ℝ) (hC : 0 < C) (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hpower : ∀ m : ℕ, ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ m‖ ≤ C)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
     (hdefect : ∀ m, m < N → ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ δ)
    (habsorb : C * h *
      (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
        ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
      (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2)
     (n : ℕ) (hn : n + 1 ≤ N) :
    ‖e (n + k)‖ ≤
      ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖ *
        (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * (N : ℝ) * (‖(M.alpha (Fin.last k))⁻¹‖ *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * δ)) *
        (1 + 2 * C * h *
          (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
          ((‖(M.alpha (Fin.last k))⁻¹‖ * (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
            (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖))) ^ (n + 1) := by
  let ξ := finiteDimensionalRealCoordinateEquiv (E := E)
  let d := Module.finrank ℝ E
  let B : ℝ := ‖ξ.toContinuousLinearMap‖
  let BInv : ℝ := ‖ξ.symm.toContinuousLinearMap‖
  let Lcoord : ℝ := B * L * BInv
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let βlast : ℝ := ‖M.beta (Fin.last k)‖
  let C₁ : ℝ := αinv * βearly
  let C₂ : ℝ := αinv * βlast
  let D : ℝ := αinv * B * δ
  let V := Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ
  let F := V →L[ℂ] ℂ
  let W := Fin d → F
  let A : V →L[ℂ] V := characteristicCompanionOperator M.alpha M.alpha_last_ne_zero
  let Tdual : F →L[ℂ] F := dualPrecomp A
  let T : W →L[ℂ] W := ContinuousLinearMap.piMap (fun _ : Fin d => Tdual)
  let coord : Fin d → E →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.proj q).comp ξ.toContinuousLinearMap
  let eCoord : Fin d → ℕ → ℂ := fun q m => (coord q (e m) : ℂ)
  let tau : Fin d → ℕ → ℂ := fun q m =>
    (coord q (M.normalizedStepForcingVector f h t yExact yNumerical m) : ℂ)
  let u : ℕ → W := fun m => finiteDimensionalRealCoordinateErrorWindow M e m
  let r : ℕ → W := fun m => fun q => tau q m • ContinuousLinearMap.proj iLast
  have hprojCoord (q : Fin d) : ‖(ContinuousLinearMap.proj q : (Fin d → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    calc
      ‖x q‖ ≤ ‖x‖ := norm_le_pi_norm x q
      _ = 1 * ‖x‖ := by ring
  have hcoordMapNorm (q : Fin d) : ‖coord q‖ ≤ B := by
    dsimp [coord, B]
    calc
      ‖(ContinuousLinearMap.proj q).comp ξ.toContinuousLinearMap‖ ≤
          ‖(ContinuousLinearMap.proj q : (Fin d → ℝ) →L[ℝ] ℝ)‖ * ‖ξ.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖ξ.toContinuousLinearMap‖ :=
            mul_le_mul_of_nonneg_right (hprojCoord q) (norm_nonneg _)
      _ = ‖ξ.toContinuousLinearMap‖ := by ring
  have hcoordNorm (q : Fin d) (x : E) : ‖coord q x‖ ≤ B * ‖x‖ := by
    calc
      ‖coord q x‖ ≤ ‖coord q‖ * ‖x‖ := (coord q).le_opNorm x
      _ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (hcoordMapNorm q) (norm_nonneg _)
  have hcoordLip (q : Fin d) (s : ℝ) (x y : E) :
      ‖coord q (f s x - f s y)‖ ≤ B * L * ‖x - y‖ := by
    calc
      ‖coord q (f s x - f s y)‖ ≤ B * ‖f s x - f s y‖ := hcoordNorm q _
      _ ≤ B * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLip s x y) (norm_nonneg _)
      _ = B * L * ‖x - y‖ := by ring
  have hcoordResidual (m : ℕ) (q : Fin d) (hm : m < N) :
      ‖coord q (M.StepEquationResidual f h (t m) (yExact m))‖ ≤ B * δ := by
    calc
      ‖coord q (M.StepEquationResidual f h (t m) (yExact m))‖ ≤
          ‖coord q‖ * ‖M.StepEquationResidual f h (t m) (yExact m)‖ := (coord q).le_opNorm _
      _ ≤ B * ‖M.StepEquationResidual f h (t m) (yExact m)‖ :=
          mul_le_mul_of_nonneg_right (hcoordMapNorm q) (norm_nonneg _)
      _ ≤ B * δ := mul_le_mul_of_nonneg_left (hdefect m hm) (norm_nonneg _)
  have hA : ∀ m : ℕ, ‖A ^ m‖ ≤ C := by
    intro m
    simpa [A] using hpower m
  have hTdual : ∀ m : ℕ, ‖Tdual ^ m‖ ≤ C := by
    intro m
    simpa [Tdual] using dualPrecomp_powerBound A C (le_of_lt hC) hA m
  have hpowCoord : ∀ m (v : W) (q : Fin d), (T ^ m) v q = (Tdual ^ m) (v q) := by
    intro m
    induction m with
    | zero =>
        intro v q
        simp [T]
    | succ m ih =>
        intro v q
        calc
          (T ^ (m + 1)) v q = (T ^ m) (T v) q := by rw [pow_succ, mul_apply_eq_comp]
          _ = (Tdual ^ m) (Tdual (v q)) := by
            rw [ih (T v) q]
            congr 1
          _ = (Tdual ^ (m + 1)) (v q) := by rw [pow_succ, mul_apply_eq_comp]
  have hT : ∀ m : ℕ, ‖T ^ m‖ ≤ C := by
    intro m
    apply ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hC)
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hC) (norm_nonneg _))).2
    intro q
    rw [hpowCoord m v q]
    calc
      ‖(Tdual ^ m) (v q)‖ ≤ ‖Tdual ^ m‖ * ‖v q‖ := (Tdual ^ m).le_opNorm _
      _ ≤ C * ‖v‖ := mul_le_mul (hTdual m) (norm_le_pi_norm v q) (norm_nonneg _) (le_of_lt hC)
  have hscalar (q : Fin d) : ∀ m, m < N → eCoord q (m + k) =
      -∑ j : Fin k, ((M.alpha (Fin.castSucc j) : ℂ) / (M.alpha (Fin.last k) : ℂ)) •
        eCoord q (m + j.val) + tau q m := by
    intro m hm
    have hrec := normalizedErrorSequence_recurrence_vector_step M f h t yExact yNumerical e
      m (hnumerical m hm) herror
    have hcoordrec : coord q (e (m + k)) =
        -∑ j : Fin k, M.normalizedAlphaCoefficient j * coord q (e (m + j.val)) +
          coord q (M.normalizedStepForcingVector f h t yExact yNumerical m) := by
      simpa [map_neg, map_sum, map_smul, smul_eq_mul] using congrArg (coord q) hrec
    have hcomplex := congrArg (fun z : ℝ => (z : ℂ)) hcoordrec
    simpa [eCoord, tau, normalizedAlphaCoefficient, Complex.ofReal_sum,
      Complex.ofReal_neg, div_eq_mul_inv] using hcomplex
  have hstate : ∀ m, m < N → u (m + 1) = T (u m) + r m := by
    intro m hm
    apply _root_.funext
    intro q
    change characteristicDualWindow M.alpha M.alpha_last_ne_zero (eCoord q) (m + 1) =
      dualPrecomp (characteristicCompanionOperator M.alpha M.alpha_last_ne_zero)
        (characteristicDualWindow M.alpha M.alpha_last_ne_zero (eCoord q) m) +
          tau q m • ContinuousLinearMap.proj iLast
    rw [dualPrecomp_apply]
    exact characteristicDualWindow_forced_step M.alpha M.alpha_last_ne_zero
      (eCoord q) (tau q) iLast hiLast m (hscalar q m hm)
  have hvectorWindow (m : ℕ) (i : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim) :
      ‖e (m + i.val)‖ ≤ BInv * ‖u m‖ := by
    have h := finiteDimensionalRealCoordinateErrorWindow_controls_error M e m i
    simpa [u] using h
  have hblockLower (m : ℕ) (i : Fin k) :
      ‖yExact m (Fin.castSucc i) - yNumerical m (Fin.castSucc i)‖ ≤ BInv * ‖u m‖ := by
    rw [herror m (Fin.castSucc i)]
    simpa using hvectorWindow m (Fin.cast (characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero).symm i)
  have hblockLast (m : ℕ) :
      ‖yExact m (Fin.last k) - yNumerical m (Fin.last k)‖ ≤ BInv * ‖u (m + 1)‖ := by
    rw [herror m (Fin.last k)]
    simp only [Fin.last]
    have htime : m + k = (m + 1) + iLast.val := by
      have hdim := characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero
      omega
    rw [htime]
    exact hvectorWindow (m + 1) iLast
  have hterm (m : ℕ) (q : Fin d) (j : Fin (k + 1)) :
      ‖M.beta j • coord q (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))‖ ≤
        ‖M.beta j‖ * B * L * ‖yExact m j - yNumerical m j‖ := by
    rw [norm_smul]
    calc
      ‖M.beta j‖ * ‖coord q (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))‖ ≤
          ‖M.beta j‖ * (B * L * ‖yExact m j - yNumerical m j‖) :=
            mul_le_mul_of_nonneg_left (hcoordLip q (t m j) (yExact m j) (yNumerical m j)) (norm_nonneg _)
      _ = ‖M.beta j‖ * B * L * ‖yExact m j - yNumerical m j‖ := by ring
  have hsumTerms (m : ℕ) (q : Fin d) :
      ‖coord q (∑ j : Fin (k + 1), M.beta j •
        (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ ≤
        ∑ j : Fin (k + 1), ‖M.beta j‖ * B * L * ‖yExact m j - yNumerical m j‖ := by
    calc
      ‖coord q (∑ j : Fin (k + 1), M.beta j •
          (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ =
          ‖∑ j : Fin (k + 1), M.beta j •
            coord q (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))‖ := by
              simp [coord, map_sum, map_smul]
      _ ≤ ∑ j : Fin (k + 1), ‖M.beta j •
          coord q (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (k + 1), ‖M.beta j‖ * B * L * ‖yExact m j - yNumerical m j‖ :=
          Finset.sum_le_sum fun j hj => hterm m q j
  have hweighted (m : ℕ) :
      ∑ j : Fin (k + 1), ‖M.beta j‖ * B * L * ‖yExact m j - yNumerical m j‖ ≤
        B * L * BInv * (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖) := by
    rw [Fin.sum_univ_castSucc]
    have hfactorOld :
        (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * B * L * (BInv * ‖u m‖)) =
          B * L * BInv * (βearly * ‖u m‖) := by
      calc
        _ = ∑ i : Fin k, (B * L * BInv * ‖u m‖) * ‖M.beta (Fin.castSucc i)‖ := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (B * L * BInv * ‖u m‖) * ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ := by
          rw [Finset.mul_sum]
        _ = B * L * BInv * (βearly * ‖u m‖) := by dsimp [βearly]; ring
    calc
      (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * B * L *
          ‖yExact m (Fin.castSucc i) - yNumerical m (Fin.castSucc i)‖) +
          ‖M.beta (Fin.last k)‖ * B * L * ‖yExact m (Fin.last k) - yNumerical m (Fin.last k)‖ ≤
        (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖ * B * L * (BInv * ‖u m‖)) +
          ‖M.beta (Fin.last k)‖ * B * L * (BInv * ‖u (m + 1)‖) := by
          apply add_le_add
          · apply Finset.sum_le_sum
            intro i hi
            calc
              ‖M.beta (Fin.castSucc i)‖ * B * L *
                  ‖yExact m (Fin.castSucc i) - yNumerical m (Fin.castSucc i)‖ =
                (‖M.beta (Fin.castSucc i)‖ * B * L) *
                  ‖yExact m (Fin.castSucc i) - yNumerical m (Fin.castSucc i)‖ := by ring
              _ ≤ (‖M.beta (Fin.castSucc i)‖ * B * L) * (BInv * ‖u m‖) :=
                mul_le_mul_of_nonneg_left (hblockLower m i) (by positivity)
              _ = ‖M.beta (Fin.castSucc i)‖ * B * L * (BInv * ‖u m‖) := by ring
          · calc
              ‖M.beta (Fin.last k)‖ * B * L * ‖yExact m (Fin.last k) - yNumerical m (Fin.last k)‖ =
                (‖M.beta (Fin.last k)‖ * B * L) *
                  ‖yExact m (Fin.last k) - yNumerical m (Fin.last k)‖ := by ring
              _ ≤ (‖M.beta (Fin.last k)‖ * B * L) * (BInv * ‖u (m + 1)‖) :=
                mul_le_mul_of_nonneg_left (hblockLast m) (by positivity)
              _ = ‖M.beta (Fin.last k)‖ * B * L * (BInv * ‖u (m + 1)‖) := by ring
      _ = B * L * BInv * (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖) := by
        rw [hfactorOld]
        dsimp [βlast]
        ring
  have hsumCoord (m : ℕ) (q : Fin d) :
      ‖coord q (∑ j : Fin (k + 1), M.beta j •
        (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ ≤
        B * L * BInv * (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖) := by
    exact (hsumTerms m q).trans (hweighted m)
  have hinside (m : ℕ) (q : Fin d) (hm : m < N) :
      ‖coord q (M.StepEquationResidual f h (t m) (yExact m) +
        h • ∑ j : Fin (k + 1), M.beta j •
          (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ ≤
        B * δ + h * (B * L * BInv) *
          (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖) := by
    have hmap : coord q (M.StepEquationResidual f h (t m) (yExact m) +
        h • ∑ j : Fin (k + 1), M.beta j •
          (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))) =
        coord q (M.StepEquationResidual f h (t m) (yExact m)) +
          h • coord q (∑ j : Fin (k + 1), M.beta j •
            (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))) := by
      simp [map_add, map_smul]
    rw [hmap]
    calc
      ‖coord q (M.StepEquationResidual f h (t m) (yExact m)) +
          h • coord q (∑ j : Fin (k + 1), M.beta j •
            (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ ≤
        ‖coord q (M.StepEquationResidual f h (t m) (yExact m))‖ +
          ‖h • coord q (∑ j : Fin (k + 1), M.beta j •
            (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ := norm_add_le _ _
      _ ≤ B * δ + h * ‖coord q (∑ j : Fin (k + 1), M.beta j •
            (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ := by
            rw [norm_smul]
            have hnorm : ‖(h : ℝ)‖ = h := by rw [Real.norm_eq_abs, abs_of_nonneg hh]
            rw [hnorm]
            exact add_le_add (hcoordResidual m q hm) le_rfl
      _ ≤ B * δ + h * (B * L * BInv) *
            (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖) := by
            apply add_le_add le_rfl
            calc
              h * ‖coord q (∑ j : Fin (k + 1), M.beta j •
                  (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ ≤
                h * (B * L * BInv * (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖)) :=
                  mul_le_mul_of_nonneg_left (hsumCoord m q) hh
              _ = h * (B * L * BInv) *
                  (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖) := by ring
  have hforceCoord (m : ℕ) (q : Fin d) (hm : m < N) :
      ‖tau q m‖ ≤ D + h * Lcoord * (C₁ * ‖u m‖ + C₂ * ‖u (m + 1)‖) := by
    have hrepr : tau q m =
        (((M.alpha (Fin.last k))⁻¹ : ℝ) : ℂ) *
          (coord q (M.StepEquationResidual f h (t m) (yExact m) +
            h • ∑ j : Fin (k + 1), M.beta j •
              (f (t m j) (yExact m j) - f (t m j) (yNumerical m j))) : ℂ) := by
      simp [tau, normalizedStepForcingVector, coord, map_smul, smul_eq_mul]
      ring
    have hnormAlpha : ‖(((M.alpha (Fin.last k))⁻¹ : ℝ) : ℂ)‖ = αinv := by
      simp [αinv, Complex.norm_real, Real.norm_eq_abs]
    have hnormOfReal (x : ℝ) : ‖(x : ℂ)‖ = ‖x‖ := by
      simp [Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖tau q m‖ = αinv *
          ‖coord q (M.StepEquationResidual f h (t m) (yExact m) +
            h • ∑ j : Fin (k + 1), M.beta j •
              (f (t m j) (yExact m j) - f (t m j) (yNumerical m j)))‖ := by
            rw [hrepr, norm_mul, hnormAlpha, hnormOfReal]
      _ ≤ αinv * (B * δ + h * (B * L * BInv) *
            (βearly * ‖u m‖ + βlast * ‖u (m + 1)‖)) :=
          mul_le_mul_of_nonneg_left (hinside m q hm) (norm_nonneg _)
      _ = D + h * Lcoord * (C₁ * ‖u m‖ + C₂ * ‖u (m + 1)‖) := by
          dsimp [D, Lcoord, C₁, C₂, αinv, βearly, βlast]
          ring
  have hprojLast : ‖(ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    calc
      ‖x iLast‖ ≤ ‖x‖ := norm_le_pi_norm x iLast
      _ = 1 * ‖x‖ := by ring
  have hforce : ∀ m, m < N → ‖r m‖ ≤ D + h * Lcoord * (C₁ * ‖u m‖ + C₂ * ‖u (m + 1)‖) := by
    intro m hm
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro q
    change ‖tau q m • (ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤ _
    calc
      ‖tau q m • (ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤ ‖tau q m‖ := by
        rw [norm_smul]
        calc
          ‖tau q m‖ * ‖(ContinuousLinearMap.proj iLast : V →L[ℂ] ℂ)‖ ≤ ‖tau q m‖ * 1 :=
            mul_le_mul_of_nonneg_left hprojLast (norm_nonneg _)
          _ = ‖tau q m‖ := by ring
      _ ≤ D + h * Lcoord * (C₁ * ‖u m‖ + C₂ * ‖u (m + 1)‖) := hforceCoord m q hm
  have hD : 0 ≤ D := by dsimp [D, αinv, B]; positivity
  have hLcoord : 0 ≤ Lcoord := by dsimp [Lcoord, B, BInv]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, αinv, βearly]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, αinv, βlast]; positivity
  have hTabsorbed : C * h * Lcoord * C₂ ≤ 1 / 2 := by
    simpa [Lcoord, C₂, αinv, βlast, B, BInv, ξ] using habsorb
  have hbound := forced_recurrence_implicit_horizon_bound T u r C D h Lcoord C₁ C₂
    hC hh hLcoord hD hC₁ hC₂ hT N hstate hforce hTabsorbed (n + 1) hn
  have htime : n + k = (n + 1) + iLast.val := by
    have hdim := characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero
    omega
  have hfinal : ‖e (n + k)‖ ≤ BInv * ‖u (n + 1)‖ := by
    rw [htime]
    have h := finiteDimensionalRealCoordinateErrorWindow_controls_error M e (n + 1) iLast
    simpa [u] using h
  calc
    ‖e (n + k)‖ ≤ BInv * ‖u (n + 1)‖ := hfinal
    _ ≤ BInv * ((2 * C * ‖u 0‖ + 2 * C * (N : ℝ) * D) *
          (1 + 2 * C * h * Lcoord * (C₁ + C₂)) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖ *
          (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
            2 * C * (N : ℝ) * (‖(M.alpha (Fin.last k))⁻¹‖ *
              ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * δ)) *
          (1 + 2 * C * h *
            (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
              ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
            ((‖(M.alpha (Fin.last k))⁻¹‖ * (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
              (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖))) ^ (n + 1) := by
              simp [u, D, Lcoord, C₁, C₂, αinv, βearly, βlast, B, BInv, ξ] <;> ring
/-- The localized real-vector LMM estimate has a mesh-independent exponential bound on a fixed horizon. -/
theorem lmm_error_window_real_finiteDimensional_exponential_horizon_bound {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → E) (e : ℕ → E)
    (N n : ℕ) (C η L S : ℝ)
    (hnumerical : ∀ m, m < N → M.SatisfiesStepEquation f h (t m) (yNumerical m))
    (herror : ∀ m j, yExact m j - yNumerical m j = e (m + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 = (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hC : 0 < C) (hη : 0 ≤ η) (hL : 0 ≤ L) (hS : 0 ≤ S) (hh : 0 < h)
    (hpower : ∀ m : ℕ, ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ m‖ ≤ C)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hdefect : ∀ m, m < N → ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ η * h)
    (habsorb : C * h *
      (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
        ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
      (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2)
    (hn : n + 1 ≤ N) (hN : (N : ℝ) * h ≤ S) :
    ‖e (n + k)‖ ≤
      ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖ *
        (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * S * (‖(M.alpha (Fin.last k))⁻¹‖ *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * η)) *
        Real.exp (2 * C *
          (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
          ((‖(M.alpha (Fin.last k))⁻¹‖ *
              (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
            (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖)) * S) := by
  let ξ := finiteDimensionalRealCoordinateEquiv (E := E)
  let B : ℝ := ‖ξ.toContinuousLinearMap‖
  let BInv : ℝ := ‖ξ.symm.toContinuousLinearMap‖
  let Lcoord : ℝ := B * L * BInv
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let βlast : ℝ := ‖M.beta (Fin.last k)‖
  let C₁ : ℝ := αinv * βearly
  let C₂ : ℝ := αinv * βlast
  let δ : ℝ := η * h
  let Q : ℝ := 2 * C * Lcoord * (C₁ + C₂)
  let q : ℝ := 1 + 2 * C * h * Lcoord * (C₁ + C₂)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have habsorb' : C * h * Lcoord * C₂ ≤ 1 / 2 := by
    simpa [Lcoord, C₂, αinv, βlast, B, BInv, ξ] using habsorb
  have hbound := lmm_error_window_real_finiteDimensional_horizon_bound M f h t
    yExact yNumerical e N hnumerical herror iLast hiLast C δ L hC hδ hh.le hL
    hpower hLip (fun m hm => by simpa [δ] using hdefect m hm) habsorb' n
    (by omega)
  have hcoef : 0 ≤ αinv * B * η := by dsimp [αinv, B]; positivity
  have hstep : (N : ℝ) * (αinv * B * (η * h)) ≤ S * (αinv * B * η) := by
    calc
      (N : ℝ) * (αinv * B * (η * h)) = (αinv * B * η) * ((N : ℝ) * h) := by ring
      _ ≤ (αinv * B * η) * S := mul_le_mul_of_nonneg_left hN hcoef
      _ = S * (αinv * B * η) := by ring
  have hbaseInner :
      2 * C * (N : ℝ) * (αinv * B * (η * h)) ≤ 2 * C * S * (αinv * B * η) := by
    calc
      2 * C * (N : ℝ) * (αinv * B * (η * h)) = (2 * C) * ((N : ℝ) * (αinv * B * (η * h))) := by ring
      _ ≤ (2 * C) * (S * (αinv * B * η)) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 * C * S * (αinv * B * η) := by ring
  have hbase :
      BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
        2 * C * (N : ℝ) * (αinv * B * (η * h))) ≤
      BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
        2 * C * S * (αinv * B * η)) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hbaseInner) (norm_nonneg _)
  have hQ : 0 ≤ Q := by dsimp [Q, Lcoord, C₁, C₂, αinv, βearly, βlast, B, BInv, ξ]; positivity
  have hqNonneg : 0 ≤ q := by dsimp [q, Lcoord, C₁, C₂, αinv, βearly, βlast, B, BInv, ξ]; positivity
  have hqEq : q = 1 + Q * h := by dsimp [q, Q]; ring
  have hfactor : q ≤ Real.exp (Q * h) := by
    rw [hqEq]
    simpa [add_comm] using Real.add_one_le_exp (Q * h)
  have hnh : (((n + 1 : ℕ) : ℝ) * h) ≤ S := by
    calc
      (((n + 1 : ℕ) : ℝ) * h) ≤ (N : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh.le
      _ ≤ S := hN
  have hpowExp : q ^ (n + 1) ≤ Real.exp (Q * (((n + 1 : ℕ) : ℝ) * h)) := by
    calc
      q ^ (n + 1) ≤ (Real.exp (Q * h)) ^ (n + 1) := pow_le_pow_left₀ hqNonneg hfactor _
      _ = Real.exp (Q * (((n + 1 : ℕ) : ℝ) * h)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hpowBound : q ^ (n + 1) ≤ Real.exp (Q * S) :=
    hpowExp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnh hQ))
  have hwindow' :
      ‖e (n + k)‖ ≤
        (BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * (N : ℝ) * (αinv * B * (η * h)))) * q ^ (n + 1) := by
    simpa [q, δ, Lcoord, C₁, C₂, αinv, βearly, βlast, B, BInv, ξ] using hbound
  calc
    ‖e (n + k)‖ ≤
        (BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * (N : ℝ) * (αinv * B * (η * h)))) * q ^ (n + 1) := hwindow'
    _ ≤ (BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * S * (αinv * B * η))) * q ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hbase (pow_nonneg hqNonneg _)
    _ ≤ (BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * S * (αinv * B * η))) * Real.exp (Q * S) :=
      mul_le_mul_of_nonneg_left hpowBound (by positivity)
    _ = ‖ξ.symm.toContinuousLinearMap‖ *
          (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
            2 * C * S * (‖(M.alpha (Fin.last k))⁻¹‖ *
              ‖ξ.toContinuousLinearMap‖ * η)) *
          Real.exp (2 * C *
            (‖ξ.toContinuousLinearMap‖ * L * ‖ξ.symm.toContinuousLinearMap‖) *
            ((‖(M.alpha (Fin.last k))⁻¹‖ *
                (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
              (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖)) * S) := by
              simp [Q, Lcoord, C₁, C₂, αinv, βearly, βlast, B, BInv, ξ] <;> ring
/-- Order-`p + 1` exact-step defects and order-`p` initial errors yield a vector-valued order-`p` bound on a fixed discrete horizon. -/
theorem lmm_error_window_real_finiteDimensional_order_horizon_bound {k : ℕ}
    (M : LinearMultistepMethod k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (h : ℝ)
    (t : ℕ → Fin (k + 1) → ℝ)
    (yExact yNumerical : ℕ → Fin (k + 1) → E) (e : ℕ → E)
    (N n p : ℕ) (C K K₀ L S : ℝ)
    (hnumerical : ∀ m, m < N → M.SatisfiesStepEquation f h (t m) (yNumerical m))
    (herror : ∀ m j, yExact m j - yNumerical m j = e (m + j.val))
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 = (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hC : 0 < C) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hL : 0 ≤ L) (hS : 0 ≤ S) (hh : 0 < h)
    (hpower : ∀ m : ℕ, ‖(characteristicCompanionOperator M.alpha M.alpha_last_ne_zero) ^ m‖ ≤ C)
    (hLip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hdefect : ∀ m, m < N → ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ K * h ^ (p + 1))
    (hstart : ∀ j : Fin k, ‖e j.val‖ ≤ K₀ * h ^ p)
    (habsorb : C * h *
      (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
        ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
      (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖) ≤ 1 / 2)
    (hn : n + 1 ≤ N) (hN : (N : ℝ) * h ≤ S) :
    ‖e (n + k)‖ ≤
      (‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖ *
        (2 * C * ((k : ℝ) *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * K₀ +
          S * (‖(M.alpha (Fin.last k))⁻¹‖ *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * K))) *
        Real.exp (2 * C *
          (‖(finiteDimensionalRealCoordinateEquiv (E := E)).toContinuousLinearMap‖ * L *
            ‖(finiteDimensionalRealCoordinateEquiv (E := E)).symm.toContinuousLinearMap‖) *
          ((‖(M.alpha (Fin.last k))⁻¹‖ *
              (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
            (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖)) * S)) * h ^ p := by
  let ξ := finiteDimensionalRealCoordinateEquiv (E := E)
  let B : ℝ := ‖ξ.toContinuousLinearMap‖
  let BInv : ℝ := ‖ξ.symm.toContinuousLinearMap‖
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let βlast : ℝ := ‖M.beta (Fin.last k)‖
  let Lcoord : ℝ := B * L * BInv
  let η : ℝ := K * h ^ p
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hpow : 0 ≤ h ^ p := pow_nonneg hh.le p
  have hstartWindow := finiteDimensionalRealCoordinateErrorWindow_norm_le_of_startError
    M e (K₀ * h ^ p) (mul_nonneg hK₀ hpow) hstart
  have hdefect' : ∀ m, m < N →
      ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ η * h := by
    intro m hm
    calc
      ‖M.StepEquationResidual f h (t m) (yExact m)‖ ≤ K * h ^ (p + 1) := hdefect m hm
      _ = (K * h ^ p) * h := by rw [pow_succ]; ring
      _ = η * h := by rfl
  have hwindow := lmm_error_window_real_finiteDimensional_exponential_horizon_bound
    M f h t yExact yNumerical e N n C η L S hnumerical herror iLast hiLast
    hC hη hL hS hh hpower hLip hdefect' habsorb hn hN
  have hwindow' : ‖e (n + k)‖ ≤
      BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
        2 * C * S * (αinv * B * (K * h ^ p))) *
        Real.exp (2 * C * (B * L * BInv) *
          ((αinv * βearly) + (αinv * βlast)) * S) := by
    simpa [B, BInv, ξ, αinv, βearly, βlast, Lcoord, η] using hwindow
  have hinner :
      2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
        2 * C * S * (αinv * B * (K * h ^ p)) ≤
      2 * C * ((k : ℝ) * B * K₀ + S * (αinv * B * K)) * h ^ p := by
    have hstartScaled : 2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ ≤
        2 * C * ((k : ℝ) * B * (K₀ * h ^ p)) :=
      mul_le_mul_of_nonneg_left hstartWindow (by positivity)
    calc
      _ = 2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
            2 * C * (S * (αinv * B * (K * h ^ p))) := by congr 1 <;> ring
      _ ≤ 2 * C * (((k : ℝ) * B * (K₀ * h ^ p)) + S * (αinv * B * (K * h ^ p))) := by
        rw [mul_add]
        exact add_le_add hstartScaled le_rfl
      _ = 2 * C * ((k : ℝ) * B * K₀ + S * (αinv * B * K)) * h ^ p := by ring
  calc
    ‖e (n + k)‖ ≤
        BInv * (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
          2 * C * S * (αinv * B * (K * h ^ p))) *
          Real.exp (2 * C * (B * L * BInv) *
            ((αinv * βearly) + (αinv * βlast)) * S) := hwindow'
    _ ≤ BInv * (2 * C * ((k : ℝ) * B * K₀ + S * (αinv * B * K)) * h ^ p) *
          Real.exp (2 * C * (B * L * BInv) *
            ((αinv * βearly) + (αinv * βlast)) * S) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
    _ = (‖ξ.symm.toContinuousLinearMap‖ *
          (2 * C * ((k : ℝ) * ‖ξ.toContinuousLinearMap‖ * K₀ +
            S * (‖(M.alpha (Fin.last k))⁻¹‖ * ‖ξ.toContinuousLinearMap‖ * K))) *
          Real.exp (2 * C *
            (‖ξ.toContinuousLinearMap‖ * L * ‖ξ.symm.toContinuousLinearMap‖) *
            ((‖(M.alpha (Fin.last k))⁻¹‖ *
                (∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖)) +
              (‖(M.alpha (Fin.last k))⁻¹‖ * ‖M.beta (Fin.last k)‖)) * S)) * h ^ p := by
                simp [B, BInv, ξ, αinv, βearly, βlast] <;> ring
/-- Root stability gives convergence on every fixed interval from merely convergent starts, for a smooth finite-dimensional IVP with a locally uniform state-Lipschitz bound. -/
theorem rootCondition_lmmConvergesOnFixedInterval {k : ℕ}
    (M : LinearMultistepMethod k) (hconsistent : M.IsConsistent)
    (hroot : M.SatisfiesRootCondition)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (yExact : ℝ → E) (t₀ T : ℝ)
    (ht₀T : t₀ ≤ T) (hsmooth : IsSmoothSolution f yExact t₀ T)
    (hLipOn : UniformlyLipschitzInStateOn f t₀ T) :
    M.LMMConvergesOnFixedInterval f yExact t₀ T := by
  have hk : 0 < k := by
    by_contra hk'
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk'
    subst k
    have hAlpha0 := (isConsistent_iff_momentConditions M).mp hconsistent |>.1
    have hzero : M.alpha (Fin.last 0) = 0 := by
      simpa using hAlpha0
    exact M.alpha_last_ne_zero hzero
  have hdim : (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim = k :=
    characteristicPowerBasis_dim M.alpha M.alpha_last_ne_zero
  let iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim :=
    ⟨k - 1, by
      have hklt : k - 1 < k := Nat.sub_lt hk (by omega)
      exact lt_of_lt_of_eq hklt hdim.symm⟩
  have hiLast : iLast.val + 1 = (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim := by
    dsimp [iLast]
    calc
      k - 1 + 1 = k := by omega
      _ = (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim := hdim.symm
  obtain ⟨C, hC, hpower⟩ := rootCondition_companion_powerBound M hroot
  obtain ⟨L, hL, hLip⟩ :=
    uniformlyLipschitzInState_clampRHSOnIcc f t₀ T ht₀T hLipOn
  let ξ := finiteDimensionalRealCoordinateEquiv (E := E)
  let B : ℝ := ‖ξ.toContinuousLinearMap‖
  let BInv : ℝ := ‖ξ.symm.toContinuousLinearMap‖
  let αinv : ℝ := ‖(M.alpha (Fin.last k))⁻¹‖
  let βearly : ℝ := ∑ i : Fin k, ‖M.beta (Fin.castSucc i)‖
  let βlast : ℝ := ‖M.beta (Fin.last k)‖
  let Lcoord : ℝ := B * L * BInv
  let Q : ℝ := 2 * C * Lcoord * (αinv * βearly + αinv * βlast)
  let duration : ℝ := T - t₀ + 1
  let D : ℝ := BInv * (2 * C) * Real.exp (Q * duration)
  let Kstart : ℝ := D * (k : ℝ) * B
  let Kdefect : ℝ := D * duration * αinv * B
  have hB : 0 ≤ B := by dsimp [B, ξ]; positivity
  have hBInv : 0 ≤ BInv := by dsimp [BInv, ξ]; positivity
  have hαinv : 0 ≤ αinv := by dsimp [αinv]; positivity
  have hβearly : 0 ≤ βearly := by dsimp [βearly]; positivity
  have hβlast : 0 ≤ βlast := by dsimp [βlast]; positivity
  have hLcoord : 0 ≤ Lcoord := by dsimp [Lcoord]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hduration : 0 ≤ duration := by dsimp [duration]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hKstart : 0 ≤ Kstart := by dsimp [Kstart]; positivity
  have hKdefect : 0 ≤ Kdefect := by dsimp [Kdefect]; positivity
  intro h yNumerical hhpos hhl hsteps hstart
  intro ε hε
  let η : ℝ := ε / (4 * (Kdefect + 1))
  let startTol : ℝ := ε / (4 * (Kstart + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hstartTol : 0 < startTol := by dsimp [startTol]; positivity
  have hstartTol_lt : startTol < ε := by
    dsimp [startTol]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [hε, hKstart]
  have frac_bound (x : ℝ) (hx : 0 ≤ x) : x / (4 * (x + 1)) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hstartSmall : Kstart * startTol ≤ ε / 4 := by
    dsimp [startTol]
    calc
      Kstart * (ε / (4 * (Kstart + 1))) = ε * (Kstart / (4 * (Kstart + 1))) := by ring
      _ ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left (frac_bound Kstart hKstart) (le_of_lt hε)
      _ = ε / 4 := by ring
  have hdefectSmall : Kdefect * η ≤ ε / 4 := by
    dsimp [η]
    calc
      Kdefect * (ε / (4 * (Kdefect + 1))) = ε * (Kdefect / (4 * (Kdefect + 1))) := by ring
      _ ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left (frac_bound Kdefect hKdefect) (le_of_lt hε)
      _ = ε / 4 := by ring
  have hResidualSmooth : IsSmoothSolution (clampRHSOnIcc f t₀ T) yExact t₀ T :=
    isSmoothSolution_clampRHSOnIcc f yExact t₀ T hsmooth
  obtain ⟨hResidual₀, hhResidual₀, hResidual⟩ :=
    consistentStepResidual_smoothUniform M hconsistent (clampRHSOnIcc f t₀ T)
      yExact t₀ T η ht₀T hResidualSmooth hη
  let κ : ℝ := C * Lcoord * (αinv * βlast)
  let hThreshold : ℝ := 1 / (2 * (κ + 1))
  let ρ : ℝ := min hResidual₀ (min 1 hThreshold)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hThresholdPos : 0 < hThreshold := by dsimp [hThreshold]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; exact lt_min hhResidual₀ (lt_min zero_lt_one hThresholdPos)
  have hstepEvent : ∀ᶠ m : ℕ in atTop, ∀ n,
      t₀ + ((n + k : ℕ) : ℝ) * h m ≤ T →
        M.SatisfiesStepEquation f (h m)
          (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
          (fun j => yNumerical m (n + j.val)) := by
    simpa [SatisfiesLMMGridStepsEventually] using hsteps
  obtain ⟨mStart, hStart⟩ := hstart startTol hstartTol
  have hstartEvent : ∀ᶠ m : ℕ in atTop, ∀ j : Fin k,
      ‖yNumerical m j.val - yExact (t₀ + (j.val : ℝ) * h m)‖ < startTol :=
    Filter.eventually_atTop.2 ⟨mStart, hStart⟩
  obtain ⟨mSmall, hSmall⟩ := Metric.tendsto_atTop.mp hhl ρ hρ
  have hsmallEvent : ∀ᶠ m : ℕ in atTop, h m < ρ := by
    refine Filter.eventually_atTop.2 ⟨mSmall, fun m hm => ?_⟩
    have hdist := hSmall m hm
    simpa [Real.dist_eq, abs_of_pos (hhpos m)] using hdist
  have hAll : ∀ᶠ m : ℕ in atTop,
      (∀ n, t₀ + ((n + k : ℕ) : ℝ) * h m ≤ T →
        M.SatisfiesStepEquation f (h m)
          (fun j => t₀ + ((n + j.val : ℕ) : ℝ) * h m)
          (fun j => yNumerical m (n + j.val))) ∧
      (∀ j : Fin k,
        ‖yNumerical m j.val - yExact (t₀ + (j.val : ℝ) * h m)‖ < startTol) ∧ h m < ρ := by
    filter_upwards [hstepEvent, hstartEvent, hsmallEvent] with m hstep hstartm hmesh
    exact ⟨hstep, hstartm, hmesh⟩
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hAll
  refine ⟨m₀, fun m hm q hq => ?_⟩
  obtain ⟨hstepsm, hstartm, hmesh⟩ := hm₀ m hm
  by_cases hqk : q < k
  · have hstartq := hstartm (⟨q, hqk⟩ : Fin k)
    exact lt_trans hstartq hstartTol_lt
  · have hkq : k ≤ q := le_of_not_gt hqk
    let n : ℕ := q - k
    let N : ℕ := n + 1
    have hnk : n + k = q := by dsimp [n]; omega
    have hNle : N ≤ q + 1 := by dsimp [N, n]; omega
    have hρResidual : ρ ≤ hResidual₀ := min_le_left _ _
    have hρOne : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hρThreshold : ρ ≤ hThreshold := (min_le_right _ _).trans (min_le_right _ _)
    have hmeshResidual : h m ≤ hResidual₀ :=
      (le_of_lt hmesh).trans hρResidual
    have hmeshOne : h m ≤ 1 := (le_of_lt hmesh).trans hρOne
    have hmeshThreshold : h m < hThreshold := lt_of_lt_of_le hmesh hρThreshold
    have hfrac : κ / (2 * (κ + 1)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [hκ]
    have habsorb : C * h m * Lcoord * (αinv * βlast) ≤ 1 / 2 := by
      calc
        C * h m * Lcoord * (αinv * βlast) = κ * h m := by dsimp [κ]; ring
        _ ≤ κ * (1 / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left (le_of_lt hmeshThreshold) hκ
        _ = κ / (2 * (κ + 1)) := by ring
        _ ≤ 1 / 2 := hfrac
    have habsorb' : C * h m * (B * L * BInv) * (αinv * βlast) ≤ 1 / 2 := by
      simpa [Lcoord] using habsorb
    have hnkN : n + 1 ≤ N := by dsimp [N]; omega
    have hNcast : (N : ℝ) ≤ (q + 1 : ℝ) := by exact_mod_cast hNle
    have hqt : (q : ℝ) * h m ≤ T - t₀ := by linarith
    have hdurationN : (N : ℝ) * h m ≤ duration := by
      calc
        (N : ℝ) * h m ≤ (q + 1 : ℝ) * h m := mul_le_mul_of_nonneg_right hNcast (hhpos m).le
        _ = (q : ℝ) * h m + h m := by push_cast; ring
        _ ≤ T - t₀ + 1 := add_le_add hqt hmeshOne
    have hcellFinal : ∀ r, r < N → t₀ + ((r + k : ℕ) : ℝ) * h m ≤ T := by
      intro r hr
      have hrn : r ≤ n := by dsimp [N] at hr; omega
      have hrq : r + k ≤ q := by
        calc
          r + k ≤ n + k := Nat.add_le_add_right hrn k
          _ = q := hnk
      have hrCast : ((r + k : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
      have hrTime := mul_le_mul_of_nonneg_right hrCast (hhpos m).le
      linarith
    let e : ℕ → E := fun i => yExact (t₀ + (i : ℝ) * h m) - yNumerical m i
    have hstartErr : ∀ j : Fin k, ‖e j.val‖ ≤ startTol := by
      intro j
      have hstartj := hstartm j
      dsimp [e]
      calc
        ‖yExact (t₀ + (j.val : ℝ) * h m) - yNumerical m j.val‖ =
            ‖-(yNumerical m j.val - yExact (t₀ + (j.val : ℝ) * h m))‖ := by congr 1 <;> abel
        _ = ‖yNumerical m j.val - yExact (t₀ + (j.val : ℝ) * h m)‖ := norm_neg _
        _ ≤ startTol := le_of_lt hstartj
    have hwindow0 := finiteDimensionalRealCoordinateErrorWindow_norm_le_of_startError
      M e startTol (le_of_lt hstartTol) hstartErr
    let tblock : ℕ → Fin (k + 1) → ℝ := fun r j =>
      t₀ + ((r + j.val : ℕ) : ℝ) * h m
    let yExactBlock : ℕ → Fin (k + 1) → E := fun r j => yExact (tblock r j)
    let yNumericalBlock : ℕ → Fin (k + 1) → E := fun r j => yNumerical m (r + j.val)
    have herrorBlock : ∀ r j, yExactBlock r j - yNumericalBlock r j = e (r + j.val) := by
      intro r j
      rfl
    have hstepsBlock : ∀ r, r < N →
        M.SatisfiesStepEquation (clampRHSOnIcc f t₀ T) (h m)
          (tblock r) (yNumericalBlock r) := by
      intro r hr
      have hfinal := hcellFinal r hr
      have hstepOrig := hstepsm r hfinal
      have htimeClamp (j : Fin (k + 1)) :
          clampTimeToIcc t₀ T (t₀ + ((r + j.val : ℕ) : ℝ) * h m) =
            t₀ + ((r + j.val : ℕ) : ℝ) * h m :=
        clampTimeToIcc_eq_self (lmmGridTime_mem_Icc ht₀T (hhpos m) r hfinal j)
      change (∑ j : Fin (k + 1), M.alpha j • yNumerical m (r + j.val)) =
        (h m) • ∑ j : Fin (k + 1), M.beta j •
          clampRHSOnIcc f t₀ T (t₀ + ((r + j.val : ℕ) : ℝ) * h m)
            (yNumerical m (r + j.val))
      rw [SatisfiesStepEquation] at hstepOrig
      simp_rw [clampRHSOnIcc, htimeClamp]
      exact hstepOrig
    have hdefectBlock : ∀ r, r < N →
        ‖M.StepEquationResidual (clampRHSOnIcc f t₀ T) (h m)
          (tblock r) (yExactBlock r)‖ ≤ η * h m := by
      intro r hr
      have hres := hResidual (h m) (hhpos m) hmeshResidual r (hcellFinal r hr)
      simpa [tblock, yExactBlock] using hres
    have hwindow := lmm_error_window_real_finiteDimensional_exponential_horizon_bound
      M (clampRHSOnIcc f t₀ T) (h m) tblock yExactBlock yNumericalBlock e N n
      C η L duration hstepsBlock herrorBlock iLast hiLast hC hη.le hL hduration
      (hhpos m) hpower hLip hdefectBlock habsorb' hnkN hdurationN
    rw [hnk] at hwindow
    have hmainBound : ‖e q‖ ≤ D *
        (‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ + duration * αinv * B * η) := by
      calc
        ‖e q‖ ≤ BInv *
            (2 * C * ‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ +
              2 * C * duration * (αinv * B * η)) * Real.exp (Q * duration) := by
                simpa [BInv, B, ξ, αinv, βearly, βlast, Lcoord, Q] using hwindow
        _ = D *
            (‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ + duration * αinv * B * η) := by
                dsimp [D]; ring
    have hmain : ‖e q‖ ≤ D *
        ((k : ℝ) * B * startTol + duration * αinv * B * η) := by
      calc
        ‖e q‖ ≤ D *
            (‖finiteDimensionalRealCoordinateErrorWindow M e 0‖ + duration * αinv * B * η) := hmainBound
        _ ≤ D * ((k : ℝ) * B * startTol + duration * αinv * B * η) :=
          mul_le_mul_of_nonneg_left (add_le_add hwindow0 le_rfl) hD
    have hmainSmall : D * ((k : ℝ) * B * startTol + duration * αinv * B * η) ≤ ε / 2 := by
      calc
        D * ((k : ℝ) * B * startTol + duration * αinv * B * η) =
            Kstart * startTol + Kdefect * η := by dsimp [Kstart, Kdefect]; ring
        _ ≤ ε / 4 + ε / 4 := add_le_add hstartSmall hdefectSmall
        _ = ε / 2 := by ring
    have herrorNorm : ‖e q‖ =
        ‖yNumerical m q - yExact (t₀ + (q : ℝ) * h m)‖ := by
      dsimp [e]
      calc
        ‖yExact (t₀ + (q : ℝ) * h m) - yNumerical m q‖ =
            ‖-(yNumerical m q - yExact (t₀ + (q : ℝ) * h m))‖ := by congr 1 <;> abel
        _ = _ := norm_neg _
    rw [← herrorNorm]
    exact lt_of_le_of_lt (hmain.trans hmainSmall) (by linarith)
/-- Root stability yields source-scope convergence for every smooth finite-dimensional IVP; an interval with reversed endpoints is vacuous. -/
theorem rootCondition_lmmConvergesForAllSmoothIVPs {k : ℕ}
    (M : LinearMultistepMethod k) (hconsistent : M.IsConsistent)
    (hroot : M.SatisfiesRootCondition) : M.LMMConvergesForAllSmoothIVPs := by
  intro E _ _ _ f yExact t₀ T hsmooth hcontinuous hLipOn
  by_cases ht₀T : t₀ ≤ T
  · exact rootCondition_lmmConvergesOnFixedInterval M hconsistent hroot
      f yExact t₀ T ht₀T hsmooth hLipOn
  · change M.LMMConvergesOnFixedInterval f yExact t₀ T
    intro h yNumerical hhpos hhl hsteps hstarts
    intro ε hε
    refine ⟨0, fun m hm n hgrid => ?_⟩
    have hTt₀ : T < t₀ := lt_of_not_ge ht₀T
    have hnonneg : 0 ≤ (n : ℝ) * h m := mul_nonneg (by positivity) (le_of_lt (hhpos m))
    linarith

/-- Dahlquist's equivalence: for a consistent linear multistep method, convergence for all smooth finite-dimensional IVPs on fixed intervals is equivalent to the root condition. -/
@[book_ref "na-thm-dahlquist"]
theorem dahlquist_zeroStability_iff_lmmConverges {k : ℕ}
    (M : LinearMultistepMethod k) (hconsistent : M.IsConsistent) :
    M.SatisfiesRootCondition ↔ M.LMMConvergesForAllSmoothIVPs := by
  constructor
  · exact rootCondition_lmmConvergesForAllSmoothIVPs M hconsistent
  · exact dahlquist_rootCondition_of_convergesForAllSmoothIVPs M hconsistent

/-- Root stability gives a finite-time bound for a dual-companion state with bounded forcing. -/
theorem rootCondition_forcedDualWindow_bound {k : ℕ}
    (M : LinearMultistepMethod k) (hroot : M.SatisfiesRootCondition)
    (e τ : ℕ → ℂ)
    (iLast : Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hiLast : iLast.val + 1 = (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim)
    (hrec : ∀ n, e (n + k) =
      -∑ j : Fin k, ((M.alpha (Fin.castSucc j) : ℂ) /
        (M.alpha (Fin.last k) : ℂ)) • e (n + j.val) + τ n)
    (B : ℝ)
    (hforce : ∀ n, ‖τ n • (ContinuousLinearMap.proj iLast :
      (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) →L[ℂ] ℂ)‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e n‖ ≤
        C * ‖characteristicDualWindow M.alpha M.alpha_last_ne_zero e 0‖ +
          (n : ℝ) * C * B := by
  obtain ⟨C, hC, hpower⟩ := rootCondition_companion_powerBound M hroot
  let A := characteristicCompanionOperator M.alpha M.alpha_last_ne_zero
  have hA : ∀ m : ℕ, ‖A ^ m‖ ≤ C := by
    intro m
    simpa [A] using hpower m
  have hdual := dualPrecomp_powerBound A C (le_of_lt hC) hA
  let u : ℕ → (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) →L[ℂ] ℂ :=
    fun n => characteristicDualWindow M.alpha M.alpha_last_ne_zero e n
  let r : ℕ → (Fin (characteristicPowerBasis M.alpha M.alpha_last_ne_zero).dim → ℂ) →L[ℂ] ℂ :=
    fun n => τ n • ContinuousLinearMap.proj iLast
  have hstate : ∀ n, u (n + 1) = dualPrecomp A (u n) + r n := by
    intro n
    exact characteristicDualWindow_forced_step M.alpha M.alpha_last_ne_zero e τ
      iLast hiLast n (hrec n)
  refine ⟨C, hC, fun n => ?_⟩
  exact forced_recurrence_bound (dualPrecomp A) u r C B hC hdual hstate hforce n

/-- The concrete consistent two-step method with parasitic root -5. -/
def parasiticExample : LinearMultistepMethod 2 where
  alpha i := if i.val = 0 then -5 else if i.val = 1 then 4 else 1
  beta i := if i.val = 0 then 2 else if i.val = 1 then 4 else 0
  alpha_last_ne_zero := by norm_num

/-- Its characteristic polynomials are z² + 4z - 5 and 4z + 2. -/
@[book_ref "na-ex-parasitic" "na-ex-8-3"]
theorem parasitic_characteristic_polynomials :
    parasiticExample.rho = Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C (-5) ∧
      parasiticExample.sigma = Polynomial.C 4 * Polynomial.X + Polynomial.C 2 := by
  simp [LinearMultistepMethod.rho, LinearMultistepMethod.sigma, characteristicPolynomial,
    parasiticExample, Fin.sum_univ_succ]
  constructor <;> ring

/-- The method is consistent but its parasitic root violates the root condition. -/
@[book_ref "na-ex-parasitic" "na-ex-8-3"]
theorem parasitic_method_consistent_not_zero_stable :
    parasiticExample.IsConsistent ∧ ¬ parasiticExample.SatisfiesRootCondition := by
  constructor
  · constructor
    · rw [parasitic_characteristic_polynomials.1]
      norm_num
    · rw [parasitic_characteristic_polynomials.1, parasitic_characteristic_polynomials.2]
      norm_num [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X]
  · intro hroot
    dsimp [LinearMultistepMethod.SatisfiesRootCondition] at hroot
    have hpoly : (parasiticExample.rho.map (algebraMap ℝ ℂ)).eval (-5 : ℂ) = 0 := by
      rw [parasitic_characteristic_polynomials.1]
      norm_num
    have h := hroot (-5 : ℂ) hpoly
    norm_num at h

/-- The recurrence mode generated by the initial perturbation 0, h². -/
def parasiticMode (h : ℝ) (n : ℕ) : ℝ := h ^ 2 / 6 * (1 - (-5 : ℝ) ^ n)

/-- The parasitic mode has precisely the stated starting values. -/
@[book_ref "na-ex-parasitic" "na-ex-8-3"]
theorem parasitic_mode_initial_values (h : ℝ) : parasiticMode h 0 = 0 ∧ parasiticMode h 1 = h ^ 2 := by
  constructor
  · simp [parasiticMode]
  · simp [parasiticMode]
    ring

/-- The parasitic mode solves yₙ₊₂ + 4yₙ₊₁ - 5yₙ = 0. -/
@[book_ref "na-ex-parasitic" "na-ex-8-3"]
theorem parasitic_mode_satisfies_recurrence (h : ℝ) (n : ℕ) :
    parasiticMode h (n + 2) + 4 * parasiticMode h (n + 1) - 5 * parasiticMode h n = 0 := by
  have hp1 : (-5 : ℝ) ^ (n + 1) = (-5 : ℝ) ^ n * (-5) := by rw [pow_succ]
  have hp2 : (-5 : ℝ) ^ (n + 2) = (-5 : ℝ) ^ n * 25 := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hp1]
    ring
  simp only [parasiticMode, hp1, hp2]
  ring

/-- The region of absolute stability for a scalar stability function. -/
@[book_ref "na-def-abs-stability"]
def absoluteStabilityRegion (R : ℂ → ℂ) : Set ℂ := {z | ‖R z‖ ≤ 1}

/-- A-stability means stability on the entire closed left half-plane. -/
@[book_ref "na-def-abs-stability"]
def AStable (R : ℂ → ℂ) : Prop := ∀ z : ℂ, z.re ≤ 0 → ‖R z‖ ≤ 1

/-- The complex extension of a real polynomial used as a stability function. -/
def realPolynomialStabilityFunction (P : Polynomial ℝ) : ℂ → ℂ :=
  fun z => (P.map (algebraMap ℝ ℂ)).eval z

/-- A real polynomial with derivative one at zero cannot be A-stable. -/
theorem polynomial_derivative_one_not_AStable (P : Polynomial ℝ)
    (hderiv : P.derivative.eval 0 = 1) :
    ¬ AStable (realPolynomialStabilityFunction P) := by
  have hdeg : 0 < P.degree := by
    by_contra h
    have hle : P.degree ≤ 0 := le_of_not_gt h
    have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hle
    rw [hconst, Polynomial.derivative_C] at hderiv
    norm_num at hderiv
  intro hstable
  have htend : Tendsto (fun x : ℝ => |P.eval x|) atBot atTop :=
    Polynomial.abs_tendsto_atBot P hdeg
  have hlarge : ∀ᶠ x in atBot, (1 : ℝ) < |P.eval x| :=
    htend.eventually (Ioi_mem_atTop 1)
  have hnegative : ∀ᶠ x : ℝ in atBot, x ≤ 0 :=
    eventually_atBot.2 ⟨0, fun x hx => hx⟩
  obtain ⟨x, hxlarge, hxnegative⟩ := (hlarge.and hnegative).exists
  have hbound := hstable (x : ℂ) (by simpa using hxnegative)
  have heval : ‖realPolynomialStabilityFunction P (x : ℂ)‖ = |P.eval x| := by
    change ‖(P.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x)‖ = _
    rw [Polynomial.eval_map_apply]
    simp
  rw [heval] at hbound
  linarith

/-- A complex polynomial with derivative one at zero has a bounded unit sublevel set. -/
theorem complexPolynomial_derivative_one_stabilityRegion_bounded (P : Polynomial ℂ)
    (hderiv : P.derivative.eval 0 = 1) :
    Bornology.IsBounded {z : ℂ | ‖P.eval z‖ ≤ 1} := by
  have hdeg : 0 < P.degree := by
    by_contra h
    have hle : P.degree ≤ 0 := le_of_not_gt h
    have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hle
    rw [hconst, Polynomial.derivative_C] at hderiv
    norm_num at hderiv
  have hcompact : IsCompact ((fun z : ℂ => P.eval z) ⁻¹' Metric.closedBall (0 : ℂ) 1) :=
    (Polynomial.isProperMap_eval P hdeg).isCompact_preimage (isCompact_closedBall _ _)
  have hset : {z : ℂ | ‖P.eval z‖ ≤ 1} =
      (fun z : ℂ => P.eval z) ⁻¹' Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [Metric.closedBall, dist_eq_norm]
  rw [hset]
  exact hcompact.isBounded

/-- Extending a real polynomial to `ℂ` preserves its derivative at zero. -/
theorem realPolynomial_complex_extension_derivative {P : Polynomial ℝ}
    (hderiv : P.derivative.eval 0 = 1) :
    ((P.map (algebraMap ℝ ℂ)).derivative).eval 0 = 1 := by
  rw [Polynomial.derivative_map, Polynomial.eval_map]
  have hzero : (0 : ℂ) = algebraMap ℝ ℂ 0 := by simp
  rw [hzero, Polynomial.eval₂_at_apply]
  simpa using congrArg (algebraMap ℝ ℂ) hderiv

/-- Explicit RK stability polynomials have degree at most the stage count; under consistency
the stability region is bounded and the method is not A-stable. -/
@[book_ref "na-prop-erk-bounded"]
theorem explicit_runge_kutta_stability_properties {s : ℕ} (M : RungeKuttaMethod s)
    (hExplicit : M.IsExplicit) :
    (rungeKuttaStabilityPolynomial M).degree ≤ s ∧
      (rungeKuttaIsConsistent M →
        Bornology.IsBounded (absoluteStabilityRegion (rungeKuttaStabilityFunction M)) ∧
          ¬ AStable (rungeKuttaStabilityFunction M)) := by
  have _hStageEquation := rungeKuttaStagePolynomial_eval_eq M hExplicit
  refine ⟨rungeKuttaStabilityPolynomial_degree_le M, ?_⟩
  intro hconsistent
  constructor
  · simpa [absoluteStabilityRegion, rungeKuttaStabilityFunction] using
      complexPolynomial_derivative_one_stabilityRegion_bounded
        ((rungeKuttaStabilityPolynomial M).map (algebraMap ℝ ℂ))
        (realPolynomial_complex_extension_derivative hconsistent)
  · change ¬ AStable (realPolynomialStabilityFunction (rungeKuttaStabilityPolynomial M))
    exact polynomial_derivative_one_not_AStable _ hconsistent

/-- Backward Euler damps the real mode λ = -1000 for every positive step. -/
@[book_ref "na-ex-euler-stiff"]
theorem backwardEuler_stable_at_minus_1000 {h : ℝ} (hh : 0 < h) :
    |1 / (1 + 1000 * h)| ≤ 1 := by
  have hden : 0 < (1 : ℝ) + 1000 * h := by positivity
  rw [abs_of_pos (div_pos (by norm_num) hden)]
  rw [div_le_one hden]
  nlinarith

/-- The forced recurrence has the variation-of-constants expansion. -/
def ForcedLinearRecurrence {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Module.End ℝ E) (x τ : ℕ → E) : Prop :=
  ∀ n, x (n + 1) = A (x n) + τ n

theorem forcedLinearRecurrence_variationOfConstants {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (A : Module.End ℝ E) (x τ : ℕ → E)
    (hrec : ForcedLinearRecurrence A x τ) (n : ℕ) :
    x n = (A ^ n) (x 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (τ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hrec n, ih]
      rw [map_add, map_sum]
      simp only [pow_succ']
      rw [Finset.sum_range_succ]
      have hterm (j : ℕ) (hj : j < n) :
          A ((A ^ (n - 1 - j)) (τ j)) = (A ^ (n - j)) (τ j) := by
        change (A * (A ^ (n - 1 - j))) (τ j) = (A ^ (n - j)) (τ j)
        have hpow : n - 1 - j + 1 = n - j := by omega
        rw [← hpow, pow_succ']
      have hsum :
          (∑ j ∈ Finset.range n, A ((A ^ (n - 1 - j)) (τ j))) =
            ∑ j ∈ Finset.range n, (A ^ (n - j)) (τ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j (Finset.mem_range.mp hj)
      rw [hsum]
      simp [add_assoc]
/-- Uniformly bounded powers control the error in a forced linear recurrence. -/
theorem forcedLinearRecurrence_norm_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Module.End ℝ E)
    (x τ : ℕ → E) (C : ℝ)
    (hpow : ∀ m v, ‖(A ^ m) v‖ ≤ C * ‖v‖)
    (hrec : ForcedLinearRecurrence A x τ) (n : ℕ) :
    ‖x n‖ ≤ C * ‖x 0‖ + C * ∑ j ∈ Finset.range n, ‖τ j‖ := by
  rw [forcedLinearRecurrence_variationOfConstants A x τ hrec n]
  calc
    ‖(A ^ n) (x 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (τ j)‖ ≤
        ‖(A ^ n) (x 0)‖ + ‖∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (τ j)‖ := norm_add_le _ _
    _ ≤ C * ‖x 0‖ + ∑ j ∈ Finset.range n, ‖(A ^ (n - 1 - j)) (τ j)‖ :=
        add_le_add (hpow n (x 0)) (norm_sum_le _ _)
    _ ≤ C * ‖x 0‖ + ∑ j ∈ Finset.range n, C * ‖τ j‖ := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j hj
        exact hpow (n - 1 - j) (τ j)
    _ = C * ‖x 0‖ + C * ∑ j ∈ Finset.range n, ‖τ j‖ := by
        rw [← Finset.mul_sum]
/-- Order-p starting error and residuals yield an order-p forced-recurrence bound. -/
theorem forcedLinearRecurrence_order_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Module.End ℝ E)
    (x τ : ℕ → E) (C K K₀ T h : ℝ) (p n : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hh : 0 < h)
    (hn : (n : ℝ) * h ≤ T)
    (hpow : ∀ m v, ‖(A ^ m) v‖ ≤ C * ‖v‖)
    (hrec : ForcedLinearRecurrence A x τ)
    (hstart : ‖x 0‖ ≤ K₀ * h ^ p)
    (hlocal : ∀ j ∈ Finset.range n, ‖τ j‖ ≤ K * h ^ (p + 1)) :
    ‖x n‖ ≤ C * (K₀ + T * K) * h ^ p := by
  have hsum : ∑ j ∈ Finset.range n, ‖τ j‖ ≤ (n : ℝ) * (K * h ^ (p + 1)) := by
    calc
      ∑ j ∈ Finset.range n, ‖τ j‖ ≤ ∑ j ∈ Finset.range n, K * h ^ (p + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hlocal j hj
      _ = (n : ℝ) * (K * h ^ (p + 1)) := by simp
  have hpowh : 0 ≤ h ^ p := pow_nonneg hh.le p
  have htime : (n : ℝ) * (K * h ^ (p + 1)) ≤ (T * K) * h ^ p := by
    calc
      (n : ℝ) * (K * h ^ (p + 1)) = K * ((n : ℝ) * h) * h ^ p := by rw [pow_succ]; ring
      _ ≤ K * T * h ^ p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK) hpowh
      _ = (T * K) * h ^ p := by ring
  calc
    ‖x n‖ ≤ C * ‖x 0‖ + C * ∑ j ∈ Finset.range n, ‖τ j‖ :=
      forcedLinearRecurrence_norm_bound A x τ C hpow hrec n
    _ ≤ C * (K₀ * h ^ p) + C * ((n : ℝ) * (K * h ^ (p + 1))) :=
      add_le_add (mul_le_mul_of_nonneg_left hstart hC) (mul_le_mul_of_nonneg_left hsum hC)
    _ ≤ C * (K₀ * h ^ p) + C * ((T * K) * h ^ p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htime hC)
    _ = C * (K₀ + T * K) * h ^ p := by ring
end LinearMultistepMethod

end

end NumericalAnalysis.NumericalOdes
