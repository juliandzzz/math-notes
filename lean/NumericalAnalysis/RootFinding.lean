module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.RootFinding

open Set Filter
open scoped Topology

/-! # Roots of nonlinear equations -/

/-- An eventual order estimate for the error of a convergent sequence. -/
def HasOrderEstimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p C : ℝ) (x : ℕ → E) (α : E) (K : ℕ) : Prop :=
  ∀ k ≥ K, ‖x (k + 1) - α‖ ≤ C * Real.rpow ‖x k - α‖ p

/-- Order `p` convergence, with nonzero finite errors as in the chapter's definition. -/
@[book_ref "na-def-order"]
def ConvergesWithOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (x : ℕ → E) (α : E) : Prop :=
  1 ≤ p ∧ Tendsto x atTop (𝓝 α) ∧ (∀ k, x k ≠ α) ∧
    ∃ C > 0, ∃ K : ℕ, HasOrderEstimate p C x α K

/-- Linear convergence with the stated eventual contraction factor. -/
@[book_ref "na-def-order"]
def HasLinearRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (x : ℕ → E) (α : E) : Prop :=
  0 < C ∧ C < 1 ∧ Tendsto x atTop (𝓝 α) ∧ ∃ K : ℕ,
    ∀ k ≥ K, ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖

/-- Superlinear convergence as vanishing successive error ratio. -/
@[book_ref "na-def-order"]
def IsSuperlinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (α : E) : Prop :=
  Tendsto x atTop (𝓝 α) ∧ (∀ k, x k ≠ α) ∧
    Tendsto (fun k => ‖x (k + 1) - α‖ / ‖x k - α‖) atTop (𝓝 0)

/-- Quadratic convergence with an eventual constant. -/
@[book_ref "na-def-order"]
def HasQuadraticRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (x : ℕ → E) (α : E) : Prop :=
  0 < C ∧ Tendsto x atTop (𝓝 α) ∧ ∃ K : ℕ,
    ∀ k ≥ K, ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ 2

/-- Vanishing derivatives below order `m` and a nonvanishing `m`th derivative. -/
@[book_ref "na-def-multiplicity"]
def HasRootMultiplicity (f : ℝ → ℝ) (α : ℝ) (m : ℕ) : Prop :=
  ContDiff ℝ m f ∧ 1 ≤ m ∧ (∀ j < m, iteratedDeriv j f α = 0) ∧ iteratedDeriv m f α ≠ 0

/-- A simple root has the chapter's first-order absolute condition number. -/
@[book_ref "na-def-multiplicity"]
noncomputable def SimpleRootConditionNumber (f : ℝ → ℝ) (α : ℝ)
    (_hroot : f α = 0) (_hf : deriv f α ≠ 0) : ℝ :=
  1 / |deriv f α|

/-- The simple and double perturbation examples have the stated exact roots. -/
@[book_ref "na-ex-double-root"]
theorem simple_and_double_root_perturbations :
    (∀ x : ℝ, x - 1 - 1 / 1000000000000 = 0 ↔ x = 1 + 1 / 1000000000000) ∧
    (∀ x : ℝ, (x - 1) ^ 2 = 1 / 1000000000000 ↔
      x = 1 + 1 / 1000000 ∨ x = 1 - 1 / 1000000) := by
  constructor
  · intro x
    constructor <;> intro h <;> linarith
  · intro x
    have hsq : (1 : ℝ) / 1000000000000 = ((1 : ℝ) / 1000000) ^ 2 := by norm_num
    rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> subst x <;> norm_num

/-- The hypotheses of the bisection method on an ordered real interval. -/
@[book_ref "na-def-bisection"]
def IsBisectionProblem (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn f (Icc a b) ∧ f a * f b < 0

inductive BisectionOutcome where
  | root (value : ℝ)
  | bracket (interval : ℝ × ℝ)

/-- One bisection update, explicitly terminating when the midpoint is a root. -/
@[book_ref "na-def-bisection"]
noncomputable def bisectionStep (f : ℝ → ℝ) (I : ℝ × ℝ) : BisectionOutcome :=
  let m := (I.1 + I.2) / 2
  if f m = 0 then .root m else if f I.1 * f m < 0 then .bracket (I.1, m) else .bracket (m, I.2)

noncomputable def bisectionAdvance (f : ℝ → ℝ) : BisectionOutcome → BisectionOutcome
  | .root α => .root α
  | .bracket I => bisectionStep f I

/-- The iterate is absorbed after a root is found, without inventing further intervals. -/
@[book_ref "na-def-bisection"]
noncomputable def bisectionIterate (f : ℝ → ℝ) (I₀ : ℝ × ℝ) (n : ℕ) : BisectionOutcome :=
  (bisectionAdvance f)^[n] (.bracket I₀)


private theorem bisectionStep_invariant (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hsign : f a * f b < 0) :
    match bisectionStep f (a, b) with
    | .root x => f x = 0 ∧ a ≤ x ∧ x ≤ b
    | .bracket (l, r) => a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l * f r < 0 ∧ r - l = (b - a) / 2 := by
  let m := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hma : m - a = (b - a) / 2 := by dsimp [m]; ring
  have hbm : b - m = (b - a) / 2 := by dsimp [m]; ring
  by_cases hroot : f m = 0
  · simpa [bisectionStep, m, hroot] using
      (show f m = 0 ∧ a ≤ m ∧ m ≤ b from ⟨hroot, ham, hmb⟩)
  · by_cases hleft : f a * f m < 0
    · simpa [bisectionStep, m, hroot, hleft] using
        (show a ≤ a ∧ a ≤ m ∧ m ≤ b ∧ f a * f m < 0 ∧ m - a = (b - a) / 2
          from ⟨le_rfl, ham, hmb, hleft, hma⟩)
    · have hfa : f a ≠ 0 := by intro h; simp [h] at hsign
      have hfb : f b ≠ 0 := by intro h; simp [h] at hsign
      have hfm : f m ≠ 0 := by intro h; exact hroot h
      have hprod : f a * f m ≠ 0 := mul_ne_zero hfa hfm
      have hpos : 0 < f a * f m := lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hprod)
      have hright : f m * f b < 0 := by
        rcases mul_neg_iff.mp hsign with ⟨hfaPos, hfbNeg⟩ | ⟨hfaNeg, hfbPos⟩
        · rcases mul_pos_iff.mp hpos with ⟨_, hfmPos⟩ | ⟨hfaNeg', _⟩
          · exact mul_neg_of_pos_of_neg hfmPos hfbNeg
          · exact False.elim (not_lt_of_ge hfaPos.le hfaNeg')
        · rcases mul_pos_iff.mp hpos with ⟨hfaPos', _⟩ | ⟨_, hfmNeg⟩
          · exact False.elim (not_lt_of_ge hfaNeg.le hfaPos')
          · exact mul_neg_of_neg_of_pos hfmNeg hfbPos
      simpa [bisectionStep, m, hroot, hleft] using
        (show a ≤ m ∧ m ≤ b ∧ b ≤ b ∧ f m * f b < 0 ∧ b - m = (b - a) / 2
          from ⟨ham, hmb, le_rfl, hright, hbm⟩)

private theorem bisectionIterate_invariant (f : ℝ → ℝ) :
    ∀ n a b, a ≤ b → f a * f b < 0 →
      match bisectionIterate f (a, b) n with
      | .root x => f x = 0 ∧ a ≤ x ∧ x ≤ b
      | .bracket (l, r) =>
          a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l * f r < 0 ∧ r - l = (b - a) / (2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
      intro a b hab hsign
      simpa [bisectionIterate] using
        (show a ≤ a ∧ a ≤ b ∧ b ≤ b ∧ f a * f b < 0 ∧
            b - a = (b - a) / (2 : ℝ) ^ 0
          from ⟨le_rfl, hab, le_rfl, hsign, by norm_num⟩)
  | succ n ih =>
      intro a b hab hsign
      change match (bisectionAdvance f) ^[Nat.succ n] (.bracket (a, b)) with
        | .root x => f x = 0 ∧ a ≤ x ∧ x ≤ b
        | .bracket (l, r) =>
            a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l * f r < 0 ∧
              r - l = (b - a) / (2 : ℝ) ^ Nat.succ n
      rw [Function.iterate_succ_apply']
      change match bisectionAdvance f (bisectionIterate f (a, b) n) with
        | .root x => f x = 0 ∧ a ≤ x ∧ x ≤ b
        | .bracket (l, r) =>
            a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l * f r < 0 ∧
              r - l = (b - a) / (2 : ℝ) ^ Nat.succ n
      cases hcurr : bisectionIterate f (a, b) n with
      | root x =>
          have hx : f x = 0 ∧ a ≤ x ∧ x ≤ b := by
            simpa [hcurr] using ih a b hab hsign
          simpa [bisectionAdvance] using hx
      | bracket I =>
          rcases I with ⟨l, r⟩
          have hcurr' : a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l * f r < 0 ∧
              r - l = (b - a) / (2 : ℝ) ^ n := by
            simpa [hcurr] using ih a b hab hsign
          rcases hcurr' with ⟨hal, hlr, hrb, hsign', hwidth⟩
          have hstep := bisectionStep_invariant f l r hlr hsign'
          cases hnext : bisectionStep f (l, r) with
          | root x =>
              have hx : f x = 0 ∧ l ≤ x ∧ x ≤ r := by simpa [hnext] using hstep
              have hx' : f x = 0 ∧ a ≤ x ∧ x ≤ b :=
                ⟨hx.1, hal.trans hx.2.1, hx.2.2.trans hrb⟩
              simpa [bisectionAdvance, hnext] using hx'
          | bracket I' =>
              rcases I' with ⟨u, v⟩
              have hstep' : l ≤ u ∧ u ≤ v ∧ v ≤ r ∧ f u * f v < 0 ∧
                  v - u = (r - l) / 2 := by simpa [hnext] using hstep
              rcases hstep' with ⟨hlu, huv, hvr, hsign'', hwidth'⟩
              have hwidth'' : v - u = (b - a) / (2 : ℝ) ^ Nat.succ n := by
                calc
                  v - u = (r - l) / 2 := hwidth'
                  _ = ((b - a) / (2 : ℝ) ^ n) / 2 := by rw [hwidth]
                  _ = (b - a) / (2 : ℝ) ^ Nat.succ n := by rw [pow_succ]; ring
              simpa [bisectionAdvance, hnext] using
                (show a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ f u * f v < 0 ∧
                    v - u = (b - a) / (2 : ℝ) ^ Nat.succ n
                  from ⟨hal.trans hlu, huv, hvr.trans hrb, hsign'', hwidth''⟩)

/-- Bisection either finds an exact root or retains a root in a bracket of width
`(b - a) / 2^n`; every root in the bracket lies within half that width of its midpoint. -/
@[book_ref "na-thm-bisection"]
theorem bisection_theorem (f : ℝ → ℝ) (a b : ℝ) (hproblem : IsBisectionProblem f a b) (n : ℕ) :
    match bisectionIterate f (a, b) n with
    | .root x => f x = 0
    | .bracket (l, r) =>
        (∃ z ∈ Icc l r, f z = 0) ∧ r - l = (b - a) / (2 : ℝ) ^ n ∧
          ∀ y, y ∈ Icc l r → f y = 0 → |(l + r) / 2 - y| ≤ (b - a) / (2 : ℝ) ^ (n + 1) := by
  rcases hproblem with ⟨hab, hcont, hsign⟩
  have hstate := bisectionIterate_invariant f n a b hab hsign
  cases hresult : bisectionIterate f (a, b) n with
  | root x =>
      have hx : f x = 0 ∧ a ≤ x ∧ x ≤ b := by simpa [hresult] using hstate
      exact hx.1
  | bracket I =>
      rcases I with ⟨l, r⟩
      have hstate' : a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l * f r < 0 ∧
          r - l = (b - a) / (2 : ℝ) ^ n := by
        simpa [hresult] using hstate
      rcases hstate' with ⟨hal, hlr, hrb, hsign', hwidth⟩
      have hcont' : ContinuousOn f (Icc l r) :=
        hcont.mono (Icc_subset_Icc hal hrb)
      have hzero : (0 : ℝ) ∈ Icc (f l) (f r) ∨ (0 : ℝ) ∈ Icc (f r) (f l) := by
        rcases mul_neg_iff.mp hsign' with ⟨hlpos, hrneg⟩ | ⟨hlneg, hrpos⟩
        · exact Or.inr ⟨le_of_lt hrneg, le_of_lt hlpos⟩
        · exact Or.inl ⟨le_of_lt hlneg, le_of_lt hrpos⟩
      have hmem : (0 : ℝ) ∈ f '' Icc l r := by
        rcases hzero with hz | hz
        · exact intermediate_value_Icc hlr hcont' hz
        · exact intermediate_value_Icc' hlr hcont' hz
      rcases hmem with ⟨z, hz, hfz⟩
      refine ⟨⟨z, hz, hfz⟩, hwidth, ?_⟩
      intro y hy _
      have hnear : |(l + r) / 2 - y| ≤ (r - l) / 2 := by
        rcases mem_Icc.mp hy with ⟨hly, hyr⟩
        rw [abs_le]
        constructor <;> linarith
      calc
        |(l + r) / 2 - y| ≤ (r - l) / 2 := hnear
        _ = (b - a) / (2 : ℝ) ^ (n + 1) := by rw [hwidth, pow_succ]; ring
/-- The four exact bisection brackets for `x^2 - 2` on `[1, 2]`. -/
@[book_ref "na-ex-bisection-trace"]
theorem bisection_trace_x_sq_minus_two :
    bisectionIterate (fun x : ℝ => x ^ 2 - 2) (1, 2) 1 = .bracket (1, 3 / 2) ∧
    bisectionIterate (fun x : ℝ => x ^ 2 - 2) (1, 2) 2 = .bracket (5 / 4, 3 / 2) ∧
    bisectionIterate (fun x : ℝ => x ^ 2 - 2) (1, 2) 3 = .bracket (11 / 8, 3 / 2) ∧
    bisectionIterate (fun x : ℝ => x ^ 2 - 2) (1, 2) 4 = .bracket (11 / 8, 23 / 16) ∧
    (23 / 16 : ℝ) - 11 / 8 = 1 / 16 := by
  norm_num [bisectionIterate, bisectionAdvance, bisectionStep, Function.iterate_succ_apply']

/-- Lean counterexample verifying that the method terminates on an exact midpoint root. -/
theorem bisection_exact_root_counterexample :
    bisectionStep (fun x : ℝ => x - 1 / 2) (0, 1) = .root (1 / 2) ∧
    (1 / 2 : ℝ) - 1 / 2 = 0 ∧ (1 - 0 : ℝ) / 2 = 1 / 2 := by
  norm_num [bisectionStep]

noncomputable def contractiveSqrtTwoMap (x : ℝ) : ℝ := x - (x ^ 2 - 2) / 4

def repellingSqrtTwoMap (x : ℝ) : ℝ := x + (x ^ 2 - 2)

/-- The two maps fix the positive root; the second moves the stated start farther away. -/
@[book_ref "na-ex-repelling"]
theorem sqrt_two_fixed_point_and_repelling_trace (α : ℝ) (hα : 0 < α) (hαsq : α ^ 2 = 2) :
    contractiveSqrtTwoMap α = α ∧ repellingSqrtTwoMap α = α ∧
    repellingSqrtTwoMap (7 / 5) = 34 / 25 ∧
    repellingSqrtTwoMap (34 / 25) = 756 / 625 ∧
    (756 / 625 : ℝ) < 34 / 25 ∧ (34 / 25 : ℝ) < 7 / 5 ∧ (7 / 5 : ℝ) < α := by
  have hstart : (7 / 5 : ℝ) < α := by
    have hsquare : (7 / 5 : ℝ) ^ 2 < α ^ 2 := by rw [hαsq]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (le_of_lt hα)).mp hsquare
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, hstart⟩
  · dsimp [contractiveSqrtTwoMap]; rw [hαsq]; ring
  · dsimp [repellingSqrtTwoMap]; rw [hαsq]; ring
  · norm_num [repellingSqrtTwoMap]
  · norm_num [repellingSqrtTwoMap]

/-- The repelling map has derivative `1 + 2α` at the positive root. -/
@[book_ref "na-ex-repelling"]
theorem repelling_sqrt_two_map_derivative (α : ℝ) :
    deriv repellingSqrtTwoMap α = 1 + 2 * α := by
  have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 - 2) (2 * α) α := by
    simpa using (hasDerivAt_pow 2 α).sub_const (2 : ℝ)
  have hsum : HasDerivAt (fun x : ℝ => x + (x ^ 2 - 2)) (1 + 2 * α) α :=
    (hasDerivAt_id α).add hpoly
  change deriv (fun x : ℝ => x + (x ^ 2 - 2)) α = 1 + 2 * α
  exact hsum.deriv

/-- A self-map of a closed, nonempty set with a uniform contraction factor. -/
@[book_ref "na-def-fixed-point"]
def IsContractionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (g : D → D) : Prop :=
  IsClosed D ∧ D.Nonempty ∧ ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧
    ∀ x y : D, ‖(g x : E) - (g y : E)‖ ≤ L * ‖(x : E) - (y : E)‖

/-- Picard iteration on the subtype representing the invariant set. -/
@[book_ref "na-def-fixed-point"]
def picardIterate {D : Type*} (g : D → D) (x₀ : D) (k : ℕ) : D :=
  (g^[k]) x₀


/-- Banach's fixed-point theorem for a closed subset of a complete real normed space. -/
@[book_ref "na-thm-banach-fp"]
theorem banach_fixed_point_on_closed_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : Set E) (g : D → D) (hclosed : IsClosed D) (hnonempty : D.Nonempty)
    (L : ℝ) (hLnonneg : 0 ≤ L) (hLlt : L < 1)
    (hcontract : ∀ x y : D, ‖(g x : E) - (g y : E)‖ ≤ L * ‖(x : E) - (y : E)‖) :
    ∃! α : D, g α = α ∧
      ∀ x₀ : D,
        Tendsto (fun k => (picardIterate (D := {x : E // x ∈ D}) g x₀ k : E)) atTop (𝓝 (α : E)) ∧
        (∀ k : ℕ, ‖(picardIterate (D := {x : E // x ∈ D}) g x₀ k : E) - (α : E)‖ ≤
          L ^ k / (1 - L) * ‖(g x₀ : E) - (x₀ : E)‖) ∧
        (∀ k : ℕ, ‖(picardIterate (D := {x : E // x ∈ D}) g x₀ (k + 1) : E) - (α : E)‖ ≤
          L / (1 - L) *
            ‖(picardIterate (D := {x : E // x ∈ D}) g x₀ k : E) -
              (picardIterate (D := {x : E // x ∈ D}) g x₀ (k + 1) : E)‖) := by
  letI : CompleteSpace D := hclosed.completeSpace_coe
  rcases hnonempty with ⟨x, hx⟩
  letI : Nonempty D := ⟨⟨x, hx⟩⟩
  let c : NNReal := ⟨L, hLnonneg⟩
  have hc : (c : ℝ) = L := rfl
  have hc_lt : c < 1 := by exact_mod_cast hLlt
  have hgLip : LipschitzWith c g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Subtype.dist_eq, dist_eq_norm, hc] using hcontract x y
  have hC : ContractingWith c g := ⟨hc_lt, hgLip⟩
  let α : D := hC.fixedPoint g
  have hα : Function.IsFixedPt g α := hC.fixedPoint_isFixedPt
  refine ⟨α, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact hα.eq
    · intro x₀
      refine ⟨?_, ?_, ?_⟩
      · convert (continuous_subtype_val.tendsto α).comp
          (hC.tendsto_iterate_fixedPoint x₀) using 1
        · ext k
          rfl
      · intro k
        have hbound := hC.apriori_dist_iterate_fixedPoint_le x₀ k
        rw [hc] at hbound
        change dist (g^[k] x₀) α ≤ dist x₀ (g x₀) * L ^ k / (1 - L) at hbound
        have hnorm : dist x₀ (g x₀) = ‖(g x₀ : E) - (x₀ : E)‖ := by
          rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        calc
          ‖(picardIterate (D := {x : E // x ∈ D}) g x₀ k : E) - (α : E)‖ =
              dist (g^[k] x₀) α := by simp [picardIterate, Subtype.dist_eq, dist_eq_norm]
          _ ≤ dist x₀ (g x₀) * L ^ k / (1 - L) := hbound
          _ = L ^ k / (1 - L) * ‖(g x₀ : E) - (x₀ : E)‖ := by rw [hnorm]; ring
      · intro k
        have hsecond : dist (g^[k + 1] x₀) α ≤
            (c : ℝ) / (1 - (c : ℝ)) * dist (g^[k] x₀) (g^[k + 1] x₀) := by
          have hfixbound := hC.dist_le_of_fixedPoint (g^[k + 1] x₀) hα
          have hcontractstep := hC.dist_le_mul (g^[k] x₀) (g^[k + 1] x₀)
          have hcontractstep' :
              dist (g^[k + 1] x₀) (g^[k + 2] x₀) ≤
                (c : ℝ) * dist (g^[k] x₀) (g^[k + 1] x₀) := by
            simpa only [Function.iterate_succ_apply'] using hcontractstep
          calc
            dist (g^[k + 1] x₀) α ≤
                dist (g^[k + 1] x₀) (g^[k + 2] x₀) / (1 - (c : ℝ)) := by
              simpa only [Function.iterate_succ_apply'] using hfixbound
            _ ≤ ((c : ℝ) * dist (g^[k] x₀) (g^[k + 1] x₀)) / (1 - (c : ℝ)) :=
              (div_le_div_iff_of_pos_right hC.one_sub_K_pos).2 hcontractstep'
            _ = (c : ℝ) / (1 - (c : ℝ)) * dist (g^[k] x₀) (g^[k + 1] x₀) := by ring
        rw [hc] at hsecond
        simpa [picardIterate, Subtype.dist_eq, dist_eq_norm] using hsecond
  · intro β hβ
    exact hC.fixedPoint_unique hβ.1
/-- The scalar Newton update, defined by its exact formula. -/
noncomputable def newtonUpdate (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x


private theorem scalar_root_local_bounds {U : Set ℝ} {f : ℝ → ℝ} {α : ℝ}
    (hU : IsOpen U) (hα : α ∈ U) (hf : ContDiffOn ℝ 2 f U) (hderiv : deriv f α ≠ 0) :
    ∃ R m : ℝ, ∃ Mnn : NNReal, 0 < R ∧ 0 < m ∧ 0 < (Mnn : ℝ) ∧
      (∀ y, |y - α| ≤ R → m ≤ |deriv f y|) ∧
      LipschitzOnWith Mnn (deriv f) (Icc (α - R) (α + R)) ∧
      Icc (α - R) (α + R) ⊆ U := by
  have hderivCont : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU (by norm_num)
  have hderivAt : ContinuousAt (deriv f) α := hderivCont.continuousAt (hU.mem_nhds hα)
  obtain ⟨u, hu, huU⟩ := (Metric.mem_nhds_iff.mp (hU.mem_nhds hα))
  obtain ⟨d, hd, hclose⟩ :=
    (Metric.continuousAt_iff.mp hderivAt) (|deriv f α| / 2) (by positivity)
  let R : ℝ := min (u / 2) (d / 2)
  have hRpos : 0 < R := by dsimp [R]; exact lt_min (half_pos hu) (half_pos hd)
  have hRu : R < u := by dsimp [R]; linarith [min_le_left (u / 2) (d / 2)]
  have hRd : R < d := by dsimp [R]; linarith [min_le_right (u / 2) (d / 2)]
  have hderivLower : ∀ y : ℝ, |y - α| ≤ R → |deriv f α| / 2 ≤ |deriv f y| := by
    intro y hy
    have hydist : dist y α ≤ R := by simpa [dist_eq_norm, Real.norm_eq_abs] using hy
    have hyclose : dist (deriv f y) (deriv f α) < |deriv f α| / 2 :=
      hclose (lt_of_le_of_lt hydist hRd)
    have hyclose' : |deriv f y - deriv f α| < |deriv f α| / 2 := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hyclose
    have htri : |deriv f α| ≤ |deriv f y| + |deriv f y - deriv f α| := by
      have hrev := abs_sub_abs_le_abs_sub (deriv f α) (deriv f y)
      have hcomm : |deriv f α - deriv f y| = |deriv f y - deriv f α| := abs_sub_comm _ _
      linarith
    dsimp [R] at hy
    linarith
  have hfderiv : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hsecondCont : ContinuousOn (iteratedDeriv 2 f) U := by
    have h := hfderiv.continuousOn_deriv_of_isOpen hU (by norm_num)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  let J : Set ℝ := Icc (α - R) (α + R)
  have hJcenter : α ∈ J := by simp [J, le_of_lt hRpos]
  have hJbound : ∀ y ∈ J, |y - α| ≤ R := by
    intro y hy
    change y ∈ Icc (α - R) (α + R) at hy
    rcases hy with ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> linarith
  have hJsubset : J ⊆ U := by
    intro y hy
    have hydist : dist y α ≤ R := by simpa [dist_eq_norm, Real.norm_eq_abs] using hJbound y hy
    exact huU (by simpa [Metric.mem_ball] using lt_of_le_of_lt hydist hRu)
  have hAbsCont : ContinuousOn (fun y : ℝ => |iteratedDeriv 2 f y|) J := by
    exact continuous_abs.continuousOn.comp (hsecondCont.mono hJsubset)
      (by intro y hy; exact Set.mem_univ _)
  let M₀ : ℝ := sSup ((fun y : ℝ => |iteratedDeriv 2 f y|) '' J)
  have hM₀bdd : BddAbove ((fun y : ℝ => |iteratedDeriv 2 f y|) '' J) :=
    isCompact_Icc.bddAbove_image hAbsCont
  have hM₀bound : ∀ y ∈ J, |iteratedDeriv 2 f y| ≤ M₀ := by
    intro y hy
    exact le_csSup hM₀bdd ⟨y, hy, rfl⟩
  have hM₀nonneg : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀bound α hJcenter)
  let M : ℝ := M₀ + 1
  have hMpos : 0 < M := by dsimp [M]; linarith
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  have hsecondBound : ∀ y ∈ J, |iteratedDeriv 2 f y| ≤ M := by
    intro y hy
    dsimp [M]
    exact (hM₀bound y hy).trans (by linarith)
  have hiter : deriv (deriv f) = iteratedDeriv 2 f := by
    symm
    simp [iteratedDeriv_succ]
  have hdfDiff : DifferentiableOn ℝ (deriv f) U := hfderiv.differentiableOn_one
  let Mnn : NNReal := ⟨M, hMnonneg⟩
  have hLip : LipschitzOnWith Mnn (deriv f) J := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro y hy
      exact (hdfDiff y (hJsubset hy)).differentiableAt (hU.mem_nhds (hJsubset hy))
    · intro y hy
      have hnorm : ‖fderiv ℝ (deriv f) y‖ ≤ M := by
        rw [← norm_deriv_eq_norm_fderiv, hiter]
        simpa [Real.norm_eq_abs] using hsecondBound y hy
      apply NNReal.coe_le_coe.1
      change ‖fderiv ℝ (deriv f) y‖ ≤ M
      exact hnorm
    · change Convex ℝ (Icc (α - R) (α + R))
      exact convex_Icc (𝕜 := ℝ) (α - R) (α + R)
  have hmpos : 0 < |deriv f α| / 2 := by exact half_pos (abs_pos.mpr hderiv)
  refine ⟨R, |deriv f α| / 2, Mnn, hRpos, hmpos, ?_, ?_, hLip, ?_⟩
  · exact hMpos
  · intro y hy
    exact hderivLower y hy
  · exact hJsubset

/-- Local quadratic convergence of Newton iteration at a simple zero. -/
@[book_ref "na-thm-newton"]
theorem newton_local_quadratic
    {U : Set ℝ} {f : ℝ → ℝ} {α : ℝ} (hU : IsOpen U) (hα : α ∈ U)
    (hf : ContDiffOn ℝ 2 f U) (hroot : f α = 0) (hderiv : deriv f α ≠ 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x₀ : ℝ, |x₀ - α| ≤ r →
      (∀ k : ℕ,
        (((newtonUpdate f)^[k] x₀ ∈ Icc (α - r) (α + r)) ∧
          deriv f ((newtonUpdate f)^[k] x₀) ≠ 0) ∧
        |(newtonUpdate f)^[k + 1] x₀ - α| ≤ C * |(newtonUpdate f)^[k] x₀ - α| ^ 2) ∧
      Tendsto (fun k : ℕ => (newtonUpdate f)^[k] x₀) atTop (𝓝 α) := by
  have hderivCont : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU (by norm_num)
  have hderivAt : ContinuousAt (deriv f) α := hderivCont.continuousAt (hU.mem_nhds hα)
  obtain ⟨u, hu, huU⟩ := (Metric.mem_nhds_iff.mp (hU.mem_nhds hα))
  obtain ⟨d, hd, hclose⟩ :=
    (Metric.continuousAt_iff.mp hderivAt) (|deriv f α| / 2) (by positivity)
  let R : ℝ := min (u / 2) (d / 2)
  have hRpos : 0 < R := by dsimp [R]; exact lt_min (half_pos hu) (half_pos hd)
  have hRu : R < u := by dsimp [R]; linarith [min_le_left (u / 2) (d / 2)]
  have hRd : R < d := by dsimp [R]; linarith [min_le_right (u / 2) (d / 2)]
  have hderivLower : ∀ y : ℝ, |y - α| ≤ R → |deriv f α| / 2 ≤ |deriv f y| := by
    intro y hy
    have hydist : dist y α ≤ R := by simpa [dist_eq_norm, Real.norm_eq_abs] using hy
    have hyclose : dist (deriv f y) (deriv f α) < |deriv f α| / 2 := hclose (lt_of_le_of_lt hydist hRd)
    have hyclose' : |deriv f y - deriv f α| < |deriv f α| / 2 := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hyclose
    have htri : |deriv f α| ≤ |deriv f y| + |deriv f y - deriv f α| := by
      have hrev := abs_sub_abs_le_abs_sub (deriv f α) (deriv f y)
      have hcomm : |deriv f α - deriv f y| = |deriv f y - deriv f α| := abs_sub_comm _ _
      linarith
    dsimp [R] at hy
    linarith
  have hfderiv : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hsecondCont : ContinuousOn (iteratedDeriv 2 f) U := by
    have h := hfderiv.continuousOn_deriv_of_isOpen hU (by norm_num)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  let J : Set ℝ := Icc (α - R) (α + R)
  have hJcenter : α ∈ J := by
    simp [J, le_of_lt hRpos]
  have hJbound : ∀ y ∈ J, |y - α| ≤ R := by
    intro y hy
    change y ∈ Icc (α - R) (α + R) at hy
    rcases hy with ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> linarith
  have hJsubset : J ⊆ U := by
    intro y hy
    have hydist : dist y α ≤ R := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hJbound y hy
    exact huU (by simpa [Metric.mem_ball] using lt_of_le_of_lt hydist hRu)
  have hAbsCont : ContinuousOn (fun y : ℝ => |iteratedDeriv 2 f y|) J := by
    exact continuous_abs.continuousOn.comp (hsecondCont.mono hJsubset)
      (by intro y hy; exact Set.mem_univ _)
  let M₀ : ℝ := sSup ((fun y : ℝ => |iteratedDeriv 2 f y|) '' J)
  have hM₀bdd : BddAbove ((fun y : ℝ => |iteratedDeriv 2 f y|) '' J) :=
    isCompact_Icc.bddAbove_image hAbsCont
  have hM₀bound : ∀ y ∈ J, |iteratedDeriv 2 f y| ≤ M₀ := by
    intro y hy
    exact le_csSup hM₀bdd ⟨y, hy, rfl⟩
  have hM₀nonneg : 0 ≤ M₀ := by
    exact (abs_nonneg _).trans (hM₀bound α hJcenter)
  let M : ℝ := M₀ + 1
  have hMpos : 0 < M := by dsimp [M]; linarith
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  have hsecondBound : ∀ y ∈ J, |iteratedDeriv 2 f y| ≤ M := by
    intro y hy
    dsimp [M]
    exact (hM₀bound y hy).trans (by linarith)
  have hiter : deriv (deriv f) = iteratedDeriv 2 f := by
    symm
    simp [iteratedDeriv_succ]
  have hdfDiff : DifferentiableOn ℝ (deriv f) U := hfderiv.differentiableOn_one
  let Mnn : NNReal := ⟨M, hMnonneg⟩
  have hLip : LipschitzOnWith Mnn (deriv f) J := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro y hy
      exact (hdfDiff y (hJsubset hy)).differentiableAt (hU.mem_nhds (hJsubset hy))
    · intro y hy
      have hnorm : ‖fderiv ℝ (deriv f) y‖ ≤ M := by
        rw [← norm_deriv_eq_norm_fderiv, hiter]
        simpa [Real.norm_eq_abs] using hsecondBound y hy
      apply NNReal.coe_le_coe.1
      change ‖fderiv ℝ (deriv f) y‖ ≤ M
      exact hnorm
    · change Convex ℝ (Icc (α - R) (α + R))
      exact convex_Icc (𝕜 := ℝ) (α - R) (α + R)
  have hfdiffF : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  let m : ℝ := |deriv f α| / 2
  have hmpos : 0 < m := by dsimp [m]; exact half_pos (abs_pos.mpr hderiv)
  let C : ℝ := M / m
  have hCpos : 0 < C := by dsimp [C]; exact div_pos hMpos hmpos
  let r : ℝ := min R (1 / (2 * C))
  have hrpos : 0 < r := lt_min hRpos (by positivity)
  have hCrhalf : C * r ≤ 1 / 2 := by
    calc
      C * r ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right R (1 / (2 * C))) hCpos.le
      _ = 1 / 2 := by field_simp [ne_of_gt hCpos]
  have hCrlt : C * r < 1 := by linarith
  have hIterLocal (x : ℝ) (hx : |x - α| ≤ r) : x ∈ J := by
    have hxR : |x - α| ≤ R := hx.trans (min_le_left R (1 / (2 * C)))
    change x ∈ Icc (α - R) (α + R)
    rw [mem_Icc]
    rw [abs_le] at hxR
    constructor <;> linarith
  have hNewtonError (x : ℝ) (hx : |x - α| ≤ r) :
      |newtonUpdate f x - α| ≤ C * |x - α| ^ 2 := by
    by_cases hxa : x = α
    · subst x
      simp [newtonUpdate, hroot]
    · have hxR : |x - α| ≤ R := hx.trans (min_le_left R (1 / (2 * C)))
      have hxJ := hIterLocal x hx
      have hdfxLower : m ≤ |deriv f x| := by
        dsimp [m]
        exact hderivLower x hxR
      have hdfxne : deriv f x ≠ 0 := by
        intro hzero
        rw [hzero, abs_zero] at hdfxLower
        linarith [hmpos]
      rcases lt_or_gt_of_ne hxa with hxaLt | haxLt
      · have hIcc : Icc x α ⊆ J :=
          Icc_subset_Icc (mem_Icc.mp hxJ).1 (mem_Icc.mp hJcenter).2
        have hfc : ContinuousOn f (Icc x α) := hf.continuousOn.mono (hIcc.trans hJsubset)
        have hfd : DifferentiableOn ℝ f (Ioo x α) :=
          hfdiffF.mono (Ioo_subset_Icc_self.trans (hIcc.trans hJsubset))
        obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f hxaLt hfc hfd
        have hξJ : ξ ∈ J := hIcc ⟨hξ.1.le, hξ.2.le⟩
        have hξnear : |x - ξ| ≤ |x - α| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hξ.1.le), abs_of_nonpos (sub_nonpos.mpr hxaLt.le)]
          linarith [hξ.1, hξ.2]
        have hden : α - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxa)
        rw [hroot] at hξeq
        field_simp [hden] at hξeq
        have hfx : f x = deriv f ξ * (x - α) := by nlinarith [hξeq]
        have hderivDiff : |deriv f x - deriv f ξ| ≤ M * |x - α| := by
          have hd := hLip.dist_le_mul x hxJ ξ hξJ
          have hlocal : |deriv f x - deriv f ξ| ≤ M * |x - ξ| := by
            simpa [dist_eq_norm, Real.norm_eq_abs, show (Mnn : ℝ) = M from rfl] using hd
          exact hlocal.trans (mul_le_mul_of_nonneg_left hξnear hMnonneg)
        have hformula : newtonUpdate f x - α =
            ((deriv f x - deriv f ξ) / deriv f x) * (x - α) := by
          simp only [newtonUpdate]
          rw [hfx]
          field_simp [hdfxne]
          ring
        have hrecip : 1 / |deriv f x| ≤ 1 / m := one_div_le_one_div_of_le hmpos hdfxLower
        have hfrac : |deriv f x - deriv f ξ| / |deriv f x| ≤ C * |x - α| := by
          calc
            |deriv f x - deriv f ξ| / |deriv f x| =
                |deriv f x - deriv f ξ| * (1 / |deriv f x|) := by rw [div_eq_mul_inv, one_div]
            _ ≤ |deriv f x - deriv f ξ| * (1 / m) :=
              mul_le_mul_of_nonneg_left hrecip (abs_nonneg _)
            _ ≤ (M * |x - α|) * (1 / m) :=
              mul_le_mul_of_nonneg_right hderivDiff (by positivity)
            _ = C * |x - α| := by dsimp [C]; field_simp [ne_of_gt hmpos]
        calc
          |newtonUpdate f x - α| =
              (|deriv f x - deriv f ξ| / |deriv f x|) * |x - α| := by
            rw [hformula, abs_mul, abs_div]
          _ ≤ (C * |x - α|) * |x - α| :=
            mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
          _ = C * |x - α| ^ 2 := by ring
      · have hIcc : Icc α x ⊆ J :=
          Icc_subset_Icc (mem_Icc.mp hJcenter).1 (mem_Icc.mp hxJ).2
        have hfc : ContinuousOn f (Icc α x) := hf.continuousOn.mono (hIcc.trans hJsubset)
        have hfd : DifferentiableOn ℝ f (Ioo α x) :=
          hfdiffF.mono (Ioo_subset_Icc_self.trans (hIcc.trans hJsubset))
        obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f haxLt hfc hfd
        have hξJ : ξ ∈ J := hIcc ⟨hξ.1.le, hξ.2.le⟩
        have hξnear : |x - ξ| ≤ |x - α| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.2.le), abs_of_nonneg (sub_nonneg.mpr haxLt.le)]
          linarith [hξ.1, hξ.2]
        have hden : x - α ≠ 0 := sub_ne_zero.mpr hxa
        rw [hroot] at hξeq
        field_simp [hden] at hξeq
        have hfx : f x = deriv f ξ * (x - α) := by nlinarith [hξeq]
        have hderivDiff : |deriv f x - deriv f ξ| ≤ M * |x - α| := by
          have hd := hLip.dist_le_mul x hxJ ξ hξJ
          have hlocal : |deriv f x - deriv f ξ| ≤ M * |x - ξ| := by
            simpa [dist_eq_norm, Real.norm_eq_abs, show (Mnn : ℝ) = M from rfl] using hd
          exact hlocal.trans (mul_le_mul_of_nonneg_left hξnear hMnonneg)
        have hformula : newtonUpdate f x - α =
            ((deriv f x - deriv f ξ) / deriv f x) * (x - α) := by
          simp only [newtonUpdate]
          rw [hfx]
          field_simp [hdfxne]
          ring
        have hrecip : 1 / |deriv f x| ≤ 1 / m := one_div_le_one_div_of_le hmpos hdfxLower
        have hfrac : |deriv f x - deriv f ξ| / |deriv f x| ≤ C * |x - α| := by
          calc
            |deriv f x - deriv f ξ| / |deriv f x| =
                |deriv f x - deriv f ξ| * (1 / |deriv f x|) := by rw [div_eq_mul_inv, one_div]
            _ ≤ |deriv f x - deriv f ξ| * (1 / m) :=
              mul_le_mul_of_nonneg_left hrecip (abs_nonneg _)
            _ ≤ (M * |x - α|) * (1 / m) :=
              mul_le_mul_of_nonneg_right hderivDiff (by positivity)
            _ = C * |x - α| := by dsimp [C]; field_simp [ne_of_gt hmpos]
        calc
          |newtonUpdate f x - α| =
              (|deriv f x - deriv f ξ| / |deriv f x|) * |x - α| := by
            rw [hformula, abs_mul, abs_div]
          _ ≤ (C * |x - α|) * |x - α| :=
            mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
          _ = C * |x - α| ^ 2 := by ring
  have hlinear (x : ℝ) (hx : |x - α| ≤ r) :
      |newtonUpdate f x - α| ≤ (C * r) * |x - α| := by
    calc
      |newtonUpdate f x - α| ≤ C * |x - α| ^ 2 := hNewtonError x hx
      _ = (C * |x - α|) * |x - α| := by ring
      _ ≤ (C * |x - α|) * r :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg hCpos.le (abs_nonneg _))
      _ = (C * r) * |x - α| := by ring
  have hIterBound (x₀ : ℝ) (hx₀ : |x₀ - α| ≤ r) :
      ∀ k : ℕ, |(newtonUpdate f)^[k] x₀ - α| ≤ r := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
        have hstep := hlinear ((newtonUpdate f)^[k] x₀) ih
        have hstep' : |(newtonUpdate f)^[k + 1] x₀ - α| ≤ (C * r) * |(newtonUpdate f)^[k] x₀ - α| := by
          simpa only [Function.iterate_succ_apply'] using hstep
        calc
          |(newtonUpdate f)^[k + 1] x₀ - α| ≤ (C * r) * |(newtonUpdate f)^[k] x₀ - α| := hstep'
          _ ≤ 1 * |(newtonUpdate f)^[k] x₀ - α| :=
            mul_le_mul_of_nonneg_right hCrlt.le (abs_nonneg _)
          _ = |(newtonUpdate f)^[k] x₀ - α| := one_mul _
          _ ≤ r := ih
  have hdecay (x₀ : ℝ) (hx₀ : |x₀ - α| ≤ r) :
      ∀ k : ℕ, |(newtonUpdate f)^[k] x₀ - α| ≤ |x₀ - α| * (C * r) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep := hlinear ((newtonUpdate f)^[k] x₀) (hIterBound x₀ hx₀ k)
        have hstep' : |(newtonUpdate f)^[k + 1] x₀ - α| ≤ (C * r) * |(newtonUpdate f)^[k] x₀ - α| := by
          simpa only [Function.iterate_succ_apply'] using hstep
        calc
          |(newtonUpdate f)^[k + 1] x₀ - α| ≤ (C * r) * |(newtonUpdate f)^[k] x₀ - α| := hstep'
          _ ≤ (C * r) * (|x₀ - α| * (C * r) ^ k) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg hCpos.le hrpos.le)
          _ = |x₀ - α| * (C * r) ^ (k + 1) := by rw [pow_succ]; ring
  have hconv (x₀ : ℝ) (hx₀ : |x₀ - α| ≤ r) :
      Tendsto (fun k : ℕ => (newtonUpdate f)^[k] x₀) atTop (𝓝 α) := by
    have hpow : Tendsto (fun k : ℕ => (C * r) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hCpos.le hrpos.le) hCrlt
    have hupper : Tendsto (fun k : ℕ => |x₀ - α| * (C * r) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hpow)
    have herr : Tendsto (fun k : ℕ => |(newtonUpdate f)^[k] x₀ - α|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun k => abs_nonneg _) (Filter.Eventually.of_forall (hdecay x₀ hx₀))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using herr
  refine ⟨r, C, hrpos, hCpos, ?_⟩
  intro x₀ hx₀
  constructor
  · intro k
    have hk := hIterBound x₀ hx₀ k
    have hmem : (newtonUpdate f)^[k] x₀ ∈ Icc (α - r) (α + r) := by
      rw [mem_Icc]
      rw [abs_le] at hk
      constructor <;> linarith
    constructor
    · constructor
      · exact hmem
      · have hkR : |(newtonUpdate f)^[k] x₀ - α| ≤ R :=
            hk.trans (min_le_left R (1 / (2 * C)))
        have hderivIter : deriv f ((newtonUpdate f)^[k] x₀) ≠ 0 := by
          intro hz
          have hlow := hderivLower ((newtonUpdate f)^[k] x₀) hkR
          rw [hz, abs_zero] at hlow
          change m ≤ 0 at hlow
          linarith
        exact hderivIter
    · simpa only [Function.iterate_succ_apply'] using
        hNewtonError ((newtonUpdate f)^[k] x₀) hk
  · exact hconv x₀ hx₀
/-- The scalar secant update, with the two nondegeneracy conditions stated in the text. -/
@[book_ref "na-def-newton-secant"]
noncomputable def IsSecantUpdate (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : Prop :=
  x₀ ≠ x₁ ∧ f x₀ ≠ f x₁ ∧
    x₂ = x₁ - f x₁ * (x₁ - x₀) / (f x₁ - f x₀)

/-- Fibonacci exponents for the two-step error recurrence of the secant method. -/
def secantFibonacci (k : ℕ) : ℕ := Nat.fib (k + 1)

@[simp] theorem secantFibonacci_zero : secantFibonacci 0 = 1 := by simp [secantFibonacci]
@[simp] theorem secantFibonacci_one : secantFibonacci 1 = 1 := by simp [secantFibonacci]

theorem secantFibonacci_add_two (n : ℕ) :
    secantFibonacci (n + 2) = secantFibonacci (n + 1) + secantFibonacci n := by
  simpa [secantFibonacci, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    Nat.fib_add_two (n := n + 1)

/-- A two-step multiplicative error bound yields Fibonacci-power decay. -/
theorem secant_product_decay (δ : ℝ) (hδ : 0 ≤ δ) (d : ℕ → ℝ)
    (hd : ∀ k, 0 ≤ d k) (h0 : d 0 ≤ δ) (h1 : d 1 ≤ δ)
    (hstep : ∀ k, d (k + 2) ≤ d (k + 1) * d k) :
    ∀ k, d k ≤ δ ^ secantFibonacci k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk0 : k = 0
      · subst k
        simpa [secantFibonacci] using h0
      by_cases hk1 : k = 1
      · subst k
        simpa [secantFibonacci] using h1
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := by
          refine ⟨k - 2, ?_⟩
          omega
        have hn₁ : d (n + 1) ≤ δ ^ secantFibonacci (n + 1) := ih (n + 1) (by omega)
        have hn : d n ≤ δ ^ secantFibonacci n := ih n (by omega)
        calc
          d (n + 2) ≤ d (n + 1) * d n := hstep n
          _ ≤ δ ^ secantFibonacci (n + 1) * δ ^ secantFibonacci n :=
            mul_le_mul hn₁ hn (hd n) (pow_nonneg hδ _)
          _ = δ ^ secantFibonacci (n + 2) := by
            rw [← pow_add, secantFibonacci_add_two]

/-- The Fibonacci exponents dominate the golden-ratio powers from the text. -/
theorem secantFibonacci_golden_lower_bound (k : ℕ) :
    (secantFibonacci k : ℝ) ≥ Real.goldenRatio ^ (k - 1) := by
  have h : ∀ n : ℕ, (secantFibonacci n : ℝ) ≥ Real.goldenRatio ^ (n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases h0 : n = 0
        · subst n
          simp [secantFibonacci]
        by_cases h1 : n = 1
        · subst n
          simp [secantFibonacci]
        by_cases h2 : n = 2
        · subst n
          simp only [secantFibonacci, Nat.reduceSub, pow_one]
          exact (le_of_lt Real.goldenRatio_lt_two)
        · have hn3 : 3 ≤ n := by omega
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := by
            refine ⟨n - 3, ?_⟩
            omega
          have hm1 : m + 1 < m + 3 := by omega
          have hm2 : m + 2 < m + 3 := by omega
          have hprev := ih (m + 2) hm2
          have hprevprev := ih (m + 1) hm1
          calc
            (secantFibonacci (m + 3) : ℝ) =
                (secantFibonacci (m + 2) : ℝ) + (secantFibonacci (m + 1) : ℝ) := by
              rw [show m + 3 = (m + 1) + 2 by omega, secantFibonacci_add_two, Nat.cast_add]
            _ ≥ Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := add_le_add hprev hprevprev
            _ = Real.goldenRatio ^ (m + 2) := by
              calc
                _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by
                  rw [pow_succ]
                  ring
                _ = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by rw [Real.goldenRatio_sq]
                _ = Real.goldenRatio ^ (m + 2) := by
                  rw [← pow_add]
  exact h k

/-- The product bound implies the golden-ratio exponent for every positive index. -/
theorem secant_product_decay_golden (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (h0 : d 0 ≤ δ) (h1 : d 1 ≤ δ)
    (hstep : ∀ k, d (k + 2) ≤ d (k + 1) * d k) :
    ∀ k, d k ≤ Real.rpow δ (Real.goldenRatio ^ (k - 1)) := by
  intro k
  calc
    d k ≤ δ ^ secantFibonacci k :=
      secant_product_decay δ (le_of_lt hδ) d hd h0 h1 hstep k
    _ = Real.rpow δ (secantFibonacci k : ℝ) := by
      symm
      exact Real.rpow_natCast δ _
    _ ≤ Real.rpow δ (Real.goldenRatio ^ (k - 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ'.le (secantFibonacci_golden_lower_bound k)

/-- Re-indexing the Fibonacci exponent gives the textbook `φ^k` rate. -/
theorem secant_product_golden_rate (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (h0 : d 0 ≤ δ) (h1 : d 1 ≤ δ)
    (hstep : ∀ k, d (k + 2) ≤ d (k + 1) * d k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ k, d k ≤ Real.rpow ρ (Real.goldenRatio ^ k) := by
  let ρ : ℝ := Real.rpow δ (1 / Real.goldenRatio)
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hinv : 1 / Real.goldenRatio ≤ 1 := by
    rw [div_le_iff₀ hφ]
    nlinarith
  have hρpos : 0 < ρ := by dsimp [ρ]; exact Real.rpow_pos_of_pos hδ _
  have hρlt : ρ < 1 := by
    dsimp [ρ]
    calc
      Real.rpow δ (1 / Real.goldenRatio) < Real.rpow δ 0 :=
        Real.rpow_lt_rpow_of_exponent_gt hδ hδ' (by positivity)
      _ = 1 := Real.rpow_zero δ
  refine ⟨ρ, hρpos, hρlt, ?_⟩
  intro k
  have hshift := secant_product_decay_golden δ hδ hδ' d hd h0 h1 hstep k
  by_cases hk : 1 ≤ k
  · have hexp : (1 / Real.goldenRatio) * Real.goldenRatio ^ k = Real.goldenRatio ^ (k - 1) := by
      calc
        (1 / Real.goldenRatio) * Real.goldenRatio ^ k =
            (1 / Real.goldenRatio) * (Real.goldenRatio ^ (k - 1) * Real.goldenRatio) := by
          rw [← Nat.sub_add_cancel hk, pow_succ]
          have hkexp : k - 1 + 1 - 1 = k - 1 := by omega
          rw [hkexp]
        _ = Real.goldenRatio ^ (k - 1) := by field_simp [ne_of_gt hφ]
    calc
      d k ≤ Real.rpow δ (Real.goldenRatio ^ (k - 1)) := hshift
      _ = Real.rpow ρ (Real.goldenRatio ^ k) := by
        dsimp [ρ]
        rw [← Real.rpow_mul (le_of_lt hδ)]
        rw [hexp.symm]
  · have hk0 : k = 0 := by omega
    subst k
    calc
      d 0 ≤ Real.rpow δ (Real.goldenRatio ^ (0 - 1)) := hshift
      _ = δ := by simp [Real.rpow_one]
      _ ≤ Real.rpow δ (1 / Real.goldenRatio) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ'.le hinv
      _ = Real.rpow ρ (Real.goldenRatio ^ 0) := by simp [ρ]

private theorem secant_dslope_deriv_bound {f : ℝ → ℝ} {lo hi α x : ℝ} {M : NNReal}
    (hα : α ∈ Icc lo hi) (hx : x ∈ Icc lo hi)
    (hf : ContinuousOn f (Icc lo hi))
    (hfd : ∀ y ∈ Icc lo hi, DifferentiableAt ℝ f y)
    (hLip : LipschitzOnWith M (deriv f) (Icc lo hi)) (hxa : x ≠ α) :
    |deriv (dslope f α) x| ≤ (M : ℝ) := by
  have hcontSeg (u v : ℝ) (hu : lo ≤ u) (hv : v ≤ hi) :
      ContinuousOn f (Icc u v) := by
    apply hf.mono
    intro y hy
    exact ⟨hu.trans hy.1, hy.2.trans hv⟩
  have hdiffSeg (u v : ℝ) (hu : lo ≤ u) (hv : v ≤ hi) :
      DifferentiableOn ℝ f (Ioo u v) := by
    intro y hy
    apply (hfd y ?_).differentiableWithinAt
    exact ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩
  have hnum : HasDerivAt (fun y : ℝ => f y - f α) (deriv f x) x :=
    (hfd x hx).hasDerivAt.sub_const (f α)
  have hden : HasDerivAt (fun y : ℝ => y - α) 1 x :=
    (hasDerivAt_id x).sub_const α
  have hquot : HasDerivAt (fun y : ℝ => (f y - f α) / (y - α))
      ((deriv f x * (x - α) - (f x - f α)) / (x - α) ^ 2) x := by
    convert hnum.div hden (sub_ne_zero.mpr hxa) using 1; ring
  have hslope : slope f α = fun y : ℝ => (f y - f α) / (y - α) := by
    funext y
    exact slope_def_field f α y
  have hevent : dslope f α =ᶠ[𝓝 x] slope f α :=
    dslope_eventuallyEq_slope_of_ne f hxa
  have hratio : deriv (dslope f α) x =
      (deriv f x * (x - α) - (f x - f α)) / (x - α) ^ 2 := by
    calc
      deriv (dslope f α) x = deriv (slope f α) x := hevent.deriv_eq
      _ = deriv (fun y : ℝ => (f y - f α) / (y - α)) x := by rw [hslope]
      _ = (deriv f x * (x - α) - (f x - f α)) / (x - α) ^ 2 := hquot.deriv
  have hfactor : f x - f α = (x - α) * dslope f α x := by
    simpa [smul_eq_mul] using (sub_smul_dslope f α x).symm
  have hderivFormula : deriv (dslope f α) x =
      (deriv f x - dslope f α x) / (x - α) := by
    rw [hratio, hfactor]
    field_simp [sub_ne_zero.mpr hxa]
  have hMnonneg : 0 ≤ (M : ℝ) := NNReal.coe_nonneg M
  have finish (c : ℝ) (hc : c ∈ Icc lo hi)
      (hqx : dslope f α x = deriv f c) (hdist : |x - c| ≤ |x - α|) :
      |deriv (dslope f α) x| ≤ (M : ℝ) := by
    rw [hderivFormula, hqx]
    have hLipxc : |deriv f x - deriv f c| ≤ (M : ℝ) * |x - c| := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul x hx c hc
    have hdenpos : 0 < |x - α| := abs_pos.mpr (sub_ne_zero.mpr hxa)
    calc
      |(deriv f x - deriv f c) / (x - α)| =
          |deriv f x - deriv f c| / |x - α| := abs_div _ _
      _ ≤ ((M : ℝ) * |x - c|) / |x - α| :=
        div_le_div_of_nonneg_right hLipxc (abs_nonneg _)
      _ ≤ ((M : ℝ) * |x - α|) / |x - α| :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdist hMnonneg) (abs_nonneg _)
      _ = (M : ℝ) := by field_simp [ne_of_gt hdenpos]
  rcases lt_or_gt_of_ne (Ne.symm hxa) with hαx | hxα
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope' f hαx
      (hcontSeg α x hα.1 hx.2) (hdiffSeg α x hα.1 hx.2)
    have hcJ : c ∈ Icc lo hi := ⟨hα.1.trans hc.1.le, hc.2.le.trans hx.2⟩
    have hqx : dslope f α x = deriv f c := by
      calc
        dslope f α x = slope f α x := dslope_of_ne f hxa
        _ = deriv f c := hderiv.symm
    have hdist : |x - c| ≤ |x - α| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hc.2.le), abs_of_nonneg (sub_nonneg.mpr hαx.le)]
      linarith [hc.1]
    exact finish c hcJ hqx hdist
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope' f hxα
      (hcontSeg x α hx.1 hα.2) (hdiffSeg x α hx.1 hα.2)
    have hcJ : c ∈ Icc lo hi := ⟨hx.1.trans hc.1.le, hc.2.le.trans hα.2⟩
    have hqx : dslope f α x = deriv f c := by
      calc
        dslope f α x = slope f α x := dslope_of_ne f hxa
        _ = slope f x α := slope_comm f α x
        _ = deriv f c := hderiv.symm
    have hdist : |x - c| ≤ |x - α| := by
      rw [abs_of_neg (by linarith [hc.1]), abs_of_neg (by linarith [hxα]) ]
      linarith [hc.2]
    exact finish c hcJ hqx hdist

/-- A derivative bound on an interval controls the endpoint difference by the MVT. -/
private theorem abs_sub_le_of_deriv_bound {g : ℝ → ℝ} {u v C : ℝ}
    (huv : u < v) (hcont : ContinuousOn g (Icc u v))
    (hdiff : DifferentiableOn ℝ g (Ioo u v))
    (hbound : ∀ y ∈ Ioo u v, |deriv g y| ≤ C) :
    |g v - g u| ≤ C * |v - u| := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope g huv hcont hdiff
  have hidentity : g v - g u = (v - u) * deriv g c := by
    rw [hderiv]
    field_simp [ne_of_gt huv]
  calc
    |g v - g u| = |v - u| * |deriv g c| := by rw [hidentity, abs_mul]
    _ ≤ |v - u| * C := mul_le_mul_of_nonneg_left (hbound c hc) (abs_nonneg _)
    _ = C * |v - u| := by ring

/-- The root divided difference is `M`-Lipschitz on an interval when `f'` is. -/
private theorem secant_dslope_lipschitz {f : ℝ → ℝ} {lo hi α a b : ℝ} {M : NNReal}
    (hα : α ∈ Icc lo hi) (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi)
    (hf : ContinuousOn f (Icc lo hi))
    (hfd : ∀ y ∈ Icc lo hi, DifferentiableAt ℝ f y)
    (hLip : LipschitzOnWith M (deriv f) (Icc lo hi)) :
    |dslope f α b - dslope f α a| ≤ (M : ℝ) * |b - a| := by
  have hqcont : ContinuousOn (dslope f α) (Icc lo hi) := by
    intro y hy
    by_cases hya : y = α
    · subst y
      exact (continuousAt_dslope_same.2 (hfd α hα)).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hya).2 ((hfd y hy).continuousAt)).continuousWithinAt
  have hqcontSeg (u v : ℝ) (hu : lo ≤ u) (hv : v ≤ hi) :
      ContinuousOn (dslope f α) (Icc u v) := by
    apply hqcont.mono
    intro y hy
    exact ⟨hu.trans hy.1, hy.2.trans hv⟩
  have hqdiffSeg (u v : ℝ) (hu : lo ≤ u) (hv : v ≤ hi)
      (hnoα : ∀ y ∈ Ioo u v, y ≠ α) : DifferentiableOn ℝ (dslope f α) (Ioo u v) := by
    intro y hy
    have hyJ : y ∈ Icc lo hi := ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩
    exact ((differentiableAt_dslope_of_ne (hnoα y hy)).2 (hfd y hyJ)).differentiableWithinAt
  have hqbound (y : ℝ) (hy : y ∈ Icc lo hi) (hya : y ≠ α) :
      |deriv (dslope f α) y| ≤ (M : ℝ) :=
    secant_dslope_deriv_bound hα hy hf hfd hLip hya
  have hordered (u v : ℝ) (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
      (huv : u ≤ v) : |dslope f α v - dslope f α u| ≤ (M : ℝ) * |v - u| := by
    by_cases huvEq : u = v
    · subst v
      simp
    · have huvlt : u < v := lt_of_le_of_ne huv huvEq
      by_cases hbetween : u < α ∧ α < v
      · have hleftBound : ∀ y ∈ Ioo u α, |deriv (dslope f α) y| ≤ (M : ℝ) := by
          intro y hy
          exact hqbound y ⟨hu.1.trans hy.1.le, hy.2.le.trans hα.2⟩ (ne_of_lt hy.2)
        have hrightBound : ∀ y ∈ Ioo α v, |deriv (dslope f α) y| ≤ (M : ℝ) := by
          intro y hy
          exact hqbound y ⟨hα.1.trans hy.1.le, hy.2.le.trans hv.2⟩ (ne_of_gt hy.1)
        have hleft := abs_sub_le_of_deriv_bound hbetween.1
          (hqcontSeg u α hu.1 hα.2)
          (hqdiffSeg u α hu.1 hα.2 (fun y hy => ne_of_lt hy.2)) hleftBound
        have hright := abs_sub_le_of_deriv_bound hbetween.2
          (hqcontSeg α v hα.1 hv.2)
          (hqdiffSeg α v hα.1 hv.2 (fun y hy => ne_of_gt hy.1)) hrightBound
        calc
          |dslope f α v - dslope f α u| =
          |(dslope f α v - dslope f α α) + (dslope f α α - dslope f α u)| := by congr 1; ring
          _ ≤ |dslope f α v - dslope f α α| + |dslope f α α - dslope f α u| := abs_add_le _ _
          _ ≤ (M : ℝ) * |v - α| + (M : ℝ) * |α - u| := add_le_add hright hleft
          _ = (M : ℝ) * |v - u| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hbetween.2.le),
              abs_of_nonneg (sub_nonneg.mpr hbetween.1.le),
              abs_of_nonneg (sub_nonneg.mpr (le_of_lt huvlt))]
            ring
      · have hnoα : ∀ y ∈ Ioo u v, y ≠ α := by
          intro y hy hya
          exact hbetween ⟨by simpa [hya] using hy.1, by simpa [hya] using hy.2⟩
        have hbound : ∀ y ∈ Ioo u v, |deriv (dslope f α) y| ≤ (M : ℝ) := by
          intro y hy
          exact hqbound y ⟨hu.1.trans hy.1.le, hy.2.le.trans hv.2⟩ (hnoα y hy)
        exact abs_sub_le_of_deriv_bound huvlt (hqcontSeg u v hu.1 hv.2)
          (hqdiffSeg u v hu.1 hv.2 hnoα) hbound
  by_cases hab : a ≤ b
  · exact hordered a b ha hb hab
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    have hrev := hordered b a hb ha hba
    calc
      |dslope f α b - dslope f α a| = |dslope f α a - dslope f α b| := abs_sub_comm _ _
      _ ≤ (M : ℝ) * |a - b| := hrev
      _ = (M : ℝ) * |b - a| := by rw [abs_sub_comm]

/-- One padded scalar secant step; after an exact hit the orbit stays at `α`. -/
noncomputable def secantStep (f : ℝ → ℝ) (α x₀ x₁ : ℝ) : ℝ :=
  if x₀ = α ∨ x₁ = α then α
  else x₁ - f x₁ * (x₁ - x₀) / (f x₁ - f x₀)

/-- The C² local secant product estimate from derivative bounds on a compact interval. -/
private theorem secant_step_error_on_interval {f : ℝ → ℝ} {lo hi α a b m : ℝ} {M : NNReal}
    (hroot : f α = 0) (hα : α ∈ Icc lo hi) (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi)
    (hf : ContinuousOn f (Icc lo hi))
    (hfd : ∀ y ∈ Icc lo hi, DifferentiableAt ℝ f y)
    (hLip : LipschitzOnWith M (deriv f) (Icc lo hi))
    (hm : 0 < m) (hderiv : ∀ y ∈ Icc lo hi, m ≤ |deriv f y|)
    (hab : a ≠ b) (haα : a ≠ α) (hbα : b ≠ α) :
    |secantStep f α a b - α| ≤ (1 + (M : ℝ) / m) * |a - α| * |b - α| := by
  have hfcontSeg (u v : ℝ) (hu : lo ≤ u) (hv : v ≤ hi) : ContinuousOn f (Icc u v) := by
    apply hf.mono
    intro y hy
    exact ⟨hu.trans hy.1, hy.2.trans hv⟩
  have hfdiffSeg (u v : ℝ) (hu : lo ≤ u) (hv : v ≤ hi) :
      DifferentiableOn ℝ f (Ioo u v) := by
    intro y hy
    exact (hfd y ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩).differentiableWithinAt
  have hMVT : ∃ c, (a < c ∧ c < b ∨ b < c ∧ c < a) ∧ deriv f c = slope f a b := by
    by_cases hablt : a < b
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope' f hablt
        (hfcontSeg a b ha.1 hb.2) (hfdiffSeg a b ha.1 hb.2)
      exact ⟨c, Or.inl hc, hderiv⟩
    · have hbal : b < a := lt_of_le_of_ne (le_of_not_gt hablt) (Ne.symm hab)
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope' f hbal
        (hfcontSeg b a hb.1 ha.2) (hfdiffSeg b a hb.1 ha.2)
      refine ⟨c, Or.inr hc, ?_⟩
      calc
        deriv f c = slope f b a := hderiv
        _ = slope f a b := slope_comm f b a
  obtain ⟨c, hc, hMVTderiv⟩ := hMVT
  have hcJ : c ∈ Icc lo hi := by
    rcases hc with ⟨hac, hcb⟩ | ⟨hbc, hca⟩
    · exact ⟨ha.1.trans hac.le, hcb.le.trans hb.2⟩
    · exact ⟨hb.1.trans hbc.le, hca.le.trans ha.2⟩
  have hratio : m ≤ |(f b - f a) / (b - a)| := by
    calc
      m ≤ |deriv f c| := hderiv c hcJ
      _ = |(f b - f a) / (b - a)| := by rw [hMVTderiv, slope_def_field]
  have hlenpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  have hden : m * |b - a| ≤ |f b - f a| := by
    have hratio' : m ≤ |f b - f a| / |b - a| := by simpa [abs_div] using hratio
    exact (le_div_iff₀ hlenpos).mp hratio'
  have hdenpos : 0 < |f b - f a| := lt_of_lt_of_le (mul_pos hm hlenpos) hden
  have hval : f b - f a ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hden
    have hpos : 0 < m * |b - a| := mul_pos hm hlenpos
    linarith
  have hqa : f a = (a - α) * dslope f α a := by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hroot a).symm
  have hqb : f b = (b - α) * dslope f α b := by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hroot b).symm
  have hnum : (b - α) * (f b - f a) - f b * (b - a) =
      (a - α) * (b - α) * (dslope f α b - dslope f α a) := by
    rw [hqa, hqb]
    ring
  have hformula : b - f b * (b - a) / (f b - f a) - α =
      ((a - α) * (b - α) * (dslope f α b - dslope f α a)) / (f b - f a) := by
    calc
      b - f b * (b - a) / (f b - f a) - α =
          ((b - α) * (f b - f a) - f b * (b - a)) / (f b - f a) := by
        field_simp [hval]
        ring
      _ = _ := by rw [hnum]
  have hstep : secantStep f α a b = b - f b * (b - a) / (f b - f a) := by
    simp [secantStep, haα, hbα]
  have herror : secantStep f α a b - α =
      ((a - α) * (b - α) * (dslope f α b - dslope f α a)) / (f b - f a) := by
    rw [hstep]
    exact hformula
  have hqbound := secant_dslope_lipschitz hα ha hb hf hfd hLip
  have hqratio : |dslope f α b - dslope f α a| / |f b - f a| ≤ (M : ℝ) / m := by
    calc
      |dslope f α b - dslope f α a| / |f b - f a| ≤
          ((M : ℝ) * |b - a|) / |f b - f a| :=
        div_le_div_of_nonneg_right hqbound (abs_nonneg _)
      _ ≤ (M : ℝ) / m := by
        rw [div_le_div_iff₀ hdenpos hm]
        have hmul₁ := mul_le_mul_of_nonneg_right hqbound hm.le
        have hmul₂ := mul_le_mul_of_nonneg_left hden (NNReal.coe_nonneg M)
        nlinarith [hmul₁, hmul₂]
  have hprodnonneg : 0 ≤ |a - α| * |b - α| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hMrnonneg : 0 ≤ (M : ℝ) / m := div_nonneg (NNReal.coe_nonneg M) hm.le
  have habs : |secantStep f α a b - α| =
      |a - α| * |b - α| * (|dslope f α b - dslope f α a| / |f b - f a|) := by
    rw [herror, abs_div, abs_mul, abs_mul]
    ring
  calc
    |secantStep f α a b - α| =
        |a - α| * |b - α| * (|dslope f α b - dslope f α a| / |f b - f a|) := habs
    _ ≤ |a - α| * |b - α| * ((M : ℝ) / m) :=
      mul_le_mul_of_nonneg_left hqratio hprodnonneg
    _ ≤ |a - α| * |b - α| * (1 + (M : ℝ) / m) :=
      mul_le_mul_of_nonneg_left (by linarith) hprodnonneg
    _ = (1 + (M : ℝ) / m) * |a - α| * |b - α| := by ring

/-- The secant orbit with its two initial guesses and exact-hit padding. -/
noncomputable def secantOrbit (f : ℝ → ℝ) (α x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => if x₀ = α then α else x₁
  | n + 2 => secantStep f α (secantOrbit f α x₀ x₁ n) (secantOrbit f α x₀ x₁ (n + 1))

@[simp] theorem secantOrbit_zero (f : ℝ → ℝ) (α x₀ x₁ : ℝ) :
    secantOrbit f α x₀ x₁ 0 = x₀ := rfl
@[simp] theorem secantOrbit_one (f : ℝ → ℝ) (α x₀ x₁ : ℝ) :
    secantOrbit f α x₀ x₁ 1 = (if x₀ = α then α else x₁) := rfl
@[simp] theorem secantOrbit_add_two (f : ℝ → ℝ) (α x₀ x₁ : ℝ) (n : ℕ) :
    secantOrbit f α x₀ x₁ (n + 2) =
      secantStep f α (secantOrbit f α x₀ x₁ n) (secantOrbit f α x₀ x₁ (n + 1)) := rfl

/-- The padded orbit remains at the root on the step after any exact hit. -/
theorem secantOrbit_hit_padded_succ (f : ℝ → ℝ) (α x₀ x₁ : ℝ) (n : ℕ)
    (hn : secantOrbit f α x₀ x₁ n = α) : secantOrbit f α x₀ x₁ (n + 1) = α := by
  cases n with
  | zero =>
      have hx₀ : x₀ = α := by simpa [secantOrbit] using hn
      simp [secantOrbit, hx₀]
  | succ n => simpa [Nat.add_assoc, secantStep, hn] using secantOrbit_add_two f α x₀ x₁ n

/-- Every iterate after an exact hit is padded by the root. -/
theorem secantOrbit_hit_stays (f : ℝ → ℝ) (α x₀ x₁ : ℝ) (n m : ℕ)
    (hnm : n ≤ m) (hn : secantOrbit f α x₀ x₁ n = α) : secantOrbit f α x₀ x₁ m = α := by
  induction hnm with
  | refl => exact hn
  | @step m hnm ih => exact secantOrbit_hit_padded_succ f α x₀ x₁ m ih

/-- Exact-hit padding turns the local secant estimate into an all-index product recurrence. -/
theorem secant_orbit_product_bound (f : ℝ → ℝ) (α r Cₛ x₀ x₁ : ℝ)
    (hCₛ : 0 < Cₛ)
    (hlocal : ∀ a b : ℝ, |a - α| ≤ r → |b - α| ≤ r → a ≠ α → b ≠ α → a ≠ b →
      |secantStep f α a b - α| ≤ Cₛ * |a - α| * |b - α|)
    (hball : ∀ k, |secantOrbit f α x₀ x₁ k - α| ≤ r)
    (hpairs : ∀ k, secantOrbit f α x₀ x₁ k = α ∨ secantOrbit f α x₀ x₁ (k + 1) = α ∨
      secantOrbit f α x₀ x₁ k ≠ secantOrbit f α x₀ x₁ (k + 1)) :
    ∀ k, Cₛ * |secantOrbit f α x₀ x₁ (k + 2) - α| ≤
      (Cₛ * |secantOrbit f α x₀ x₁ (k + 1) - α|) *
        (Cₛ * |secantOrbit f α x₀ x₁ k - α|) := by
  intro k
  have hnext := secantOrbit_add_two f α x₀ x₁ k
  rw [hnext]
  by_cases ha : secantOrbit f α x₀ x₁ k = α
  · simp [secantStep, ha]
  by_cases hb : secantOrbit f α x₀ x₁ (k + 1) = α
  · simp [secantStep, ha, hb]
  · have hab : secantOrbit f α x₀ x₁ k ≠ secantOrbit f α x₀ x₁ (k + 1) := by
      rcases hpairs k with h | h | h
      · exact (ha h).elim
      · exact (hb h).elim
      · exact h
    have hstep := hlocal (secantOrbit f α x₀ x₁ k) (secantOrbit f α x₀ x₁ (k + 1))
      (hball k) (hball (k + 1)) ha hb hab
    have hformula : secantStep f α (secantOrbit f α x₀ x₁ k)
        (secantOrbit f α x₀ x₁ (k + 1)) =
        secantOrbit f α x₀ x₁ (k + 1) -
          f (secantOrbit f α x₀ x₁ (k + 1)) *
            (secantOrbit f α x₀ x₁ (k + 1) - secantOrbit f α x₀ x₁ k) /
              (f (secantOrbit f α x₀ x₁ (k + 1)) - f (secantOrbit f α x₀ x₁ k)) := by
      simp [secantStep, ha, hb]
    rw [hformula] at hstep
    rw [hformula]
    calc
      Cₛ * |(secantOrbit f α x₀ x₁ (k + 1) -
          f (secantOrbit f α x₀ x₁ (k + 1)) *
            (secantOrbit f α x₀ x₁ (k + 1) - secantOrbit f α x₀ x₁ k) /
              (f (secantOrbit f α x₀ x₁ (k + 1)) - f (secantOrbit f α x₀ x₁ k)) : ℝ) - α| ≤
          Cₛ * (Cₛ * |secantOrbit f α x₀ x₁ k - α| *
            |secantOrbit f α x₀ x₁ (k + 1) - α|) :=
        mul_le_mul_of_nonneg_left hstep hCₛ.le
      _ = (Cₛ * |secantOrbit f α x₀ x₁ (k + 1) - α|) *
          (Cₛ * |secantOrbit f α x₀ x₁ k - α|) := by ring

/-- The padded orbit inherits the golden-ratio decay from its local product estimate. -/
theorem secant_orbit_golden_decay (f : ℝ → ℝ) (α r Cₛ δ x₀ x₁ : ℝ)
    (hCₛ : 0 < Cₛ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hlocal : ∀ a b : ℝ, |a - α| ≤ r → |b - α| ≤ r → a ≠ α → b ≠ α → a ≠ b →
      |secantStep f α a b - α| ≤ Cₛ * |a - α| * |b - α|)
    (hball : ∀ k, |secantOrbit f α x₀ x₁ k - α| ≤ r)
    (hpairs : ∀ k, secantOrbit f α x₀ x₁ k = α ∨ secantOrbit f α x₀ x₁ (k + 1) = α ∨
      secantOrbit f α x₀ x₁ k ≠ secantOrbit f α x₀ x₁ (k + 1))
    (h0 : Cₛ * |x₀ - α| ≤ δ) (h1 : Cₛ * |x₁ - α| ≤ δ) :
    ∀ k, Cₛ * |secantOrbit f α x₀ x₁ k - α| ≤
      Real.rpow δ (Real.goldenRatio ^ (k - 1)) := by
  apply secant_product_decay_golden δ hδ hδ' (fun k => Cₛ * |secantOrbit f α x₀ x₁ k - α|)
    (fun k => mul_nonneg hCₛ.le (abs_nonneg _)) ?_ ?_ ?_
  · simpa [secantOrbit] using h0
  · by_cases hx₀ : x₀ = α
    · simpa [secantOrbit, hx₀] using hδ.le
    · simpa [secantOrbit, hx₀] using h1
  · intro k
    simpa [Nat.add_assoc] using secant_orbit_product_bound f α r Cₛ x₀ x₁ hCₛ hlocal hball hpairs k

/-- The padded orbit satisfies the textbook `A ρ^(φ^k)` bound once its local product estimate holds. -/
theorem secant_orbit_superlinear_rate (f : ℝ → ℝ) (α r Cₛ δ x₀ x₁ : ℝ)
    (hCₛ : 0 < Cₛ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hlocal : ∀ a b : ℝ, |a - α| ≤ r → |b - α| ≤ r → a ≠ α → b ≠ α → a ≠ b →
      |secantStep f α a b - α| ≤ Cₛ * |a - α| * |b - α|)
    (hball : ∀ k, |secantOrbit f α x₀ x₁ k - α| ≤ r)
    (hpairs : ∀ k, secantOrbit f α x₀ x₁ k = α ∨ secantOrbit f α x₀ x₁ (k + 1) = α ∨
      secantOrbit f α x₀ x₁ k ≠ secantOrbit f α x₀ x₁ (k + 1))
    (h0 : Cₛ * |x₀ - α| ≤ δ) (h1 : Cₛ * |x₁ - α| ≤ δ) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ k, |secantOrbit f α x₀ x₁ k - α| ≤ A * Real.rpow ρ (Real.goldenRatio ^ k) := by
  have hprod : ∀ k,
      (Cₛ * |secantOrbit f α x₀ x₁ (k + 2) - α|) ≤
        (Cₛ * |secantOrbit f α x₀ x₁ (k + 1) - α|) *
          (Cₛ * |secantOrbit f α x₀ x₁ k - α|) := by
    intro k
    exact secant_orbit_product_bound f α r Cₛ x₀ x₁ hCₛ hlocal hball hpairs k
  obtain ⟨ρ, hρ, hρlt, hdecay⟩ := secant_product_golden_rate δ hδ hδ'
    (fun k => Cₛ * |secantOrbit f α x₀ x₁ k - α|)
    (fun k => mul_nonneg hCₛ.le (abs_nonneg _))
     (by simpa [secantOrbit] using h0) (by
       by_cases hx₀ : x₀ = α
       · simpa [secantOrbit, hx₀] using hδ.le
       · simpa [secantOrbit, hx₀] using h1) hprod
  refine ⟨1 / Cₛ, ρ, by positivity, hρ, hρlt, ?_⟩
  intro k
  calc
    |secantOrbit f α x₀ x₁ k - α| =
        (Cₛ * |secantOrbit f α x₀ x₁ k - α|) / Cₛ := by field_simp [ne_of_gt hCₛ]
    _ ≤ Real.rpow ρ (Real.goldenRatio ^ k) / Cₛ :=
      div_le_div_of_nonneg_right (hdecay k) hCₛ.le
    _ = (1 / Cₛ) * Real.rpow ρ (Real.goldenRatio ^ k) := by ring

/-- Local superlinear convergence of the padded secant method at a simple root. -/
@[book_ref "na-prop-secant"]
theorem secant_local_superlinear {U : Set ℝ} {f : ℝ → ℝ} {α : ℝ}
    (hU : IsOpen U) (hα : α ∈ U) (hf : ContDiffOn ℝ 2 f U)
    (hroot : f α = 0) (hderiv : deriv f α ≠ 0) :
    ∃ r Cₛ : ℝ, 0 < r ∧ 0 < Cₛ ∧ Cₛ * r < 1 ∧
      ∀ x₀ x₁ : ℝ, |x₀ - α| ≤ r → |x₁ - α| ≤ r → x₀ ≠ x₁ →
        (∀ k, |secantOrbit f α x₀ x₁ k - α| ≤ r) ∧
        (∀ k, secantOrbit f α x₀ x₁ k = α ∨ secantOrbit f α x₀ x₁ (k + 1) = α ∨
          secantOrbit f α x₀ x₁ k ≠ secantOrbit f α x₀ x₁ (k + 1)) ∧
        (∀ k, secantOrbit f α x₀ x₁ k ≠ α → secantOrbit f α x₀ x₁ (k + 1) ≠ α →
          f (secantOrbit f α x₀ x₁ (k + 1)) ≠ f (secantOrbit f α x₀ x₁ k)) ∧
        ((∃ k, secantOrbit f α x₀ x₁ k = α) ∨
          (∀ k, secantOrbit f α x₀ x₁ k ≠ secantOrbit f α x₀ x₁ (k + 1))) ∧
        (∀ j k, j ≤ k → secantOrbit f α x₀ x₁ j = α → secantOrbit f α x₀ x₁ k = α) ∧
        (∀ k, |secantOrbit f α x₀ x₁ (k + 2) - α| ≤
          Cₛ * |secantOrbit f α x₀ x₁ (k + 1) - α| * |secantOrbit f α x₀ x₁ k - α|) ∧
        ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ < 1 ∧
          ∀ k, |secantOrbit f α x₀ x₁ k - α| ≤ A * Real.rpow ρ (Real.goldenRatio ^ k) := by
  obtain ⟨R, m, Mnn, hRpos, hmpos, hMpos, hderivLower, hLip, hUbig⟩ :=
    scalar_root_local_bounds hU hα hf hderiv
  let Cₛ : ℝ := 1 + (Mnn : ℝ) / m
  have hCₛpos : 0 < Cₛ := by
    dsimp [Cₛ]
    have hratio : 0 ≤ (Mnn : ℝ) / m := div_nonneg (le_of_lt hMpos) hmpos.le
    linarith
  let r : ℝ := min R (1 / (2 * Cₛ))
  have hrpos : 0 < r := by dsimp [r]; exact lt_min hRpos (by positivity)
  have hrR : r ≤ R := min_le_left R (1 / (2 * Cₛ))
  have hCrhalf : Cₛ * r ≤ 1 / 2 := by
    calc
      Cₛ * r ≤ Cₛ * (1 / (2 * Cₛ)) :=
        mul_le_mul_of_nonneg_left (min_le_right R (1 / (2 * Cₛ))) hCₛpos.le
      _ = 1 / 2 := by field_simp [ne_of_gt hCₛpos]
  have hCrlt : Cₛ * r < 1 := by linarith
  let δ : ℝ := Cₛ * r
  have hδpos : 0 < δ := by dsimp [δ]; exact mul_pos hCₛpos hrpos
  have hδlt : δ < 1 := by simpa [δ] using hCrlt
  have hsmallSubset : Icc (α - r) (α + r) ⊆ Icc (α - R) (α + R) := by
    apply Icc_subset_Icc <;> dsimp [r] at hrR <;> linarith
  have hUsmall : Icc (α - r) (α + r) ⊆ U := hsmallSubset.trans hUbig
  have hcenter : α ∈ Icc (α - r) (α + r) := by
    rw [mem_Icc]
    constructor <;> linarith [hrpos]
  have hballIcc (y : ℝ) (hy : |y - α| ≤ r) : y ∈ Icc (α - r) (α + r) := by
    rw [mem_Icc]
    rw [abs_le] at hy
    constructor <;> linarith
  have hIccBall (y : ℝ) (hy : y ∈ Icc (α - r) (α + r)) : |y - α| ≤ r := by
    rcases mem_Icc.mp hy with ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> linarith
  have hfcont : ContinuousOn f (Icc (α - r) (α + r)) := hf.continuousOn.mono hUsmall
  have hfDiff : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  have hfdAt : ∀ y ∈ Icc (α - r) (α + r), DifferentiableAt ℝ f y := by
    intro y hy
    have hyU : y ∈ U := hUsmall hy
    exact (hfDiff y hyU).differentiableAt (hU.mem_nhds hyU)
  have hLipSmall : LipschitzOnWith Mnn (deriv f) (Icc (α - r) (α + r)) :=
    hLip.mono hsmallSubset
  have hderivSmall : ∀ y ∈ Icc (α - r) (α + r), m ≤ |deriv f y| := by
    intro y hy
    exact hderivLower y ((hIccBall y hy).trans hrR)
  have hlocal : ∀ a b : ℝ, |a - α| ≤ r → |b - α| ≤ r → a ≠ α → b ≠ α → a ≠ b →
      |secantStep f α a b - α| ≤ Cₛ * |a - α| * |b - α| := by
    intro a b ha hb haα hbα hab
    have hstep := secant_step_error_on_interval (f := f) (lo := α - r) (hi := α + r)
      (α := α) (a := a) (b := b) (m := m) (M := Mnn) hroot hcenter
      (hballIcc a ha) (hballIcc b hb) hfcont hfdAt hLipSmall hmpos hderivSmall hab haα hbα
    simpa [Cₛ] using hstep
  refine ⟨r, Cₛ, hrpos, hCₛpos, hCrlt, ?_⟩
  intro x₀ x₁ hx₀ hx₁ hneq
  let x : ℕ → ℝ := secantOrbit f α x₀ x₁
  have hcontrol : ∀ k, |x k - α| ≤ r ∧ |x (k + 1) - α| ≤ r ∧
      (x k = α ∨ x (k + 1) = α ∨ x k ≠ x (k + 1)) := by
    intro k
    induction k with
    | zero =>
        have hball1 : |x 1 - α| ≤ r := by
          by_cases hx₀α : x₀ = α
          · simpa [x, secantOrbit_one, hx₀α] using hrpos.le
          · simpa [x, secantOrbit_one, hx₀α] using hx₁
        have hpairs0 : x 0 = α ∨ x 1 = α ∨ x 0 ≠ x 1 := by
          by_cases hx₀α : x₀ = α
          · simp [x, secantOrbit_zero, hx₀α]
          · by_cases hx₁α : x₁ = α
            · simp [x, secantOrbit_zero, secantOrbit_one, hx₀α, hx₁α]
            · right
              right
              simpa [x, secantOrbit_zero, secantOrbit_one, hx₀α] using hneq
        exact ⟨hx₀, hball1, hpairs0⟩
    | succ k ih =>
        have hrec : x (k + 2) = secantStep f α (x k) (x (k + 1)) := by
          simpa [x] using secantOrbit_add_two f α x₀ x₁ k
        have hnext : |secantStep f α (x k) (x (k + 1)) - α| ≤ r := by
          by_cases ha : x k = α
          · simpa [secantStep, ha] using hrpos.le
          · by_cases hb : x (k + 1) = α
            · simpa [secantStep, ha, hb] using hrpos.le
            · have hab : x k ≠ x (k + 1) := by
                rcases ih.2.2 with h | h | h
                · exact (ha h).elim
                · exact (hb h).elim
                · exact h
              have herror := hlocal (x k) (x (k + 1)) ih.1 ih.2.1 ha hb hab
              have hfirst : Cₛ * |x k - α| ≤ Cₛ * r :=
                mul_le_mul_of_nonneg_left ih.1 hCₛpos.le
              have hprod : Cₛ * |x k - α| * |x (k + 1) - α| ≤ Cₛ * r * r := by
                calc
                  Cₛ * |x k - α| * |x (k + 1) - α| =
                      (Cₛ * |x k - α|) * |x (k + 1) - α| := rfl
                  _ ≤ (Cₛ * r) * |x (k + 1) - α| :=
                    mul_le_mul_of_nonneg_right hfirst (abs_nonneg _)
                  _ ≤ (Cₛ * r) * r :=
                    mul_le_mul_of_nonneg_left ih.2.1 (mul_nonneg hCₛpos.le hrpos.le)
              have hprodR : Cₛ * r * r ≤ r := by
                calc
                  Cₛ * r * r = (Cₛ * r) * r := by ring
                  _ ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right hCrhalf hrpos.le
                  _ ≤ r := by linarith
              calc
                |secantStep f α (x k) (x (k + 1)) - α| ≤
                    Cₛ * |x k - α| * |x (k + 1) - α| := herror
                _ ≤ Cₛ * r * r := hprod
                _ ≤ r := hprodR
        have hpairnext : x (k + 1) = α ∨ x (k + 2) = α ∨ x (k + 1) ≠ x (k + 2) := by
          by_cases hb : x (k + 1) = α
          · exact Or.inl hb
          · by_cases ha : x k = α
            · right
              left
              rw [hrec]
              simp [secantStep, ha]
            · have hab : x k ≠ x (k + 1) := by
                rcases ih.2.2 with h | h | h
                · exact (ha h).elim
                · exact (hb h).elim
                · exact h
              have herror := hlocal (x k) (x (k + 1)) ih.1 ih.2.1 ha hb hab
              by_cases hc : x (k + 2) = α
              · exact Or.inr (Or.inl hc)
              · right
                right
                intro heq
                have hbpos : 0 < |x (k + 1) - α| := abs_pos.mpr (sub_ne_zero.mpr hb)
                have hfactor : Cₛ * |x k - α| < 1 := by
                  calc
                    Cₛ * |x k - α| ≤ Cₛ * r := mul_le_mul_of_nonneg_left ih.1 hCₛpos.le
                    _ ≤ 1 / 2 := hCrhalf
                    _ < 1 := by norm_num
                have hstrict : (Cₛ * |x k - α|) * |x (k + 1) - α| < |x (k + 1) - α| := by
                  calc
                    (Cₛ * |x k - α|) * |x (k + 1) - α| <
                        1 * |x (k + 1) - α| := mul_lt_mul_of_pos_right hfactor hbpos
                    _ = |x (k + 1) - α| := by ring
                have hlocalStep : |x (k + 2) - α| ≤
                    Cₛ * |x k - α| * |x (k + 1) - α| := by
                  calc
                    |x (k + 2) - α| = |secantStep f α (x k) (x (k + 1)) - α| := by rw [hrec]
                    _ ≤ Cₛ * |x k - α| * |x (k + 1) - α| := herror
                rw [← heq] at hlocalStep
                have hlocalStep' : |x (k + 1) - α| ≤
                    (Cₛ * |x k - α|) * |x (k + 1) - α| := by
                  simpa [mul_assoc] using hlocalStep
                linarith
        have hballnext : |x (k + 2) - α| ≤ r := by rw [hrec]; exact hnext
        exact ⟨ih.2.1, by simpa [Nat.add_assoc] using hballnext, by simpa [Nat.add_assoc] using hpairnext⟩
  have hball : ∀ k, |x k - α| ≤ r := fun k => (hcontrol k).1
  have hpairs : ∀ k, x k = α ∨ x (k + 1) = α ∨ x k ≠ x (k + 1) :=
    fun k => (hcontrol k).2.2
  have hstay : ∀ j k, j ≤ k → x j = α → x k = α := by
    intro j k hj hhit
    exact secantOrbit_hit_stays f α x₀ x₁ j k hj (by simpa [x] using hhit)
  have hproduct : ∀ k, |x (k + 2) - α| ≤
      Cₛ * |x (k + 1) - α| * |x k - α| := by
    intro k
    have hrec : x (k + 2) = secantStep f α (x k) (x (k + 1)) := by
      simpa [x] using secantOrbit_add_two f α x₀ x₁ k
    by_cases ha : x k = α
    · rw [hrec]
      simp [secantStep, ha]
    · by_cases hb : x (k + 1) = α
      · rw [hrec]
        simp [secantStep, ha, hb]
      · have hab : x k ≠ x (k + 1) := by
          rcases hpairs k with h | h | h
          · exact (ha h).elim
          · exact (hb h).elim
          · exact h
        have herror := hlocal (x k) (x (k + 1)) (hball k) (hball (k + 1)) ha hb hab
        rw [hrec]
        calc
          |secantStep f α (x k) (x (k + 1)) - α| ≤
              Cₛ * |x k - α| * |x (k + 1) - α| := herror
          _ = Cₛ * |x (k + 1) - α| * |x k - α| := by ring

  have hactive : ∀ k, x k ≠ α → x (k + 1) ≠ α → f (x (k + 1)) ≠ f (x k) := by
    intro k ha hb hfeq
    have hab : x k ≠ x (k + 1) := by
      rcases hpairs k with h | h | h
      · exact (ha h).elim
      · exact (hb h).elim
      · exact h
    have herror := hlocal (x k) (x (k + 1)) (hball k) (hball (k + 1)) ha hb hab
    have hstep : secantStep f α (x k) (x (k + 1)) = x (k + 1) := by
      simp [secantStep, ha, hb, hfeq]
    rw [hstep] at herror
    have hbpos : 0 < |x (k + 1) - α| := abs_pos.mpr (sub_ne_zero.mpr hb)
    have hfactor : Cₛ * |x k - α| < 1 := by
      calc
        Cₛ * |x k - α| ≤ Cₛ * r := mul_le_mul_of_nonneg_left (hball k) hCₛpos.le
        _ ≤ 1 / 2 := hCrhalf
        _ < 1 := by norm_num
    have hstrict : (Cₛ * |x k - α|) * |x (k + 1) - α| < |x (k + 1) - α| := by
      calc
        (Cₛ * |x k - α|) * |x (k + 1) - α| < 1 * |x (k + 1) - α| :=
          mul_lt_mul_of_pos_right hfactor hbpos
        _ = |x (k + 1) - α| := by ring
    have hbound : |x (k + 1) - α| ≤
        (Cₛ * |x k - α|) * |x (k + 1) - α| := by
      simpa [mul_assoc] using herror
    linarith
  have h0δ : Cₛ * |x₀ - α| ≤ δ := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left hx₀ hCₛpos.le
  have h1δ : Cₛ * |x₁ - α| ≤ δ := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left hx₁ hCₛpos.le
  have hrate := secant_orbit_superlinear_rate f α r Cₛ δ x₀ x₁
    hCₛpos hδpos hδlt hlocal (by simpa [x] using hball) (by simpa [x] using hpairs) h0δ h1δ
  refine ⟨?_, ?_, ?_, ?_, ?_, hproduct, hrate⟩
  · intro k
    simpa [x] using hball k
  · intro k
    simpa [x] using hpairs k
  · simpa [x] using hactive
  · by_cases hhit : ∃ k, x k = α
    · exact Or.inl (by simpa [x] using hhit)
    · right
      intro k
      rcases hpairs k with ha | hb | hab
      · exact (hhit ⟨k, ha⟩).elim
      · exact (hhit ⟨k + 1, hb⟩).elim
      · exact hab
  · intro j k hj hhit
    simpa [x] using hstay j k hj hhit

/-- Newton and secant updates, under their derivative/secant nondegeneracy conditions. -/
@[book_ref "na-def-newton-secant"]
def IsNewtonUpdate (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ deriv f x ≠ 0 ∧ y = newtonUpdate f x

/-- The Newton map for the `x^2 - 2` example and its exact first two iterates. -/
@[book_ref "na-ex-newton-start"]
theorem newton_steps_for_x_sq_minus_two :
    newtonUpdate (fun x : ℝ => x ^ 2 - 2) (3 / 2) = 17 / 12 ∧
    newtonUpdate (fun x : ℝ => x ^ 2 - 2) (17 / 12) = 577 / 408 ∧
    newtonUpdate (fun x : ℝ => x ^ 2 - 2) (1 / 10000) = 200000001 / 20000 := by
  norm_num [newtonUpdate, deriv_pow]

/-- The Newton proof's displayed choice `M/(2m)` is zero for an affine function. -/
theorem affine_newton_proof_constant_is_not_positive :
    deriv (fun x : ℝ => x) 0 = 1 ∧
    deriv (fun x : ℝ => deriv (fun y : ℝ => y) x) 0 = 0 ∧
    (0 : ℝ) / (2 * 1) = 0 ∧ ¬ (0 : ℝ) / (2 * 1) > 0 := by
  norm_num [deriv_id, deriv_const]

/-- The Newton formula for a root of multiplicity `m` contracts the signed error by `(m-1)/m`. -/
@[book_ref "na-ex-3-2"]
theorem newton_step_for_multiple_root (m : ℕ) (hm : 2 ≤ m) (α x : ℝ) (hx : x ≠ α) :
    x - (x - α) ^ m / ((m : ℝ) * (x - α) ^ (m - 1)) - α =
      ((m : ℝ) - 1) / (m : ℝ) * (x - α) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < m))
  have hxa : x - α ≠ 0 := sub_ne_zero.mpr hx
  have hpow : (x - α) ^ m = (x - α) ^ (m - 1) * (x - α) := by
    calc
      (x - α) ^ m = (x - α) ^ (m - 1 + 1) := by congr 1; omega
      _ = (x - α) ^ (m - 1) * (x - α) := by rw [pow_succ]
  rw [hpow]
  field_simp [hm0, hxa]
  ring

/-- Exact residual-to-error factorization for a positive square root of two. -/
@[book_ref "na-ex-3-3"]
theorem positive_root_error_from_residual (x α : ℝ) (hx : 0 < x) (hα : 0 < α)
    (hαsq : α ^ 2 = 2) : |x - α| = |x ^ 2 - 2| / (x + α) := by
  have hfactor : x ^ 2 - 2 = (x - α) * (x + α) := by
    calc
      x ^ 2 - 2 = x ^ 2 - α ^ 2 := by rw [hαsq]
      _ = (x - α) * (x + α) := by ring
  rw [hfactor, abs_mul, abs_of_pos (add_pos hx hα)]
  field_simp

/-- The exact system-Newton definition as a linear equation in the Fréchet derivative. -/
@[book_ref "na-def-system-newton"]
def IsSystemNewtonStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : E → E) (x s : E) : Prop :=
  x ∈ U ∧ DifferentiableAt ℝ F x ∧ (fderiv ℝ F x) s = -F x

/-- Invertibility makes the exact Newton step relation uniquely solvable. -/
theorem systemNewtonStep_existsUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (U : Set E) (F : E → E) (x : E) (hx : x ∈ U) (hF : DifferentiableAt ℝ F x)
    (hJ : IsUnit (fderiv ℝ F x)) : ∃! s : E, IsSystemNewtonStep U F x s := by
  have hbij : Function.Bijective (fderiv ℝ F x) :=
    (ContinuousLinearMap.isUnit_iff_bijective).mp hJ
  obtain ⟨s, hs⟩ := hbij.2 (-F x)
  refine ⟨s, ⟨hx, hF, hs⟩, ?_⟩
  intro t ht
  apply hbij.1
  exact ht.2.2.trans hs.symm

/-- The chapter's inexact Newton residual condition for a proposed system step. -/
@[book_ref "na-def-system-newton"]
def IsInexactSystemNewtonStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : E → E) (x s : E) (η : ℝ) : Prop :=
  x ∈ U ∧ DifferentiableAt ℝ F x ∧ ‖(fderiv ℝ F x) s + F x‖ ≤ η * ‖F x‖

/-- The next system iterate is obtained by adding the Newton step. -/
@[book_ref "na-def-system-newton"]
def systemNewtonUpdate {E : Type*} [Add E] (x s : E) : E := x + s

/-- The exact Newton direction obtained from an invertible system Jacobian. -/
noncomputable def systemNewtonDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) : E := Ring.inverse (fderiv ℝ F x) (-F x)

/-- The system Newton update using the inverse Jacobian action. -/
noncomputable def systemNewtonMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) : E := systemNewtonUpdate x (systemNewtonDirection F x)

/-- The recursively defined orbit of exact system-Newton updates. -/
noncomputable def systemNewtonOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => systemNewtonMap F (systemNewtonOrbit F x₀ n)

@[simp] theorem systemNewtonOrbit_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x₀ : E) : systemNewtonOrbit F x₀ 0 = x₀ := rfl
@[simp] theorem systemNewtonOrbit_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x₀ : E) (k : ℕ) :
    systemNewtonOrbit F x₀ (k + 1) = systemNewtonMap F (systemNewtonOrbit F x₀ k) := rfl

/-- Local quadratic convergence of exact Newton iteration for a finite-dimensional system. -/
@[book_ref "na-thm-system-newton"]
theorem system_newton_local_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {U : Set E} {F : E → E} {α : E}
    (hU : IsOpen U) (hα : α ∈ U) (hF : ContDiffOn ℝ 2 F U) (hroot : F α = 0)
    (hJ : Function.Bijective (fderiv ℝ F α)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x₀ : E, ‖x₀ - α‖ ≤ r → ∀ k : ℕ,
      ‖systemNewtonOrbit F x₀ k - α‖ ≤ r ∧
      ‖systemNewtonOrbit F x₀ (k + 1) - α‖ ≤ r ∧
      systemNewtonOrbit F x₀ k ∈ U ∧
      IsUnit (fderiv ℝ F (systemNewtonOrbit F x₀ k)) ∧
      IsSystemNewtonStep U F (systemNewtonOrbit F x₀ k)
        (systemNewtonDirection F (systemNewtonOrbit F x₀ k)) ∧
      (∃! s : E, IsSystemNewtonStep U F (systemNewtonOrbit F x₀ k) s) ∧
      systemNewtonOrbit F x₀ (k + 1) = systemNewtonUpdate (systemNewtonOrbit F x₀ k)
        (systemNewtonDirection F (systemNewtonOrbit F x₀ k)) ∧
      ‖systemNewtonOrbit F x₀ (k + 1) - α‖ ≤
        C * ‖systemNewtonOrbit F x₀ k - α‖ ^ 2 := by
  let J : E → (E →L[ℝ] E) := fun x => fderiv ℝ F x
  have hJunitα : IsUnit (J α) := by
    dsimp [J]
    exact (ContinuousLinearMap.isUnit_iff_bijective).2 hJ
  have hJcontOn : ContDiffOn ℝ 1 J U := hF.fderiv_of_isOpen hU (by norm_num)
  have hJat : ContDiffAt ℝ 1 J α := hJcontOn.contDiffAt (hU.mem_nhds hα)
  obtain ⟨K, t, ht, hJlip⟩ := hJat.exists_lipschitzOnWith
  have hJcont : ContinuousAt J α := hJat.continuousAt
  have hunitNhd : {x : E | IsUnit (J x)} ∈ 𝓝 α := by
    filter_upwards [hJcont.eventually (Units.nhds hJunitα.unit)] with x hx
    exact hx
  have hInvAt : ContinuousAt Ring.inverse (J α) := by
    rw [← hJunitα.unit_spec]
    exact NormedRing.inverse_continuousAt hJunitα.unit
  have hInvCont : ContinuousAt (fun x : E => Ring.inverse (J x)) α := hInvAt.comp hJcont
  have hInvNormCont : ContinuousAt (fun x : E => ‖Ring.inverse (J x)‖) α :=
    continuous_norm.continuousAt.comp hInvCont
  let B : ℝ := ‖Ring.inverse (J α)‖ + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hInvBoundNhd : {x : E | ‖Ring.inverse (J x)‖ ≤ B} ∈ 𝓝 α := by
    have hev := hInvNormCont.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev] with x hx
    have hdist : |‖Ring.inverse (J x)‖ - ‖Ring.inverse (J α)‖| < 1 := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using (Metric.mem_ball.mp hx)
    dsimp [B]
    linarith [(abs_lt.mp hdist).2]
  let S : Set E := t ∩ (U ∩ ({x : E | IsUnit (J x)} ∩ {x : E | ‖Ring.inverse (J x)‖ ≤ B}))
  have hS : S ∈ 𝓝 α := by
    change t ∩ (U ∩ ({x : E | IsUnit (J x)} ∩ {x : E | ‖Ring.inverse (J x)‖ ≤ B})) ∈ 𝓝 α
    exact Filter.inter_mem ht (Filter.inter_mem (hU.mem_nhds hα)
      (Filter.inter_mem hunitNhd hInvBoundNhd))
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  let R : ℝ := ε / 2
  have hRpos : 0 < R := by dsimp [R]; exact half_pos hε
  have hRε : R < ε := by dsimp [R]; linarith
  have hballS (x : E) (hx : ‖x - α‖ ≤ R) : x ∈ S := by
    apply hεS
    apply Metric.mem_ball.mpr
    have hdist : dist x α ≤ R := by simpa [dist_eq_norm] using hx
    exact lt_of_le_of_lt hdist hRε
  let L : ℝ := (K : ℝ) + 1
  have hLpos : 0 < L := by dsimp [L]; positivity
  let C : ℝ := B * L + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  let r : ℝ := min R (1 / (2 * C))
  have hrpos : 0 < r := by dsimp [r]; exact lt_min hRpos (by positivity)
  have hrR : r ≤ R := min_le_left R (1 / (2 * C))
  have hCrhalf : C * r ≤ 1 / 2 := by
    calc
      C * r ≤ C * (1 / (2 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right R (1 / (2 * C))) hCpos.le
      _ = 1 / 2 := by field_simp [ne_of_gt hCpos]
  have hCrlt : C * r < 1 := by linarith
  have hCrsq : C * r ^ 2 ≤ r := by
    calc
      C * r ^ 2 = (C * r) * r := by ring
      _ ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right hCrhalf hrpos.le
      _ ≤ r := by linarith
  have hFdiffOn : DifferentiableOn ℝ F U := hF.differentiableOn (by norm_num)
  have hNewtonError (x : E) (hxR : ‖x - α‖ ≤ R) (hJx : IsUnit (J x)) :
      ‖systemNewtonMap F x - α‖ ≤ C * ‖x - α‖ ^ 2 := by
    have hxS := hballS x hxR
    let seg : Set E := segment ℝ α x
    have hαball : α ∈ Metric.closedBall α R := Metric.mem_closedBall_self hRpos.le
    have hxball : x ∈ Metric.closedBall α R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxR
    have hsegBall : seg ⊆ Metric.closedBall α R := by
      apply (convex_closedBall α R).segment_subset hαball hxball
    have hαxball : α ∈ Metric.closedBall x ‖x - α‖ := by
      change dist α x ≤ ‖x - α‖
      simp [dist_eq_norm, norm_sub_rev]
    have hxxball : x ∈ Metric.closedBall x ‖x - α‖ :=
      Metric.mem_closedBall_self (norm_nonneg _)
    have hsegX : seg ⊆ Metric.closedBall x ‖x - α‖ := by
      exact (convex_closedBall x ‖x - α‖).segment_subset hαxball hxxball
    have hFderiv (y : E) (hy : y ∈ seg) : HasFDerivAt
        (fun z : E => F z - J x z) (J y - J x) y := by
      have hyR : ‖y - α‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hsegBall hy
      have hyS := hballS y hyR
      have hyU : y ∈ U := hyS.2.1
      have hyDiff : DifferentiableAt ℝ F y :=
        (hFdiffOn y hyU).differentiableAt (hU.mem_nhds hyU)
      have hFhas : HasFDerivAt F (J y) y := by simpa [J] using hyDiff.hasFDerivAt
      have hfunc : (fun z : E => F z - J x z) = F - J x := by
        funext z
        rfl
      rw [hfunc]
      exact hFhas.sub ((J x).hasFDerivAt)
    let g : E → E := fun y => F y - J x y
    have hgDiffAt : ∀ y ∈ seg, DifferentiableAt ℝ g y := by
      intro y hy
      exact (hFderiv y hy).differentiableAt
    have hderivBound : ∀ y ∈ seg, ‖fderiv ℝ g y - (0 : E →L[ℝ] E)‖ ≤
        L * ‖x - α‖ := by
      intro y hy
      have hyR : ‖y - α‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hsegBall hy
      have hyS := hballS y hyR
      have hLip := hJlip.dist_le_mul y hyS.1 x hxS.1
      have hJdiff : ‖J y - J x‖ ≤ (K : ℝ) * ‖y - x‖ := by
        simpa [dist_eq_norm] using hLip
      have hyx : ‖y - x‖ ≤ ‖x - α‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hsegX hy
      calc
        ‖fderiv ℝ g y - (0 : E →L[ℝ] E)‖ = ‖J y - J x‖ := by
          rw [(hFderiv y hy).fderiv]
          simp
        _ ≤ (K : ℝ) * ‖y - x‖ := hJdiff
        _ ≤ (K : ℝ) * ‖x - α‖ :=
          mul_le_mul_of_nonneg_left hyx (NNReal.coe_nonneg K)
        _ ≤ L * ‖x - α‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    have hrem0 : ‖g x - g α‖ ≤ (L * ‖x - α‖) * ‖x - α‖ := by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
        (f := g) (s := seg) (φ := (0 : E →L[ℝ] E)) hgDiffAt hderivBound
        (convex_segment α x) (left_mem_segment ℝ α x) (right_mem_segment ℝ α x)
      simpa [g] using h
    have hremEq : g x - g α = F x - F α - J x (x - α) := by
      dsimp [g]
      rw [map_sub]
      abel
    have hrem : ‖F x - F α - J x (x - α)‖ ≤ L * ‖x - α‖ ^ 2 := by
      calc
        ‖F x - F α - J x (x - α)‖ = ‖g x - g α‖ := by rw [← hremEq]
        _ ≤ (L * ‖x - α‖) * ‖x - α‖ := hrem0
        _ = L * ‖x - α‖ ^ 2 := by ring
    have hresEq : J x (x - α) - F x = -(F x - F α - J x (x - α)) := by
      rw [hroot]
      abel
    have hresBound : ‖J x (x - α) - F x‖ ≤ L * ‖x - α‖ ^ 2 := by
      rw [hresEq, norm_neg]
      simpa [hroot] using hrem
    have hAinv : Ring.inverse (J x) (J x (x - α)) = x - α := by
      have hmul : Ring.inverse (J x) * J x = (1 : E →L[ℝ] E) :=
        Ring.inverse_mul_cancel (J x) hJx
      have h := congrArg (fun A : E →L[ℝ] E => A (x - α)) hmul
      simpa using h
    have hmapEq : systemNewtonMap F x - α =
        Ring.inverse (J x) ((J x) (x - α) - F x) := by
      change x + Ring.inverse (J x) (-F x) - α = _
      calc
        x + Ring.inverse (J x) (-F x) - α =
            Ring.inverse (J x) (J x (x - α)) + Ring.inverse (J x) (-F x) := by
          rw [hAinv]
          abel
        _ = Ring.inverse (J x) ((J x) (x - α) - F x) := by
          have hneg : Ring.inverse (J x) (-F x) = -Ring.inverse (J x) (F x) := by
            exact map_neg (Ring.inverse (J x)) (F x)
          have hsub : Ring.inverse (J x) ((J x) (x - α) - F x) =
              Ring.inverse (J x) (J x (x - α)) - Ring.inverse (J x) (F x) := by
            exact map_sub (Ring.inverse (J x)) (J x (x - α)) (F x)
          rw [hneg, hsub]
          abel
    calc
      ‖systemNewtonMap F x - α‖ = ‖Ring.inverse (J x) ((J x) (x - α) - F x)‖ := by rw [hmapEq]
      _ ≤ ‖Ring.inverse (J x)‖ * ‖(J x) (x - α) - F x‖ :=
        (Ring.inverse (J x)).le_opNorm _
      _ ≤ B * ‖(J x) (x - α) - F x‖ :=
        mul_le_mul_of_nonneg_right hxS.2.2.2 (norm_nonneg _)
      _ ≤ B * (L * ‖x - α‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hresBound hBpos.le
      _ ≤ C * ‖x - α‖ ^ 2 := by
        calc
          B * (L * ‖x - α‖ ^ 2) = (B * L) * ‖x - α‖ ^ 2 := by ring
          _ ≤ C * ‖x - α‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)
  refine ⟨r, C, hrpos, hCpos, ?_⟩
  intro x₀ hx₀ k
  let x : ℕ → E := systemNewtonOrbit F x₀
  have hball : ∀ k, ‖x k - α‖ ≤ r := by
    intro k
    induction k with
    | zero => simpa [x, systemNewtonOrbit] using hx₀
    | succ k ih =>
      have hxR : ‖x k - α‖ ≤ R := ih.trans hrR
      have hxS := hballS (x k) hxR
      have hrec : x (k + 1) = systemNewtonMap F (x k) := by
        simp [x]
      have herr := hNewtonError (x k) hxR hxS.2.2.1
      calc
        ‖x (k + 1) - α‖ = ‖systemNewtonMap F (x k) - α‖ := by rw [hrec]
        _ ≤ C * ‖x k - α‖ ^ 2 := herr
        _ ≤ C * r ^ 2 := mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) hrpos.le).2 ih) hCpos.le
        _ ≤ r := hCrsq
  have hUalong (k : ℕ) : x k ∈ U := by
    have hxR : ‖x k - α‖ ≤ R := (hball k).trans hrR
    exact (hballS (x k) hxR).2.1
  have hJalong (k : ℕ) : IsUnit (J (x k)) := by
    have hxR : ‖x k - α‖ ≤ R := (hball k).trans hrR
    exact (hballS (x k) hxR).2.2.1
  have hFalong (k : ℕ) : DifferentiableAt ℝ F (x k) :=
    (hFdiffOn (x k) (hUalong k)).differentiableAt (hU.mem_nhds (hUalong k))
  have hStepAlong (k : ℕ) : IsSystemNewtonStep U F (x k) (systemNewtonDirection F (x k)) := by
    refine ⟨hUalong k, hFalong k, ?_⟩
    have hmul : J (x k) * Ring.inverse (J (x k)) = (1 : E →L[ℝ] E) :=
      Ring.mul_inverse_cancel (J (x k)) (hJalong k)
    have h := congrArg (fun A : E →L[ℝ] E => A (-F (x k))) hmul
    simpa [systemNewtonDirection, J] using h
  have hUniqueAlong (k : ℕ) : ∃! s : E, IsSystemNewtonStep U F (x k) s :=
    systemNewtonStep_existsUnique U F (x k) (hUalong k) (hFalong k) (hJalong k)
  have hUpdateAlong (k : ℕ) :
      x (k + 1) = systemNewtonUpdate (x k) (systemNewtonDirection F (x k)) := by
    simp [x, systemNewtonMap]
  have hQuadraticAlong (k : ℕ) : ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ 2 := by
    rw [hUpdateAlong k]
    have hxR : ‖x k - α‖ ≤ R := (hball k).trans hrR
    exact hNewtonError (x k) hxR (hJalong k)
  exact ⟨hball k, hball (k + 1), hUalong k, hJalong k, hStepAlong k,
    hUniqueAlong k, hUpdateAlong k, hQuadraticAlong k⟩

/-- The exact rational Newton steps and residuals in the two-dimensional example. -/
@[book_ref "na-ex-system-newton"]
theorem two_by_two_system_newton_trace :
    (1 : ℝ) ^ 2 + 1 ^ 2 - 4 = -2 ∧ (1 : ℝ) ^ 2 - 1 - 1 = -1 ∧
    2 * (2 / 3 : ℝ) + 2 * (1 / 3) = 2 ∧ 2 * (2 / 3 : ℝ) - 1 / 3 = 1 ∧
    (1 + 2 / 3 : ℝ) = 5 / 3 ∧ (1 + 1 / 3 : ℝ) = 4 / 3 ∧
    (5 / 3 : ℝ) ^ 2 + (4 / 3) ^ 2 - 4 = 5 / 9 ∧
    (5 / 3 : ℝ) ^ 2 - 4 / 3 - 1 = 4 / 9 ∧
    (10 / 3 : ℝ) * (-47 / 330) + (8 / 3) * (-1 / 33) = -5 / 9 ∧
    (10 / 3 : ℝ) * (-47 / 330) - (-1 / 33) = -4 / 9 ∧
    (5 / 3 : ℝ) + (-47 / 330) = 503 / 330 ∧ (4 / 3 : ℝ) + (-1 / 33) = 43 / 33 ∧
    (503 / 330 : ℝ) ^ 2 + (43 / 33) ^ 2 - 4 = 2309 / 108900 ∧
    (503 / 330 : ℝ) ^ 2 - 43 / 33 - 1 = 2209 / 108900 := by
  norm_num

/-- Twenty-two bisections meet the exercise width, while twenty-one do not. -/
@[book_ref "na-ex-3-1"]
theorem bisection_count_for_width_four :
    (4 : ℝ) / (2 : ℝ) ^ 22 ≤ 1 / 1000000 ∧
    1 / 1000000 < (4 : ℝ) / (2 : ℝ) ^ 21 ∧
    (4 : ℝ) / (2 : ℝ) ^ 22 = 1 / 1048576 := by norm_num

end NumericalAnalysis.RootFinding
