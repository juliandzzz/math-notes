module

import Mathlib
public import Mathlib
public meta import WebMeta


namespace NumericalAnalysis.Quadrature

-- BEGIN: exact-difference
/-- The forward quotient of `x ↦ x²` is exactly `2*x + h` over ℚ. -/
@[book_ref "na-ex-diff-identity"]
theorem forward_difference_sq (x h : ℚ) (hh : h ≠ 0) :
    ((x + h) ^ 2 - x ^ 2) / h = 2 * x + h := by
  field_simp [hh]
  ring

/-- The centered quotient of `x ↦ x²` is exactly its derivative. -/
@[book_ref "na-ex-diff-identity"]
theorem centered_difference_sq (x h : ℚ) (hh : h ≠ 0) :
    ((x + h) ^ 2 - (x - h) ^ 2) / (2 * h) = 2 * x := by
  field_simp [hh]
  ring
-- END: exact-difference

end NumericalAnalysis.Quadrature



@[expose] public section

namespace NumericalAnalysis.Quadrature

open Polynomial
open Set MeasureTheory
open scoped BigOperators Interval

/-! # Quadrature and finite differences -/

/-- An `n`-point quadrature rule on `[a,b]`, given by its nodes and weights. -/
@[book_ref "na-def-quadrature"]
structure QuadratureRule (a b : ℝ) (n : ℕ) where
  node : Fin n → ℝ
  weight : Fin n → ℝ
  node_mem : ∀ i, node i ∈ Set.Icc a b
  nodes_injective : Function.Injective node

/-- Apply a quadrature rule to sampled function values. -/
@[book_ref "na-def-quadrature"]
def QuadratureRule.apply {a b : ℝ} {n : ℕ} (Q : QuadratureRule a b n) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, Q.weight i * f (Q.node i)

/-- The Lagrange basis polynomial for a node in a finite distinct node set. -/
noncomputable def lagrangeBasis {n : ℕ} (x : Fin n → ℝ) (_hx : Function.Injective x) (i : Fin n) :
    Polynomial ℝ :=
  C ((∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (X - C (x j))

private theorem lagrangeBasis_eq_mathlib {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) :
    lagrangeBasis x hx i = Lagrange.basis Finset.univ x i := by
  classical
  simp [lagrangeBasis, Lagrange.basis, Lagrange.basisDivisor,
    Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]

/-- An interpolatory quadrature rule integrates each Lagrange basis function. -/
@[book_ref "na-def-quadrature"]
def QuadratureRule.IsInterpolatory {a b : ℝ} {n : ℕ} (Q : QuadratureRule a b n) : Prop :=
  ∀ i, Q.weight i = ∫ t in a..b, (lagrangeBasis Q.node Q.nodes_injective i).eval t

/-- An interpolatory rule integrates every polynomial of degree below its node count. -/
theorem QuadratureRule.apply_eq_integral_of_natDegree_lt {a b : ℝ} {n : ℕ}
    (Q : QuadratureRule a b n) (hInterp : Q.IsInterpolatory)
    (p : Polynomial ℝ) (hp : p.natDegree < n) :
    Q.apply p.eval = ∫ t in a..b, p.eval t := by
  classical
  have hinj : Set.InjOn Q.node (↑(Finset.univ : Finset (Fin n))) := by
    intro i hi j hj hij
    exact Q.nodes_injective hij
  have hdegree : p.degree < (n : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact (natDegree_lt_iff_degree_lt hp0).mp hp
  have hpoly : p = Lagrange.interpolate Finset.univ Q.node (fun i => p.eval (Q.node i)) := by
    apply Lagrange.eq_interpolate hinj
    simpa using hdegree
  have heval : p.eval = fun t : ℝ =>
      ∑ i : Fin n, p.eval (Q.node i) * (lagrangeBasis Q.node Q.nodes_injective i).eval t := by
    funext t
    calc
      p.eval t = (Lagrange.interpolate Finset.univ Q.node
          (fun i => p.eval (Q.node i))).eval t := congrArg (fun q : Polynomial ℝ => q.eval t) hpoly
      _ = ∑ i : Fin n, p.eval (Q.node i) *
            (lagrangeBasis Q.node Q.nodes_injective i).eval t := by
          simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
          apply Finset.sum_congr rfl
          intro i hi
          rw [lagrangeBasis_eq_mathlib]
  have hinterpIntegrable : ∀ i ∈ Finset.univ,
      IntervalIntegrable (fun t : ℝ => p.eval (Q.node i) *
        (lagrangeBasis Q.node Q.nodes_injective i).eval t) volume a b := by
    intro i hi
    have hcont : ContinuousOn (fun t : ℝ => p.eval (Q.node i) *
        (lagrangeBasis Q.node Q.nodes_injective i).eval t) (Set.uIcc a b) := by
      fun_prop
    exact hcont.intervalIntegrable
  have hintegral : ∫ t in a..b, p.eval t =
      ∑ i : Fin n, p.eval (Q.node i) *
        ∫ t in a..b, (lagrangeBasis Q.node Q.nodes_injective i).eval t := by
    calc
      ∫ t in a..b, p.eval t =
          ∫ t in a..b, ∑ i : Fin n, p.eval (Q.node i) *
            (lagrangeBasis Q.node Q.nodes_injective i).eval t := by rw [heval]
      _ = ∑ i : Fin n, ∫ t in a..b, p.eval (Q.node i) *
            (lagrangeBasis Q.node Q.nodes_injective i).eval t := by
          simpa using (intervalIntegral.integral_finsetSum
            (a := a) (b := b) (μ := volume) (s := Finset.univ) hinterpIntegrable)
      _ = ∑ i : Fin n, p.eval (Q.node i) *
            ∫ t in a..b, (lagrangeBasis Q.node Q.nodes_injective i).eval t := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [intervalIntegral.integral_const_mul]
  have happly : Q.apply p.eval = ∑ i : Fin n, p.eval (Q.node i) *
      ∫ t in a..b, (lagrangeBasis Q.node Q.nodes_injective i).eval t := by
    simp only [QuadratureRule.apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hInterp i]
    exact mul_comm _ _
  exact happly.trans hintegral.symm

/-- Orthogonality upgrades an interpolatory `n`-node rule to degree `2n-1` exactness. -/
theorem QuadratureRule.apply_eq_integral_of_natDegree_le_two_mul_sub_one
    {a b : ℝ} {n : ℕ} (Q : QuadratureRule a b n) (hn : 1 ≤ n)
    (hInterp : Q.IsInterpolatory) (q : Polynomial ℝ) (hqmonic : q.Monic)
    (hqdegree : q.natDegree = n) (hQnode : ∀ i, q.IsRoot (Q.node i))
    (horth : ∀ s : Polynomial ℝ, s.natDegree < n →
      (∫ x in a..b, q.eval x * s.eval x) = 0)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * n - 1) :
    Q.apply p.eval = ∫ x in a..b, p.eval x := by
  classical
  let quotient : Polynomial ℝ := p /ₘ q
  let remainder : Polynomial ℝ := p %ₘ q
  have hqne : q ≠ 0 := hqmonic.ne_zero
  have hqneOne : q ≠ 1 := by
    intro hqOne
    have hdegreeOne : q.natDegree = 0 := by simp [hqOne]
    omega
  have hdecomp : p = remainder + q * quotient := by
    dsimp [remainder, quotient]
    exact (Polynomial.modByMonic_add_div p q).symm
  have hremdegree : remainder.natDegree < n := by
    simpa [remainder, hqdegree] using
      (Polynomial.natDegree_modByMonic_lt p hqmonic hqneOne)
  have hquotdegree : quotient.natDegree < n := by
    by_cases hquot : quotient = 0
    · simp [hquot]
      omega
    · have hpne : p ≠ 0 := by
        intro hp0
        apply hquot
        simp [quotient, hp0]
      have hqle : q.degree ≤ p.degree := by
        by_contra hnot
        have hlt : p.degree < q.degree := lt_of_not_ge hnot
        have hzero : quotient = 0 := by
          dsimp [quotient]
          exact (Polynomial.divByMonic_eq_zero_iff hqmonic).2 hlt
        exact hquot hzero
      have hdegreeSum : n + quotient.natDegree = p.natDegree := by
        have hsum := Polynomial.degree_add_divByMonic hqmonic hqle
        have hqdegree' : q.degree = (n : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hqne, hqdegree]
        rw [hqdegree', Polynomial.degree_eq_natDegree hquot,
          Polynomial.degree_eq_natDegree hpne] at hsum
        exact_mod_cast hsum
      omega
  have hrootEval (i : Fin n) : q.eval (Q.node i) = 0 := by
    change q.eval (Q.node i) = 0
    exact hQnode i
  have hmulApply : Q.apply (q * quotient).eval = 0 := by
    simp [QuadratureRule.apply, Polynomial.eval_mul, hrootEval]
  have happlyDecomp : Q.apply p.eval = Q.apply remainder.eval + Q.apply (q * quotient).eval := by
    rw [hdecomp]
    unfold QuadratureRule.apply
    simp only [Polynomial.eval_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hremCont : ContinuousOn remainder.eval (Set.uIcc a b) := by fun_prop
  have hmulCont : ContinuousOn (q * quotient).eval (Set.uIcc a b) := by fun_prop
  have hremIntegrable : IntervalIntegrable remainder.eval volume a b := hremCont.intervalIntegrable
  have hmulIntegrable : IntervalIntegrable (q * quotient).eval volume a b := hmulCont.intervalIntegrable
  have hmulIntegral : (∫ x in a..b, (q * quotient).eval x) = 0 := by
    simpa only [Polynomial.eval_mul] using (horth quotient hquotdegree)
  have hintegralDecomp : (∫ x in a..b, p.eval x) = ∫ x in a..b, remainder.eval x := by
    rw [hdecomp]
    simp_rw [Polynomial.eval_add]
    rw [intervalIntegral.integral_add hremIntegrable hmulIntegrable]
    rw [hmulIntegral, add_zero]
  have hlow := Q.apply_eq_integral_of_natDegree_lt hInterp remainder hremdegree
  calc
    Q.apply p.eval = Q.apply remainder.eval := by rw [happlyDecomp, hmulApply, add_zero]
    _ = ∫ x in a..b, remainder.eval x := hlow
    _ = ∫ x in a..b, p.eval x := hintegralDecomp.symm

/-- A rule has degree of exactness `d` when it is exact through `d` and fails for some polynomial up to `d+1`. -/
@[book_ref "na-def-quadrature"]
def QuadratureRule.HasExactness {a b : ℝ} {n : ℕ} (Q : QuadratureRule a b n) (d : ℕ) : Prop :=
  (∀ p : Polynomial ℝ, p.natDegree ≤ d → Q.apply p.eval = ∫ t in a..b, p.eval t) ∧
    ∃ p : Polynomial ℝ, p.natDegree ≤ d + 1 ∧ Q.apply p.eval ≠ ∫ t in a..b, p.eval t

/-- The weight condition number of a quadrature rule. -/
@[book_ref "na-def-quadrature"]
def QuadratureRule.weightConditioning {a b : ℝ} {n : ℕ} (Q : QuadratureRule a b n) : ℝ :=
  ∑ i : Fin n, |Q.weight i|

/-- Sample perturbations of size at most `δ` change a quadrature value by at most its weight condition number times `δ`. -/
@[book_ref "na-def-quadrature"]
theorem QuadratureRule.apply_perturbation_bound {a b : ℝ} {n : ℕ}
    (Q : QuadratureRule a b n) (f g : ℝ → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hfg : ∀ i, |g (Q.node i) - f (Q.node i)| ≤ δ) :
    |Q.apply g - Q.apply f| ≤ Q.weightConditioning * δ := by
  unfold QuadratureRule.apply QuadratureRule.weightConditioning
  have hsum : (∑ i : Fin n, Q.weight i * g (Q.node i)) -
      (∑ i : Fin n, Q.weight i * f (Q.node i)) =
      ∑ i : Fin n, Q.weight i * (g (Q.node i) - f (Q.node i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  calc
    |∑ i : Fin n, Q.weight i * (g (Q.node i) - f (Q.node i))| ≤
        ∑ i : Fin n, |Q.weight i * (g (Q.node i) - f (Q.node i))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |Q.weight i| * |g (Q.node i) - f (Q.node i)| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul]
    _ ≤ ∑ i : Fin n, |Q.weight i| * δ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hfg i) (abs_nonneg _)
    _ = (∑ i : Fin n, |Q.weight i|) * δ := by rw [Finset.sum_mul]

/-- If the rule integrates constants and all weights are nonnegative, its conditioning equals the interval length. -/
@[book_ref "na-def-quadrature"]
theorem QuadratureRule.weightConditioning_eq_length {a b : ℝ} {n : ℕ}
    (Q : QuadratureRule a b n) (hconst : Q.apply (fun _ => 1) = b - a)
    (hw : ∀ i, 0 ≤ Q.weight i) : Q.weightConditioning = b - a := by
  unfold QuadratureRule.weightConditioning
  calc
    (∑ i : Fin n, |Q.weight i|) = ∑ i : Fin n, Q.weight i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact abs_of_nonneg (hw i)
    _ = Q.apply (fun _ => 1) := by simp [QuadratureRule.apply]
    _ = b - a := hconst

/-- The nine closed Newton--Cotes weights on `[0,8]`, indexed from `0` through `8`. -/
@[book_ref "na-ex-nc-negative"]
def newtonCotesWeights : Fin 9 → ℚ :=
  ![3956 / 14175, 23552 / 14175, -3712 / 14175, 41984 / 14175, -18160 / 14175,
    41984 / 14175, -3712 / 14175, 23552 / 14175, 3956 / 14175]

/-- The Newton--Cotes weights sum to the interval length `8`. -/
@[book_ref "na-ex-nc-negative"]
theorem newtonCotesWeights_sum : (∑ i : Fin 9, newtonCotesWeights i) = 8 := by
  norm_num [newtonCotesWeights, Fin.sum_univ_succ]

/-- The sum of the absolute Newton--Cotes weights is `54856/4725`, larger than `8`. -/
@[book_ref "na-ex-nc-negative"]
theorem newtonCotesWeights_abs_sum : (∑ i : Fin 9, |newtonCotesWeights i|) = 54856 / 4725 := by
  norm_num [newtonCotesWeights, Fin.sum_univ_succ]

/-- A Newton--Cotes weight is negative. -/
@[book_ref "na-ex-nc-negative"]
theorem newtonCotesWeight_negative : newtonCotesWeights (2 : Fin 9) < 0 := by
  norm_num [newtonCotesWeights]

/-- The absolute-weight sum in the Newton--Cotes example exceeds the interval length. -/
@[book_ref "na-ex-nc-negative"]
theorem newtonCotesWeights_abs_sum_gt_length : 54856 / 4725 > (8 : ℚ) := by
  norm_num

/-- The composite trapezoid sum on `N` equal panels. -/
@[book_ref "na-def-composite-rules"]
noncomputable def compositeTrapezoid (a b : ℝ) (N : ℕ) (_hN : 1 ≤ N) (f : ℝ → ℝ) : ℝ :=
  let h : ℝ := (b - a) / (N : ℝ)
  h * ((1 / 2 : ℝ) * f a +
    Finset.sum (Finset.Icc 1 (N - 1)) (fun j => f (a + (j : ℝ) * h)) +
    (1 / 2 : ℝ) * f b)

/-- The composite Simpson sum on an even number `N` of equal panels. -/
@[book_ref "na-def-composite-rules", book_ref "na-form-simpson"]
noncomputable def compositeSimpson (a b : ℝ) (N : ℕ) (_hN : 1 ≤ N) (_hEven : Even N)
    (f : ℝ → ℝ) : ℝ :=
  let h : ℝ := (b - a) / (N : ℝ)
  (h / 3) * (f a + f b +
    4 * Finset.sum (Finset.Icc 1 (N / 2)) (fun j => f (a + ((2 * j - 1 : ℕ) : ℝ) * h)) +
    2 * Finset.sum (Finset.Icc 1 (N / 2 - 1)) (fun j => f (a + ((2 * j : ℕ) : ℝ) * h)))

/-- The trapezoid rule for `x^4` on four equal panels is `113/512`. -/
@[book_ref "na-ex-trapezoid-bound"]
theorem trapezoid_x4_four_panels :
    compositeTrapezoid 0 1 4 (by norm_num) (fun x : ℝ => x ^ 4) = 113 / 512 := by
  norm_num [compositeTrapezoid, Finset.sum_Icc_succ_top]

/- The elementary integral used in the worked trapezoid example. -/
@[book_ref "na-ex-trapezoid-bound"]
theorem integral_x4_unit_interval : (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 5 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 5 / 5) (Set.Icc 0 1) := by fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 5 / 5) (x ^ 4) x := by
    intro x hx
    convert ((hasDerivAt_id x).pow 5).div_const (5 : ℝ) using 1 <;> norm_num
  have hpow : ContinuousOn (fun x : ℝ => x ^ 4) (Set.Icc 0 1) := by fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 4) volume 0 1 :=
    hpow.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  norm_num

/-- The exact quadrature error in the four-panel trapezoid example. -/
@[book_ref "na-ex-trapezoid-bound"]
theorem trapezoid_x4_error :
    |(∫ x in (0 : ℝ)..1, x ^ 4) -
      compositeTrapezoid 0 1 4 (by norm_num) (fun x => x ^ 4)| = 53 / 2560 := by
  rw [integral_x4_unit_interval, trapezoid_x4_four_panels]
  norm_num

/-- The four-panel trapezoid bound in the example evaluates to `1/16`. -/
@[book_ref "na-ex-trapezoid-bound"]
theorem trapezoid_x4_bound_value : (1 / 4 : ℝ) ^ 2 * 12 / 12 = 1 / 16 := by
  norm_num

/-- The computed trapezoid error is below the stated example bound. -/
@[book_ref "na-ex-trapezoid-bound"]
theorem trapezoid_x4_error_le_bound :
    |(∫ x in (0 : ℝ)..1, x ^ 4) -
      compositeTrapezoid 0 1 4 (by norm_num) (fun x => x ^ 4)| ≤ 1 / 16 := by
  rw [trapezoid_x4_error]
  norm_num

/-- Simpson's one-panel value for `x^3` on `[0,1]` is the exact integral `1/4`. -/
@[book_ref "na-ex-simpson"]
theorem simpson_x3_value : ((0 : ℚ) ^ 3 + 4 * (1 / 2) ^ 3 + 1 ^ 3) / 6 = 1 / 4 := by
  norm_num

/-- The exact integral of `x^3` on `[0,1]` is `1/4`. -/
@[book_ref "na-ex-simpson"]
theorem integral_x3_unit_interval : (∫ x in (0 : ℝ)..1, x ^ 3) = 1 / 4 := by
  norm_num

/-- Composite Simpson on two half-panels integrates `x^3` exactly. -/
@[book_ref "na-ex-simpson"]
theorem compositeSimpson_x3_exact :
    compositeSimpson 0 1 2 (by norm_num) (by norm_num) (fun x : ℝ => x ^ 3) =
      ∫ x in (0 : ℝ)..1, x ^ 3 := by
  rw [integral_x3_unit_interval]
  norm_num [compositeSimpson, Finset.sum_Icc_succ_top]

/-- Rodrigues's formula for the Legendre polynomial `P_n`. -/
@[book_ref "na-def-gauss-legendre"]
noncomputable def legendrePolynomial (n : ℕ) : Polynomial ℝ :=
  C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
    (Polynomial.derivative^[n] ((X ^ 2 - 1) ^ n))

private theorem legendreBase_factor : (X ^ 2 - 1 : Polynomial ℝ) =
    (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
  simp
  ring

private theorem legendreBase_monic : (X ^ 2 - 1 : Polynomial ℝ).Monic := by
  rw [legendreBase_factor]
  exact (monic_X_sub_C (1 : ℝ)).mul (monic_X_sub_C (-1 : ℝ))

private theorem legendreBase_natDegree : (X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by
  rw [legendreBase_factor, natDegree_mul (X_sub_C_ne_zero (1 : ℝ)) (X_sub_C_ne_zero (-1 : ℝ))]
  rw [natDegree_X_sub_C, natDegree_X_sub_C]

private theorem legendreBase_pow_natDegree (n : ℕ) :
    ((X ^ 2 - 1 : Polynomial ℝ) ^ n).natDegree = 2 * n := by
  rw [natDegree_pow, legendreBase_natDegree]
  ring

private theorem legendreBase_pow_monic (n : ℕ) : ((X ^ 2 - 1 : Polynomial ℝ) ^ n).Monic :=
  legendreBase_monic.pow n

private theorem legendreBase_pow_coeff_top (n : ℕ) :
    ((X ^ 2 - 1 : Polynomial ℝ) ^ n).coeff (n + n) = 1 := by
  calc
    ((X ^ 2 - 1 : Polynomial ℝ) ^ n).coeff (n + n) =
        ((X ^ 2 - 1 : Polynomial ℝ) ^ n).coeff (((X ^ 2 - 1 : Polynomial ℝ) ^ n).natDegree) := by
      congr 1
      rw [legendreBase_pow_natDegree]
      omega
    _ = 1 := (legendreBase_pow_monic n).coeff_natDegree

private theorem legendreBase_iter_deriv_natDegree (n : ℕ) :
    (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).natDegree = n := by
  have hcoeff :
      (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).coeff n ≠ 0 := by
    rw [Polynomial.coeff_iterate_derivative, legendreBase_pow_coeff_top n]
    have hpos : 0 < ((n + n).descFactorial n : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : n ≤ n + n))
    simpa using hpos.ne'
  apply Nat.le_antisymm
  · have h := Polynomial.natDegree_iterate_derivative ((X ^ 2 - 1 : Polynomial ℝ) ^ n) n
    rw [legendreBase_pow_natDegree] at h
    omega
  · exact Polynomial.le_natDegree_of_ne_zero hcoeff

private theorem legendreBase_deriv_eval_endpoints (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval (-1) = 0 ∧
    (Polynomial.derivative^[k] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval 1 = 0 := by
  have hpow : (X ^ 2 - 1 : Polynomial ℝ) ^ n =
      (X - C (1 : ℝ)) ^ n * (X - C (-1 : ℝ)) ^ n := by
    rw [legendreBase_factor, mul_pow]
  have hdiv1 : (X - C (1 : ℝ)) ^ n ∣ (X ^ 2 - 1 : Polynomial ℝ) ^ n :=
    ⟨(X - C (-1 : ℝ)) ^ n, hpow⟩
  have hdivm1 : (X - C (-1 : ℝ)) ^ n ∣ (X ^ 2 - 1 : Polynomial ℝ) ^ n := by
    refine ⟨(X - C (1 : ℝ)) ^ n, ?_⟩
    rw [hpow, mul_comm]
  have hdiv1' := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k hdiv1
  have hdivm1' := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k hdivm1
  constructor
  · rcases hdivm1' with ⟨r, hr⟩
    rw [hr, Polynomial.eval_mul]
    have hkpos : 0 < n - k := Nat.sub_pos_of_lt hk
    simp [Nat.ne_of_gt hkpos]
  · rcases hdiv1' with ⟨r, hr⟩
    rw [hr, Polynomial.eval_mul]
    have hkpos : 0 < n - k := Nat.sub_pos_of_lt hk
    simp [Nat.ne_of_gt hkpos]

private theorem integral_legendreBase_iter_derivative_mul_poly_zero (n k : ℕ) (hk : k ≤ n)
    (p : Polynomial ℝ) (hp : p.natDegree < k) :
    (∫ x in (-1 : ℝ)..1,
      (Polynomial.derivative^[k] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x * p.eval x) = 0 := by
  induction k generalizing n p with
  | zero => omega
  | succ k ih =>
      let u : Polynomial ℝ := Polynomial.derivative^[k] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)
      have hiter : Polynomial.derivative^[k + 1] ((X ^ 2 - 1 : Polynomial ℝ) ^ n) = u.derivative := by
        simp [u, Function.iterate_succ_apply']
      have hend := legendreBase_deriv_eval_endpoints n k (by omega)
      have hu1 : u.eval (-1) = 0 := by simpa [u] using hend.1
      have hu2 : u.eval 1 = 0 := by simpa [u] using hend.2
      have hpderivCont : Continuous p.derivative.eval := by fun_prop
      have huderivCont : Continuous u.derivative.eval := by fun_prop
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (-1 : ℝ)) (b := (1 : ℝ))
        (fun x _ => p.hasDerivAt x) (fun x _ => u.hasDerivAt x)
        hpderivCont.continuousOn.intervalIntegrable huderivCont.continuousOn.intervalIntegrable
      have hparts0 : (∫ x in (-1 : ℝ)..1, p.eval x * u.derivative.eval x) =
          -(∫ x in (-1 : ℝ)..1, p.derivative.eval x * u.eval x) := by
        simpa [hu1, hu2] using hparts
      have hparts1 : (∫ x in (-1 : ℝ)..1, u.derivative.eval x * p.eval x) =
          -(∫ x in (-1 : ℝ)..1, u.eval x * p.derivative.eval x) := by
        simpa [mul_comm] using hparts0
      rw [hiter]
      by_cases hk0 : k = 0
      · subst k
        have hpdeg : p.natDegree = 0 := by omega
        have hpderiv : p.derivative = 0 := Polynomial.derivative_of_natDegree_zero hpdeg
        simpa [hpderiv] using hparts1
      · have hpderiv : p.derivative.natDegree < k := by
          have hle := Polynomial.natDegree_derivative_le p
          omega
        have hzero := ih n (by omega) p.derivative hpderiv
        have hzero' : (∫ x in (-1 : ℝ)..1, u.eval x * p.derivative.eval x) = 0 := by
          simpa [u] using hzero
        rw [hzero'] at hparts1
        simpa using hparts1

/-- Rodrigues' polynomial has degree exactly its order. -/
theorem legendrePolynomial_natDegree (n : ℕ) : (legendrePolynomial n).natDegree = n := by
  have hc : (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) ≠ 0 := by positivity
  have hcoeffD :
      (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).coeff n ≠ 0 := by
    rw [Polynomial.coeff_iterate_derivative, legendreBase_pow_coeff_top n]
    have hpos : 0 < ((n + n).descFactorial n : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : n ≤ n + n))
    simpa using hpos.ne'
  have hcoeff : (legendrePolynomial n).coeff n ≠ 0 := by
    change (C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * _).coeff n ≠ 0
    rw [Polynomial.coeff_C_mul]
    exact mul_ne_zero hc hcoeffD
  apply Nat.le_antisymm
  · rw [legendrePolynomial, Polynomial.natDegree_C_mul hc]
    exact (legendreBase_iter_deriv_natDegree n).le
  · exact Polynomial.le_natDegree_of_ne_zero hcoeff

/-- The leading coefficient in Rodrigues' formula is its top falling factorial times the normalization. -/
theorem legendrePolynomial_leadingCoeff (n : ℕ) :
    (legendrePolynomial n).leadingCoeff =
      (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * ((n + n).descFactorial n : ℝ) := by
  calc
    (legendrePolynomial n).leadingCoeff =
        (legendrePolynomial n).coeff (legendrePolynomial n).natDegree := by
      symm
      exact Polynomial.coeff_natDegree
    _ = (legendrePolynomial n).coeff n := by rw [legendrePolynomial_natDegree]
    _ = (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * ((n + n).descFactorial n : ℝ) := by
      rw [legendrePolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
        legendreBase_pow_coeff_top]
      simp

/-- Rodrigues' Legendre polynomial is orthogonal on `[-1,1]` to every lower-degree polynomial. -/
theorem legendrePolynomial_orthogonal (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < n) :
    (∫ x in (-1 : ℝ)..1, (legendrePolynomial n).eval x * p.eval x) = 0 := by
  have hbase := integral_legendreBase_iter_derivative_mul_poly_zero n n le_rfl p hp
  change (∫ x in (-1 : ℝ)..1, (C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
    Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x * p.eval x) = 0
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
  rw [intervalIntegral.integral_const_mul, hbase]
  ring

/-- Affine coordinate mapping `[a,b]` to the Legendre reference interval `[-1,1]`. -/
noncomputable def legendreAffineToUnit (a b : ℝ) : Polynomial ℝ :=
  C (2 / (b - a)) * X + C (-((a + b) / (b - a)))

private noncomputable def legendreAffineFromUnit (a b : ℝ) : Polynomial ℝ :=
  C ((b - a) / 2) * X + C ((a + b) / 2)

/-- The Legendre polynomial transported from `[-1,1]` to `[a,b]`. -/
noncomputable def shiftedLegendrePolynomial (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  (legendrePolynomial n).comp (legendreAffineToUnit a b)

private theorem legendreAffineToUnit_natDegree {a b : ℝ} (hab : a < b) :
    (legendreAffineToUnit a b).natDegree = 1 := by
  have hc : (2 / (b-a) : ℝ) ≠ 0 := by
    apply div_ne_zero
    · norm_num
    · exact sub_ne_zero.mpr (ne_of_gt hab)
  have hlin : (C (2 / (b-a)) * X : Polynomial ℝ).natDegree = 1 := by
    rw [natDegree_C_mul hc]
    simp
  have hconst : (C (-((a+b)/(b-a))) : Polynomial ℝ).natDegree = 0 := by simp
  rw [legendreAffineToUnit, natDegree_add_eq_left_of_natDegree_lt (by rw [hconst, hlin]; omega)]
  exact hlin

private theorem legendreAffineFromUnit_natDegree {a b : ℝ} (hab : a < b) :
    (legendreAffineFromUnit a b).natDegree = 1 := by
  have hc : ((b-a)/2 : ℝ) ≠ 0 := by
    apply div_ne_zero
    · exact sub_ne_zero.mpr (ne_of_gt hab)
    · norm_num
  have hlin : (C ((b-a)/2) * X : Polynomial ℝ).natDegree = 1 := by
    rw [natDegree_C_mul hc]
    simp
  have hconst : (C ((a+b)/2) : Polynomial ℝ).natDegree = 0 := by simp
  rw [legendreAffineFromUnit, natDegree_add_eq_left_of_natDegree_lt (by rw [hconst, hlin]; omega)]
  exact hlin

private theorem legendreAffineToUnit_eval_fromUnit {a b : ℝ} (hab : a < b) (t : ℝ) :
    (legendreAffineToUnit a b).eval (((b-a)/2)*t + (a+b)/2) = t := by
  have hba : b-a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  simp [legendreAffineToUnit]
  field_simp [hba]
  ring

/-- The shifted Legendre polynomial still has degree `n` on every nondegenerate interval. -/
theorem shiftedLegendrePolynomial_natDegree {a b : ℝ} (hab : a < b) (n : ℕ) :
    (shiftedLegendrePolynomial a b n).natDegree = n := by
  rw [shiftedLegendrePolynomial, natDegree_comp, legendrePolynomial_natDegree,
    legendreAffineToUnit_natDegree hab]
  simp

private theorem legendreAffine_comp_degree_lt {a b : ℝ} (hab : a < b) (n : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree < n) :
    (p.comp (legendreAffineFromUnit a b)).natDegree < n := by
  calc
    (p.comp (legendreAffineFromUnit a b)).natDegree ≤
        p.natDegree * (legendreAffineFromUnit a b).natDegree := natDegree_comp_le
    _ = p.natDegree := by rw [legendreAffineFromUnit_natDegree hab]; simp
    _ < n := hp

/-- The shifted Legendre polynomial is orthogonal to every lower-degree polynomial on `[a,b]`. -/
theorem shiftedLegendrePolynomial_orthogonal {a b : ℝ} (hab : a < b) (n : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree < n) :
    (∫ x in a..b, (shiftedLegendrePolynomial a b n).eval x * p.eval x) = 0 := by
  let c : ℝ := (b-a)/2
  let d : ℝ := (a+b)/2
  let q : Polynomial ℝ := p.comp (legendreAffineFromUnit a b)
  let f : ℝ → ℝ := fun x => (shiftedLegendrePolynomial a b n).eval x * p.eval x
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hpoint (t : ℝ) : f (c*t+d) = (legendrePolynomial n).eval t * q.eval t := by
    simp [f, q, shiftedLegendrePolynomial, legendreAffineFromUnit, c, d,
      Polynomial.eval_comp, legendreAffineToUnit_eval_fromUnit hab t]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := (1 : ℝ)) f hc d
  have hleftend : c * (-1) + d = a := by dsimp [c, d]; ring
  have hrightend : c * 1 + d = b := by dsimp [c, d]; ring
  have hsub' : (∫ t in (-1 : ℝ)..1, f (c*t+d)) = c⁻¹ * (∫ x in a..b, f x) := by
    rw [hleftend, hrightend, smul_eq_mul] at hsub
    exact hsub
  have hchange : (∫ x in a..b, f x) = c * (∫ t in (-1 : ℝ)..1, f (c*t+d)) := by
    calc
      (∫ x in a..b, f x) = c * (c⁻¹ * (∫ x in a..b, f x)) := by field_simp [hc]
      _ = c * (∫ t in (-1 : ℝ)..1, f (c*t+d)) := by rw [← hsub']
  have hleft : (∫ t in (-1 : ℝ)..1, f (c*t+d)) =
      (∫ t in (-1 : ℝ)..1, (legendrePolynomial n).eval t * q.eval t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hpoint t
  have hunit := legendrePolynomial_orthogonal n q (legendreAffine_comp_degree_lt hab n p hp)
  rw [hchange, hleft, hunit]
  ring

/-- Normalize the shifted Legendre polynomial to be monic. -/
noncomputable def shiftedLegendrePolynomialMonic (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  C ((shiftedLegendrePolynomial a b n).leadingCoeff⁻¹) * shiftedLegendrePolynomial a b n

private theorem shiftedLegendrePolynomial_ne_zero {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    shiftedLegendrePolynomial a b n ≠ 0 := by
  intro hz
  have hdegree := shiftedLegendrePolynomial_natDegree hab n
  rw [hz] at hdegree
  simp at hdegree
  omega

theorem shiftedLegendrePolynomialMonic_natDegree {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    (shiftedLegendrePolynomialMonic a b n).natDegree = n := by
  have hne := shiftedLegendrePolynomial_ne_zero hab n hn
  have hlc : (shiftedLegendrePolynomial a b n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  rw [shiftedLegendrePolynomialMonic, natDegree_C_mul (inv_ne_zero hlc)]
  exact shiftedLegendrePolynomial_natDegree hab n

theorem shiftedLegendrePolynomialMonic_monic {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    (shiftedLegendrePolynomialMonic a b n).Monic := by
  have hne := shiftedLegendrePolynomial_ne_zero hab n hn
  have hlc : (shiftedLegendrePolynomial a b n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  change (C ((shiftedLegendrePolynomial a b n).leadingCoeff⁻¹) *
    shiftedLegendrePolynomial a b n).leadingCoeff = 1
  rw [leadingCoeff_mul, leadingCoeff_C]
  field_simp [hlc]

theorem shiftedLegendrePolynomialMonic_orthogonal {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (p : Polynomial ℝ) (hp : p.natDegree < n) :
    (∫ x in a..b, (shiftedLegendrePolynomialMonic a b n).eval x * p.eval x) = 0 := by
  have hshift := shiftedLegendrePolynomial_orthogonal hab n p hp
  have hne := shiftedLegendrePolynomial_ne_zero hab n hn
  have hlc : (shiftedLegendrePolynomial a b n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  change (∫ x in a..b, (C ((shiftedLegendrePolynomial a b n).leadingCoeff⁻¹) *
    shiftedLegendrePolynomial a b n).eval x * p.eval x) = 0
  simp_rw [eval_mul, eval_C, mul_assoc]
  rw [intervalIntegral.integral_const_mul, hshift]
  ring

private theorem unit_beta_moment (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) =
      (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      let F : ℝ → ℝ := fun x => x * (1 - x ^ 2) ^ (n + 1)
      let dF : ℝ → ℝ := fun x => (1 - x ^ 2) ^ n * (1 - (2 * (n : ℝ) + 3) * x ^ 2)
      have hinner (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
        convert ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)) using 1
        · funext y; rfl
        · simp [id_eq]
      have hderiv (x : ℝ) : HasDerivAt F (dF x) x := by
        dsimp [F, dF]
        convert (hasDerivAt_id x).mul ((hinner x).pow (n + 1)) using 1
        · funext y; rfl
        · simp only [Pi.pow_apply, id_eq]
          rw [Nat.add_comm n 1, pow_succ]
          rw [show 1 + n - 1 = n by omega]
          push_cast
          ring
      have hdFcont : Continuous dF := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (a := (-1 : ℝ)) (b := 1) (f := F) (f' := dF) (by norm_num)
        (by fun_prop) (fun x _ => hderiv x) hdFcont.continuousOn.intervalIntegrable
      have hz : (∫ x in (-1 : ℝ)..1, dF x) = 0 := by
        simpa [F] using hftc
      have hIcont : Continuous (fun x : ℝ => (1 - x ^ 2) ^ n) := by fun_prop
      have hJcont : Continuous (fun x : ℝ => x ^ 2 * (1 - x ^ 2) ^ n) := by fun_prop
      have hJscaledcont : Continuous (fun x : ℝ => (2 * (n : ℝ) + 3) * (x ^ 2 * (1 - x ^ 2) ^ n)) := by fun_prop
      have hsplit : (∫ x in (-1 : ℝ)..1, dF x) =
          (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) -
            (2 * (n : ℝ) + 3) * (∫ x in (-1 : ℝ)..1, x ^ 2 * (1 - x ^ 2) ^ n) := by
        calc
          _ = ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ n - (2 * (n : ℝ) + 3) * (x ^ 2 * (1 - x ^ 2) ^ n)) := by
            congr 1; funext x; dsimp [dF]; ring
          _ = _ := by
            rw [intervalIntegral.integral_sub hIcont.continuousOn.intervalIntegrable
              hJscaledcont.continuousOn.intervalIntegrable]
            rw [intervalIntegral.integral_const_mul]
      have hrel : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (n + 1)) =
          (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) -
            (∫ x in (-1 : ℝ)..1, x ^ 2 * (1 - x ^ 2) ^ n) := by
        calc
          _ = ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ n - x ^ 2 * (1 - x ^ 2) ^ n) := by
            congr 1; funext x; rw [pow_succ]; ring
          _ = _ := by
            rw [intervalIntegral.integral_sub hIcont.continuousOn.intervalIntegrable hJcont.continuousOn.intervalIntegrable]
      rw [hsplit] at hz
      have hrec : (2 * (n : ℝ) + 3) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (n + 1)) =
          2 * ((n : ℝ) + 1) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) := by
        rw [hrel]
        nlinarith [hz]
      have hclosed : (2 * (n : ℝ) + 3) *
          ((2 : ℝ) ^ (2 * (n + 1) + 1) * ((n + 1).factorial : ℝ) ^ 2 / ((2 * (n + 1) + 1).factorial : ℝ)) =
          2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ)) := by
        have hfac1 : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by norm_num [Nat.factorial_succ]
        have hfac2 : ((2 * (n + 1) + 1).factorial : ℝ) = (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) * ((2 * n + 1).factorial : ℝ) := by
          have hn1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
          have hn2 : 2 * n + 2 = (2 * n + 1) + 1 := by omega
          rw [hn1, Nat.factorial_succ, hn2, Nat.factorial_succ]
          push_cast; ring
        rw [hfac1, hfac2]
        have hpow : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
        rw [hpow, pow_add]
        have hf : (2 * n + 1).factorial ≠ 0 := by positivity
        field_simp [hf]
      have hc : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      apply (mul_left_cancel₀ hc)
      calc
        (2 * (n : ℝ) + 3) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (n + 1)) =
            2 * ((n : ℝ) + 1) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) := hrec
        _ = (2 * (n : ℝ) + 3) *
            ((2 : ℝ) ^ (2 * (n + 1) + 1) * ((n + 1).factorial : ℝ) ^ 2 / ((2 * (n + 1) + 1).factorial : ℝ)) := by rw [ih, hclosed]


private theorem integral_legendreBase_iter_derivative_mul_poly_eq (n k : ℕ) (hk : k ≤ n) (p : Polynomial ℝ) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[k] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x * p.eval x) =
      (-1 : ℝ) ^ k * (∫ x in (-1 : ℝ)..1, ((X ^ 2 - 1 : Polynomial ℝ) ^ n).eval x * (Polynomial.derivative^[k] p).eval x) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
      let u : Polynomial ℝ := Polynomial.derivative^[k] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)
      have hiter : Polynomial.derivative^[k + 1] ((X ^ 2 - 1 : Polynomial ℝ) ^ n) = u.derivative := by
        simp [u, Function.iterate_succ_apply']
      have hpiter : Polynomial.derivative^[k] p.derivative = Polynomial.derivative^[k + 1] p := by
        simpa using (Function.iterate_add_apply Polynomial.derivative k 1 p).symm
      have hend := legendreBase_deriv_eval_endpoints n k (by omega)
      have hu1 : u.eval (-1) = 0 := by simpa [u] using hend.1
      have hu2 : u.eval 1 = 0 := by simpa [u] using hend.2
      have hpderivCont : Continuous p.derivative.eval := by fun_prop
      have huderivCont : Continuous u.derivative.eval := by fun_prop
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (-1 : ℝ)) (b := (1 : ℝ))
        (fun x _ => p.hasDerivAt x) (fun x _ => u.hasDerivAt x)
        hpderivCont.continuousOn.intervalIntegrable huderivCont.continuousOn.intervalIntegrable
      have hparts0 : (∫ x in (-1 : ℝ)..1, p.eval x * u.derivative.eval x) =
          -(∫ x in (-1 : ℝ)..1, p.derivative.eval x * u.eval x) := by
        simpa [hu1, hu2] using hparts
      have hparts1 : (∫ x in (-1 : ℝ)..1, u.derivative.eval x * p.eval x) =
          -(∫ x in (-1 : ℝ)..1, u.eval x * p.derivative.eval x) := by
        simpa [mul_comm] using hparts0
      rw [hiter, hparts1, ih (by omega) p.derivative, hpiter]
      rw [pow_succ]
      ring

private theorem legendreBase_iter_deriv_top (n : ℕ) :
    Polynomial.derivative^[2 * n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n) = C ((2 * n).factorial : ℝ) := by
  let g : Polynomial ℝ := (X ^ 2 - 1 : Polynomial ℝ) ^ n
  have hdegree : g.natDegree = 2 * n := by simpa [g] using legendreBase_pow_natDegree n
  have hnat : (Polynomial.derivative^[2 * n] g).natDegree ≤ 0 := by
    have h := Polynomial.natDegree_iterate_derivative g (2 * n)
    rw [hdegree] at h
    omega
  have hcoeff : (Polynomial.derivative^[2 * n] g).coeff 0 = ((2 * n).factorial : ℝ) := by
    rw [Polynomial.coeff_iterate_derivative]
    simp only [Nat.zero_add]
    have htop := legendreBase_pow_coeff_top n
    rw [show n + n = 2 * n by omega] at htop
    have hgcoeff : g.coeff (2 * n) = 1 := by simpa [g] using htop
    rw [hgcoeff]
    simp [Nat.descFactorial_self]
  rw [Polynomial.eq_C_of_natDegree_le_zero hnat, hcoeff]

private theorem unit_derivative_sq (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x ^ 2) =
      ((2 * n).factorial : ℝ) * (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ) := by
  let g : Polynomial ℝ := (X ^ 2 - 1 : Polynomial ℝ) ^ n
  have hiter : Polynomial.derivative^[n] (Polynomial.derivative^[n] g) = Polynomial.derivative^[2 * n] g := by
    calc
      _ = Polynomial.derivative^[n + n] g := (Function.iterate_add_apply Polynomial.derivative n n g).symm
      _ = _ := by congr 1; omega
  have hparts := integral_legendreBase_iter_derivative_mul_poly_eq n n le_rfl (Polynomial.derivative^[n] g)
  have hD := legendreBase_iter_deriv_top n
  have hG : (∫ x in (-1 : ℝ)..1, g.eval x) =
      (-1 : ℝ) ^ n * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) := by
    calc
      _ = ∫ x in (-1 : ℝ)..1, (-1 : ℝ) ^ n * (1 - x ^ 2) ^ n := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp [g]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
        rw [show x ^ 2 - 1 = -(1 - x ^ 2) by ring, neg_pow]
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hparts' : (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] g).eval x ^ 2) =
      (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) * (∫ x in (-1 : ℝ)..1, g.eval x) := by
    have h := hparts
    rw [hiter, hD] at h
    simp only [Polynomial.eval_C] at h
    have hi : (∫ x in (-1 : ℝ)..1, g.eval x * (2 * n).factorial) =
        (2 * n).factorial * (∫ x in (-1 : ℝ)..1, g.eval x) := by
      rw [show (fun x : ℝ => g.eval x * (2 * n).factorial) = fun x => (2 * n).factorial * g.eval x by funext x; ring, intervalIntegral.integral_const_mul]
    calc
      (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] g).eval x ^ 2) =
          (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] g).eval x * (Polynomial.derivative^[n] g).eval x) := by
        congr 1; funext x; ring
      _ = (-1 : ℝ) ^ n * ((2 * n).factorial * (∫ x in (-1 : ℝ)..1, g.eval x)) := h.trans (by rw [hi])
      _ = _ := by ring
  rw [hparts', hG, unit_beta_moment]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((2 * n).factorial * (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ)) := by ring
    _ = _ := by rw [hsign]; ring


private theorem unit_legendre_sq (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (legendrePolynomial n).eval x ^ 2) = 2 / (2 * (n : ℝ) + 1) := by
  let A : ℝ := 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))
  have hpoint (x : ℝ) : (legendrePolynomial n).eval x ^ 2 =
      A ^ 2 * (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x ^ 2 := by
    simp [legendrePolynomial, A, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  calc
    _ = ∫ x in (-1 : ℝ)..1, A ^ 2 * (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact hpoint x
    _ = A ^ 2 * (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] ((X ^ 2 - 1 : Polynomial ℝ) ^ n)).eval x ^ 2) := by rw [intervalIntegral.integral_const_mul]
    _ = 2 / (2 * (n : ℝ) + 1) := by
      rw [unit_derivative_sq n]
      have hfac : ((2 * n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
        rw [show 2 * n + 1 = (2 * n) + 1 by omega, Nat.factorial_succ]
        push_cast
        rfl
      have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        have hn : 2 * n + 1 = n + n + 1 := by omega
        rw [hn, pow_succ, pow_add]
        ring
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hnf2 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
      have hpow2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [A]
      rw [hfac, hpow]
      field_simp [hnf, hnf2, hpow2]


private theorem legendreAffineToUnit_leadingCoeff {a b : ℝ} (hab : a < b) :
    (legendreAffineToUnit a b).leadingCoeff = 2 / (b - a) := by
  calc
    (legendreAffineToUnit a b).leadingCoeff = (legendreAffineToUnit a b).coeff 1 := by
      rw [← legendreAffineToUnit_natDegree hab]; exact Polynomial.coeff_natDegree.symm
    _ = 2 / (b - a) := by simp [legendreAffineToUnit]

private theorem shiftedLegendrePolynomial_leadingCoeff {a b : ℝ} (hab : a < b) (n : ℕ) :
    (shiftedLegendrePolynomial a b n).leadingCoeff =
      (legendrePolynomial n).leadingCoeff * (2 / (b - a)) ^ n := by
  rw [shiftedLegendrePolynomial, Polynomial.leadingCoeff_comp]
  · rw [legendrePolynomial_natDegree, legendreAffineToUnit_leadingCoeff hab]
  · rw [legendreAffineToUnit_natDegree hab]; norm_num

private theorem shiftedLegendrePolynomialMonic_sq_integral_intermediate {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∫ x in a..b, (shiftedLegendrePolynomialMonic a b n).eval x ^ 2) =
      ((b - a) / 2) * ((shiftedLegendrePolynomial a b n).leadingCoeff⁻¹) ^ 2 * (2 / (2 * (n : ℝ) + 1)) := by
  let c : ℝ := (b - a) / 2
  let d : ℝ := (a + b) / 2
  let q : ℝ → ℝ := fun x => (shiftedLegendrePolynomialMonic a b n).eval x ^ 2
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hleft : c * (-1) + d = a := by dsimp [c, d]; ring
  have hright : c * 1 + d = b := by dsimp [c, d]; ring
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := (1 : ℝ)) q hc d
  have hsub' : (∫ t in (-1 : ℝ)..1, q (c * t + d)) = c⁻¹ * (∫ x in a..b, q x) := by
    rw [hleft, hright, smul_eq_mul] at hsub
    exact hsub
  have hchange : (∫ x in a..b, q x) = c * (∫ t in (-1 : ℝ)..1, q (c * t + d)) := by
    calc
      _ = c * (c⁻¹ * (∫ x in a..b, q x)) := by field_simp [hc]
      _ = _ := by rw [← hsub']
  have hpoint (t : ℝ) :
      (shiftedLegendrePolynomialMonic a b n).eval (c * t + d) =
        (shiftedLegendrePolynomial a b n).leadingCoeff⁻¹ * (legendrePolynomial n).eval t := by
    simp [shiftedLegendrePolynomialMonic, shiftedLegendrePolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, c, d, legendreAffineToUnit_eval_fromUnit hab t]
  have hleft' : (∫ t in (-1 : ℝ)..1, q (c * t + d)) =
      ((shiftedLegendrePolynomial a b n).leadingCoeff⁻¹) ^ 2 *
        (∫ t in (-1 : ℝ)..1, (legendrePolynomial n).eval t ^ 2) := by
    calc
      _ = ∫ t in (-1 : ℝ)..1, ((shiftedLegendrePolynomial a b n).leadingCoeff⁻¹) ^ 2 * (legendrePolynomial n).eval t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp [q]
        rw [hpoint t]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  rw [hchange, hleft', unit_legendre_sq]
  dsimp [c]
  ring


private theorem legendrePolynomial_leadingCoeff_closed (n : ℕ) :
    (legendrePolynomial n).leadingCoeff = ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
  have hfall : (n.factorial : ℝ) * ((2 * n).descFactorial n : ℝ) = ((2 * n).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (show n ≤ 2 * n by omega)
    have harg : 2 * n - n = n := by omega
    rw [harg] at h
    exact_mod_cast h
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [legendrePolynomial_leadingCoeff, show n + n = 2 * n by omega]
  field_simp [hnf, hpow]
  nlinarith [hfall]


/-- The exact squared norm of the monic Legendre polynomial shifted to a strict interval. -/
theorem shiftedLegendrePolynomialMonic_sq_integral {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∫ x in a..b, (shiftedLegendrePolynomialMonic a b n).eval x ^ 2) =
      (b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4 /
        ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) ^ 2) := by
  let c : ℝ := (b - a) / 2
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hc : c ≠ 0 := ne_of_gt hcpos
  have hratio : 2 / (b - a) = c⁻¹ := by
    dsimp [c]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  have hLC : (shiftedLegendrePolynomial a b n).leadingCoeff =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) * c⁻¹ ^ n := by
    rw [shiftedLegendrePolynomial_leadingCoeff hab n, legendrePolynomial_leadingCoeff_closed n, hratio]
  rw [shiftedLegendrePolynomialMonic_sq_integral_intermediate hab n, hLC]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfac : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hLCinv :
      (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) * c⁻¹ ^ n)⁻¹ ^ 2 =
        ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ)) ^ 2 * c ^ (2 * n) := by
    field_simp [hc, hnf, hfac]
    rw [← pow_mul]
    rw [show n * 2 = 2 * n by omega]
    rw [← mul_pow]
    simp [hc]
  rw [hLCinv]
  have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    have hn : 2 * n + 1 = n + n + 1 := by omega
    rw [hn, pow_succ, pow_add]
    ring
  have hcpow : c ^ (2 * n + 1) = (b - a) ^ (2 * n + 1) / (2 : ℝ) ^ (2 * n + 1) := by
    dsimp [c]
    rw [div_pow]
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  calc
    _ = c ^ (2 * n + 1) * ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ)) ^ 2 * (2 / (2 * (n : ℝ) + 1)) := by
      rw [← show c * c ^ (2 * n) = c ^ (2 * n + 1) by rw [pow_succ]; ring]
      ring
    _ = _ := by
      rw [hcpow, hpow]
      field_simp [hba, hnf, hfac, hodd]

/-- The two-point Gauss--Legendre sum on `[-1,1]`, whose nodes are `±1/sqrt(3)` and weights are one. -/
@[book_ref "na-ex-gauss2"]
noncomputable def gaussLegendreTwoPoint (f : ℝ → ℝ) : ℝ :=
  f (-1 / Real.sqrt 3) + f (1 / Real.sqrt 3)

/-- The two-point Gauss--Legendre sum integrates `x^3` exactly. -/
@[book_ref "na-ex-gauss2"]
theorem gaussLegendreTwoPoint_x3 : gaussLegendreTwoPoint (fun x => x ^ 3) = 0 := by
  unfold gaussLegendreTwoPoint
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hs]
  ring

/-- The integral of `x^3` on `[-1,1]` is zero, matching the two-node sum. -/
@[book_ref "na-ex-gauss2"]
theorem integral_x3_symmetric : (∫ x in (-1 : ℝ)..1, x ^ 3) = 0 := by
  norm_num

/-- The integral of `x^4` on `[-1,1]` is `2/5`. -/
@[book_ref "na-ex-gauss2"]
theorem integral_x4_symmetric : (∫ x in (-1 : ℝ)..1, x ^ 4) = 2 / 5 := by
  norm_num

/-- The two-point Gauss--Legendre sum applied to `x^4` is `2/9`. -/
@[book_ref "na-ex-gauss2"]
theorem gaussLegendreTwoPoint_x4 : gaussLegendreTwoPoint (fun x => x ^ 4) = 2 / 9 := by
  unfold gaussLegendreTwoPoint
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  nlinarith [hsq]

/-- The `x^4` Gauss--Legendre error on `[-1,1]` is `8/45`. -/
@[book_ref "na-ex-gauss2"]
theorem gaussLegendreTwoPoint_x4_error :
    (∫ x in (-1 : ℝ)..1, x ^ 4) - gaussLegendreTwoPoint (fun x => x ^ 4) = 8 / 45 := by
  rw [integral_x4_symmetric, gaussLegendreTwoPoint_x4]
  norm_num

/-- The forward and centered finite-difference quotients. -/
@[book_ref "na-def-finite-diff"]
noncomputable def forwardDifference (f : ℝ → ℝ) (x h : ℝ) (_hh : 0 < h) : ℝ :=
  (f (x + h) - f x) / h

@[book_ref "na-def-finite-diff"]
noncomputable def centeredDifference (f : ℝ → ℝ) (x h : ℝ) (_hh : 0 < h) : ℝ :=
  (f (x + h) - f (x - h)) / (2 * h)

/-- Evaluation perturbations add the `2 ε_f / h` rounding term to a forward truncation bound. -/
@[book_ref "na-prop-diff-tradeoff"]
theorem forwardDifference_perturbation_bound (f fhat : ℝ → ℝ) (x h eps M2 fp : ℝ)
    (hh : 0 < h) (_heps : 0 < eps)
    (htrunc : |forwardDifference f x h hh - fp| ≤ (M2 / 2) * h)
    (hplus : |fhat (x + h) - f (x + h)| ≤ eps)
    (hcenter : |fhat x - f x| ≤ eps) :
    |forwardDifference fhat x h hh - fp| ≤ (M2 / 2) * h + 2 * eps / h := by
  have hsplit : forwardDifference fhat x h hh - fp =
      (forwardDifference f x h hh - fp) +
        ((fhat (x + h) - f (x + h)) - (fhat x - f x)) / h := by
    unfold forwardDifference
    field_simp [ne_of_gt hh]
    ring
  have hdiff : |(fhat (x + h) - f (x + h)) - (fhat x - f x)| ≤ 2 * eps := by
    calc
      |(fhat (x + h) - f (x + h)) - (fhat x - f x)| ≤
          |fhat (x + h) - f (x + h)| + |fhat x - f x| := abs_sub _ _
      _ ≤ eps + eps := add_le_add hplus hcenter
      _ = 2 * eps := by ring
  have hround :
      |((fhat (x + h) - f (x + h)) - (fhat x - f x)) / h| ≤ 2 * eps / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hdiff (le_of_lt hh)
  calc
    |forwardDifference fhat x h hh - fp| =
        |(forwardDifference f x h hh - fp) +
          ((fhat (x + h) - f (x + h)) - (fhat x - f x)) / h| := by rw [hsplit]
    _ ≤ |forwardDifference f x h hh - fp| +
        |((fhat (x + h) - f (x + h)) - (fhat x - f x)) / h| := abs_add_le _ _
    _ ≤ (M2 / 2) * h + 2 * eps / h := add_le_add htrunc hround

/-- Evaluation perturbations add the `ε_f / h` rounding term to a centered truncation bound. -/
@[book_ref "na-prop-diff-tradeoff"]
theorem centeredDifference_perturbation_bound (f fhat : ℝ → ℝ) (x h eps M3 fp : ℝ)
    (hh : 0 < h) (_heps : 0 < eps)
    (htrunc : |centeredDifference f x h hh - fp| ≤ (M3 / 6) * h ^ 2)
    (hplus : |fhat (x + h) - f (x + h)| ≤ eps)
    (hminus : |fhat (x - h) - f (x - h)| ≤ eps) :
    |centeredDifference fhat x h hh - fp| ≤ (M3 / 6) * h ^ 2 + eps / h := by
  have hden : 0 < 2 * h := by positivity
  have hsplit : centeredDifference fhat x h hh - fp =
      (centeredDifference f x h hh - fp) +
        ((fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))) / (2 * h) := by
    unfold centeredDifference
    field_simp [ne_of_gt hh, ne_of_gt hden]
    ring
  have hdiff :
      |(fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))| ≤ 2 * eps := by
    calc
      |(fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))| ≤
          |fhat (x + h) - f (x + h)| + |fhat (x - h) - f (x - h)| := abs_sub _ _
      _ ≤ eps + eps := add_le_add hplus hminus
      _ = 2 * eps := by ring
  have hround :
      |((fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))) / (2 * h)| ≤ eps / h := by
    rw [abs_div, abs_of_pos hden]
    calc
      |(fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))| / (2 * h) ≤
          (2 * eps) / (2 * h) := div_le_div_of_nonneg_right hdiff (le_of_lt hden)
      _ = eps / h := by field_simp [ne_of_gt hh]
  calc
    |centeredDifference fhat x h hh - fp| =
        |(centeredDifference f x h hh - fp) +
          ((fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))) / (2 * h)| := by rw [hsplit]
    _ ≤ |centeredDifference f x h hh - fp| +
        |((fhat (x + h) - f (x + h)) - (fhat (x - h) - f (x - h))) / (2 * h)| := abs_add_le _ _
    _ ≤ (M3 / 6) * h ^ 2 + eps / h := add_le_add htrunc hround



/-- The forward difference for `x^3` has truncation term `3xh+h²`. -/
@[book_ref "na-ex-5-2"]
theorem forward_difference_cube (x h : ℚ) (hh : h ≠ 0) :
    ((x + h) ^ 3 - x ^ 3) / h = 3 * x ^ 2 + 3 * x * h + h ^ 2 := by
  field_simp [hh]
  ring

/-- The centered difference for `x^3` has truncation term `h²`. -/
@[book_ref "na-ex-5-2"]
theorem centered_difference_cube (x h : ℚ) (hh : h ≠ 0) :
    ((x + h) ^ 3 - (x - h) ^ 3) / (2 * h) = 3 * x ^ 2 + h ^ 2 := by
  field_simp [hh]
  ring

/-- The symbolic trapezoid error bound for `e^x` on ten panels is `e/1200`. -/
@[book_ref "na-ex-5-1"]
theorem trapezoid_exp_ten_panel_bound :
    Real.exp 1 * (1 / 10 : ℝ) ^ 2 / 12 = Real.exp 1 / 1200 := by
  ring

/-- The one-panel Simpson value for `x^3` is `1/4`, as in exercise 5.3. -/
@[book_ref "na-ex-5-3"]
theorem simpson_exercise_x3 : ((0 : ℚ) ^ 3 + 4 * (1 / 2) ^ 3 + 1 ^ 3) / 6 = 1 / 4 := by
  norm_num

/-- The one-panel Simpson value for `x^4` is `5/24`. -/
@[book_ref "na-ex-5-3"]
theorem simpson_exercise_x4_value : (4 * (1 / 2 : ℚ) ^ 4 + 1 ^ 4) / 6 = 5 / 24 := by
  norm_num

/-- The error in the exercise's `x^4` Simpson example is `1/120`. -/
@[book_ref "na-ex-5-3"]
theorem simpson_exercise_x4_error : (5 / 24 : ℚ) - 1 / 5 = 1 / 120 := by
  norm_num

/-- Composite Simpson gives `5/24` for `x^4` on `[0,1]` with two half-panels. -/
@[book_ref "na-ex-5-3"]
theorem compositeSimpson_x4_value :
    compositeSimpson 0 1 2 (by norm_num) (by norm_num) (fun x : ℝ => x ^ 4) = 5 / 24 := by
  norm_num [compositeSimpson, Finset.sum_Icc_succ_top]

/-- The exact signed `x^4` Simpson error from exercise 5.3 is `1/120`. -/
@[book_ref "na-ex-5-3"]
theorem compositeSimpson_x4_error :
    compositeSimpson 0 1 2 (by norm_num) (by norm_num) (fun x : ℝ => x ^ 4) -
      (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 120 := by
  rw [compositeSimpson_x4_value, integral_x4_unit_interval]
  norm_num

/-- The maximum size of the second derivative on the interval of integration. -/
noncomputable def maxAbsSecondDerivative (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun x : ℝ => ‖iteratedDerivWithin 2 f (Set.uIcc a b) x‖) '' Set.uIcc a b)

/-- On a nondegenerate interval, the derivative supremum in `maxAbsSecondDerivative` is attained. -/
theorem maxAbsSecondDerivative_attained {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 f (Set.uIcc a b)) :
    ∃ x ∈ Set.uIcc a b,
      ‖iteratedDerivWithin 2 f (Set.uIcc a b) x‖ = maxAbsSecondDerivative f a b := by
  have hD : ContinuousOn
      (fun x : ℝ => ‖iteratedDerivWithin 2 f (Set.uIcc a b) x‖) (Set.uIcc a b) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hab)).norm
  obtain ⟨x, hx, hmax⟩ := isCompact_uIcc.exists_isMaxOn (by simp [Set.uIcc]) hD
  have hsup_le : maxAbsSecondDerivative f a b ≤
      ‖iteratedDerivWithin 2 f (Set.uIcc a b) x‖ := by
    unfold maxAbsSecondDerivative
    apply csSup_le (Set.image_nonempty.mpr ⟨x, hx⟩)
    rintro y ⟨z, hz, rfl⟩
    exact hmax hz
  have hx_le : ‖iteratedDerivWithin 2 f (Set.uIcc a b) x‖ ≤
      maxAbsSecondDerivative f a b := by
    unfold maxAbsSecondDerivative
    exact le_csSup (isCompact_uIcc.bddAbove_image hD) (Set.mem_image_of_mem _ hx)
  exact ⟨x, hx, le_antisymm hx_le hsup_le⟩

/-- The maximum size of the fourth derivative on the interval of integration. -/
noncomputable def maxAbsFourthDerivative (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun x : ℝ => ‖iteratedDerivWithin 4 f (Set.uIcc a b) x‖) '' Set.uIcc a b)

/-- On a nondegenerate interval, the fourth-derivative supremum is attained. -/
theorem maxAbsFourthDerivative_attained {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) :
    ∃ x ∈ Set.uIcc a b,
      ‖iteratedDerivWithin 4 f (Set.uIcc a b) x‖ = maxAbsFourthDerivative f a b := by
  have hD : ContinuousOn
      (fun x : ℝ => ‖iteratedDerivWithin 4 f (Set.uIcc a b) x‖) (Set.uIcc a b) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hab)).norm
  obtain ⟨x, hx, hmax⟩ := isCompact_uIcc.exists_isMaxOn (by simp [Set.uIcc]) hD
  have hsup_le : maxAbsFourthDerivative f a b ≤
      ‖iteratedDerivWithin 4 f (Set.uIcc a b) x‖ := by
    unfold maxAbsFourthDerivative
    apply csSup_le (Set.image_nonempty.mpr ⟨x, hx⟩)
    rintro y ⟨z, hz, rfl⟩
    exact hmax hz
  have hx_le : ‖iteratedDerivWithin 4 f (Set.uIcc a b) x‖ ≤
      maxAbsFourthDerivative f a b := by
    unfold maxAbsFourthDerivative
    exact le_csSup (isCompact_uIcc.bddAbove_image hD) (Set.mem_image_of_mem _ hx)
  exact ⟨x, hx, le_antisymm hx_le hsup_le⟩

private theorem iteratedDerivWithin_hasDerivAt_of_mem_Ioo
    {a b x : ℝ} (hab : a < b) (f : ℝ → ℝ) {m : ℕ}
    (hf : ContDiffOn ℝ m f (Set.uIcc a b)) (k : ℕ) (hk : k < m)
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (iteratedDerivWithin k f (Set.uIcc a b))
      (iteratedDerivWithin (k + 1) f (Set.uIcc a b) x) x := by
  have hxU : x ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_lt hab]
    exact ⟨hx.1.le, hx.2.le⟩
  have hU : Set.uIcc a b ∈ nhds x := by
    rw [Set.uIcc_of_lt hab]
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
      (fun y hy => Set.Ioo_subset_Icc_self hy)
  have hdiff := hf.differentiableOn_iteratedDerivWithin
    (by exact_mod_cast hk) (uniqueDiffOn_uIcc (ne_of_lt hab))
  have hdw : HasDerivWithinAt (iteratedDerivWithin k f (Set.uIcc a b))
      (derivWithin (iteratedDerivWithin k f (Set.uIcc a b)) (Set.uIcc a b) x)
      (Set.uIcc a b) x :=
    (hdiff x hxU).hasDerivWithinAt
  rw [iteratedDerivWithin_succ]
  exact hdw.hasDerivAt hU

private theorem maxAbsFourthDerivative_bound {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) (x : ℝ) (hx : x ∈ Set.uIcc a b) :
    ‖iteratedDerivWithin 4 f (Set.uIcc a b) x‖ ≤ maxAbsFourthDerivative f a b := by
  have hD : ContinuousOn
      (fun y : ℝ => ‖iteratedDerivWithin 4 f (Set.uIcc a b) y‖) (Set.uIcc a b) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hab)).norm
  unfold maxAbsFourthDerivative
  exact le_csSup (isCompact_uIcc.bddAbove_image hD) (Set.mem_image_of_mem _ hx)

private theorem simpson_integral_primitive_hasDerivAt
    {a b x : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := by
  have hxU : x ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_lt hab]
    exact ⟨hx.1.le, hx.2.le⟩
  have hU : Set.uIcc a b ∈ nhds x := by
    rw [Set.uIcc_of_lt hab]
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
      (fun y hy => Set.Ioo_subset_Icc_self hy)
  have hfCont : ContinuousOn f (Set.uIcc a b) := hf.continuousOn
  have hIcc : Set.Icc a x ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_lt hab]
    exact Set.Icc_subset_Icc le_rfl hx.2.le
  have hInt : IntervalIntegrable f volume a x :=
    (hfCont.mono hIcc).intervalIntegrable_of_Icc hx.1.le
  have hIoo : Set.Ioo a b ⊆ Set.uIcc a b := by
    intro y hy
    rw [Set.uIcc_of_lt hab]
    exact ⟨hy.1.le, hy.2.le⟩
  have hcontIoo : ContinuousOn f (Set.Ioo a b) := hfCont.mono hIoo
  have hmeas : StronglyMeasurableAtFilter f (nhds x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcontIoo x hx
  have hcontAt : ContinuousAt f x := (hfCont x hxU).continuousAt hU
  exact intervalIntegral.integral_hasDerivAt_right hInt hmeas hcontAt

private theorem simpson_integral_primitive_continuousOn
    {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) :
    ContinuousOn (fun y => ∫ t in a..y, f t) (Set.uIcc a b) := by
  have hInt : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable
  have ha : a ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_lt hab]
    exact ⟨le_rfl, hab.le⟩
  exact intervalIntegral.continuousOn_primitive_interval' hInt ha

/-- Reindex the interior nodes so the composite rule agrees with Mathlib’s trapezoidal rule. -/
private theorem simpson_cauchy_remainder
    {h : ℝ} (hh : 0 < h) (E E1 E2 E3 : ℝ → ℝ)
    (hEcont : ContinuousOn E (Set.Icc 0 h))
    (hE1cont : ContinuousOn E1 (Set.Icc 0 h))
    (hE2cont : ContinuousOn E2 (Set.Icc 0 h))
    (hEderiv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt E (E1 t) t)
    (hE1deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt E1 (E2 t) t)
    (hE2deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt E2 (E3 t) t)
    (hE0 : E 0 = 0) (hE10 : E1 0 = 0) (hE20 : E2 0 = 0) :
    ∃ t1 t2 t3, t1 ∈ Set.Ioo 0 h ∧ t2 ∈ Set.Ioo 0 t1 ∧ t3 ∈ Set.Ioo 0 t2 ∧
      E h = h ^ 5 * E3 t3 / (60 * t3 ^ 2) := by
  obtain ⟨t1, ht1, hmvt1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t : ℝ => t ^ 5) (fun t => 5 * t ^ 4) (by positivity)
    (by fun_prop)
    (by
      intro t ht
      convert ((hasDerivAt_id t).pow 5) using 1 <;> norm_num
      ext x
      rfl)
    E E1 hEcont hEderiv
  have hIcc1 : Set.Icc 0 t1 ⊆ Set.Icc 0 h :=
    Set.Icc_subset_Icc le_rfl ht1.2.le
  have hIoo1 : Set.Ioo 0 t1 ⊆ Set.Ioo 0 h := by
    intro t ht
    exact ⟨ht.1, lt_trans ht.2 ht1.2⟩
  obtain ⟨t2, ht2, hmvt2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t : ℝ => t ^ 4) (fun t => 4 * t ^ 3) ht1.1
    (by fun_prop)
    (by
      intro t ht
      convert ((hasDerivAt_id t).pow 4) using 1 <;> norm_num
      ext x
      rfl)
    E1 E2 (hE1cont.mono hIcc1) (fun t ht => hE1deriv t (hIoo1 ht))
  have hIcc2 : Set.Icc 0 t2 ⊆ Set.Icc 0 t1 :=
    Set.Icc_subset_Icc le_rfl ht2.2.le
  have hIoo2 : Set.Ioo 0 t2 ⊆ Set.Ioo 0 t1 := by
    intro t ht
    exact ⟨ht.1, lt_trans ht.2 ht2.2⟩
  obtain ⟨t3, ht3, hmvt3⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t : ℝ => t ^ 3) (fun t => 3 * t ^ 2) ht2.1
    (by fun_prop)
    (by
      intro t ht
      convert ((hasDerivAt_id t).pow 3) using 1 <;> norm_num
      ext x
      rfl)
    E2 E3 (hE2cont.mono (hIcc2.trans hIcc1))
      (fun t ht => hE2deriv t (hIoo1 (hIoo2 ht)))
  have hmvt1' : E h * (5 * t1 ^ 4) = h ^ 5 * E1 t1 := by
    simpa [hE0] using hmvt1
  have hmvt2' : E1 t1 * (4 * t2 ^ 3) = t1 ^ 4 * E2 t2 := by
    simpa [hE10] using hmvt2
  have hmvt3' : E2 t2 * (3 * t3 ^ 2) = t2 ^ 3 * E3 t3 := by
    simpa [hE20] using hmvt3
  have ht1ne : t1 ≠ 0 := ne_of_gt ht1.1
  have ht2ne : t2 ≠ 0 := ne_of_gt ht2.1
  have ht3ne : t3 ≠ 0 := ne_of_gt ht3.1
  have hden1 : (5 * t1 ^ 4 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ht1ne)
  have hden2 : (4 * t2 ^ 3 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ht2ne)
  have hden3 : (3 * t3 ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht3ne)
  have hratio1 : E h = h ^ 5 * E1 t1 / (5 * t1 ^ 4) := by
    field_simp [hden1]
    nlinarith [hmvt1']
  have hratio2 : E1 t1 = t1 ^ 4 * E2 t2 / (4 * t2 ^ 3) := by
    field_simp [hden2]
    nlinarith [hmvt2']
  have hratio3 : E2 t2 = t2 ^ 3 * E3 t3 / (3 * t3 ^ 2) := by
    field_simp [hden3]
    nlinarith [hmvt3']
  refine ⟨t1, t2, t3, ht1, ht2, ht3, ?_⟩
  calc
    E h = h ^ 5 * E1 t1 / (5 * t1 ^ 4) := hratio1
    _ = h ^ 5 * (t1 ^ 4 * E2 t2 / (4 * t2 ^ 3)) / (5 * t1 ^ 4) := by rw [hratio2]
    _ = h ^ 5 * (t1 ^ 4 * (t2 ^ 3 * E3 t3 / (3 * t3 ^ 2)) / (4 * t2 ^ 3)) / (5 * t1 ^ 4) := by rw [hratio3]
    _ = h ^ 5 * E3 t3 / (60 * t3 ^ 2) := by
      field_simp [hden1, hden2, hden3]
      <;> ring

private lemma integral_panel_eq_primitive {a b c t : ℝ} (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc a b)) (ha : a ≤ c - t) (ht : 0 ≤ t)
    (hb : c + t ≤ b) :
    (∫ y in c - t..c + t, f y) = (∫ y in a..c + t, f y) - (∫ y in a..c - t, f y) := by
  have hmid : c - t ≤ c + t := by linarith
  have hIntR : IntervalIntegrable f volume a (c + t) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hb)).intervalIntegrable_of_Icc (le_trans ha hmid)
  have hIntL : IntervalIntegrable f volume a (c - t) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (le_trans hmid hb))).intervalIntegrable_of_Icc ha
  simpa using (intervalIntegral.integral_interval_sub_left hIntR hIntL).symm

private lemma iterDeriv_shift_plus {a b c t : ℝ} (hab : a < b)
    (hx : c + t ∈ Set.Ioo a b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) (n : ℕ) (hn : n < 4) :
    HasDerivAt (fun s => iteratedDerivWithin n f (Set.uIcc a b) (c + s))
      (iteratedDerivWithin (n + 1) f (Set.uIcc a b) (c + t)) t := by
  have hD := iteratedDerivWithin_hasDerivAt_of_mem_Ioo hab f hf n hn hx
  convert hD.comp t ((hasDerivAt_id t).const_add c) using 1 <;> simp [Function.comp_def]

private lemma iterDeriv_shift_minus {a b c t : ℝ} (hab : a < b)
    (hx : c - t ∈ Set.Ioo a b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) (n : ℕ) (hn : n < 4) :
    HasDerivAt (fun s => iteratedDerivWithin n f (Set.uIcc a b) (c - s))
      (-iteratedDerivWithin (n + 1) f (Set.uIcc a b) (c - t)) t := by
  have hD := iteratedDerivWithin_hasDerivAt_of_mem_Ioo hab f hf n hn hx
  convert hD.comp t ((hasDerivAt_id t).const_sub c) using 1 <;> simp [Function.comp_def]

theorem simpson_paired_panel_remainder {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) :
    ∃ ξ ∈ Set.Ioo a b,
      (∫ y in a..b, f y) - (((b - a) / 2) / 3) *
        (f a + 4 * f ((a + b) / 2) + f b) =
      -((((b - a) / 2) ^ 5) / 90) * iteratedDerivWithin 4 f (Set.uIcc a b) ξ := by
  let U : Set ℝ := Set.uIcc a b
  let c : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  let J : Set ℝ := Set.Icc 0 h
  let D (n : ℕ) (x : ℝ) := iteratedDerivWithin n f U x
  let F (u : ℝ) := ∫ y in a..u, f y
  let FP (t : ℝ) := F (c + t)
  let FM (t : ℝ) := F (c - t)
  let P (n : ℕ) (t : ℝ) := D n (c + t)
  let Q (n : ℕ) (t : ℝ) := D n (c - t)
  let E : ℝ → ℝ := FP - FM - (fun t : ℝ => t / 3) * (fun t => Q 0 t + 4 * D 0 c + P 0 t)
  let E1 : ℝ → ℝ := (fun t : ℝ => (2 / 3) * (P 0 t + Q 0 t)) - (fun _ : ℝ => (4 / 3) * D 0 c) - (fun t : ℝ => t / 3) * (fun t => P 1 t - Q 1 t)
  let E2 : ℝ → ℝ := (fun t : ℝ => (1 / 3) * (P 1 t - Q 1 t)) - (fun t : ℝ => t / 3) * (fun t => P 2 t + Q 2 t)
  let E3 : ℝ → ℝ := fun t : ℝ => -(t / 3) * (P 3 t - Q 3 t)
  have hpos : 0 < h := by dsimp [h]; linarith
  have hcont : ContinuousOn f (Set.Icc a b) := by
    simpa [U, Set.uIcc_of_lt hab] using hf.continuousOn
  have hFcont : ContinuousOn F (Set.Icc a b) := by
    simpa [F, U, Set.uIcc_of_lt hab] using simpson_integral_primitive_continuousOn hab f hf
  have hDcont (n : ℕ) (hn : n ≤ 4) : ContinuousOn (D n) (Set.Icc a b) := by
    have hd := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hn) (uniqueDiffOn_uIcc (ne_of_lt hab))
    simpa [D, U, Set.uIcc_of_lt hab] using hd
  have hplus (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : c + t ∈ Set.Ioo a b := by
    rcases ht with ⟨ht0, hth⟩
    constructor <;> dsimp [c, h] at * <;> nlinarith
  have hminus (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : c - t ∈ Set.Ioo a b := by
    rcases ht with ⟨ht0, hth⟩
    constructor <;> dsimp [c, h] at * <;> nlinarith
  have hMapsP : Set.MapsTo (fun t : ℝ => c + t) J (Set.Icc a b) := by
    intro t ht; rcases ht with ⟨ht0, hth⟩; constructor <;> dsimp [J, c, h] at * <;> nlinarith
  have hMapsM : Set.MapsTo (fun t : ℝ => c - t) J (Set.Icc a b) := by
    intro t ht; rcases ht with ⟨ht0, hth⟩; constructor <;> dsimp [J, c, h] at * <;> nlinarith
  have hFPcont : ContinuousOn FP J := by
    have hm : ContinuousOn (fun t : ℝ => c + t) J := continuousOn_const.add continuousOn_id
    have hh := hFcont.comp hm hMapsP
    simpa [FP, F, Function.comp_def] using hh
  have hFMcont : ContinuousOn FM J := by
    have hm : ContinuousOn (fun t : ℝ => c - t) J := continuousOn_const.sub continuousOn_id
    have hh := hFcont.comp hm hMapsM
    simpa [FM, F, Function.comp_def] using hh
  have hPcont (n : ℕ) (hn : n ≤ 4) : ContinuousOn (P n) J := by
    have hc := hDcont n hn
    have hm : ContinuousOn (fun t : ℝ => c + t) J := continuousOn_const.add continuousOn_id
    have hh := hc.comp hm hMapsP
    simpa [P, D, U, Function.comp_def] using hh
  have hQcont (n : ℕ) (hn : n ≤ 4) : ContinuousOn (Q n) J := by
    have hc := hDcont n hn
    have hm : ContinuousOn (fun t : ℝ => c - t) J := continuousOn_const.sub continuousOn_id
    have hh := hc.comp hm hMapsM
    simpa [Q, D, U, Function.comp_def] using hh
  have hNodesCont : ContinuousOn (fun t : ℝ => Q 0 t + 4 * D 0 c + P 0 t) J := by
    exact ((hQcont 0 (by omega)).add continuousOn_const).add (hPcont 0 (by omega))
  have hDiff1Cont : ContinuousOn (fun t : ℝ => P 1 t - Q 1 t) J :=
    (hPcont 1 (by omega)).sub (hQcont 1 (by omega))
  have hSum2Cont : ContinuousOn (fun t : ℝ => P 2 t + Q 2 t) J :=
    (hPcont 2 (by omega)).add (hQcont 2 (by omega))
  have hEcont : ContinuousOn E J := by
    dsimp [E]
    exact (hFPcont.sub hFMcont).sub ((continuousOn_id.div_const 3).mul hNodesCont)
  have hE1cont : ContinuousOn E1 J := by
    have hfirst := (hPcont 0 (by omega)).add (hQcont 0 (by omega)) |>.const_mul (2 / 3 : ℝ)
    have hconst : ContinuousOn (fun _ : ℝ => (4 / 3 : ℝ) * D 0 c) J := continuousOn_const
    have hlin := (continuousOn_id.div_const 3).mul hDiff1Cont
    simpa [E1] using (hfirst.sub hconst).sub hlin
  have hE2cont : ContinuousOn E2 J := by
    have hfirst := hDiff1Cont.const_mul (1 / 3 : ℝ)
    have hlin := (continuousOn_id.div_const 3).mul hSum2Cont
    simpa [E2] using hfirst.sub hlin
  have hPderiv (n : ℕ) (hn : n < 4) (t : ℝ) (ht : t ∈ Set.Ioo 0 h) :
      HasDerivAt (P n) (D (n + 1) (c + t)) t := by
    dsimp [P, D, U]
    exact iterDeriv_shift_plus hab (hplus t ht) f hf n hn
  have hQderiv (n : ℕ) (hn : n < 4) (t : ℝ) (ht : t ∈ Set.Ioo 0 h) :
      HasDerivAt (Q n) (-D (n + 1) (c - t)) t := by
    dsimp [Q, D, U]
    exact iterDeriv_shift_minus hab (hminus t ht) f hf n hn
  have hFPderiv (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : HasDerivAt FP (D 0 (c + t)) t := by
    have hp := simpson_integral_primitive_hasDerivAt hab f hf (hplus t ht)
    have hc := hp.comp t ((hasDerivAt_id t).const_add c)
    simpa [FP, F, D, U, Function.comp_def] using hc
  have hFMderiv (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : HasDerivAt FM (-D 0 (c - t)) t := by
    have hp := simpson_integral_primitive_hasDerivAt hab f hf (hminus t ht)
    have hc := hp.comp t ((hasDerivAt_id t).const_sub c)
    simpa [FM, F, D, U, Function.comp_def] using hc
  have hEderiv (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : HasDerivAt E (E1 t) t := by
    have hnode : HasDerivAt (fun s : ℝ => Q 0 s + 4 * D 0 c + P 0 s)
        (-D 1 (c - t) + D 1 (c + t)) t := by
      convert ((hQderiv 0 (by omega) t ht).add (hasDerivAt_const t (4 * D 0 c))).add
        (hPderiv 0 (by omega) t ht) using 1 <;> dsimp [P, Q, D, U] at * <;> ring
    have hterm := ((hasDerivAt_id t).div_const (3 : ℝ)).mul hnode
    have hcalc := (hFPderiv t ht).sub (hFMderiv t ht) |>.sub hterm
    change HasDerivAt E (E1 t) t
    convert hcalc using 1 <;> dsimp [E1, P, Q, D, U] <;> ring
  have hE1deriv (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : HasDerivAt E1 (E2 t) t := by
    have hfirst := ((hPderiv 0 (by omega) t ht).add (hQderiv 0 (by omega) t ht)).const_mul (2 / 3 : ℝ)
    have hconst : HasDerivAt (fun _ : ℝ => (4 / 3 : ℝ) * D 0 c) 0 t := hasDerivAt_const t ((4 / 3 : ℝ) * D 0 c)
    have hdiff : HasDerivAt (fun s : ℝ => P 1 s - Q 1 s)
        (D 2 (c + t) + D 2 (c - t)) t := by
      convert (hPderiv 1 (by omega) t ht).sub (hQderiv 1 (by omega) t ht) using 1 <;> dsimp [P, Q, D, U] at * <;> ring
    have hterm := ((hasDerivAt_id t).div_const (3 : ℝ)).mul hdiff
    have hcalc := (hfirst.sub hconst).sub hterm
    change HasDerivAt E1 (E2 t) t
    convert hcalc using 1 <;> dsimp [E2, P, Q, D, U] <;> ring
  have hE2deriv (t : ℝ) (ht : t ∈ Set.Ioo 0 h) : HasDerivAt E2 (E3 t) t := by
    have hfirst := ((hPderiv 1 (by omega) t ht).sub (hQderiv 1 (by omega) t ht)).const_mul (1 / 3 : ℝ)
    have hsum : HasDerivAt (fun s : ℝ => P 2 s + Q 2 s)
        (D 3 (c + t) - D 3 (c - t)) t := by
      convert (hPderiv 2 (by omega) t ht).add (hQderiv 2 (by omega) t ht) using 1 <;> dsimp [P, Q, D, U] at * <;> ring
    have hterm := ((hasDerivAt_id t).div_const (3 : ℝ)).mul hsum
    have hcalc := hfirst.sub hterm
    change HasDerivAt E2 (E3 t) t
    convert hcalc using 1 <;> dsimp [E3, P, Q, D, U] <;> ring
  have hE0 : E 0 = 0 := by simp [E, FP, FM, F]
  have hE10 : E1 0 = 0 := by
    dsimp [E1, P, Q]
    norm_num
    ring
  have hE20 : E2 0 = 0 := by simp [E2, P, Q]
  obtain ⟨t1, t2, t3, ht1, ht2, ht3, hcombine⟩ :=
    simpson_cauchy_remainder hpos E E1 E2 E3 hEcont hE1cont hE2cont
      hEderiv hE1deriv hE2deriv hE0 hE10 hE20
  have ht3h : t3 ∈ Set.Ioo 0 h := ⟨ht3.1, lt_trans ht3.2 (lt_trans ht2.2 ht1.2)⟩
  have hleft3 : c - t3 ∈ Set.Ioo a b := hminus t3 ht3h
  have hright3 : c + t3 ∈ Set.Ioo a b := hplus t3 ht3h
  have hD3cont : ContinuousOn (D 3) (Set.Icc a b) := hDcont 3 (by omega)
  have hMvtCont : ContinuousOn (D 3) (Set.Icc (c - t3) (c + t3)) :=
    hD3cont.mono (Set.Icc_subset_Icc hleft3.1.le hright3.2.le)
  have hMvtDeriv (z : ℝ) (hz : z ∈ Set.Ioo (c - t3) (c + t3)) :
      HasDerivAt (D 3) (D 4 z) z := by
    rcases hz with ⟨hzl, hzu⟩
    have hzab : z ∈ Set.Ioo a b := ⟨lt_trans hleft3.1 hzl, lt_trans hzu hright3.2⟩
    have hd := iteratedDerivWithin_hasDerivAt_of_mem_Ioo hab f hf 3 (by norm_num) hzab
    simpa [D, U] using hd
  obtain ⟨ξ, hξpanel, hmv⟩ := exists_hasDerivAt_eq_slope (D 3) (D 4)
    (a := c - t3) (b := c + t3) (by nlinarith [ht3h.1]) hMvtCont hMvtDeriv
  have hξ : ξ ∈ Set.Ioo a b :=
    ⟨lt_trans hleft3.1 hξpanel.1, lt_trans hξpanel.2 hright3.2⟩
  have hdenξ : (c + t3) - (c - t3) ≠ 0 := by nlinarith [ht3h.1]
  have hmulξ := (eq_div_iff hdenξ).1 hmv
  have hdiffξ : D 3 (c + t3) - D 3 (c - t3) = 2 * t3 * D 4 ξ := by
    calc
      D 3 (c + t3) - D 3 (c - t3) = D 4 ξ * ((c + t3) - (c - t3)) := hmulξ.symm
      _ = 2 * t3 * D 4 ξ := by rw [show (c + t3) - (c - t3) = 2 * t3 by ring]; ring
  have hE3ξ : E3 t3 = -(2 * t3 ^ 2 / 3) * D 4 ξ := by
    dsimp [E3, P, Q]
    rw [hdiffξ]
    ring
  have hrem : E h = -(h ^ 5 / 90) * D 4 ξ := by
    rw [hcombine, hE3ξ]
    field_simp [ne_of_gt ht3h.1] <;> ring
  have hcplus : c + h = b := by dsimp [c, h]; ring
  have hcminus : c - h = a := by dsimp [c, h]; ring
  have hpanel : E h = (∫ y in a..b, f y) - (h / 3) * (f a + 4 * f c + f b) := by
    dsimp [E, FP, FM, F, P, Q, D]
    rw [hcplus, hcminus]
    simp
  have hfinal : (∫ y in a..b, f y) - (h / 3) * (f a + 4 * f c + f b) =
      -(h ^ 5 / 90) * D 4 ξ := by
    rw [← hpanel]
    exact hrem
  refine ⟨ξ, hξ, ?_⟩
  simpa [h, c, D, U] using hfinal

theorem simpson_paired_panel_error_bound {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) :
    |(∫ y in a..b, f y) - (((b - a) / 2) / 3) * (f a + 4 * f ((a + b) / 2) + f b)| ≤
      ((((b - a) / 2) ^ 5) / 90) * maxAbsFourthDerivative f a b := by
  obtain ⟨ξ, hξ, hrem⟩ := simpson_paired_panel_remainder hab f hf
  have hξU : ξ ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_lt hab]
    exact ⟨hξ.1.le, hξ.2.le⟩
  have hD := maxAbsFourthDerivative_bound (ne_of_lt hab) f hf ξ hξU
  let h : ℝ := (b - a) / 2
  have hcoeff : 0 ≤ h ^ 5 / 90 := by positivity
  have hAbs : |iteratedDerivWithin 4 f (Set.uIcc a b) ξ| ≤ maxAbsFourthDerivative f a b := by
    simpa [Real.norm_eq_abs] using hD
  have hbound : |-(h ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc a b) ξ| ≤
      (h ^ 5 / 90) * maxAbsFourthDerivative f a b := by
    calc
      |-(h ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc a b) ξ| =
          (h ^ 5 / 90) * |iteratedDerivWithin 4 f (Set.uIcc a b) ξ| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hcoeff]
      _ ≤ (h ^ 5 / 90) * maxAbsFourthDerivative f a b :=
        mul_le_mul_of_nonneg_left hAbs hcoeff
  rw [hrem]
  simpa [h] using hbound
private theorem simpson_node_weights (X : ℕ → ℝ) : ∀ m, 0 < m →
    (∑ k ∈ Finset.range m, (X (2 * k) + 4 * X (2 * k + 1) + X (2 * k + 2))) =
      X 0 + X (2 * m) + 4 * (∑ j ∈ Finset.Icc 1 m, X (2 * j - 1)) +
        2 * (∑ j ∈ Finset.Icc 1 (m - 1), X (2 * j)) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
    intro hm
    cases n with
    | zero =>
      norm_num [Finset.sum_Icc_succ_top]
      all_goals ring
    | succ p =>
      have hih := ih (by omega)
      have hodd : (∑ j ∈ Finset.Icc 1 (p + 2), X (2 * j - 1)) =
          (∑ j ∈ Finset.Icc 1 (p + 1), X (2 * j - 1)) + X (2 * (p + 2) - 1) := by
        exact Finset.sum_Icc_succ_top (by omega) (fun j => X (2 * j - 1))
      have heven : (∑ j ∈ Finset.Icc 1 (p + 1), X (2 * j)) =
          (∑ j ∈ Finset.Icc 1 p, X (2 * j)) + X (2 * (p + 1)) := by
        exact Finset.sum_Icc_succ_top (by omega) (fun j => X (2 * j))
      have hoddIdx : 2 * (p + 2) - 1 = 2 * (p + 1) + 1 := by omega
      have hendIdx : 2 * (p + 1) + 2 = 2 * (p + 2) := by omega
      calc
        ∑ k ∈ Finset.range (p + 2), (X (2 * k) + 4 * X (2 * k + 1) + X (2 * k + 2)) =
            (∑ k ∈ Finset.range (p + 1), (X (2 * k) + 4 * X (2 * k + 1) + X (2 * k + 2))) +
              (X (2 * (p + 1)) + 4 * X (2 * (p + 1) + 1) + X (2 * (p + 1) + 2)) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (Finset.sum_range_succ (fun k => X (2 * k) + 4 * X (2 * k + 1) + X (2 * k + 2)) (p + 1))
        _ = X 0 + X (2 * (p + 2)) + 4 * (∑ j ∈ Finset.Icc 1 (p + 2), X (2 * j - 1)) +
              2 * (∑ j ∈ Finset.Icc 1 (p + 1), X (2 * j)) := by
          rw [hih, hodd, heven]
          rw [hoddIdx, hendIdx]
          simp only [Nat.add_sub_cancel]
          ring

theorem compositeSimpson_eq_sum_paired_panels {a b : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hEven : Even N) (f : ℝ → ℝ) :
    compositeSimpson a b N hN hEven f =
      ∑ k ∈ Finset.range (N / 2),
        (((b - a) / (N : ℝ)) / 3) *
          (f (a + ((2 * k : ℕ) : ℝ) * ((b - a) / (N : ℝ))) +
            4 * f (a + ((2 * k + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ))) +
            f (a + ((2 * k + 2 : ℕ) : ℝ) * ((b - a) / (N : ℝ)))) := by
  obtain ⟨m, hNm⟩ := hEven
  have hm : 0 < m := by omega
  have hNmul : N = 2 * m := by omega
  have hdiv : N / 2 = m := by omega
  let h : ℝ := (b - a) / (N : ℝ)
  let X : ℕ → ℝ := fun j => f (a + (j : ℝ) * h)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < N by omega))
  have hgridN : a + (N : ℝ) * h = b := by
    dsimp [h]
    field_simp [hNne]
    ring
  have hNcast : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hNmul
  have hgridM : a + 2 * (m : ℝ) * h = b := by
    rw [hNcast] at hgridN
    exact hgridN
  change (h / 3) *
      (f a + f b + 4 * (∑ j ∈ Finset.Icc 1 (N / 2), f (a + ((2 * j - 1 : ℕ) : ℝ) * h)) +
        2 * (∑ j ∈ Finset.Icc 1 (N / 2 - 1), f (a + ((2 * j : ℕ) : ℝ) * h))) =
    ∑ k ∈ Finset.range (N / 2), (h / 3) *
      (f (a + ((2 * k : ℕ) : ℝ) * h) + 4 * f (a + ((2 * k + 1 : ℕ) : ℝ) * h) +
        f (a + ((2 * k + 2 : ℕ) : ℝ) * h))
  rw [hdiv]
  have hweights := simpson_node_weights X m hm
  have hweights' : (∑ k ∈ Finset.range m, (f (a + ((2 * k : ℕ) : ℝ) * h) +
        4 * f (a + ((2 * k + 1 : ℕ) : ℝ) * h) + f (a + ((2 * k + 2 : ℕ) : ℝ) * h))) =
      f a + f b + 4 * (∑ j ∈ Finset.Icc 1 m, f (a + ((2 * j - 1 : ℕ) : ℝ) * h)) +
        2 * (∑ j ∈ Finset.Icc 1 (m - 1), f (a + ((2 * j : ℕ) : ℝ) * h)) := by
    simpa [X, hgridM] using hweights
  rw [← Finset.mul_sum]
  rw [← hweights']

theorem paired_panel_integrals_eq_global {a b : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hEven : Even N) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    (∑ k ∈ Finset.range (N / 2),
      ∫ x in (a + ((2 * k : ℕ) : ℝ) * ((b - a) / (N : ℝ)))..
        (a + ((2 * (k + 1) : ℕ) : ℝ) * ((b - a) / (N : ℝ))), f x) =
      ∫ x in a..b, f x := by
  obtain ⟨m, hNm⟩ := hEven
  have hm : 0 < m := by omega
  have hNmul : N = 2 * m := by omega
  have hdiv : N / 2 = m := by omega
  let h : ℝ := (b - a) / (N : ℝ)
  let u : ℕ → ℝ := fun k => a + ((2 * k : ℕ) : ℝ) * h
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < N by omega))
  have hgridN : a + (N : ℝ) * h = b := by
    dsimp [h]
    field_simp [hNne]
    ring
  have hNcast : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hNmul
  have hgridM : a + 2 * (m : ℝ) * h = b := by
    rw [hNcast] at hgridN
    exact hgridN
  have hh : 0 ≤ h := by
    dsimp [h]
    exact div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hu0 : u 0 = a := by simp [u]
  have hum : u m = b := by simpa [u] using hgridM
  have hu_mono : Monotone u := by
    intro i j hij
    dsimp [u]
    have hij' : ((2 * i : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hij)
    nlinarith [mul_le_mul_of_nonneg_right hij' hh]
  have hint : ∀ k < m, IntervalIntegrable f volume (u k) (u (k + 1)) := by
    intro k hk
    have hleft : a ≤ u k := by
      calc a = u 0 := hu0.symm
        _ ≤ u k := hu_mono (Nat.zero_le k)
    have hright : u (k + 1) ≤ b := by
      calc u (k + 1) ≤ u m := hu_mono (Nat.succ_le_of_lt hk)
        _ = b := hum
    have hsub : Set.Icc (u k) (u (k + 1)) ⊆ Set.Icc a b := by
      intro x hx
      exact ⟨hleft.trans hx.1, hx.2.trans hright⟩
    exact (hf.mono hsub).intervalIntegrable_of_Icc (hu_mono (Nat.le_succ k))
  calc
    (∑ k ∈ Finset.range (N / 2),
      ∫ x in (a + ((2 * k : ℕ) : ℝ) * ((b - a) / (N : ℝ)) )..
        (a + ((2 * (k + 1) : ℕ) : ℝ) * ((b - a) / (N : ℝ))), f x) =
      ∑ k ∈ Finset.range m, ∫ x in u k..u (k + 1), f x := by
        simp [u, h, hdiv]
    _ = ∫ x in u 0..u m, f x :=
      intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := u) (n := m) hint
    _ = ∫ x in a..b, f x := by rw [hu0, hum]

/-- Composite Simpson's rule has the classical fourth-derivative error bound. -/
@[book_ref "na-prop-simpson"]
theorem compositeSimpson_error_bound {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (hN : 1 ≤ N) (hEven : Even N) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.uIcc a b)) :
    |(∫ x in a..b, f x) - compositeSimpson a b N hN hEven f| ≤
      ((b - a) / 180) * ((b - a) / (N : ℝ)) ^ 4 * maxAbsFourthDerivative f a b := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp [compositeSimpson]
  · obtain ⟨m, hNm⟩ := hEven
    have hEvenOrig : Even N := ⟨m, hNm⟩
    have hm : 0 < m := by omega
    have hNmul : N = 2 * m := by omega
    have hdiv : N / 2 = m := by omega
    let step : ℝ := (b - a) / (N : ℝ)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hstepPos : 0 < step := by
      dsimp [step]
      exact div_pos (sub_pos.mpr hab) hNpos
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hgridN : a + (N : ℝ) * step = b := by
      dsimp [step]
      field_simp [hNne]
      ring
    have hNcast : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hNmul
    have hgrid : a + 2 * (m : ℝ) * step = b := by
      rw [hNcast] at hgridN
      exact hgridN
    have hfIcc : ContDiffOn ℝ 4 f (Set.Icc a b) := by
      simpa [Set.uIcc_of_lt hab] using hf
    let panelIntegral (k : ℕ) : ℝ :=
      ∫ x in (a + ((2 * k : ℕ) : ℝ) * step)..(a + ((2 * (k + 1) : ℕ) : ℝ) * step), f x
    let panelApproximation (k : ℕ) : ℝ :=
      (step / 3) *
        (f (a + ((2 * k : ℕ) : ℝ) * step) +
          4 * f (a + ((2 * k + 1 : ℕ) : ℝ) * step) +
          f (a + ((2 * k + 2 : ℕ) : ℝ) * step))
    have hIntegral :
        (∑ k ∈ Finset.range m, panelIntegral k) = ∫ x in a..b, f x := by
      have h := paired_panel_integrals_eq_global hN hEvenOrig hab.le f hfIcc.continuousOn
      simpa [panelIntegral, step, hdiv] using h
    have hSimpson :
        compositeSimpson a b N hN hEvenOrig f =
          ∑ k ∈ Finset.range m, panelApproximation k := by
      have h := compositeSimpson_eq_sum_paired_panels (a := a) (b := b) hN hEvenOrig f
      simpa [panelApproximation, step, hdiv] using h
    have hpair (k : ℕ) (hk : k < m) :
        |panelIntegral k - panelApproximation k| ≤
          (step ^ 5 / 90) * maxAbsFourthDerivative f a b := by
      let x₀ : ℝ := a + ((2 * k : ℕ) : ℝ) * step
      let x₁ : ℝ := a + ((2 * (k + 1) : ℕ) : ℝ) * step
      have hwidth : x₁ - x₀ = 2 * step := by
        dsimp [x₀, x₁]
        push_cast
        ring
      have hx₀ : a ≤ x₀ := by
        dsimp [x₀]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_of_lt hstepPos))
      have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hk)
      have hx₁ : x₁ ≤ b := by
        rw [← hgrid]
        dsimp [x₁]
        push_cast
        nlinarith [hstepPos, hkm]
      have hx : x₀ < x₁ := by
        linarith [hwidth, hstepPos]
      have hsubset : Set.uIcc x₀ x₁ ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_lt hx, Set.uIcc_of_lt hab]
        intro y hy
        exact ⟨hx₀.trans hy.1, hy.2.trans hx₁⟩
      have hfLocal : ContDiffOn ℝ 4 f (Set.uIcc x₀ x₁) := hf.mono hsubset
      obtain ⟨ξ, hξ, hrem⟩ := simpson_paired_panel_remainder hx f hfLocal
      have hξGlobal : ξ ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt hx₀ hξ.1, lt_of_lt_of_le hξ.2 hx₁⟩
      have hξLocalU : ξ ∈ Set.uIcc x₀ x₁ := by
        rw [Set.uIcc_of_lt hx]
        exact ⟨hξ.1.le, hξ.2.le⟩
      have hξGlobalU : ξ ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_lt hab]
        exact ⟨hξGlobal.1.le, hξGlobal.2.le⟩
      have hU : Set.uIcc a b ∈ nhds ξ := by
        rw [Set.uIcc_of_lt hab]
        exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξGlobal)
          (fun y hy => Set.Ioo_subset_Icc_self hy)
      have hAt : ContDiffAt ℝ 4 f ξ := hf.contDiffAt hU
      have hDsame :
          iteratedDerivWithin 4 f (Set.uIcc x₀ x₁) ξ =
            iteratedDerivWithin 4 f (Set.uIcc a b) ξ := by
        rw [iteratedDerivWithin_eq_iteratedDeriv
              (uniqueDiffOn_uIcc (ne_of_lt hx)) hAt hξLocalU,
            iteratedDerivWithin_eq_iteratedDeriv
              (uniqueDiffOn_uIcc (ne_of_lt hab)) hAt hξGlobalU]
      have hD :
          |iteratedDerivWithin 4 f (Set.uIcc a b) ξ| ≤ maxAbsFourthDerivative f a b := by
        simpa [Real.norm_eq_abs] using
          (maxAbsFourthDerivative_bound (ne_of_lt hab) f hf ξ hξGlobalU)
      have hhalfExpr :
          ((2 * (k : ℝ) + 2) * step - 2 * (k : ℝ) * step) / 2 = step := by ring
      have hmidExpr :
          (a + 2 * (k : ℝ) * step + (a + (2 * (k : ℝ) + 2) * step)) / 2 =
            a + (2 * (k : ℝ) + 1) * step := by ring
      have hrightNode :
          a + 2 * ((k : ℝ) + 1) * step = a + (2 * (k : ℝ) + 2) * step := by ring
      have hremStep :
          panelIntegral k - panelApproximation k =
            -(step ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc x₀ x₁) ξ := by
        simpa [panelIntegral, panelApproximation, x₀, x₁, hhalfExpr, hmidExpr, hrightNode] using hrem
      have hrem' :
          panelIntegral k - panelApproximation k =
            -(step ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc a b) ξ := by
        calc
          panelIntegral k - panelApproximation k =
              -(step ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc x₀ x₁) ξ := hremStep
          _ = -(step ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc a b) ξ := by
                rw [hDsame]
      have hcoeff : 0 ≤ step ^ 5 / 90 := by positivity
      calc
        |panelIntegral k - panelApproximation k| =
            |-(step ^ 5 / 90) * iteratedDerivWithin 4 f (Set.uIcc a b) ξ| := by
              rw [hrem']
        _ = (step ^ 5 / 90) *
              |iteratedDerivWithin 4 f (Set.uIcc a b) ξ| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hcoeff]
        _ ≤ (step ^ 5 / 90) * maxAbsFourthDerivative f a b :=
              mul_le_mul_of_nonneg_left (by simpa using hD) hcoeff
    have hsumBound :
        |∑ k ∈ Finset.range m, (panelIntegral k - panelApproximation k)| ≤
          (m : ℝ) * ((step ^ 5 / 90) * maxAbsFourthDerivative f a b) := by
      calc
        |∑ k ∈ Finset.range m, (panelIntegral k - panelApproximation k)| ≤
            ∑ k ∈ Finset.range m, |panelIntegral k - panelApproximation k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range m,
              ((step ^ 5 / 90) * maxAbsFourthDerivative f a b) := by
              apply Finset.sum_le_sum
              intro k hk
              exact hpair k (Finset.mem_range.mp hk)
        _ = (m : ℝ) * ((step ^ 5 / 90) * maxAbsFourthDerivative f a b) := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    have hdiff :
        (∫ x in a..b, f x) - compositeSimpson a b N hN hEvenOrig f =
          ∑ k ∈ Finset.range m, (panelIntegral k - panelApproximation k) := by
      calc
        (∫ x in a..b, f x) - compositeSimpson a b N hN hEvenOrig f =
            (∑ k ∈ Finset.range m, panelIntegral k) -
              (∑ k ∈ Finset.range m, panelApproximation k) := by
                rw [← hIntegral, hSimpson]
        _ = ∑ k ∈ Finset.range m, (panelIntegral k - panelApproximation k) := by
              rw [← Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ k ∈ Finset.range m, (panelIntegral k - panelApproximation k)| ≤
          (m : ℝ) * ((step ^ 5 / 90) * maxAbsFourthDerivative f a b) := hsumBound
      _ = ((b - a) / 180) * step ^ 4 * maxAbsFourthDerivative f a b := by
          have hlength : b - a = 2 * (m : ℝ) * step := by linarith [hgrid]
          rw [hlength]
          ring
      _ = ((b - a) / 180) * ((b - a) / (N : ℝ)) ^ 4 *
            maxAbsFourthDerivative f a b := by rfl


private theorem compositeTrapezoid_eq_trapezoidalIntegral (a b : ℝ) (N : ℕ)
    (hN : 1 ≤ N) (f : ℝ → ℝ) :
    compositeTrapezoid a b N hN f = trapezoidal_integral f N a b := by
  have hsum :
      (∑ j ∈ Finset.Icc 1 (N - 1), f (a + (j : ℝ) * ((b - a) / (N : ℝ)))) =
        ∑ k ∈ Finset.range (N - 1), f (a + ((k + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ)) := by
    symm
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro k hk l hl hkl
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · omega
    · intro k hk
      congr 1
      push_cast
      ring
  simp only [compositeTrapezoid, trapezoidal_integral]
  rw [hsum]
  push_cast
  ring

/-- The composite trapezoid rule has the textbook second-derivative error bound. -/
@[book_ref "na-thm-trapezoid"]
theorem compositeTrapezoid_error_bound {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (hN : 1 ≤ N) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Set.uIcc a b)) :
    |(∫ x in a..b, f x) - compositeTrapezoid a b N hN f| ≤
      ((b - a) / 12) * ((b - a) / (N : ℝ)) ^ 2 * maxAbsSecondDerivative f a b := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp [compositeTrapezoid]
  · let ζ := maxAbsSecondDerivative f a b
    have hD : ContinuousOn
        (fun x : ℝ => ‖iteratedDerivWithin 2 f (Set.uIcc a b) x‖) (Set.uIcc a b) :=
      (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc (ne_of_lt hab))).norm
    have hboundOn (x : ℝ) (hx : x ∈ Set.uIcc a b) :
        |iteratedDerivWithin 2 f (Set.uIcc a b) x| ≤ ζ := by
      unfold ζ maxAbsSecondDerivative
      have h := le_csSup (isCompact_uIcc.bddAbove_image hD) (Set.mem_image_of_mem _ hx)
      simpa [Real.norm_eq_abs] using h
    have hζ_nonneg : 0 ≤ ζ := by
      have ha : a ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_lt hab]
        exact ⟨le_rfl, hab.le⟩
      exact (abs_nonneg _).trans (hboundOn a ha)
    have hbound (x : ℝ) :
        |iteratedDerivWithin 2 f (Set.uIcc a b) x| ≤ ζ := by
      by_cases hx : x ∈ Set.uIcc a b
      · exact hboundOn x hx
      · rw [Set.uIcc_of_lt hab] at hx ⊢
        rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])]
        simpa using hζ_nonneg
    have hNpos : 0 < N := by omega
    have hRule : |trapezoidal_error f N a b| ≤
        |b - a| ^ 3 * ζ / (12 * (N : ℝ) ^ 2) :=
      trapezoidal_error_le_of_c2 hf hbound hNpos
    have hError : |(∫ x in a..b, f x) - compositeTrapezoid a b N hN f| =
        |trapezoidal_error f N a b| := by
      unfold trapezoidal_error
      rw [compositeTrapezoid_eq_trapezoidalIntegral a b N hN f, abs_sub_comm]
    rw [hError]
    rw [abs_of_pos (sub_pos.mpr hab)] at hRule
    have hRhs : (b - a) ^ 3 * ζ / (12 * (N : ℝ) ^ 2) =
        ((b - a) / 12) * ((b - a) / (N : ℝ)) ^ 2 * ζ := by
      ring
    rw [hRhs] at hRule
    exact hRule

private theorem orthogonal_integral_pos_of_nonneg_continuous_pos_at
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : Continuous f)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) (hpos : 0 < f x) :
    0 < ∫ t in a..b, f t := by
  have hfi : IntervalIntegrable f volume a b := by
    exact hcont.continuousOn.intervalIntegrable_of_Icc hab.le
  have h0 : 0 ≤ᵐ[volume.restrict (Ι a b)] f := by
    rw [Filter.EventuallyLE, Set.uIoc_of_le hab.le]
    refine MeasureTheory.ae_restrict_of_ae_eq_of_ae_restrict MeasureTheory.Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with y hy
    exact hnonneg y hy
  have hopen : IsOpen (Function.support f ∩ Set.Ioo a b) :=
    hcont.isOpen_support.inter isOpen_Ioo
  have hxset : x ∈ Function.support f ∩ Set.Ioo a b :=
    ⟨Function.mem_support.mpr hpos.ne', hx⟩
  have hmeasure : 0 < volume (Function.support f ∩ Set.Ioo a b) :=
    IsOpen.measure_pos volume hopen ⟨x, hxset⟩
  have hsubset : Function.support f ∩ Set.Ioo a b ⊆ Function.support f ∩ Set.Ioc a b := by
    rintro y ⟨hs, hy⟩
    exact ⟨hs, ⟨hy.1, hy.2.le⟩⟩
  have hmeasure' : 0 < volume (Function.support f ∩ Set.Ioc a b) :=
    hmeasure.trans_le (measure_mono hsubset)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0 hfi]
  exact ⟨hab, hmeasure'⟩

theorem exists_eval_ne_zero_Ioo {a b : ℝ} (hab : a < b) {q : Polynomial ℝ} (hq : q ≠ 0) :
    ∃ x ∈ Set.Ioo a b, q.eval x ≠ 0 := by
  by_contra hnone
  have hzero : ∀ x ∈ Set.Ioo a b, q.eval x = 0 := by
    intro x hx
    by_contra hxne
    exact hnone ⟨x, hx, hxne⟩
  have hsubset : Set.Ioo a b ⊆ {x | q.IsRoot x} := by
    intro x hx
    change q.eval x = 0
    exact hzero x hx
  have hinfinite : {x | q.IsRoot x}.Infinite :=
    (Set.Ioo_infinite hab).mono hsubset
  exact hq (Polynomial.eq_zero_of_infinite_isRoot q hinfinite)

theorem card_finset_real_roots_le_natDegree (q : Polynomial ℝ) (hq : q ≠ 0)
    (S : Finset ℝ) (hroots : ∀ x ∈ S, q.IsRoot x) :
    S.card ≤ q.natDegree := by
  have hsub : S ⊆ q.roots.toFinset := by
    intro x hx
    simp only [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hq).2 (hroots x hx)
  calc
    S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q

theorem orthogonality_forces_card_eq_of_sign_data
    {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (q : Polynomial ℝ) (hq : q ≠ 0) (hdegree : q.natDegree = n)
    (horth : ∀ p : Polynomial ℝ, p.natDegree ≤ n - 1 →
      (∫ x in a..b, q.eval x * p.eval x) = 0)
    (S : Finset ℝ) (p : Polynomial ℝ)
    (hp : p = ∏ r ∈ S, (Polynomial.X - Polynomial.C r))
    (hroots : ∀ r ∈ S, q.IsRoot r)
    (hinside : ∀ r ∈ S, r ∈ Set.Ioo a b)
    (hsign : (∀ x ∈ Set.Ioo a b, 0 ≤ q.eval x * p.eval x) ∨
      (∀ x ∈ Set.Ioo a b, q.eval x * p.eval x ≤ 0)) :
    S.card = n ∧ ∀ r ∈ S, q.IsRoot r ∧ r ∈ Set.Ioo a b := by
  have hSle : S.card ≤ n := by
    calc
      S.card ≤ q.natDegree := card_finset_real_roots_le_natDegree q hq S hroots
      _ = n := hdegree
  have hpne : p ≠ 0 := by
    rw [hp]
    exact Finset.prod_ne_zero_iff.mpr (fun r hr => Polynomial.X_sub_C_ne_zero r)
  have hprodne : q * p ≠ 0 := mul_ne_zero hq hpne
  obtain ⟨x, hx, hxeval⟩ := exists_eval_ne_zero_Ioo hab hprodne
  have hfxne : q.eval x * p.eval x ≠ 0 := by
    simpa [Polynomial.eval_mul] using hxeval
  have hpdegree : p.natDegree = S.card := by
    rw [hp]
    simp
  have hcardeq : S.card = n := by
    by_contra hne
    have hlt : S.card < n := by omega
    have hple : p.natDegree ≤ n - 1 := by omega
    let f : ℝ → ℝ := fun t => q.eval t * p.eval t
    have hfcont : Continuous f := by fun_prop
    have horthP : (∫ t in a..b, f t) = 0 := by
      simpa [f] using horth p hple
    rcases hsign with hnonneg | hnonpos
    · have hnonnegF : ∀ t ∈ Set.Ioo a b, 0 ≤ f t := by
        intro t ht
        simpa [f] using hnonneg t ht
      have hxpos : 0 < f x := by
        apply lt_of_le_of_ne (hnonnegF x hx)
        exact Ne.symm (by simpa [f] using hfxne)
      have hintpos := orthogonal_integral_pos_of_nonneg_continuous_pos_at
        hab hfcont hnonnegF hx hxpos
      rw [horthP] at hintpos
      linarith
    · have hnonnegF : ∀ t ∈ Set.Ioo a b, 0 ≤ -f t := by
        intro t ht
        exact neg_nonneg.mpr (by simpa [f] using hnonpos t ht)
      have hxfneg : f x < 0 := by
        apply lt_of_le_of_ne (by simpa [f] using hnonpos x hx)
        exact by simpa [f] using hfxne
      have hxpos : 0 < -f x := neg_pos.mpr hxfneg
      have hintpos := orthogonal_integral_pos_of_nonneg_continuous_pos_at
        hab hfcont.neg hnonnegF hx hxpos
      have hfalse : 0 < (0 : ℝ) := by
        simp [intervalIntegral.integral_neg, horthP] at hintpos
      exact (lt_irrefl 0) hfalse
  constructor
  · exact hcardeq
  · intro r hr
    exact ⟨hroots r hr, hinside r hr⟩

lemma continuous_nonzero_sign_on_Ioo
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hzero : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
  let x0 : ℝ := (a + b) / 2
  have hx0 : x0 ∈ Set.Ioo a b := by
    rw [Set.mem_Ioo]
    dsimp [x0]
    constructor <;> linarith
  have hcont' : ContinuousOn f (Set.Ioo a b) := hcont.mono Ioo_subset_Icc_self
  rcases lt_or_gt_of_ne (hzero x0 hx0) with hneg0 | hpos0
  · right
    intro y hy
    rcases lt_or_gt_of_ne (hzero y hy) with hyneg | hypos
    · exact hyneg
    · have hzeroMem : (0 : ℝ) ∈ Set.Icc (f x0) (f y) := ⟨le_of_lt hneg0, le_of_lt hypos⟩
      have hroot := (isPreconnected_Ioo.intermediate_value hx0 hy hcont') hzeroMem
      rcases hroot with ⟨z, hz, hfz⟩
      exfalso
      exact (hzero z hz) (by simpa using hfz)
  · left
    intro y hy
    rcases lt_or_gt_of_ne (hzero y hy) with hyneg | hypos
    · have hzeroMem : (0 : ℝ) ∈ Set.Icc (f y) (f x0) := ⟨le_of_lt hyneg, le_of_lt hpos0⟩
      have hroot := (isPreconnected_Ioo.intermediate_value hy hx0 hcont') hzeroMem
      rcases hroot with ⟨z, hz, hfz⟩
      exfalso
      exact (hzero z hz) (by simpa using hfz)
    · exact hypos

lemma even_finset_linear_product_nonneg (S : Finset ℝ) (m : ℝ → ℕ)
    (heven : ∀ r ∈ S, Even (m r)) (x : ℝ) :
    0 ≤ ∏ r ∈ S, (x - r) ^ m r := by
  apply Finset.prod_nonneg
  intro r hr
  rcases heven r hr with ⟨k, hk⟩
  rw [hk, pow_add]
  exact mul_self_nonneg _

lemma factorized_even_root_product_fixed_sign
    {a b : ℝ} (hab : a < b) (q u : Polynomial ℝ)
    (Sin Sout : Finset ℝ) (min mout : ℝ → ℕ)
    (hfactor : q = u * ((∏ r ∈ Sin, (Polynomial.X - Polynomial.C r) ^ min r) *
      (∏ r ∈ Sout, (Polynomial.X - Polynomial.C r) ^ mout r)))
    (_hin : ∀ r ∈ Sin, r ∈ Set.Ioo a b)
    (hout : ∀ r ∈ Sout, r ∉ Set.Ioo a b)
    (heven : ∀ r ∈ Sin, Even (min r))
    (huno : ∀ x ∈ Set.Ioo a b, u.eval x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 ≤ q.eval x) ∨ (∀ x ∈ Set.Ioo a b, q.eval x ≤ 0) := by
  let g : ℝ → ℝ := fun x => u.eval x * ∏ r ∈ Sout, (x - r) ^ mout r
  let v : ℝ → ℝ := fun x => ∏ r ∈ Sin, (x - r) ^ min r
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    fun_prop
  have hgne : ∀ x ∈ Set.Ioo a b, g x ≠ 0 := by
    intro x hx
    dsimp [g]
    apply mul_ne_zero (huno x hx)
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hxr : x ≠ r := by
      intro hEq
      apply hout r hr
      simpa [hEq] using hx
    exact pow_ne_zero _ (sub_ne_zero.mpr hxr)
  have hgsign := continuous_nonzero_sign_on_Ioo hab hgcont hgne
  have hvnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ v x := by
    intro x hx
    dsimp [v]
    exact even_finset_linear_product_nonneg Sin min heven x
  have hEval : ∀ x, q.eval x = g x * v x := by
    intro x
    rw [hfactor]
    simp [g, v, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow]
    ring
  rcases hgsign with hpos | hneg
  · left
    intro x hx
    rw [hEval x]
    exact mul_nonneg (le_of_lt (hpos x hx)) (hvnonneg x hx)
  · right
    intro x hx
    rw [hEval x]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hneg x hx)) (hvnonneg x hx)

theorem orthogonality_card_eq_from_factorization
    {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (q : Polynomial ℝ) (hq : q ≠ 0) (hdegree : q.natDegree = n)
    (horth : ∀ p : Polynomial ℝ, p.natDegree ≤ n - 1 →
      (∫ x in a..b, q.eval x * p.eval x) = 0)
    (S : Finset ℝ) (p : Polynomial ℝ)
    (hp : p = ∏ r ∈ S, (Polynomial.X - Polynomial.C r))
    (hroots : ∀ r ∈ S, q.IsRoot r) (hinside : ∀ r ∈ S, r ∈ Set.Ioo a b)
    (u : Polynomial ℝ) (Sin Sout : Finset ℝ) (min mout : ℝ → ℕ)
    (hfactor : q * p = u * ((∏ r ∈ Sin, (Polynomial.X - Polynomial.C r) ^ min r) *
      (∏ r ∈ Sout, (Polynomial.X - Polynomial.C r) ^ mout r)))
    (hin : ∀ r ∈ Sin, r ∈ Set.Ioo a b) (hout : ∀ r ∈ Sout, r ∉ Set.Ioo a b)
    (heven : ∀ r ∈ Sin, Even (min r)) (huno : ∀ x ∈ Set.Ioo a b, u.eval x ≠ 0) :
    S.card = n ∧ ∀ r ∈ S, q.IsRoot r ∧ r ∈ Set.Ioo a b := by
  have hsignPoly := factorized_even_root_product_fixed_sign
    hab (q * p) u Sin Sout min mout hfactor hin hout heven huno
  have hsign : (∀ x ∈ Set.Ioo a b, 0 ≤ q.eval x * p.eval x) ∨
      (∀ x ∈ Set.Ioo a b, q.eval x * p.eval x ≤ 0) := by
    rcases hsignPoly with hpos | hneg
    · left
      intro x hx
      simpa [Polynomial.eval_mul] using hpos x hx
    · right
      intro x hx
      simpa [Polynomial.eval_mul] using hneg x hx
  exact orthogonality_forces_card_eq_of_sign_data
    hab n hn q hq hdegree horth S p hp hroots hinside hsign


noncomputable def realRootFinset (q : Polynomial ℝ) : Finset ℝ := by
  classical
  exact q.roots.toFinset

noncomputable def oddRootsInside (q : Polynomial ℝ) (a b : ℝ) : Finset ℝ := by
  classical
  exact (realRootFinset q).filter (fun r => r ∈ Set.Ioo a b ∧ Odd (rootMultiplicity r q))

noncomputable def realRootsInside (q : Polynomial ℝ) (a b : ℝ) : Finset ℝ := by
  classical
  exact (realRootFinset q).filter (fun r => r ∈ Set.Ioo a b)

noncomputable def realRootsOutside (q : Polynomial ℝ) (a b : ℝ) : Finset ℝ := by
  classical
  exact (realRootFinset q).filter (fun r => r ∉ Set.Ioo a b)

noncomputable def linearRootProduct (S : Finset ℝ) : Polynomial ℝ := by
  classical
  exact ∏ r ∈ S, (X - C r)

noncomputable def rootMultiplicityProduct (S : Finset ℝ) (m : ℝ → ℕ) : Polynomial ℝ := by
  classical
  exact ∏ r ∈ S, (X - C r) ^ m r

noncomputable def adjustedRootMultiplicity (q : Polynomial ℝ) (a b : ℝ) : ℝ → ℕ := by
  classical
  exact fun r => rootMultiplicity r q + if r ∈ oddRootsInside q a b then 1 else 0

lemma prod_linear_pow_mul_subset_product
    (R S : Finset ℝ) (hSR : S ⊆ R) (m : ℝ → ℕ) :
    (∏ r ∈ R, (X - C r) ^ m r) * (∏ r ∈ S, (X - C r)) =
      ∏ r ∈ R, (X - C r) ^ (m r + if r ∈ S then 1 else 0) := by
  have hpad : (∏ r ∈ R, if r ∈ S then (X - C r) else 1) =
      ∏ r ∈ S, (X - C r) := by
    symm
    calc
      (∏ r ∈ S, (X - C r)) = ∏ r ∈ S, if r ∈ S then (X - C r) else 1 := by simp
      _ = ∏ r ∈ R, if r ∈ S then (X - C r) else 1 := by
        apply Finset.prod_subset hSR
        intro r hrR hrnot
        simp [hrnot]
  calc
    (∏ r ∈ R, (X - C r) ^ m r) * (∏ r ∈ S, (X - C r)) =
        (∏ r ∈ R, (X - C r) ^ m r) * (∏ r ∈ R, if r ∈ S then (X - C r) else 1) := by rw [hpad]
    _ = ∏ r ∈ R, ((X - C r) ^ m r * if r ∈ S then (X - C r) else 1) := by rw [← Finset.prod_mul_distrib]
    _ = ∏ r ∈ R, (X - C r) ^ (m r + if r ∈ S then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro r hr
      by_cases hs : r ∈ S <;> simp [hs, pow_add]

theorem odd_root_product_factorization
    {a b : ℝ} (_hab : a < b) (q : Polynomial ℝ) (hq : q ≠ 0) :
    ∃ u : Polynomial ℝ,
      q * linearRootProduct (oddRootsInside q a b) =
        u * (rootMultiplicityProduct (realRootsInside q a b) (adjustedRootMultiplicity q a b) *
          rootMultiplicityProduct (realRootsOutside q a b) (fun r => rootMultiplicity r q)) ∧
      u.roots = 0 ∧
      (∀ r ∈ realRootsInside q a b, Even (adjustedRootMultiplicity q a b r)) ∧
      (∀ r ∈ realRootsInside q a b, r ∈ Set.Ioo a b) ∧
      (∀ r ∈ realRootsOutside q a b, r ∉ Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, u.eval x ≠ 0) ∧
      (∀ r ∈ oddRootsInside q a b, q.IsRoot r ∧ r ∈ Set.Ioo a b ∧ Odd (rootMultiplicity r q)) := by
  classical
  obtain ⟨u, hu, hcard, huRoots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul q
  let R : Finset ℝ := realRootFinset q
  let S : Finset ℝ := oddRootsInside q a b
  let Sin : Finset ℝ := realRootsInside q a b
  let Sout : Finset ℝ := realRootsOutside q a b
  let m : ℝ → ℕ := fun r => rootMultiplicity r q
  let e : ℝ → ℕ := adjustedRootMultiplicity q a b
  have hqfact : rootMultiplicityProduct R m * u = q := by
    change (∏ r ∈ q.roots.toFinset, (X - C r) ^ rootMultiplicity r q) * u = q
    rw [← Polynomial.prod_multiset_root_eq_finset_root]
    exact hu
  have hSsub : S ⊆ R := by
    dsimp [S, oddRootsInside, R, realRootFinset]
    exact Finset.filter_subset _ _
  have hcombine : rootMultiplicityProduct R m * linearRootProduct S = rootMultiplicityProduct R e := by
    change (∏ r ∈ R, (X - C r) ^ m r) * (∏ r ∈ S, (X - C r)) =
      ∏ r ∈ R, (X - C r) ^ (m r + if r ∈ S then 1 else 0)
    exact prod_linear_pow_mul_subset_product R S hSsub m
  have hsplit : rootMultiplicityProduct Sin e * rootMultiplicityProduct Sout e = rootMultiplicityProduct R e := by
    dsimp [rootMultiplicityProduct, Sin, realRootsInside, Sout, realRootsOutside, R, realRootFinset]
    exact Finset.prod_filter_mul_prod_filter_not _ _ _
  have hSout : ∀ r ∈ Sout, r ∉ S := by
    intro r hr hoddmem
    have hrout : r ∉ Set.Ioo a b := (Finset.mem_filter.mp hr).2
    have hrin : r ∈ Set.Ioo a b := (Finset.mem_filter.mp hoddmem).2.1
    exact hrout hrin
  have hOutProd : rootMultiplicityProduct Sout e =
      rootMultiplicityProduct Sout m := by
    unfold rootMultiplicityProduct
    apply Finset.prod_congr rfl
    intro r hr
    have hrnotOdd : r ∉ oddRootsInside q a b := by simpa [S] using hSout r hr
    simp [e, adjustedRootMultiplicity, m, hrnotOdd]
  have heven : ∀ r ∈ Sin, Even (e r) := by
    intro r hr
    have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
    have hrIn : r ∈ Set.Ioo a b := (Finset.mem_filter.mp hr).2
    rcases Nat.even_or_odd (m r) with hmEven | hmOdd
    · have hrnotOdd : r ∉ S := by
        intro hrS
        exact (Nat.not_odd_iff_even.mpr hmEven) (Finset.mem_filter.mp hrS).2.2
      have hrnotOdd' : r ∉ oddRootsInside q a b := by simpa [S] using hrnotOdd
      simpa [e, adjustedRootMultiplicity, m, hrnotOdd'] using hmEven
    · have hrOdd : r ∈ S := by
        dsimp [S, oddRootsInside, R, realRootFinset]
        exact Finset.mem_filter.mpr ⟨hrR, hrIn, hmOdd⟩
      have hrOdd' : r ∈ oddRootsInside q a b := by simpa [S] using hrOdd
      simpa [e, adjustedRootMultiplicity, m, hrOdd'] using hmOdd.add_one
  have hfactorLocal : q * linearRootProduct S =
      u * (rootMultiplicityProduct Sin e * rootMultiplicityProduct Sout m) := by
    calc
      q * linearRootProduct S = (rootMultiplicityProduct R m * u) * linearRootProduct S := by rw [← hqfact]
      _ = u * (rootMultiplicityProduct R m * linearRootProduct S) := by ring
      _ = u * rootMultiplicityProduct R e := by rw [hcombine]
      _ = u * (rootMultiplicityProduct Sin e * rootMultiplicityProduct Sout e) := by rw [← hsplit]
      _ = u * (rootMultiplicityProduct Sin e * rootMultiplicityProduct Sout m) := by rw [hOutProd]
  have hpne : linearRootProduct S ≠ 0 := by
    unfold linearRootProduct
    exact Finset.prod_ne_zero_iff.mpr (fun r hr => Polynomial.X_sub_C_ne_zero r)
  have huNe : u ≠ 0 := by
    intro hz
    apply hq
    rw [← hqfact, hz]
    simp
  have hunonzero : ∀ x ∈ Set.Ioo a b, u.eval x ≠ 0 := by
    intro x hx hx0
    have hxroot : u.IsRoot x := by
      change u.eval x = 0
      exact hx0
    have hxmem : x ∈ u.roots := (Polynomial.mem_roots huNe).2 hxroot
    rw [huRoots] at hxmem
    simp at hxmem
  refine ⟨u, ?_, huRoots, heven, ?_, ?_, hunonzero, ?_⟩
  · simpa [R, S, Sin, Sout, m, e, realRootFinset, oddRootsInside, realRootsInside, realRootsOutside, linearRootProduct, rootMultiplicityProduct, adjustedRootMultiplicity] using hfactorLocal
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrR, hrProps⟩
    have hrRoots : r ∈ q.roots := by simpa [R, realRootFinset] using hrR
    exact ⟨(Polynomial.mem_roots hq).1 hrRoots, hrProps.1, hrProps.2⟩

/-- An orthogonal polynomial of degree `n` has `n` distinct roots in `(a,b)` when `a < b`. -/
@[book_ref "na-lem-op-roots"]
theorem orthogonal_polynomial_has_n_interior_roots
    {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (q : Polynomial ℝ) (hq : q ≠ 0) (hdegree : q.natDegree = n)
    (horth : ∀ p : Polynomial ℝ, p.natDegree ≤ n - 1 →
      (∫ x in a..b, q.eval x * p.eval x) = 0) :
    ∃ S : Finset ℝ, S.card = n ∧
      ∀ r ∈ S, q.IsRoot r ∧ r ∈ Set.Ioo a b := by
  classical
  obtain ⟨u, hfactor, huRoots, heven, hin, hout, hunonzero, hS⟩ :=
    odd_root_product_factorization hab q hq
  have hp : linearRootProduct (oddRootsInside q a b) =
      ∏ r ∈ oddRootsInside q a b, (X - C r) := by simp [linearRootProduct]
  have hroots : ∀ r ∈ oddRootsInside q a b, q.IsRoot r := by
    intro r hr
    exact (hS r hr).1
  have hinside : ∀ r ∈ oddRootsInside q a b, r ∈ Set.Ioo a b := by
    intro r hr
    exact (hS r hr).2.1
  have hfactor' : q * linearRootProduct (oddRootsInside q a b) =
      u * ((∏ r ∈ realRootsInside q a b, (X - C r) ^ adjustedRootMultiplicity q a b r) *
        (∏ r ∈ realRootsOutside q a b, (X - C r) ^ rootMultiplicity r q)) := by
    simpa [rootMultiplicityProduct] using hfactor
  obtain ⟨hcard, hresult⟩ := orthogonality_card_eq_from_factorization
    hab n hn q hq hdegree horth (oddRootsInside q a b)
    (linearRootProduct (oddRootsInside q a b)) hp hroots hinside
    u (realRootsInside q a b) (realRootsOutside q a b)
    (adjustedRootMultiplicity q a b) (fun r => rootMultiplicity r q)
    hfactor' hin hout heven hunonzero
  exact ⟨oddRootsInside q a b, hcard, hresult⟩

/-- The shifted Legendre polynomial supplies `n` distinct interior Gauss nodes on `[a,b]`. -/
theorem shiftedLegendrePolynomialMonic_has_nodes {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    ∃ nodes : Fin n → ℝ, Function.Injective nodes ∧
      ∀ i, (shiftedLegendrePolynomialMonic a b n).IsRoot (nodes i) ∧ nodes i ∈ Set.Ioo a b := by
  classical
  let q := shiftedLegendrePolynomialMonic a b n
  have hdegree : q.natDegree = n := shiftedLegendrePolynomialMonic_natDegree hab n hn
  have hq : q ≠ 0 := by
    intro hzero
    rw [hzero] at hdegree
    simp at hdegree
    omega
  have horth : ∀ p : Polynomial ℝ, p.natDegree ≤ n - 1 →
      (∫ x in a..b, q.eval x * p.eval x) = 0 := by
    intro p hp
    simpa [q] using
      shiftedLegendrePolynomialMonic_orthogonal hab n hn p (by omega)
  obtain ⟨S, hcard, hS⟩ :=
    orthogonal_polynomial_has_n_interior_roots hab n hn q hq hdegree horth
  let e : {x // x ∈ S} ≃ Fin n := Finset.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  · intro i
    exact hS _ (e.symm i).property

private theorem lagrangeBasis_eval_at_node {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (i j : Fin n) :
    (lagrangeBasis x hx i).eval (x j) = if i = j then 1 else 0 := by
  classical
  have hinj : Set.InjOn x (↑(Finset.univ : Finset (Fin n))) := by
    intro i hi j hj hij
    exact hx hij
  by_cases hij : i = j
  · subst j
    rw [lagrangeBasis_eq_mathlib x hx i]
    simpa using Lagrange.eval_basis_self hinj (Finset.mem_univ i)
  · rw [lagrangeBasis_eq_mathlib x hx i]
    have hzero := Lagrange.eval_basis_of_ne (F := ℝ) (s := Finset.univ) (v := x) hij (Finset.mem_univ j)
    simp [hij, hzero]

private theorem lagrangeBasis_natDegree_le {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) : (lagrangeBasis x hx i).natDegree ≤ n - 1 := by
  classical
  have hinj : Set.InjOn x (↑(Finset.univ : Finset (Fin n))) := by
    intro i hi j hj hij
    exact hx hij
  rw [lagrangeBasis_eq_mathlib x hx i]
  rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i)]
  simp

noncomputable def gaussLegendreNodes {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) : Fin n → ℝ :=
  Classical.choose (shiftedLegendrePolynomialMonic_has_nodes hab n hn)

theorem gaussLegendreNodes_injective {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (gaussLegendreNodes hab n hn) :=
  (Classical.choose_spec (shiftedLegendrePolynomialMonic_has_nodes hab n hn)).1

theorem gaussLegendreNodes_roots {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (shiftedLegendrePolynomialMonic a b n).IsRoot (gaussLegendreNodes hab n hn i) ∧
      gaussLegendreNodes hab n hn i ∈ Set.Ioo a b :=
  (Classical.choose_spec (shiftedLegendrePolynomialMonic_has_nodes hab n hn)).2 i

/-- Interpolatory Gauss--Legendre rule on a strict interval, with its nodes from shifted Rodrigues. -/
noncomputable def gaussLegendreRule {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    QuadratureRule a b n where
  node := gaussLegendreNodes hab n hn
  weight i := ∫ x in a..b,
    (lagrangeBasis (gaussLegendreNodes hab n hn) (gaussLegendreNodes_injective hab n hn) i).eval x
  node_mem i := Set.Ioo_subset_Icc_self (gaussLegendreNodes_roots hab n hn i).2
  nodes_injective := gaussLegendreNodes_injective hab n hn

theorem gaussLegendreRule_interpolatory {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    (gaussLegendreRule hab n hn).IsInterpolatory := by
  intro i
  rfl

/-- The shifted Gauss--Legendre rule integrates every polynomial through degree `2n-1`. -/
theorem gaussLegendreRule_exact_of_natDegree_le_two_mul_sub_one
    {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * n - 1) :
    (gaussLegendreRule hab n hn).apply p.eval = ∫ x in a..b, p.eval x := by
  let Q := gaussLegendreRule hab n hn
  let q := shiftedLegendrePolynomialMonic a b n
  have hInterp : Q.IsInterpolatory := by
    simpa [Q] using gaussLegendreRule_interpolatory hab n hn
  have hmonic : q.Monic := by
    simpa [q] using shiftedLegendrePolynomialMonic_monic hab n hn
  have hdegree : q.natDegree = n := by
    simpa [q] using shiftedLegendrePolynomialMonic_natDegree hab n hn
  have hQnode : ∀ i, q.IsRoot (Q.node i) := by
    intro i
    exact (gaussLegendreNodes_roots hab n hn i).1
  have horth : ∀ s : Polynomial ℝ, s.natDegree < n →
      (∫ x in a..b, q.eval x * s.eval x) = 0 := by
    intro s hs
    simpa [q] using shiftedLegendrePolynomialMonic_orthogonal hab n hn s hs
  exact Q.apply_eq_integral_of_natDegree_le_two_mul_sub_one hn hInterp q hmonic hdegree hQnode horth p hp

/-- Every interpolatory Gauss--Legendre weight is strictly positive. -/
theorem gaussLegendreRule_weight_pos {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin n) : 0 < (gaussLegendreRule hab n hn).weight i := by
  let Q := gaussLegendreRule hab n hn
  let ell := lagrangeBasis Q.node Q.nodes_injective i
  have hellDegree : ell.natDegree ≤ n - 1 := by
    simpa [ell] using lagrangeBasis_natDegree_le Q.node Q.nodes_injective i
  have hdegree : (ell ^ 2).natDegree ≤ 2 * n - 1 := by
    rw [Polynomial.natDegree_pow]
    omega
  have happly : Q.apply (ell ^ 2).eval = Q.weight i := by
    unfold QuadratureRule.apply
    simp [ell, Polynomial.eval_pow, lagrangeBasis_eval_at_node]
  have hexact := gaussLegendreRule_exact_of_natDegree_le_two_mul_sub_one hab n hn
    (ell ^ 2) hdegree
  have hweight : Q.weight i = ∫ x in a..b, ell.eval x ^ 2 := by
    calc
      Q.weight i = Q.apply (ell ^ 2).eval := happly.symm
      _ = ∫ x in a..b, (ell ^ 2).eval x := hexact
      _ = ∫ x in a..b, ell.eval x ^ 2 := by congr 1; ext x; simp
  rw [hweight]
  apply intervalIntegral.integral_pos hab
  · fun_prop
  · intro x hx
    exact sq_nonneg (ell.eval x)
  · refine ⟨Q.node i, Q.node_mem i, ?_⟩
    have heval : ell.eval (Q.node i) = 1 := by
      simpa [ell] using lagrangeBasis_eval_at_node Q.node Q.nodes_injective i i
    rw [heval]
    norm_num

noncomputable def gaussLegendreHermiteTerm {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (f f' : ℝ → ℝ) (i : Fin n) : Polynomial ℝ :=
  let ell := lagrangeBasis x hx i
  ell ^ 2 * (C (f (x i)) + (X - C (x i)) *
    C (f' (x i) - 2 * f (x i) * ell.derivative.eval (x i)))
noncomputable def gaussLegendreHermiteInterpolant {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (f f' : ℝ → ℝ) : Polynomial ℝ :=
  ∑ i : Fin n, gaussLegendreHermiteTerm x hx f f' i
private theorem gaussLegendreHermiteTerm_eval_at_node {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (f f' : ℝ → ℝ) (i j : Fin n) :
    (gaussLegendreHermiteTerm x hx f f' i).eval (x j) = if i = j then f (x j) else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    simp [gaussLegendreHermiteTerm, lagrangeBasis_eval_at_node]
  · simp [gaussLegendreHermiteTerm, lagrangeBasis_eval_at_node, hij]
private theorem gaussLegendreHermiteTerm_derivative_eval_at_node {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (f f' : ℝ → ℝ) (i j : Fin n) :
    (gaussLegendreHermiteTerm x hx f f' i).derivative.eval (x j) = if i = j then f' (x j) else 0 := by
  classical
  let ell := lagrangeBasis x hx i
  let alpha := f (x i)
  let beta := f' (x i) - 2 * f (x i) * ell.derivative.eval (x i)
  let s : Polynomial ℝ := ell ^ 2
  let t : Polynomial ℝ := C alpha + (X - C (x i)) * C beta
  have hprod : (s*t).derivative.eval (x j) =
      s.derivative.eval (x j) * t.eval (x j) + s.eval (x j) * t.derivative.eval (x j) := by
    simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
  change (s*t).derivative.eval (x j) = if i=j then f' (x j) else 0
  by_cases hij : i=j
  · subst j
    have hell : ell.eval (x i) = 1 := by simpa [ell] using lagrangeBasis_eval_at_node x hx i i
    have hsval : s.eval (x i) = 1 := by simp [s, hell]
    have hsderiv : s.derivative.eval (x i) = 2 * ell.derivative.eval (x i) := by simp [s, Polynomial.derivative_pow, hell]
    have htval : t.eval (x i) = alpha := by simp [t]
    have htderiv : t.derivative.eval (x i) = beta := by simp [t, Polynomial.derivative_mul]
    rw [hprod, hsderiv, hsval, htval, htderiv]
    simp [alpha, beta]
    ring
  · have hell : ell.eval (x j) = 0 := by simpa [hij] using lagrangeBasis_eval_at_node x hx i j
    have hsval : s.eval (x j) = 0 := by simp [s, hell]
    have hsderiv : s.derivative.eval (x j) = 0 := by simp [s, Polynomial.derivative_pow, hell]
    rw [hprod, hsderiv, hsval]
    simp [hij]
theorem gaussLegendreHermiteInterpolant_eval_at_node {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (f f' : ℝ → ℝ) (j : Fin n) :
    (gaussLegendreHermiteInterpolant x hx f f').eval (x j) = f (x j) := by
  classical
  rw [gaussLegendreHermiteInterpolant, Polynomial.eval_finsetSum]
  simp [gaussLegendreHermiteTerm_eval_at_node]
theorem gaussLegendreHermiteInterpolant_derivative_eval_at_node {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (f f' : ℝ → ℝ) (j : Fin n) :
    (gaussLegendreHermiteInterpolant x hx f f').derivative.eval (x j) = f' (x j) := by
  classical
  rw [gaussLegendreHermiteInterpolant, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  simp [gaussLegendreHermiteTerm_derivative_eval_at_node]
private theorem gaussLegendreHermiteTerm_natDegree_le {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (f f' : ℝ → ℝ) (i : Fin n) :
    (gaussLegendreHermiteTerm x hx f f' i).natDegree ≤ 2 * n - 1 := by
  classical
  let ell := lagrangeBasis x hx i
  let beta := f' (x i) - 2 * f (x i) * ell.derivative.eval (x i)
  let bracket := C (f (x i)) + (X - C (x i)) * C beta
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i)
  have hellDegree : ell.natDegree ≤ n-1 := by
    simpa [ell] using lagrangeBasis_natDegree_le x hx i
  have hlinear : ((X - C (x i)) * C beta : Polynomial ℝ).natDegree ≤ 1 := by
    calc
      ((X - C (x i)) * C beta).natDegree ≤ (X - C (x i)).natDegree + (C beta).natDegree := natDegree_mul_le
      _ = 1 := by simp
  have hbracket : bracket.natDegree ≤ 1 := by
    calc
      bracket.natDegree ≤ max (C (f (x i))).natDegree ((X - C (x i)) * C beta).natDegree := natDegree_add_le _ _
      _ ≤ 1 := max_le (by simp) hlinear
  change (ell ^ 2 * bracket).natDegree ≤ 2*n-1
  calc
    (ell ^ 2 * bracket).natDegree ≤ (ell ^ 2).natDegree + bracket.natDegree := natDegree_mul_le
    _ = 2 * ell.natDegree + bracket.natDegree := by rw [natDegree_pow]
    _ ≤ 2 * (n-1) + 1 := by omega
    _ ≤ 2*n-1 := by omega
theorem gaussLegendreHermiteInterpolant_natDegree_le {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (f f' : ℝ → ℝ) :
    (gaussLegendreHermiteInterpolant x hx f f').natDegree ≤ 2 * n - 1 := by
  classical
  unfold gaussLegendreHermiteInterpolant
  apply Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
  intro i hi
  exact gaussLegendreHermiteTerm_natDegree_le x hx f f' i

private theorem exists_ordered_zeros_iterated_deriv {a b : ℝ} (m : ℕ)
    (D : ℕ → ℝ → ℝ)
    (hcont : ∀ k ≤ m, ContinuousOn (D k) (Set.Icc a b))
    (hderiv : ∀ k < m, ∀ z ∈ Set.Ioo a b, HasDerivAt (D k) (D (k+1) z) z)
    (points : Fin (m+1) → ℝ) (hmono : StrictMono points)
    (hmem : ∀ i, points i ∈ Set.Icc a b)
    (hzero : ∀ i, D 0 (points i) = 0) :
    ∃ z ∈ Set.Icc a b, D m z = 0 := by
  induction m generalizing D with
  | zero =>
      exact ⟨points 0, hmem 0, hzero 0⟩
  | succ m ih =>
      let left (i : Fin (m+1)) : Fin (m+2) := ⟨i.val, by omega⟩
      let right (i : Fin (m+1)) : Fin (m+2) := ⟨i.val+1, by omega⟩
      have hRolle (i : Fin (m+1)) : ∃ z ∈ Set.Ioo (points (left i)) (points (right i)), D 1 z = 0 := by
        have hidx : left i < right i := by
          apply Fin.mk_lt_mk.mpr
          omega
        have hlt : points (left i) < points (right i) := hmono hidx
        have hinterval : Set.Icc (points (left i)) (points (right i)) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (hmem (left i)).1 (hmem (right i)).2
        have hleft : D 0 (points (left i)) = 0 := hzero (left i)
        have hright : D 0 (points (right i)) = 0 := hzero (right i)
        refine exists_hasDerivAt_eq_zero hlt ((hcont 0 (by omega)).mono hinterval) ?_ ?_
        · simp [hleft, hright]
        · intro z hz
          have hzab : z ∈ Set.Ioo a b := by
            exact ⟨lt_of_le_of_lt (hmem (left i)).1 hz.1, lt_of_lt_of_le hz.2 (hmem (right i)).2⟩
          exact hderiv 0 (by omega) z hzab
      let y : Fin (m+1) → ℝ := fun i => Classical.choose (hRolle i)
      have hySpec (i : Fin (m+1)) : y i ∈ Set.Ioo (points (left i)) (points (right i)) ∧ D 1 (y i) = 0 :=
        Classical.choose_spec (hRolle i)
      have hmonoY : StrictMono y := by
        intro i j hij
        have hidx : right i ≤ left j := by
          apply Fin.mk_le_mk.mpr
          omega
        calc
          y i < points (right i) := (hySpec i).1.2
          _ ≤ points (left j) := hmono.monotone hidx
          _ < y j := (hySpec j).1.1
      have hmemY : ∀ i, y i ∈ Set.Icc a b := by
        intro i
        rcases hySpec i with ⟨⟨hleft, hright⟩, hy⟩
        exact ⟨le_trans (hmem (left i)).1 hleft.le, le_trans hright.le (hmem (right i)).2⟩
      have hzeroY : ∀ i, D 1 (y i) = 0 := fun i => (hySpec i).2
      have hcontY : ∀ k ≤ m, ContinuousOn ((fun k z => D (k+1) z) k) (Set.Icc a b) := by
        intro k hk
        exact hcont (k+1) (by omega)
      have hderivY : ∀ k < m, ∀ z ∈ Set.Ioo a b,
          HasDerivAt ((fun k z => D (k+1) z) k) (((fun k z => D (k+1) z) (k+1)) z) z := by
        intro k hk z hz
        exact hderiv (k+1) (by omega) z hz
      obtain ⟨z, hz, hzeroz⟩ := ih (fun k z => D (k+1) z) hcontY hderivY y hmonoY hmemY hzeroY
      refine ⟨z, hz, ?_⟩
      simpa using hzeroz
private theorem rolle_drop_iterated_deriv {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (k m M : ℕ) (hkm : k < M) (hf : ContDiffOn ℝ M f (Set.uIcc a b))
    (x : Fin (m + 1) → ℝ) (hxmono : StrictMono x)
    (hx : ∀ i, x i ∈ Set.Icc a b)
    (hzero : ∀ i, iteratedDerivWithin k f (Set.uIcc a b) (x i) = 0) :
    ∃ y : Fin m → ℝ, StrictMono y ∧
      (∀ i, y i ∈ Set.Ioo (x i.castSucc) (x i.succ)) ∧ (∀ i, y i ∈ Set.Ioo a b) ∧
      (∀ i, iteratedDerivWithin (k + 1) f (Set.uIcc a b) (y i) = 0) := by
  classical
  have hcont : ContinuousOn (iteratedDerivWithin k f (Set.uIcc a b)) (Set.uIcc a b) :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast (Nat.le_of_lt hkm))
      (uniqueDiffOn_uIcc (ne_of_lt hab))
  have hrolle : ∀ i : Fin m, ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ),
      iteratedDerivWithin (k + 1) f (Set.uIcc a b) y = 0 := by
    intro i
    have hleft := hx i.castSucc
    have hright := hx i.succ
    have hleftlt : x i.castSucc < x i.succ := hxmono Fin.castSucc_lt_succ
    have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_lt hab]
      intro t ht
      exact ⟨le_trans hleft.1 ht.1, le_trans ht.2 hright.2⟩
    have hconti : ContinuousOn (iteratedDerivWithin k f (Set.uIcc a b))
        (Set.Icc (x i.castSucc) (x i.succ)) := hcont.mono hsub
    have hends : iteratedDerivWithin k f (Set.uIcc a b) (x i.castSucc) =
        iteratedDerivWithin k f (Set.uIcc a b) (x i.succ) := by
      rw [hzero i.castSucc, hzero i.succ]
    obtain ⟨y, hy, hyzero⟩ := exists_hasDerivAt_eq_zero hleftlt hconti hends (by
      intro y hy
      exact iteratedDerivWithin_hasDerivAt_of_mem_Ioo hab f hf k hkm
        ⟨lt_of_le_of_lt hleft.1 hy.1, lt_of_lt_of_le hy.2 hright.2⟩)
    exact ⟨y, hy, hyzero⟩
  choose y hy using hrolle
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hval : i.val + 1 ≤ j.val := by
      exact Nat.succ_le_of_lt (Fin.lt_iff_val_lt_val.mp hij)
    have hfin : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by
      simpa [Fin.val_succ, Fin.val_castSucc] using hval)
    exact lt_trans (hy i).1.2 (lt_of_le_of_lt (hxmono.monotone hfin) (hy j).1.1)
  · intro i
    exact (hy i).1
  · intro i
    exact ⟨lt_of_le_of_lt (hx i.castSucc).1 (hy i).1.1, lt_of_lt_of_le (hy i).1.2 (hx i.succ).2⟩
  · intro i
    exact (hy i).2

private theorem repeated_rolle_iterated_deriv {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∀ (m k M : ℕ), k + m ≤ M → ContDiffOn ℝ M f (Set.uIcc a b)
      → (x : Fin (m + 1) → ℝ) → StrictMono x
      → (∀ i, x i ∈ Set.Ioo a b)
      → (∀ i, iteratedDerivWithin k f (Set.uIcc a b) (x i) = 0)
      → ∃ ξ ∈ Set.Ioo a b, iteratedDerivWithin (k + m) f (Set.uIcc a b) ξ = 0 := by
  intro m
  induction m with
  | zero =>
      intro k M hkm hf x hxmono hx hzero
      refine ⟨x 0, hx 0, ?_⟩
      simpa using hzero 0
  | succ m ih =>
      intro k M hkm hf x hxmono hx hzero
      obtain ⟨y, hprops⟩ := rolle_drop_iterated_deriv hab f k (m + 1) M (by omega) hf
        x hxmono (fun i => Set.Ioo_subset_Icc_self (hx i)) hzero
      rcases hprops with ⟨hyMono, hprops⟩
      rcases hprops with ⟨hyLocal, hprops⟩
      rcases hprops with ⟨hyGlobal, hyZero⟩
      have hidx : (k + 1) + m = k + (m + 1) := by omega
      have hresult := ih (k + 1) M (by omega) hf y hyMono hyGlobal hyZero
      simpa [hidx] using hresult

private theorem repeated_rolle_finset_deriv {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (m k M : ℕ) (hkm : k + m ≤ M) (hf : ContDiffOn ℝ M f (Set.uIcc a b))
    (S : Finset ℝ) (hcard : S.card = m + 1)
    (hS : ∀ x ∈ S, x ∈ Set.Ioo a b ∧ iteratedDerivWithin k f (Set.uIcc a b) x = 0) :
    ∃ ξ ∈ Set.Ioo a b, iteratedDerivWithin (k + m) f (Set.uIcc a b) ξ = 0 := by
  classical
  let e : Fin (m + 1) ≃o {x // x ∈ S} := S.orderIsoOfFin hcard
  let x : Fin (m + 1) → ℝ := fun i => (e i).val
  have hxmono : StrictMono x := by
    intro i j hij
    change (e i).val < (e j).val
    exact e.strictMono hij
  have hx : ∀ i, x i ∈ Set.Ioo a b := by
    intro i
    exact (hS (e i).val (e i).property).1
  have hz : ∀ i, iteratedDerivWithin k f (Set.uIcc a b) (x i) = 0 := by
    intro i
    exact (hS (e i).val (e i).property).2
  exact repeated_rolle_iterated_deriv hab f m k M hkm hf x hxmono hx hz

private theorem iteratedDeriv_polynomial_eval (p : Polynomial ℝ) :
    ∀ k : ℕ, iteratedDeriv k (fun x : ℝ => p.eval x) =
      fun x => (Polynomial.derivative^[k] p).eval x := by
  intro k
  induction k with
  | zero =>
      funext x
      simp
  | succ k ih =>
      funext x
      rw [iteratedDeriv_succ, ih]
      simpa [Function.iterate_succ_apply'] using
        (Polynomial.hasDerivAt (Polynomial.derivative^[k] p) x).deriv

private theorem iteratedDerivWithin_polynomial_eval {a b : ℝ} (hab : a < b)
    (p : Polynomial ℝ) (k : ℕ) (x : ℝ) (hx : x ∈ Set.uIcc a b) :
    iteratedDerivWithin k (fun y : ℝ => p.eval y) (Set.uIcc a b) x =
      (Polynomial.derivative^[k] p).eval x := by
  have hcont : ContDiffAt ℝ k (fun y : ℝ => p.eval y) x := by
    have heval : (fun y : ℝ => p.eval y) = (fun y => p.aeval y) := by
      funext y
      simp [Polynomial.aeval_def]
    rw [heval]
    exact (Polynomial.contDiff_aeval p k).contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_uIcc (ne_of_lt hab)) hcont hx]
  rw [iteratedDeriv_polynomial_eval]

private theorem iterated_derivative_monic_top (p : Polynomial ℝ) (m : ℕ)
    (hdeg : p.natDegree = m) (hmonic : p.Monic) :
    Polynomial.derivative^[m] p = Polynomial.C (m.factorial : ℝ) := by
  apply Polynomial.ext
  intro k
  by_cases hk : k = 0
  · subst k
    rw [Polynomial.coeff_iterate_derivative]
    rw [Nat.zero_add, Nat.descFactorial_self]
    rw [← hdeg, hmonic.coeff_natDegree]
    simp
  · have hcoeff : p.coeff (k + m) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
    rw [Polynomial.coeff_iterate_derivative, hcoeff]
    simp [hk]

private theorem polynomial_eval_contDiffOn (p : Polynomial ℝ) (m : ℕ) (s : Set ℝ) :
    ContDiffOn ℝ m (fun x : ℝ => p.eval x) s := by
  have heval : (fun x : ℝ => p.eval x) = (fun x => p.aeval x) := by
    funext x
    simp [Polynomial.aeval_def]
  rw [heval]
  exact (Polynomial.contDiff_aeval p m).contDiffOn

private theorem gaussLegendre_root_eq_node {a b : ℝ} (hab : a < b) (n : ℕ)
    (hn : 1 ≤ n) (z : ℝ)
    (hz : (shiftedLegendrePolynomialMonic a b n).IsRoot z) :
    ∃ i : Fin n, gaussLegendreNodes hab n hn i = z := by
  classical
  let q := shiftedLegendrePolynomialMonic a b n
  let S : Finset ℝ := Finset.univ.image (gaussLegendreNodes hab n hn)
  have hdegree : q.natDegree = n := by
    simpa [q] using shiftedLegendrePolynomialMonic_natDegree hab n hn
  have hq : q ≠ 0 := by
    intro hzero
    rw [hzero] at hdegree
    simp at hdegree
    omega
  have hS : ∀ x ∈ S, q.eval x = 0 := by
    intro x hx
    change x ∈ Finset.univ.image (gaussLegendreNodes hab n hn) at hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (gaussLegendreNodes_roots hab n hn i).1
  have hcard : S.card = n := by
    dsimp [S]
    rw [Finset.card_image_of_injective Finset.univ (gaussLegendreNodes_injective hab n hn)]
    simp
  have hroots : q.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS (by rw [hdegree, hcard]) hq
  have hzroot : z ∈ q.roots := (Polynomial.mem_roots hq).2 (by simpa [q] using hz)
  rw [hroots] at hzroot
  have hzS : z ∈ S := by simpa using hzroot
  rcases Finset.mem_image.mp hzS with ⟨i, hi, hnode⟩
  exact ⟨i, hnode⟩

private theorem hermite_remainder_rolle {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (F : ℝ → ℝ) (hfF : ContDiffOn ℝ (2 * n) F (Set.uIcc a b))
    (nodes : Fin n → ℝ) (hnodes : Function.Injective nodes)
    (hnodeIn : ∀ i, nodes i ∈ Set.Ioo a b) (z : ℝ) (hz : z ∈ Set.Icc a b)
    (hzNode : ∀ i, z ≠ nodes i)
    (hFnode : ∀ i, F (nodes i) = 0)
    (hFderivNode : ∀ i, HasDerivAt F 0 (nodes i))
    (hFz : F z = 0) :
    ∃ ξ ∈ Set.Ioo a b, iteratedDerivWithin (2 * n) F (Set.uIcc a b) ξ = 0 := by
  classical
  let N : Finset ℝ := Finset.univ.image nodes
  have hNcard : N.card = n := by
    dsimp [N]
    simpa [N] using Finset.card_image_of_injective Finset.univ hnodes
  have hzNotN : z ∉ N := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    exact hzNode i heq.symm
  let S0 : Finset ℝ := insert z N
  have hS0card : S0.card = n + 1 := by
    dsimp [S0]
    rw [Finset.card_insert_of_notMem hzNotN, hNcard]
  have hS0 : ∀ x ∈ S0, x ∈ Set.Icc a b ∧ F x = 0 := by
    intro x hxS
    rcases Finset.mem_insert.mp hxS with hxz | hxN
    · subst x
      exact ⟨hz, hFz⟩
    · rcases Finset.mem_image.mp hxN with ⟨i, hi, rfl⟩
      exact ⟨Set.Ioo_subset_Icc_self (hnodeIn i), hFnode i⟩
  let e : Fin (n + 1) ≃o {x // x ∈ S0} := S0.orderIsoOfFin hS0card
  let xs : Fin (n + 1) → ℝ := fun i => (e i).val
  have hxsMono : StrictMono xs := by
    intro i j hij
    change (e i).val < (e j).val
    exact e.strictMono hij
  have hxsIcc : ∀ i, xs i ∈ Set.Icc a b := by
    intro i
    exact (hS0 (xs i) (e i).property).1
  have hxsZero : ∀ i, iteratedDerivWithin 0 F (Set.uIcc a b) (xs i) = 0 := by
    intro i
    simpa using (hS0 (xs i) (e i).property).2
  have h2n : 0 < 2 * n := by omega
  obtain ⟨y, hprops⟩ := rolle_drop_iterated_deriv hab F 0 n (2 * n) h2n hfF
    xs hxsMono hxsIcc hxsZero
  rcases hprops with ⟨hyMono, hprops⟩
  rcases hprops with ⟨hyLocal, hprops⟩
  rcases hprops with ⟨hyGlobal, hyZero⟩
  have hyNotS0 : ∀ i, y i ∉ S0 := by
    intro i hyMem
    obtain ⟨j, hj⟩ := e.surjective ⟨y i, hyMem⟩
    have hval : xs j = y i := congrArg Subtype.val hj
    by_cases hji : j ≤ i.castSucc
    · have hle : xs j ≤ xs i.castSucc := hxsMono.monotone hji
      rw [hval] at hle
      exact (not_le_of_gt (hyLocal i).1) hle
    · have hidx : i.val + 1 ≤ j.val := by
        have hlt : i.castSucc < j := lt_of_not_ge hji
        exact Nat.succ_le_of_lt (Fin.lt_iff_val_lt_val.mp hlt)
      have hfin : i.succ ≤ j := Fin.le_iff_val_le_val.mpr (by simpa [Fin.val_succ] using hidx)
      have hle : xs i.succ ≤ xs j := hxsMono.monotone hfin
      rw [hval] at hle
      exact (not_le_of_gt (hyLocal i).2) hle
  let Y : Finset ℝ := Finset.univ.image y
  have hYcard : Y.card = n := by
    dsimp [Y]
    simpa [Y] using Finset.card_image_of_injective Finset.univ hyMono.injective
  have hdisj : Disjoint N Y := by
    rw [Finset.disjoint_left]
    intro x hxN hxY
    rcases Finset.mem_image.mp hxY with ⟨i, hi, rfl⟩
    apply hyNotS0 i
    exact Finset.mem_insert_of_mem hxN
  let U : Finset ℝ := N ∪ Y
  have hUcard : U.card = 2 * n := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hdisj, hNcard, hYcard]
    omega
  have hFderivWithin : ∀ i, iteratedDerivWithin 1 F (Set.uIcc a b) (nodes i) = 0 := by
    intro i
    rw [iteratedDerivWithin_one]
    have hnodeU : nodes i ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_lt hab]
      exact Set.Ioo_subset_Icc_self (hnodeIn i)
    exact (hFderivNode i).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_uIcc (ne_of_lt hab)).uniqueDiffWithinAt hnodeU)
  have hU : ∀ x ∈ U, x ∈ Set.Ioo a b ∧ iteratedDerivWithin 1 F (Set.uIcc a b) x = 0 := by
    intro x hxU
    rcases Finset.mem_union.mp hxU with hxN | hxY
    · rcases Finset.mem_image.mp hxN with ⟨i, hi, rfl⟩
      exact ⟨hnodeIn i, hFderivWithin i⟩
    · rcases Finset.mem_image.mp hxY with ⟨i, hi, rfl⟩
      exact ⟨⟨lt_of_le_of_lt (hxsIcc i.castSucc).1 (hyLocal i).1, lt_of_lt_of_le (hyLocal i).2 (hxsIcc i.succ).2⟩, hyZero i⟩
  have hkm : 1 + (2 * n - 1) ≤ 2 * n := by omega
  have hUcard' : U.card = (2 * n - 1) + 1 := by rw [hUcard]; omega
  have hresult := repeated_rolle_finset_deriv hab F (2 * n - 1) 1 (2 * n) hkm hfF U hUcard' hU
  have hmindex : 1 + (2 * n - 1) = 2 * n := by omega
  simpa [hmindex] using hresult

private theorem gaussLegendreHermite_pointwise_error {a b : ℝ} (hab : a < b)
    (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (2 * n) f (Set.uIcc a b)) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b,
      f x - (gaussLegendreHermiteInterpolant (gaussLegendreNodes hab n hn)
        (gaussLegendreNodes_injective hab n hn) f
        (iteratedDerivWithin 1 f (Set.uIcc a b))).eval x =
          iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ / ((2 * n).factorial : ℝ) *
            (shiftedLegendrePolynomialMonic a b n).eval x ^ 2 := by
  classical
  let nodes : Fin n → ℝ := gaussLegendreNodes hab n hn
  let q : Polynomial ℝ := shiftedLegendrePolynomialMonic a b n
  let q2 : Polynomial ℝ := q ^ 2
  let D : ℝ → ℝ := iteratedDerivWithin 1 f (Set.uIcc a b)
  let H : Polynomial ℝ := gaussLegendreHermiteInterpolant nodes
    (gaussLegendreNodes_injective hab n hn) f D
  change ∃ ξ ∈ Set.Icc a b,
    f x - H.eval x = iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ /
      ((2 * n).factorial : ℝ) * q.eval x ^ 2
  have hnodes : Function.Injective nodes := by
    simpa [nodes] using gaussLegendreNodes_injective hab n hn
  have hnodesIn (i : Fin n) : nodes i ∈ Set.Ioo a b := by
    simpa [nodes] using (gaussLegendreNodes_roots hab n hn i).2
  have hqnode (i : Fin n) : q.eval (nodes i) = 0 := by
    simpa [q, nodes] using (gaussLegendreNodes_roots hab n hn i).1
  have hHnode (i : Fin n) : H.eval (nodes i) = f (nodes i) := by
    simpa [H] using
      gaussLegendreHermiteInterpolant_eval_at_node nodes hnodes f D i
  have hHderivNode (i : Fin n) : H.derivative.eval (nodes i) = D (nodes i) := by
    simpa [H] using
      gaussLegendreHermiteInterpolant_derivative_eval_at_node nodes hnodes f D i
  have hqmonic : q.Monic := by
    simpa [q] using shiftedLegendrePolynomialMonic_monic hab n hn
  have hqdegree : q.natDegree = n := by
    simpa [q] using shiftedLegendrePolynomialMonic_natDegree hab n hn
  have hq2degree : q2.natDegree = 2 * n := by
    dsimp [q2]
    rw [Polynomial.natDegree_pow, hqdegree]
  have hq2monic : q2.Monic := by
    dsimp [q2]
    exact hqmonic.pow 2
  have hq2top : Polynomial.derivative^[2 * n] q2 =
      Polynomial.C ((2 * n).factorial : ℝ) :=
    iterated_derivative_monic_top q2 (2 * n) hq2degree hq2monic
  have hHdegree : H.natDegree ≤ 2 * n - 1 := by
    simpa [H] using
      gaussLegendreHermiteInterpolant_natDegree_le nodes hnodes f D
  have hHtop : Polynomial.derivative^[2 * n] H = 0 := by
    exact Polynomial.iterate_derivative_eq_zero (by omega)
  have hHcont : ContDiffOn ℝ (2 * n) (fun y : ℝ => H.eval y) (Set.uIcc a b) :=
    polynomial_eval_contDiffOn H (2 * n) (Set.uIcc a b)
  have hq2cont : ContDiffOn ℝ (2 * n) (fun y : ℝ => q2.eval y) (Set.uIcc a b) :=
    polynomial_eval_contDiffOn q2 (2 * n) (Set.uIcc a b)
  have hHwithin (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      iteratedDerivWithin (2 * n) (fun t : ℝ => H.eval t) (Set.uIcc a b) y = 0 := by
    rw [iteratedDerivWithin_polynomial_eval hab H (2 * n) y hy, hHtop]
    simp
  by_cases hxnodes : ∃ i : Fin n, nodes i = x
  · rcases hxnodes with ⟨i, hix⟩
    have hxi : x = nodes i := hix.symm
    subst x
    refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    change f (nodes i) - H.eval (nodes i) =
      iteratedDerivWithin (2 * n) f (Set.uIcc a b) a /
        ((2 * n).factorial : ℝ) * q.eval (nodes i) ^ 2
    rw [hHnode i, hqnode i]
    simp
  · have hnotnodes : ∀ i : Fin n, x ≠ nodes i := by
      intro i hix
      exact hxnodes ⟨i, hix.symm⟩
    have hqnonzero : q.eval x ≠ 0 := by
      intro hzero
      obtain ⟨i, hix⟩ := gaussLegendre_root_eq_node hab n hn x (by simpa [q] using hzero)
      exact hxnodes ⟨i, hix⟩
    have hq2nonzero : q2.eval x ≠ 0 := by
      simp [q2, Polynomial.eval_pow, hqnonzero]
    let c : ℝ := (f x - H.eval x) / q2.eval x
    let F : ℝ → ℝ := (f - fun y : ℝ => H.eval y) - fun y => c * q2.eval y
    have hFcont : ContDiffOn ℝ (2 * n) F (Set.uIcc a b) := by
      dsimp [F]
      have hconst : ContDiffOn ℝ (2 * n) (fun _ : ℝ => c) (Set.uIcc a b) := by
        fun_prop
      exact (hf.sub hHcont).sub (hconst.mul hq2cont)
    have hFnode : ∀ i : Fin n, F (nodes i) = 0 := by
      intro i
      simp [F, q2, hHnode i, hqnode i]
    have hFderivNode : ∀ i : Fin n, HasDerivAt F 0 (nodes i) := by
      intro i
      have hfnode : HasDerivAt f (D (nodes i)) (nodes i) := by
        have h := iteratedDerivWithin_hasDerivAt_of_mem_Ioo (m := 2 * n)
          hab f hf 0 (by omega) (hnodesIn i)
        simpa [D] using h
      have hHnode' : HasDerivAt (fun y : ℝ => H.eval y)
          (H.derivative.eval (nodes i)) (nodes i) := Polynomial.hasDerivAt H (nodes i)
      have hq2node' : q2.derivative.eval (nodes i) = 0 := by
        simp [q2, Polynomial.derivative_pow, hqnode i]
      have hq2node : HasDerivAt (fun y : ℝ => q2.eval y) 0 (nodes i) := by
        simpa [hq2node'] using Polynomial.hasDerivAt q2 (nodes i)
      change HasDerivAt ((f - fun y : ℝ => H.eval y) - fun y => c * q2.eval y)
        0 (nodes i)
      simpa [hHderivNode i] using (hfnode.sub hHnode').sub (hq2node.const_mul c)
    have hFz : F x = 0 := by
      dsimp [F, c]
      field_simp [hq2nonzero]
      ring
    obtain ⟨ξ, hξ, hξzero⟩ := hermite_remainder_rolle hab n hn F hFcont
      nodes hnodes hnodesIn x hx hnotnodes hFnode hFderivNode hFz
    have hξU : ξ ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_lt hab]
      exact ⟨hξ.1.le, hξ.2.le⟩
    have hq2within :
        iteratedDerivWithin (2 * n) (fun y : ℝ => q2.eval y) (Set.uIcc a b) ξ =
          ((2 * n).factorial : ℝ) := by
      rw [iteratedDerivWithin_polynomial_eval hab q2 (2 * n) ξ hξU, hq2top]
      simp
    have hfAt : ContDiffWithinAt ℝ (2 * n) f (Set.uIcc a b) ξ := hf ξ hξU
    have hHAt : ContDiffWithinAt ℝ (2 * n) (fun y : ℝ => H.eval y)
        (Set.uIcc a b) ξ := hHcont ξ hξU
    have hq2At : ContDiffWithinAt ℝ (2 * n) (fun y : ℝ => q2.eval y)
        (Set.uIcc a b) ξ := hq2cont ξ hξU
    have hconstOn : ContDiffOn ℝ (2 * n) (fun _ : ℝ => c) (Set.uIcc a b) := by
      fun_prop
    have hconstAt : ContDiffWithinAt ℝ (2 * n) (fun _ : ℝ => c)
        (Set.uIcc a b) ξ := hconstOn ξ hξU
    have hRtimesAt : ContDiffWithinAt ℝ (2 * n)
        (fun y : ℝ => c * q2.eval y) (Set.uIcc a b) ξ := hconstAt.mul hq2At
    have hFfunEq : F =
        (fun y : ℝ => f y - H.eval y) - fun y => c * q2.eval y := by
      funext y
      dsimp [F]
    have hFwithin :
        iteratedDerivWithin (2 * n) F (Set.uIcc a b) ξ =
          iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ -
            iteratedDerivWithin (2 * n) (fun y : ℝ => H.eval y) (Set.uIcc a b) ξ -
              c * iteratedDerivWithin (2 * n) (fun y : ℝ => q2.eval y) (Set.uIcc a b) ξ := by
      rw [hFfunEq]
      rw [iteratedDerivWithin_sub hξU (uniqueDiffOn_uIcc (ne_of_lt hab))
        (hfAt.sub hHAt) hRtimesAt]
      rw [iteratedDerivWithin_const_mul_field c (fun y : ℝ => q2.eval y)]
      have hfirstEq : Set.EqOn (fun y : ℝ => f y - H.eval y)
          (f - fun y => H.eval y) (Set.uIcc a b) := by
        intro y hy
        rfl
      have hfirstDeriv :
          iteratedDerivWithin (2 * n) (fun y : ℝ => f y - H.eval y) (Set.uIcc a b) ξ =
            iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ -
              iteratedDerivWithin (2 * n) (fun y : ℝ => H.eval y) (Set.uIcc a b) ξ := by
        calc
          _ = iteratedDerivWithin (2 * n) (f - fun y => H.eval y) (Set.uIcc a b) ξ :=
            iteratedDerivWithin_congr hfirstEq hξU
          _ = _ := iteratedDerivWithin_sub hξU
            (uniqueDiffOn_uIcc (ne_of_lt hab)) hfAt hHAt
      rw [hfirstDeriv]
    have hfacpos : (0 : ℝ) < (2 * n).factorial := by positivity
    have hmul : ((2 * n).factorial : ℝ) * c =
        iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ := by
      rw [hFwithin, hHwithin ξ hξU, hq2within] at hξzero
      linarith
    have hc : c = iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ /
        ((2 * n).factorial : ℝ) := by
      field_simp [ne_of_gt hfacpos]
      nlinarith [hmul]
    have hremain : f x - H.eval x = c * q2.eval x := by
      have hFz' : f x - H.eval x - c * q2.eval x = 0 := by
        simpa [F] using hFz
      linarith
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    calc
      f x - H.eval x = c * q.eval x ^ 2 := by
        simpa [q2, Polynomial.eval_pow] using hremain
      _ = q.eval x ^ 2 * c := by ring
      _ = iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ /
          ((2 * n).factorial : ℝ) * q.eval x ^ 2 := by
        rw [hc]
        ring

/-- The global Gauss--Legendre error has one common `2n`-th derivative value. -/
theorem gaussLegendreRule_error {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (2 * n) f (Set.uIcc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      (∫ y in a..b, f y) - (gaussLegendreRule hab n hn).apply f =
        iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ *
          ((b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4) /
            (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) ^ 3) := by
  classical
  let nodes : Fin n → ℝ := gaussLegendreNodes hab n hn
  let q : Polynomial ℝ := shiftedLegendrePolynomialMonic a b n
  let q2 : Polynomial ℝ := q ^ 2
  let D : ℝ → ℝ := iteratedDerivWithin 1 f (Set.uIcc a b)
  let H : Polynomial ℝ := gaussLegendreHermiteInterpolant nodes
    (gaussLegendreNodes_injective hab n hn) f D
  let Q : QuadratureRule a b n := gaussLegendreRule hab n hn
  let d : ℝ → ℝ := iteratedDerivWithin (2 * n) f (Set.uIcc a b)
  let g : ℝ → ℝ := fun y => q2.eval y
  let A : ℝ := ∫ y in a..b, g y
  let E : ℝ := (∫ y in a..b, f y) - Q.apply f
  have hnodes : Function.Injective nodes := by
    simpa [nodes] using gaussLegendreNodes_injective hab n hn
  have hHnode (i : Fin n) : H.eval (nodes i) = f (nodes i) := by
    simpa [H] using gaussLegendreHermiteInterpolant_eval_at_node nodes hnodes f D i
  have hHdegree : H.natDegree ≤ 2 * n - 1 := by
    simpa [H] using gaussLegendreHermiteInterpolant_natDegree_le nodes hnodes f D
  have hHcont : ContDiffOn ℝ (2 * n) (fun y : ℝ => H.eval y) (Set.uIcc a b) :=
    polynomial_eval_contDiffOn H (2 * n) (Set.uIcc a b)
  have hq2cont : ContDiffOn ℝ (2 * n) (fun y : ℝ => q2.eval y) (Set.uIcc a b) :=
    polynomial_eval_contDiffOn q2 (2 * n) (Set.uIcc a b)
  have hAformula : A =
      (b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4 /
        ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) ^ 2) := by
    dsimp [A, g]
    calc
      (∫ y in a..b, q2.eval y) = ∫ y in a..b, q.eval y ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        simp [q2, Polynomial.eval_pow]
      _ = _ := by
        simpa [q] using shiftedLegendrePolynomialMonic_sq_integral hab n
  have hApos : 0 < A := by
    rw [hAformula]
    positivity
  have hfacpos : (0 : ℝ) < (2 * n).factorial := by positivity
  have hdcont : ContinuousOn d (Set.uIcc a b) := by
    dsimp [d]
    exact hf.continuousOn_iteratedDerivWithin
      (by exact_mod_cast (le_refl (2 * n))) (uniqueDiffOn_uIcc (ne_of_lt hab))
  obtain ⟨xmin, hxmin, hmin⟩ :=
    isCompact_uIcc.exists_isMinOn (by simp [Set.uIcc]) hdcont
  obtain ⟨xmax, hxmax, hmax⟩ :=
    isCompact_uIcc.exists_isMaxOn (by simp [Set.uIcc]) hdcont
  have hIfH : IntervalIntegrable (fun y : ℝ => f y - H.eval y) volume a b :=
    (hf.continuousOn.sub hHcont.continuousOn).intervalIntegrable
  have hgcont : ContinuousOn g (Set.uIcc a b) := by
    simpa [g] using hq2cont.continuousOn
  have hconstmin : ContinuousOn (fun _ : ℝ => d xmin / (2 * n).factorial)
      (Set.uIcc a b) := continuousOn_const
  have hconstmax : ContinuousOn (fun _ : ℝ => d xmax / (2 * n).factorial)
      (Set.uIcc a b) := continuousOn_const
  have hminCont : ContinuousOn (fun y : ℝ => d xmin / (2 * n).factorial * g y)
      (Set.uIcc a b) := hconstmin.mul hgcont
  have hmaxCont : ContinuousOn (fun y : ℝ => d xmax / (2 * n).factorial * g y)
      (Set.uIcc a b) := hconstmax.mul hgcont
  have hImin : IntervalIntegrable (fun y : ℝ => d xmin / (2 * n).factorial * g y) volume a b :=
    hminCont.intervalIntegrable
  have hImax : IntervalIntegrable (fun y : ℝ => d xmax / (2 * n).factorial * g y) volume a b :=
    hmaxCont.intervalIntegrable
  have hAmin : (∫ y in a..b, d xmin / (2 * n).factorial * g y) =
      d xmin / (2 * n).factorial * A := by
    dsimp [A]
    rw [intervalIntegral.integral_const_mul]
  have hAmax : (∫ y in a..b, d xmax / (2 * n).factorial * g y) =
      d xmax / (2 * n).factorial * A := by
    dsimp [A]
    rw [intervalIntegral.integral_const_mul]
  have hLower : ∀ y ∈ Set.Icc a b,
      d xmin / (2 * n).factorial * g y ≤ f y - H.eval y := by
    intro y hy
    obtain ⟨ξ, hξ, hrem⟩ := gaussLegendreHermite_pointwise_error hab n hn f hf y hy
    have hξU : ξ ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_lt hab]
      exact hξ
    have hminξ : d xmin ≤ d ξ := hmin hξU
    have hcoef : d xmin / (2 * n).factorial ≤ d ξ / (2 * n).factorial :=
      div_le_div_of_nonneg_right hminξ (le_of_lt hfacpos)
    have hgy : 0 ≤ g y := by
      dsimp [g, q2]
      rw [Polynomial.eval_pow]
      exact sq_nonneg _
    have hrem' : f y - H.eval y = d ξ / (2 * n).factorial * g y := by
      simpa [H, D, nodes, q, g, q2] using hrem
    calc
      d xmin / (2 * n).factorial * g y ≤ d ξ / (2 * n).factorial * g y :=
        mul_le_mul_of_nonneg_right hcoef hgy
      _ = f y - H.eval y := hrem'.symm
  have hUpper : ∀ y ∈ Set.Icc a b,
      f y - H.eval y ≤ d xmax / (2 * n).factorial * g y := by
    intro y hy
    obtain ⟨ξ, hξ, hrem⟩ := gaussLegendreHermite_pointwise_error hab n hn f hf y hy
    have hξU : ξ ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_lt hab]
      exact hξ
    have hmaxξ : d ξ ≤ d xmax := hmax hξU
    have hcoef : d ξ / (2 * n).factorial ≤ d xmax / (2 * n).factorial :=
      div_le_div_of_nonneg_right hmaxξ (le_of_lt hfacpos)
    have hgy : 0 ≤ g y := by
      dsimp [g, q2]
      rw [Polynomial.eval_pow]
      exact sq_nonneg _
    have hrem' : f y - H.eval y = d ξ / (2 * n).factorial * g y := by
      simpa [H, D, nodes, q, g, q2] using hrem
    calc
      f y - H.eval y = d ξ / (2 * n).factorial * g y := hrem'
      _ ≤ d xmax / (2 * n).factorial * g y :=
        mul_le_mul_of_nonneg_right hcoef hgy
  have hErrorEq : E = ∫ y in a..b, (f y - H.eval y) := by
    have hIf : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable
    have hIH : IntervalIntegrable (fun y : ℝ => H.eval y) volume a b :=
      hHcont.continuousOn.intervalIntegrable
    have hHexact : Q.apply H.eval = ∫ y in a..b, H.eval y := by
      simpa [Q] using
        gaussLegendreRule_exact_of_natDegree_le_two_mul_sub_one hab n hn H hHdegree
    have hQf : Q.apply f = Q.apply H.eval := by
      change ∑ i : Fin n, Q.weight i * f (Q.node i) =
        ∑ i : Fin n, Q.weight i * H.eval (Q.node i)
      apply Finset.sum_congr rfl
      intro i hi
      have hnode : H.eval (Q.node i) = f (Q.node i) := by
        simpa [Q, gaussLegendreRule, nodes] using hHnode i
      rw [hnode]
    dsimp [E]
    calc
      (∫ y in a..b, f y) - Q.apply f =
          (∫ y in a..b, f y) - (∫ y in a..b, H.eval y) := by rw [hQf, hHexact]
      _ = ∫ y in a..b, (f y - H.eval y) :=
        (intervalIntegral.integral_sub hIf hIH).symm
  have hLowerInt : (d xmin / (2 * n).factorial) * A ≤ E := by
    have hmono := intervalIntegral.integral_mono_on hab.le hImin hIfH hLower
    calc
      d xmin / (2 * n).factorial * A = ∫ y in a..b, d xmin / (2 * n).factorial * g y := hAmin.symm
      _ ≤ ∫ y in a..b, (f y - H.eval y) := hmono
      _ = E := hErrorEq.symm
  have hUpperInt : E ≤ (d xmax / (2 * n).factorial) * A := by
    have hmono := intervalIntegral.integral_mono_on hab.le hIfH hImax hUpper
    calc
      E = ∫ y in a..b, (f y - H.eval y) := hErrorEq
      _ ≤ ∫ y in a..b, d xmax / (2 * n).factorial * g y := hmono
      _ = d xmax / (2 * n).factorial * A := hAmax
  have hscale : 0 < (2 * n).factorial / A := div_pos hfacpos hApos
  have hscaleIdentity (v : ℝ) :
      v = (v / (2 * n).factorial * A) * ((2 * n).factorial / A) := by
    field_simp [ne_of_gt hfacpos, ne_of_gt hApos]
    <;> ring
  let c : ℝ := E * ((2 * n).factorial / A)
  have hcBounds : c ∈ Set.Icc (d xmin) (d xmax) := by
    rw [Set.mem_Icc]
    constructor
    · calc
        d xmin = (d xmin / (2 * n).factorial * A) * ((2 * n).factorial / A) := hscaleIdentity _
        _ ≤ E * ((2 * n).factorial / A) :=
          mul_le_mul_of_nonneg_right hLowerInt (le_of_lt hscale)
        _ = c := rfl
    · calc
        c = E * ((2 * n).factorial / A) := rfl
        _ ≤ (d xmax / (2 * n).factorial * A) * ((2 * n).factorial / A) :=
          mul_le_mul_of_nonneg_right hUpperInt (le_of_lt hscale)
        _ = d xmax := (hscaleIdentity _).symm
  have hxminIcc : xmin ∈ Set.Icc a b := by
    simpa [Set.uIcc_of_lt hab] using hxmin
  have hxmaxIcc : xmax ∈ Set.Icc a b := by
    simpa [Set.uIcc_of_lt hab] using hxmax
  have hdcontIcc : ContinuousOn d (Set.Icc a b) := by
    simpa [Set.uIcc_of_lt hab] using hdcont
  obtain ⟨ξ, hξ, hDξ⟩ :=
    (isPreconnected_Icc.intermediate_value hxminIcc hxmaxIcc hdcontIcc) hcBounds
  have hDξ' : d ξ = E * ((2 * n).factorial / A) := by
    simpa [c] using hDξ
  have hErrorNorm : E = d ξ * (A / (2 * n).factorial) := by
    calc
      E = (E * ((2 * n).factorial / A)) * (A / (2 * n).factorial) := by
        field_simp [ne_of_gt hfacpos, ne_of_gt hApos]
        <;> ring
      _ = d ξ * (A / (2 * n).factorial) := by rw [← hDξ']
  have hAoverFac : A / (2 * n).factorial =
      (b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4 /
        (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) ^ 3) := by
    rw [hAformula]
    field_simp [ne_of_gt hfacpos]
    <;> ring
    <;> norm_num
  have hcoeferr : E = d ξ *
      ((b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4 /
        (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) ^ 3)) := by
    simpa [hAoverFac] using hErrorNorm
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by norm_num
  have hden : (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) ^ 3 ≠ 0 := by positivity
  refine ⟨ξ, hξ, ?_⟩
  calc
    (∫ y in a..b, f y) - (gaussLegendreRule hab n hn).apply f = E := rfl
    _ = d ξ * ((b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4 /
        (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) ^ 3)) := hcoeferr
    _ = d ξ * ((b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4 /
        ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) ^ 3)) := by rw [hcast]
    _ = d ξ * ((b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4) /
        ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) ^ 3) := by
      field_simp [hden]
      <;> ring
    _ = _ := by simp [d]

/-- All clauses of the textbook Gauss--Legendre theorem hold on a strict interval. -/
@[book_ref "na-thm-gauss-legendre"]
theorem gaussLegendreRule_complete {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    (gaussLegendreRule hab n hn).IsInterpolatory ∧
      (∀ i : Fin n, 0 < (gaussLegendreRule hab n hn).weight i) ∧
      (∀ p : Polynomial ℝ, p.natDegree ≤ 2 * n - 1 →
        (gaussLegendreRule hab n hn).apply p.eval = ∫ y in a..b, p.eval y) ∧
      (∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * n) f (Set.uIcc a b) →
        ∃ ξ ∈ Set.Icc a b,
          (∫ y in a..b, f y) - (gaussLegendreRule hab n hn).apply f =
            iteratedDerivWithin (2 * n) f (Set.uIcc a b) ξ *
              ((b - a) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 4) /
                (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) ^ 3)) := by
  constructor
  · exact gaussLegendreRule_interpolatory hab n hn
  constructor
  · intro i
    exact gaussLegendreRule_weight_pos hab n hn i
  constructor
  · intro p hp
    exact gaussLegendreRule_exact_of_natDegree_le_two_mul_sub_one hab n hn p hp
  · intro f hf
    exact gaussLegendreRule_error hab n hn f hf

private theorem intervalIntegral_exists_mean_value_of_continuousOn {a b : ℝ}
    (hab : a < b) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc a b)) :
    ∃ ξ ∈ Set.Icc a b, (∫ y in a..b, f y) = f ξ * (b - a) := by
  have hwidth : 0 < b - a := sub_pos.mpr hab
  have hfI : IntervalIntegrable f volume a b := hf.intervalIntegrable
  obtain ⟨xmin, hxmin, hmin⟩ :=
    isCompact_uIcc.exists_isMinOn (by simp [Set.uIcc]) hf
  obtain ⟨xmax, hxmax, hmax⟩ :=
    isCompact_uIcc.exists_isMaxOn (by simp [Set.uIcc]) hf
  have hLower : ∀ x ∈ Set.Icc a b, f xmin ≤ f x := by
    intro x hx
    have hxU : x ∈ Set.uIcc a b := by rw [Set.uIcc_of_lt hab]; exact hx
    exact hmin hxU
  have hUpper : ∀ x ∈ Set.Icc a b, f x ≤ f xmax := by
    intro x hx
    have hxU : x ∈ Set.uIcc a b := by rw [Set.uIcc_of_lt hab]; exact hx
    exact hmax hxU
  have hIntegralLower : f xmin * (b - a) ≤ ∫ y in a..b, f y := by
    have h := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hfI hLower
    simpa [intervalIntegral.integral_const, mul_comm] using h
  have hIntegralUpper : ∫ y in a..b, f y ≤ f xmax * (b - a) := by
    have h := intervalIntegral.integral_mono_on hab.le hfI intervalIntegrable_const hUpper
    simpa [intervalIntegral.integral_const, mul_comm] using h
  have hAverage : (∫ y in a..b, f y) / (b - a) ∈ Set.Icc (f xmin) (f xmax) := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hwidth]
      exact hIntegralLower
    · rw [div_le_iff₀ hwidth]
      exact hIntegralUpper
  have hxminIcc : xmin ∈ Set.Icc a b := by simpa [Set.uIcc_of_lt hab] using hxmin
  have hxmaxIcc : xmax ∈ Set.Icc a b := by simpa [Set.uIcc_of_lt hab] using hxmax
  have hfIcc : ContinuousOn f (Set.Icc a b) := by simpa [Set.uIcc_of_lt hab] using hf
  have hRange : (∫ y in a..b, f y) / (b - a) ∈ f '' Set.Icc a b :=
    (isPreconnected_Icc.intermediate_value hxminIcc hxmaxIcc hfIcc) hAverage
  rcases (Set.mem_image f (Set.Icc a b) _).mp hRange with ⟨ξ, hξ, hξval⟩
  refine ⟨ξ, hξ, ?_⟩
  calc
    (∫ y in a..b, f y) = ((∫ y in a..b, f y) / (b - a)) * (b - a) := by
      field_simp [ne_of_gt hwidth]
      <;> ring
    _ = f ξ * (b - a) := by rw [← hξval]

/-- The order-zero Gauss rule is the empty quadrature rule. -/
def gaussLegendreRuleZero {a b : ℝ} : QuadratureRule a b 0 where
  node := Fin.elim0
  weight := Fin.elim0
  node_mem := by intro i; exact Fin.elim0 i
  nodes_injective := by intro i; exact Fin.elim0 i

/-- The full Gauss--Legendre statement at order zero, with degree bound interpreted in `WithBot ℕ`. -/
@[book_ref "na-thm-gauss-legendre"]
theorem gaussLegendreRule_zero_complete {a b : ℝ} (hab : a < b) :
    shiftedLegendrePolynomialMonic a b 0 = 1 ∧
      (∀ x : ℝ, ¬ (shiftedLegendrePolynomialMonic a b 0).IsRoot x) ∧
      (gaussLegendreRuleZero (a := a) (b := b)).IsInterpolatory ∧
      (∀ i : Fin 0, 0 < (gaussLegendreRuleZero (a := a) (b := b)).weight i) ∧
      (∀ p : Polynomial ℝ, p.degree ≤ (⊥ : WithBot ℕ) →
        (gaussLegendreRuleZero (a := a) (b := b)).apply p.eval = ∫ y in a..b, p.eval y) ∧
      (∀ f : ℝ → ℝ, ContDiffOn ℝ 0 f (Set.uIcc a b) →
        ∃ ξ ∈ Set.Icc a b,
          (∫ y in a..b, f y) - (gaussLegendreRuleZero (a := a) (b := b)).apply f =
            iteratedDerivWithin 0 f (Set.uIcc a b) ξ * (b - a)) := by
  have hq0 : shiftedLegendrePolynomialMonic a b 0 = 1 := by
    simp [shiftedLegendrePolynomialMonic, shiftedLegendrePolynomial, legendrePolynomial]
  have hrootless : ∀ x : ℝ, ¬ (shiftedLegendrePolynomialMonic a b 0).IsRoot x := by
    intro x hx
    rw [hq0] at hx
    simpa using hx
  refine ⟨hq0, hrootless, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro p hp
    have hdegree : p.degree = (⊥ : WithBot ℕ) := le_antisymm hp bot_le
    have hpzero : p = 0 := Polynomial.degree_eq_bot.mp hdegree
    subst p
    simp [gaussLegendreRuleZero, QuadratureRule.apply]
  · intro f hf
    obtain ⟨ξ, hξ, hmean⟩ :=
      intervalIntegral_exists_mean_value_of_continuousOn hab f hf.continuousOn
    refine ⟨ξ, hξ, ?_⟩
    simpa [gaussLegendreRuleZero, QuadratureRule.apply] using hmean

/-! ## Honest formalization boundary

The global composite trapezoid and composite Simpson error bounds are proved above. The
strict-interval orthogonal-polynomial root theorem and complete Gauss--Legendre theorem
(interpolatory weights, positivity, degree-`2n-1` exactness, and sharp error) are also proved.
The printed `na-lem-op-roots` label remains open: without `a < b`, the claim fails for
`a = b = 0`, `n = 1`, and `q = X + 1`. Finite-difference truncation/rounding optimality
statements remain unformalized. -/

end NumericalAnalysis.Quadrature
