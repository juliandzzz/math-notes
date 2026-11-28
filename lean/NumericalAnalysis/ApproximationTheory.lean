module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.ApproximationTheory

open Polynomial
open scoped InnerProductSpace

/-- The Lagrange basis polynomial at node `i` for a finite set of distinct real nodes. -/
@[book_ref "na-def-lagrange"]
noncomputable def lagrangeBasis {n : ℕ} (x : Fin (n + 1) → ℝ)
    (_hx : Function.Injective x) (i : Fin (n + 1)) : Polynomial ℝ :=
  C ((∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (X - C (x j))

/-- The Lagrange polynomial through the data `(x i, y i)`. -/
@[book_ref "na-def-lagrange"]
noncomputable def lagrangeInterpolant {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), C (y i) * lagrangeBasis x hx i

/-- The Lagrange basis takes the Kronecker-delta values at distinct nodes. -/
@[book_ref "na-def-lagrange"]
theorem lagrangeBasis_eval (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (i k : Fin (n + 1)) :
    (lagrangeBasis x hx i).eval (x k) = if i = k then 1 else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    have hD : (∏ j ∈ Finset.univ.erase i, (x i - x j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      apply sub_ne_zero.mpr
      intro hval
      exact (Finset.mem_erase.mp hj).1 (hx hval.symm)
    simp [lagrangeBasis, Polynomial.eval_prod, hD]
  · have hmem : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    have hz : (∏ j ∈ Finset.univ.erase i, (x k - x j)) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    simp [lagrangeBasis, Polynomial.eval_prod, hz, hik]

/-- Each Lagrange basis polynomial has degree at most the number of nodes minus one. -/
theorem lagrangeBasis_natDegree_le {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (i : Fin (n + 1)) :
    (lagrangeBasis x hx i).natDegree ≤ n := by
  classical
  change (C ((∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (X - C (x j))).natDegree ≤ n
  calc
    (C ((∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) *
        ∏ j ∈ Finset.univ.erase i, (X - C (x j))).natDegree ≤
        (∏ j ∈ Finset.univ.erase i, (X - C (x j))).natDegree :=
      Polynomial.natDegree_C_mul_le
        ((∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹)
        (∏ j ∈ Finset.univ.erase i, (X - C (x j)))
    _ ≤ ∑ j ∈ Finset.univ.erase i, (X - C (x j)).natDegree :=
      Polynomial.natDegree_prod_le (Finset.univ.erase i)
        (fun j : Fin (n + 1) => X - C (x j))
    _ ≤ ∑ j ∈ Finset.univ.erase i, 1 :=
      Finset.sum_le_sum
        (s := Finset.univ.erase i)
        (f := fun j : Fin (n + 1) => (X - C (x j)).natDegree)
        (g := fun _ => 1)
        (fun j hj => Polynomial.natDegree_X_sub_C_le (x j))
    _ = n := by simp

/-- The Lagrange formula has degree at most `n` and interpolates every datum. -/
@[book_ref "na-def-lagrange"]
theorem lagrangeInterpolant_spec {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) :
    (lagrangeInterpolant x y hx).natDegree ≤ n ∧
      ∀ k, (lagrangeInterpolant x y hx).eval (x k) = y k := by
  constructor
  · classical
    unfold lagrangeInterpolant
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree_le x hx i)
  · intro k
    unfold lagrangeInterpolant
    rw [Polynomial.eval_finsetSum]
    simp [lagrangeBasis_eval]

/-- Distinct real nodes determine a unique interpolating polynomial of degree at most `n`. -/
@[book_ref "na-thm-interpolation"]
theorem polynomial_interpolation_existsUnique {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) :
    ∃! p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ i, p.eval (x i) = y i := by
  refine ⟨lagrangeInterpolant x y hx, lagrangeInterpolant_spec x y hx, ?_⟩
  intro q hq
  rcases hq with ⟨hqdeg, hqval⟩
  have hmax : max (lagrangeInterpolant x y hx).natDegree q.natDegree <
      Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.max_lt.mpr ⟨Nat.lt_succ_of_le (lagrangeInterpolant_spec x y hx).1,
      Nat.lt_succ_of_le hqdeg⟩
  have heq : lagrangeInterpolant x y hx = q :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq
      (lagrangeInterpolant x y hx) q hx
      (fun i => by rw [(lagrangeInterpolant_spec x y hx).2 i, hqval i]) hmax
  exact heq.symm

/-- The Lagrange linear interpolant at two distinct nodes. -/
@[book_ref "na-ex-4-1"]
noncomputable def twoNodeInterpolant (x₀ x₁ f₀ f₁ : ℝ) : Polynomial ℝ :=
  C (f₀ / (x₁ - x₀)) * (C x₁ - X) + C (f₁ / (x₁ - x₀)) * (X - C x₀)

/-- The two-node Lagrange formula interpolates the two prescribed endpoint values. -/
@[book_ref "na-ex-4-1"]
theorem twoNodeInterpolant_eval (x₀ x₁ f₀ f₁ : ℝ) (h : x₀ ≠ x₁) :
    (twoNodeInterpolant x₀ x₁ f₀ f₁).eval x₀ = f₀ ∧
      (twoNodeInterpolant x₀ x₁ f₀ f₁).eval x₁ = f₁ := by
  constructor
  · simp [twoNodeInterpolant, sub_ne_zero.mpr h.symm]
  · simp [twoNodeInterpolant, sub_ne_zero.mpr h.symm]

/-- Repeated nodes cannot carry two independently prescribed values. -/
@[book_ref "na-ex-4-1"]
theorem repeated_nodes_cannot_interpolate (x₀ x₁ f₀ f₁ : ℝ)
    (hnode : x₀ = x₁) (hdata : f₀ ≠ f₁) :
    ¬ ∃ p : Polynomial ℝ, p.eval x₀ = f₀ ∧ p.eval x₁ = f₁ := by
  rintro ⟨p, hp₀, hp₁⟩
  apply hdata
  rw [← hnode] at hp₁
  exact hp₀.symm.trans hp₁

/-- Newton's nested form for the three-node table in the worked example. -/
@[book_ref "na-ex-newton-table"]
noncomputable def newtonQuadratic : Polynomial ℝ :=
  C 2 - (X + C 1) + C 2 * (X + C 1) * X

@[book_ref "na-ex-newton-table"]
theorem newton_table_values :
    ((1 - 2 : ℝ) / (0 - (-1)) = -1) ∧
      ((4 - 1 : ℝ) / (1 - 0) = 3) ∧
      ((11 - 4 : ℝ) / (2 - 1) = 7) ∧
      ((3 - (-1 : ℝ)) / (1 - (-1)) = 2) ∧
      ((7 - 3 : ℝ) / (2 - 0) = 2) ∧
      ((2 - 2 : ℝ) / (2 - (-1)) = 0) := by
  norm_num

@[book_ref "na-ex-newton-table"]
theorem newtonQuadratic_eq_expanded : newtonQuadratic = 2 * X ^ 2 + X + 1 := by
  simp only [newtonQuadratic, Polynomial.C_1, Polynomial.C_ofNat]
  ring

@[book_ref "na-ex-newton-table"]
theorem newtonQuadratic_fits_fourth_point : newtonQuadratic.eval 2 = 11 := by
  rw [newtonQuadratic_eq_expanded]
  norm_num

/-- The Lebesgue function is the sum of the absolute Lagrange basis values. -/
@[book_ref "na-def-lebesgue"]
noncomputable def lebesgueFunction {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), |(lagrangeBasis x hx i).eval t|

/-- The barycentric weights associated with distinct interpolation nodes. -/
@[book_ref "na-def-barycentric"]
noncomputable def barycentricWeight {n : ℕ} (x : Fin (n + 1) → ℝ)
    (_hx : Function.Injective x) (i : Fin (n + 1)) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹

/-- The first barycentric formula away from the interpolation nodes. -/
@[book_ref "na-def-barycentric"]
noncomputable def firstBarycentricForm {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (t : ℝ) (_ht : ∀ i, t ≠ x i) : ℝ :=
  (∏ i : Fin (n + 1), (t - x i)) *
    ∑ i : Fin (n + 1), barycentricWeight x hx i * y i / (t - x i)

/-- The second barycentric formula away from the interpolation nodes. -/
@[book_ref "na-def-barycentric"]
noncomputable def secondBarycentricForm {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (t : ℝ) (_ht : ∀ i, t ≠ x i) : ℝ :=
  (∑ i : Fin (n + 1), barycentricWeight x hx i * y i / (t - x i)) /
    (∑ i : Fin (n + 1), barycentricWeight x hx i / (t - x i))

/-- The second barycentric ratio for an arbitrary weight vector. -/
noncomputable def barycentricRatio {n : ℕ} (x w y : Fin (n + 1) → ℝ)
    (t : ℝ) (_ht : ∀ i, t ≠ x i) : ℝ :=
  (∑ i : Fin (n + 1), w i * y i / (t - x i)) /
    (∑ i : Fin (n + 1), w i / (t - x i))

/-- A common nonzero scaling of all barycentric weights leaves the ratio unchanged. -/
@[book_ref "na-form-barycentric"]
theorem barycentricRatio_scale {n : ℕ} (x w y : Fin (n + 1) → ℝ)
    (t c : ℝ) (ht : ∀ i, t ≠ x i) (hc : c ≠ 0)
    (hden : (∑ i : Fin (n + 1), w i / (t - x i)) ≠ 0) :
    barycentricRatio x (fun i => c * w i) y t ht = barycentricRatio x w y t ht := by
  have hnum :
      (∑ i : Fin (n + 1), (c * w i) * y i / (t - x i)) =
        c * (∑ i : Fin (n + 1), w i * y i / (t - x i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hden' :
      (∑ i : Fin (n + 1), c * w i / (t - x i)) =
        c * (∑ i : Fin (n + 1), w i / (t - x i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold barycentricRatio
  rw [hnum, hden']
  field_simp [hc, hden]

/-- The degree-`N` orthogonal projection onto the first `N + 1` basis vectors. -/
@[book_ref "na-def-spectral-expansion"]
noncomputable def spectralProjection {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (φ : ℕ → H) (_hφ : Orthonormal ℝ φ) (f : H) (N : ℕ) : H :=
  ∑ k ∈ Finset.range (N + 1), ⟪f, φ k⟫_ℝ • φ k

/-- The Chebyshev polynomial `T_n`, using its standard polynomial recurrence. -/
@[book_ref "na-def-chebyshev"]
noncomputable def chebyshevPolynomial (n : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.T ℝ n

/-- The concrete quadratic interpolant in the hand-computed example. -/
@[book_ref "na-ex-lagrange-hand"]
noncomputable def handQuadratic : Polynomial ℝ := 2 * X ^ 2 + X + 1

@[book_ref "na-ex-lagrange-hand"]
theorem handQuadratic_interpolates :
    handQuadratic.eval (-1) = 2 ∧ handQuadratic.eval 0 = 1 ∧ handQuadratic.eval 1 = 4 := by
  norm_num [handQuadratic]

/-- The Euclidean norm of a finite real vector, written as the square root of the sum of squares. -/
noncomputable def finiteTwoNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (v i) ^ 2)

/-- A family of `n + 1` polynomials is a basis of the polynomials of natural degree at most `n`. -/
def IsPolynomialBasis (n : ℕ) (phi : Fin (n + 1) → Polynomial ℝ) : Prop :=
  (∀ j, (phi j).natDegree ≤ n) ∧
    ∀ p : Polynomial ℝ, p.natDegree ≤ n ↔
      ∃! c : Fin (n + 1) → ℝ, p = ∑ j, Polynomial.C (c j) * phi j

/-- The discrete least-squares design matrix has entries `phi_j (x_i)`. -/
def leastSquaresDesignMatrix {m n : ℕ} (x : Fin m → ℝ)
    (phi : Fin (n + 1) → Polynomial ℝ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  fun i j => (phi j).eval (x i)

/-- The Euclidean residual norm for a coefficient vector in a discrete polynomial fit. -/
noncomputable def discreteLeastSquaresObjective {m n : ℕ} (x y : Fin m → ℝ)
    (phi : Fin (n + 1) → Polynomial ℝ) (c : Fin (n + 1) → ℝ) : ℝ :=
  finiteTwoNorm (Matrix.mulVec (leastSquaresDesignMatrix x phi) c - y)

/-- A coefficient vector is a discrete least-squares fit exactly when it minimizes the
Euclidean residual norm over all coefficient vectors. -/
@[book_ref "na-def-least-squares"]
def IsDiscreteLeastSquaresMinimizer {m n : ℕ} (_hm : n + 1 < m)
    (x y : Fin m → ℝ) (phi : Fin (n + 1) → Polynomial ℝ)
    (_hphi : IsPolynomialBasis n phi) (c : Fin (n + 1) → ℝ) : Prop :=
  ∀ c', discreteLeastSquaresObjective x y phi c ≤ discreteLeastSquaresObjective x y phi c'

/-- A discrete least-squares fit for more data points than polynomial coefficients. -/
@[book_ref "na-def-least-squares"]
structure DiscreteLeastSquaresFit {m n : ℕ} (hm : n + 1 < m)
    (x y : Fin m → ℝ) (phi : Fin (n + 1) → Polynomial ℝ)
    (hphi : IsPolynomialBasis n phi) where
  coefficients : Fin (n + 1) → ℝ
  is_minimizer : IsDiscreteLeastSquaresMinimizer hm x y phi hphi coefficients

/-- The polynomial determined by least-squares coefficients in the prescribed basis. -/
@[book_ref "na-def-least-squares"]
noncomputable def discreteLeastSquaresPolynomial {n : ℕ} (phi : Fin (n + 1) → Polynomial ℝ)
    (c : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ j, Polynomial.C (c j) * phi j

/-- Divided differences on a finite indexed node sequence, defined by the recursive quotient formula. -/
noncomputable def dividedDifferenceAux (f : ℝ → ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, x => f (x 0)
  | n + 1, x =>
      (dividedDifferenceAux f n (fun i => x i.succ) -
        dividedDifferenceAux f n (fun i => x i.castSucc)) / (x (Fin.last (n + 1)) - x 0)

/-- The divided difference of data at a finite family of distinct real nodes. -/
@[book_ref "na-def-newton-interp"]
noncomputable def dividedDifference {n : ℕ} (f : ℝ → ℝ) (x : Fin (n + 1) → ℝ)
    (_hx : Function.Injective x) : ℝ :=
  dividedDifferenceAux f n x

/-- The first `k + 1` nodes of a finite node family indexed through `n`. -/
def prefixNodes {n k : ℕ} (hkn : k ≤ n) (x : Fin (n + 1) → ℝ) : Fin (k + 1) → ℝ :=
  fun i => x ⟨i.val, by omega⟩

/-- The Newton interpolant in divided-difference form for distinct nodes. -/
@[book_ref "na-def-newton-interp"]
noncomputable def newtonForm {n : ℕ} (f : ℝ → ℝ) (x : Fin (n + 1) → ℝ)
    (_hx : Function.Injective x) : Polynomial ℝ :=
  ∑ k : Fin (n + 1),
    Polynomial.C (dividedDifferenceAux f k.val (prefixNodes (by omega) x)) *
      ∏ j : Fin k.val, (X - Polynomial.C (x ⟨j.val, by omega⟩))



/-- The compact interval on which the Chebyshev uniform norm is measured. -/
local instance chebyshevIntervalCompactSpace :
    CompactSpace (Set.Icc (-1 : ℝ) 1) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Restrict a polynomial to the compact interval `[-1, 1]`. -/
def polynomialRestriction (p : Polynomial ℝ) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x => p.eval x.1, p.continuous.comp continuous_subtype_val⟩

/-- The uniform norm of a real polynomial on `[-1, 1]`. -/
noncomputable def polynomialUniformNorm (p : Polynomial ℝ) : ℝ :=
  ‖polynomialRestriction p‖

/-- A uniform-norm bound on `[-1, 1]` is equivalent to the pointwise bound. -/
theorem polynomialUniformNorm_le_iff {p : Polynomial ℝ} {c : ℝ} (hc : 0 ≤ c) :
    polynomialUniformNorm p ≤ c ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ c := by
  unfold polynomialUniformNorm
  rw [ContinuousMap.norm_le _ hc]
  constructor
  · intro h x hx
    simpa [polynomialRestriction, Real.norm_eq_abs] using h ⟨x, hx⟩
  · intro h x
    simpa [polynomialRestriction, Real.norm_eq_abs] using h x.1 x.2

/-- Every pointwise value is bounded by the polynomial's uniform norm. -/
theorem polynomial_eval_abs_le_uniformNorm {p : Polynomial ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |p.eval x| ≤ polynomialUniformNorm p := by
  have h := (polynomialRestriction p).norm_coe_le_norm ⟨x, hx⟩
  simpa [polynomialUniformNorm, polynomialRestriction, Real.norm_eq_abs] using h

/-- The monic normalization of the degree-`n` Chebyshev polynomial. -/
noncomputable def chebyshevNodalPolynomial (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ) ^ (n - 1))⁻¹ * chebyshevPolynomial n

private theorem chebyshevNodalPolynomial_monic (n : ℕ) :
    (chebyshevNodalPolynomial n).Monic := by
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  simp only [chebyshevPolynomial, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  exact inv_mul_cancel₀ (by positivity)

private theorem chebyshevNodalPolynomial_uniformNorm (n : ℕ) :
    polynomialUniformNorm (chebyshevNodalPolynomial n) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
  let s : ℝ := (2 : ℝ) ^ (n - 1)
  have hs : 0 < s := by dsimp [s]; positivity
  apply le_antisymm
  · apply (polynomialUniformNorm_le_iff (inv_nonneg.mpr hs.le)).2
    intro x hx
    have hxabs : |x| ≤ 1 := abs_le.mpr (by
      change -1 ≤ x ∧ x ≤ 1 at hx
      exact hx)
    have hT : |(chebyshevPolynomial n).eval x| ≤ 1 := by
      simpa [chebyshevPolynomial] using
        (Polynomial.Chebyshev.abs_eval_T_real_le_one (n : ℤ) hxabs)
    change |(Polynomial.C ((2 : ℝ) ^ (n - 1))⁻¹ * chebyshevPolynomial n).eval x| ≤ s⁻¹
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    calc
      |((2 : ℝ) ^ (n - 1))⁻¹ * (chebyshevPolynomial n).eval x| =
          |((2 : ℝ) ^ (n - 1))⁻¹| * |(chebyshevPolynomial n).eval x| := by rw [abs_mul]
      _ = s⁻¹ * |(chebyshevPolynomial n).eval x| := by
        rw [abs_of_nonneg (inv_nonneg.mpr hs.le)]
      _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hs.le)
      _ = s⁻¹ := by ring
  · have hTone : (chebyshevPolynomial n).eval 1 = 1 := by
      simp [chebyshevPolynomial]
    have hEval : |(chebyshevNodalPolynomial n).eval 1| = s⁻¹ := by
      rw [chebyshevNodalPolynomial, Polynomial.eval_mul, Polynomial.eval_C, hTone]
      simp [s]
    calc
      s⁻¹ = |(chebyshevNodalPolynomial n).eval 1| := hEval.symm
      _ ≤ polynomialUniformNorm (chebyshevNodalPolynomial n) :=
        polynomial_eval_abs_le_uniformNorm (p := chebyshevNodalPolynomial n) (x := 1) (by norm_num)

private theorem chebyshevNodalPolynomial_eq_of_uniformNorm_le {n : ℕ}
    (hn : 1 ≤ n) {q : Polynomial ℝ} (hqMonic : q.Monic) (hqDegree : q.natDegree = n)
    (hqNorm : polynomialUniformNorm q ≤ ((2 : ℝ) ^ (n - 1))⁻¹) :
    q = chebyshevNodalPolynomial n := by
  let s : ℝ := (2 : ℝ) ^ (n - 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hq0 : q ≠ 0 := by
    intro hq
    subst q
    simp at hqDegree
    omega
  have hqBound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ s⁻¹ := by
    intro x hx
    have h := (polynomialUniformNorm_le_iff (inv_nonneg.mpr hs.le)).1 hqNorm x hx
    simpa [s] using h
  let p : Polynomial ℝ := Polynomial.C s * q
  have hpDegree : p.degree ≤ (n : WithBot ℕ) := by
    change (Polynomial.C s * q).degree ≤ (n : WithBot ℕ)
    rw [Polynomial.degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hs.ne') q]
    rw [Polynomial.degree_eq_natDegree hq0, hqDegree]
  have hpBound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 := by
    intro x hx
    change |(Polynomial.C s * q).eval x| ≤ 1
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hs]
    calc
      s * |q.eval x| ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left (hqBound x hx) hs.le
      _ = 1 := mul_inv_cancel₀ hs.ne'
  have hqCoeff : q.coeff n = 1 := by
    simpa [hqDegree] using hqMonic.coeff_natDegree
  have hpCoeff : p.coeff n = (2 : ℝ) ^ (n - 1) := by
    calc
      p.coeff n = s * q.coeff n := by simp [p, Polynomial.coeff_C_mul]
      _ = s := by rw [hqCoeff, mul_one]
      _ = (2 : ℝ) ^ (n - 1) := rfl
  have hpEq : p = chebyshevPolynomial n := by
    have h :=
      (Polynomial.Chebyshev.coeff_eq_iff_of_forall_abs_le_one hpDegree hpBound).mp hpCoeff
    simpa [chebyshevPolynomial] using h
  calc
    q = Polynomial.C 1 * q := by simp
    _ = Polynomial.C (s⁻¹ * s) * q := by rw [inv_mul_cancel₀ hs.ne']
    _ = Polynomial.C s⁻¹ * (Polynomial.C s * q) := by
      change Polynomial.C (s⁻¹ * s) * q = Polynomial.C s⁻¹ * (Polynomial.C s * q)
      rw [map_mul]
      ring
    _ = Polynomial.C s⁻¹ * p := rfl
    _ = Polynomial.C s⁻¹ * chebyshevPolynomial n := by rw [hpEq]
    _ = chebyshevNodalPolynomial n := rfl

/-- The scaled Chebyshev polynomial uniquely minimizes the uniform norm among monic
polynomials of the same positive degree. -/
@[book_ref "na-prop-chebyshev-minimax"]
theorem chebyshev_nodal_minimax {n : ℕ} (hn : 1 ≤ n) :
    (chebyshevNodalPolynomial n).Monic ∧
      polynomialUniformNorm (chebyshevNodalPolynomial n) = ((2 : ℝ) ^ (n - 1))⁻¹ ∧
      ∀ q : Polynomial ℝ, q.Monic → q.natDegree = n →
        polynomialUniformNorm (chebyshevNodalPolynomial n) ≤ polynomialUniformNorm q ∧
          (q ≠ chebyshevNodalPolynomial n →
            polynomialUniformNorm (chebyshevNodalPolynomial n) < polynomialUniformNorm q) := by
  refine ⟨chebyshevNodalPolynomial_monic n, chebyshevNodalPolynomial_uniformNorm n, ?_⟩
  intro q hqMonic hqDegree
  have hNorm : polynomialUniformNorm (chebyshevNodalPolynomial n) = ((2 : ℝ) ^ (n - 1))⁻¹ :=
    chebyshevNodalPolynomial_uniformNorm n
  have hStrict : q ≠ chebyshevNodalPolynomial n →
      ((2 : ℝ) ^ (n - 1))⁻¹ < polynomialUniformNorm q := by
    intro hqNe
    by_contra h
    have hqLe : polynomialUniformNorm q ≤ ((2 : ℝ) ^ (n - 1))⁻¹ := le_of_not_gt h
    exact hqNe (chebyshevNodalPolynomial_eq_of_uniformNorm_le hn hqMonic hqDegree hqLe)
  constructor
  · by_cases hqEq : q = chebyshevNodalPolynomial n
    · rw [hqEq, hNorm]
    · rw [hNorm]
      exact (hStrict hqEq).le
  · intro hqNe
    rw [hNorm]
    exact hStrict hqNe


local instance lebesgueIntervalCompactSpace (a b : ℝ) : CompactSpace (Set.Icc a b) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Restrict a real polynomial to the closed interval `[a, b]`. -/
noncomputable def polynomialRestrictionOnIcc (a b : ℝ) (p : Polynomial ℝ) :
    C(Set.Icc a b, ℝ) :=
  ⟨fun t => p.eval t, p.continuous.comp continuous_subtype_val⟩

/-- The Lebesgue function bundled as a continuous function on the approximation interval. -/
noncomputable def lebesgueFunctionOnIcc {n : ℕ} (a b : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) : C(Set.Icc a b, ℝ) :=
  ⟨fun t => lebesgueFunction x hx t, by
    change Continuous fun t : Set.Icc a b => lebesgueFunction x hx (t : ℝ)
    unfold lebesgueFunction
    fun_prop⟩

/-- The Lebesgue constant is the uniform norm of the Lebesgue function. -/
@[book_ref "na-def-lebesgue"]
noncomputable def lebesgueConstantOnIcc {n : ℕ} (a b : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) : ℝ :=
  ‖lebesgueFunctionOnIcc a b x hx‖

private theorem lebesgueFunction_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (t : ℝ) : 0 ≤ lebesgueFunction x hx t := by
  unfold lebesgueFunction
  exact Finset.sum_nonneg fun i hi => abs_nonneg _

private theorem lebesgueFunction_le_constant {n : ℕ} (a b : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    lebesgueFunction x hx t ≤ lebesgueConstantOnIcc a b x hx := by
  have h := (lebesgueFunctionOnIcc a b x hx).norm_coe_le_norm ⟨t, ht⟩
  simpa [lebesgueConstantOnIcc, lebesgueFunctionOnIcc, Real.norm_eq_abs,
    abs_of_nonneg (lebesgueFunction_nonneg x hx t)] using h

private theorem exists_lebesgueFunction_eq_lebesgueConstantOnIcc {n : ℕ}
    (a b : ℝ) (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) :
    ∃ t : Set.Icc a b, lebesgueFunction x hx t = lebesgueConstantOnIcc a b x hx := by
  have hdom : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨x 0, hNodes 0⟩, Set.mem_univ _⟩
  obtain ⟨t, ht, hmax⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc a b))).exists_isMaxOn hdom
      (lebesgueFunctionOnIcc a b x hx).continuous.continuousOn
  have hnorm_le : lebesgueConstantOnIcc a b x hx ≤ lebesgueFunction x hx t := by
    apply (ContinuousMap.norm_le (lebesgueFunctionOnIcc a b x hx)
      (lebesgueFunction_nonneg x hx t)).2
    intro y
    rw [Real.norm_eq_abs]
    change |lebesgueFunction x hx (y : ℝ)| ≤ lebesgueFunction x hx (t : ℝ)
    rw [abs_of_nonneg (lebesgueFunction_nonneg x hx y)]
    exact hmax (Set.mem_univ y)
  exact ⟨t, le_antisymm (lebesgueFunction_le_constant a b x hx t.2) hnorm_le⟩

/-- The linear interpolation map as a finite sum of nodal evaluations times Lagrange bases. -/
noncomputable def lebesgueInterpolationLinearMap {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) :
    C(Set.Icc a b, ℝ) →ₗ[ℝ] C(Set.Icc a b, ℝ) where
  toFun f := ∑ i : Fin (n + 1),
    f ⟨x i, hNodes i⟩ • polynomialRestrictionOnIcc a b (lagrangeBasis x hx i)
  map_add' f g := by
    ext t
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' c f := by
    ext t
    simp [Finset.smul_sum, smul_smul, mul_comm]

private theorem lebesgueInterpolationLinearMap_apply {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) (f : C(Set.Icc a b, ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (lebesgueInterpolationLinearMap a b x hx hNodes f) ⟨t, ht⟩ =
      ∑ i : Fin (n + 1), f ⟨x i, hNodes i⟩ * (lagrangeBasis x hx i).eval t := by
  simp [lebesgueInterpolationLinearMap, polynomialRestrictionOnIcc]

theorem lebesgueInterpolationLinearMap_norm_le {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) (f : C(Set.Icc a b, ℝ)) :
    ‖lebesgueInterpolationLinearMap a b x hx hNodes f‖ ≤
      lebesgueConstantOnIcc a b x hx * ‖f‖ := by
  have hLambda : 0 ≤ lebesgueConstantOnIcc a b x hx := norm_nonneg _
  apply (ContinuousMap.norm_le _ (mul_nonneg hLambda (norm_nonneg f))).2
  intro t
  have hInput (i : Fin (n + 1)) : |f ⟨x i, hNodes i⟩| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm f ⟨x i, hNodes i⟩)
  have hsum := Finset.abs_sum_le_sum_abs
    (fun i : Fin (n + 1) => f ⟨x i, hNodes i⟩ * (lagrangeBasis x hx i).eval (t : ℝ))
    Finset.univ
  calc
    ‖(lebesgueInterpolationLinearMap a b x hx hNodes f) t‖ =
        |∑ i : Fin (n + 1), f ⟨x i, hNodes i⟩ * (lagrangeBasis x hx i).eval (t : ℝ)| := by
          rw [Real.norm_eq_abs, lebesgueInterpolationLinearMap_apply a b x hx hNodes f t.2]
    _ ≤ ∑ i : Fin (n + 1), |f ⟨x i, hNodes i⟩ * (lagrangeBasis x hx i).eval (t : ℝ)| :=
          hsum
    _ ≤ ∑ i : Fin (n + 1), ‖f‖ * |(lagrangeBasis x hx i).eval (t : ℝ)| :=
          Finset.sum_le_sum fun i hi => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hInput i) (abs_nonneg _)
    _ = ‖f‖ * lebesgueFunction x hx t := by
          rw [← Finset.mul_sum]
          rfl
    _ ≤ ‖f‖ * lebesgueConstantOnIcc a b x hx :=
          mul_le_mul_of_nonneg_left
            (lebesgueFunction_le_constant a b x hx t.2) (norm_nonneg _)
    _ = lebesgueConstantOnIcc a b x hx * ‖f‖ := by ring

/-- The interpolation operator on `C[a,b]`, with the inherited uniform norm. -/
noncomputable def lebesgueInterpolationOperator {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) :
    C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  (lebesgueInterpolationLinearMap a b x hx hNodes).mkContinuous
    (lebesgueConstantOnIcc a b x hx)
    (lebesgueInterpolationLinearMap_norm_le a b x hx hNodes)

private theorem lebesgueInterpolationOperator_apply {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) (f : C(Set.Icc a b, ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (lebesgueInterpolationOperator a b x hx hNodes f) ⟨t, ht⟩ =
      ∑ i : Fin (n + 1), f ⟨x i, hNodes i⟩ * (lagrangeBasis x hx i).eval t := by
  simp [lebesgueInterpolationOperator, lebesgueInterpolationLinearMap_apply]

/-- The interpolation operator norm is exactly its Lebesgue constant. -/
@[book_ref "na-prop-lebesgue"]
theorem lebesgueInterpolationOperator_norm_eq {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) :
    ‖lebesgueInterpolationOperator a b x hx hNodes‖ =
      lebesgueConstantOnIcc a b x hx := by
  classical
  let T := lebesgueInterpolationOperator a b x hx hNodes
  obtain ⟨tmax, htmax⟩ :=
    exists_lebesgueFunction_eq_lebesgueConstantOnIcc a b x hx hNodes
  let signs : Fin (n + 1) → ℝ := fun i =>
    if (lagrangeBasis x hx i).eval (tmax : ℝ) < 0 then -1 else 1
  have hsign_bounds (i : Fin (n + 1)) : signs i ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases h : (lagrangeBasis x hx i).eval (tmax : ℝ) < 0 <;> simp [signs, h]
  have hsign_abs (i : Fin (n + 1)) : |signs i| = 1 := by
    by_cases h : (lagrangeBasis x hx i).eval (tmax : ℝ) < 0 <;> simp [signs, h]
  have hsign_mul (i : Fin (n + 1)) :
      signs i * (lagrangeBasis x hx i).eval (tmax : ℝ) =
        |(lagrangeBasis x hx i).eval (tmax : ℝ)| := by
    by_cases h : (lagrangeBasis x hx i).eval (tmax : ℝ) < 0
    · simp [signs, h, abs_of_neg h]
    · have hnonneg : 0 ≤ (lagrangeBasis x hx i).eval (tmax : ℝ) := le_of_not_gt h
      simp [signs, h, abs_of_nonneg hnonneg]
  let nodeSet : Set (Set.Icc a b) :=
    Set.range (fun i : Fin (n + 1) => (⟨x i, hNodes i⟩ : Set.Icc a b))
  let p : Polynomial ℝ := lagrangeInterpolant x signs hx
  let nodalData : C(nodeSet, ℝ) := (polynomialRestrictionOnIcc a b p).restrict nodeSet
  have hnodalData (z : nodeSet) : nodalData z ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨i, hi⟩ := z.property
    have hz : p.eval (z.1 : ℝ) = signs i := by
      rw [← hi]
      simpa [p] using (lagrangeInterpolant_spec x signs hx).2 i
    change p.eval (z.1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    rw [hz]
    exact hsign_bounds i
  have hnodeSet_closed : IsClosed nodeSet := by
    apply Set.Finite.isClosed
    exact Set.finite_range _
  obtain ⟨g, hg, hgRestrict⟩ :=
    nodalData.exists_restrict_eq_forall_mem_of_closed hnodalData
      ⟨0, by norm_num⟩ hnodeSet_closed
  have hAtNode (i : Fin (n + 1)) : g ⟨x i, hNodes i⟩ = signs i := by
    let z : nodeSet := ⟨⟨x i, hNodes i⟩, ⟨i, rfl⟩⟩
    calc
      g ⟨x i, hNodes i⟩ = (g.restrict nodeSet) z := rfl
      _ = nodalData z := congrArg (fun u : C(nodeSet, ℝ) => u z) hgRestrict
      _ = p.eval (x i) := rfl
      _ = signs i := (lagrangeInterpolant_spec x signs hx).2 i
  have hg_norm_le : ‖g‖ ≤ 1 := by
    apply (ContinuousMap.norm_le g (by norm_num)).2
    intro y
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(hg y).1, (hg y).2⟩
  have hg_norm_ge : 1 ≤ ‖g‖ := by
    calc
      1 = ‖g ⟨x 0, hNodes 0⟩‖ := by
        rw [Real.norm_eq_abs, hAtNode 0, hsign_abs 0]
      _ ≤ ‖g‖ := g.norm_coe_le_norm ⟨x 0, hNodes 0⟩
  have hg_norm : ‖g‖ = 1 := le_antisymm hg_norm_le hg_norm_ge
  have hTg : T g tmax = lebesgueConstantOnIcc a b x hx := by
    calc
      T g tmax =
          ∑ i : Fin (n + 1), g ⟨x i, hNodes i⟩ *
            (lagrangeBasis x hx i).eval (tmax : ℝ) :=
        lebesgueInterpolationOperator_apply a b x hx hNodes g tmax.2
      _ = ∑ i : Fin (n + 1), signs i * (lagrangeBasis x hx i).eval (tmax : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hAtNode i]
      _ = lebesgueFunction x hx (tmax : ℝ) := by
        unfold lebesgueFunction
        apply Finset.sum_congr rfl
        intro i hi
        exact hsign_mul i
      _ = lebesgueConstantOnIcc a b x hx := htmax
  have hLambda_nonneg : 0 ≤ lebesgueConstantOnIcc a b x hx := by
    unfold lebesgueConstantOnIcc
    exact norm_nonneg (lebesgueFunctionOnIcc a b x hx)
  have hpoint : lebesgueConstantOnIcc a b x hx ≤ ‖T g‖ := by
    calc
      lebesgueConstantOnIcc a b x hx = ‖T g tmax‖ := by
        rw [hTg, Real.norm_eq_abs]
        exact (abs_of_nonneg hLambda_nonneg).symm
      _ ≤ ‖T g‖ := ContinuousMap.norm_coe_le_norm (T g) tmax
  have hlower : lebesgueConstantOnIcc a b x hx ≤ ‖T‖ := by
    calc
      lebesgueConstantOnIcc a b x hx ≤ ‖T g‖ := hpoint
      _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ = ‖T‖ := by rw [hg_norm, mul_one]
  have hupper : ‖T‖ ≤ lebesgueConstantOnIcc a b x hx := by
    apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _)
    intro f
    change ‖lebesgueInterpolationLinearMap a b x hx hNodes f‖ ≤
      lebesgueConstantOnIcc a b x hx * ‖f‖
    exact lebesgueInterpolationLinearMap_norm_le a b x hx hNodes f
  exact le_antisymm hupper hlower

private theorem lebesgueInterpolationOperator_reproduces_polynomial {n : ℕ}
    (a b : ℝ) (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ n) :
    lebesgueInterpolationOperator a b x hx hNodes (polynomialRestrictionOnIcc a b p) =
      polynomialRestrictionOnIcc a b p := by
  classical
  let y : Fin (n + 1) → ℝ := fun i => p.eval (x i)
  have hEq : lagrangeInterpolant x y hx = p :=
    (polynomial_interpolation_existsUnique x y hx).unique
      (lagrangeInterpolant_spec x y hx) ⟨hp, fun i => rfl⟩
  ext t
  rw [lebesgueInterpolationOperator_apply a b x hx hNodes
    (polynomialRestrictionOnIcc a b p) t.2]
  change (∑ i : Fin (n + 1), p.eval (x i) *
    (lagrangeBasis x hx i).eval (t : ℝ)) = p.eval (t : ℝ)
  calc
    _ = (lagrangeInterpolant x y hx).eval (t : ℝ) := by
      simp [lagrangeInterpolant, y, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C]
    _ = p.eval (t : ℝ) := by rw [hEq]

/-- Best degree-`n` polynomial approximation error in the uniform norm on `[a,b]`. -/
noncomputable def bestApproximationErrorOnIcc {n : ℕ} (a b : ℝ)
    (f : C(Set.Icc a b, ℝ)) : ℝ :=
  sInf (Set.range (fun q : {p : Polynomial ℝ // p.natDegree ≤ n} =>
    ‖f - polynomialRestrictionOnIcc a b q.1‖))

/-- The Lebesgue interpolation error is at most `(1 + Lambda_n)` times the best
degree-`n` uniform approximation error. -/
@[book_ref "na-prop-lebesgue"]
theorem lebesgue_near_optimality_bound {n : ℕ} (a b : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hNodes : ∀ i, x i ∈ Set.Icc a b) (f : C(Set.Icc a b, ℝ)) :
    ‖f - lebesgueInterpolationOperator a b x hx hNodes f‖ ≤
      (1 + lebesgueConstantOnIcc a b x hx) * bestApproximationErrorOnIcc (n := n) a b f := by
  classical
  let T := lebesgueInterpolationOperator a b x hx hNodes
  let S : Set ℝ := Set.range (fun q : {p : Polynomial ℝ // p.natDegree ≤ n} =>
    ‖f - polynomialRestrictionOnIcc a b q.1‖)
  let C : ℝ := 1 + lebesgueConstantOnIcc a b x hx
  have hLambda_nonneg : 0 ≤ lebesgueConstantOnIcc a b x hx := by
    unfold lebesgueConstantOnIcc
    exact norm_nonneg (lebesgueFunctionOnIcc a b x hx)
  have hC : 0 < C := by dsimp [C]; linarith
  have hTnorm : ‖T‖ = lebesgueConstantOnIcc a b x hx :=
    lebesgueInterpolationOperator_norm_eq a b x hx hNodes
  have hS_nonempty : S.Nonempty := by
    let q0 : {p : Polynomial ℝ // p.natDegree ≤ n} := ⟨0, by simp⟩
    exact ⟨‖f - polynomialRestrictionOnIcc a b q0.1‖, ⟨q0, rfl⟩⟩
  have hbound (q : {p : Polynomial ℝ // p.natDegree ≤ n}) :
      ‖f - T f‖ ≤ C * ‖f - polynomialRestrictionOnIcc a b q.1‖ := by
    let qf := polynomialRestrictionOnIcc a b q.1
    have hrepr : T qf = qf :=
      lebesgueInterpolationOperator_reproduces_polynomial a b x hx hNodes q.1 q.2
    have hdiff : f - T f = (f - qf) - T (f - qf) := by
      rw [map_sub, hrepr]
      abel
    calc
      ‖f - T f‖ = ‖(f - qf) - T (f - qf)‖ := by rw [hdiff]
      _ ≤ ‖f - qf‖ + ‖T (f - qf)‖ := norm_sub_le _ _
      _ ≤ ‖f - qf‖ + ‖T‖ * ‖f - qf‖ :=
        add_le_add_right (T.le_opNorm (f - qf)) _
      _ = C * ‖f - qf‖ := by
        dsimp [C, qf]
        rw [hTnorm]
        ring
  have hInf : ‖f - T f‖ / C ≤ sInf S := by
    apply le_csInf hS_nonempty
    intro y hy
    rcases hy with ⟨q, rfl⟩
    apply (div_le_iff₀ hC).2
    simpa [mul_comm] using hbound q
  have hfinal : ‖f - T f‖ ≤ sInf S * C := (div_le_iff₀ hC).1 hInf
  simpa [C, S, bestApproximationErrorOnIcc, mul_comm] using hfinal
end NumericalAnalysis.ApproximationTheory
