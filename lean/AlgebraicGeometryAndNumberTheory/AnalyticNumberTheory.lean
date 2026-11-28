module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.AnalyticNumberTheory

open scoped UpperHalfPlane LSeries.notation

noncomputable section

/-- Dirichlet convolution on complex-valued arithmetic functions, using Mathlib's convolution product. -/
@[book_ref "p10-ant-def-dirichlet"]
def dirichletConvolution (f g : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := f * g

/-- Pointwise, Dirichlet convolution sums over factorizations of the index. -/
@[book_ref "p10-ant-def-dirichlet"]
theorem dirichletConvolution_apply (f g : ArithmeticFunction ℂ) (n : ℕ) :
    dirichletConvolution f g n = ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 := by
  simp [dirichletConvolution]

/-- The Möbius function is the convolution inverse of the constant-one arithmetic function. -/
@[book_ref "p10-ant-def-dirichlet"]
theorem mobius_convolution_zeta :
    dirichletConvolution (↑ArithmeticFunction.moebius : ArithmeticFunction ℂ)
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
  simp [dirichletConvolution]

/-- The Riemann zeta Euler product converges in the half-plane of absolute convergence. -/
@[book_ref "p10-ant-thm-euler-product"]
theorem zeta_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

/-- The Jacobi theta function transforms under the modular inversion `τ ↦ -1/τ`. -/
@[book_ref "p10-ant-lem-theta"]
theorem jacobiTheta_modular_transformation (τ : ℍ) :
    jacobiTheta ↑(ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (τ : ℂ) :=
  jacobiTheta_S_smul τ

/-- The completed Riemann zeta function is invariant under `s ↦ 1 - s`. -/
@[book_ref "p10-ant-thm-functional-eq"]
theorem completedRiemannZeta_functional_equation (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- The regularized value of the Riemann zeta function at zero. -/
@[book_ref "p10-ant-thm-functional-eq"]
theorem riemannZeta_zero_value : riemannZeta 0 = -1 / 2 := riemannZeta_zero

/-- The trivial zeros of the Riemann zeta function at the negative even integers. -/
@[book_ref "p10-ant-thm-functional-eq"]
theorem riemannZeta_trivial_zero (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

/-- The meromorphic continuation of a Dirichlet series associated to a character. -/
@[book_ref "p10-ant-def-l-function"]
noncomputable def dirichletLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ s

/-- In the region of absolute convergence, the Dirichlet L-function has its Euler product. -/
@[book_ref "p10-ant-def-l-function"]
theorem dirichletLFunction_eulerProduct {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹) = dirichletLFunction χ s := by
  rw [dirichletLFunction, DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact DirichletCharacter.LSeries_eulerProduct_tprod χ hs

/-- Orthogonality of the characters modulo a positive modulus on its unit classes. -/
@[book_ref "p10-ant-lem-orthogonality"]
theorem dirichletCharacter_orthogonality {q : ℕ} [NeZero q] {a b : ZMod q}
    (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b) =
      if a = b then (q.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

/-- A non-principal Dirichlet L-function does not vanish at one. -/
@[book_ref "p10-ant-thm-dirichlet-ap"]
theorem dirichletLFunction_one_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : dirichletLFunction χ 1 ≠ 0 := by
  simpa [dirichletLFunction] using DirichletCharacter.LFunction_apply_one_ne_zero hχ

/-- The Riemann zeta function is nonzero on the line `Re(s) = 1`, including Mathlib's value at the pole. -/
@[book_ref "p10-ant-thm-nonvanishing"]
theorem riemannZeta_ne_zero_on_one_line {s : ℂ} (hs : s.re = 1) : riemannZeta s ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  rw [hs]

/-- Chebyshev's exact decomposition of `ψ` into prime-power contributions from `θ`. -/
@[book_ref "p10-ant-thm-pnt"]
theorem chebyshev_psi_theta_decomposition {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x = Chebyshev.theta x +
      ∑ n ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) :=
  Chebyshev.psi_eq_theta_add_sum_theta hx

/-- The Chebyshev functions `ψ` and `θ` differ by at most an explicit square-root error. -/
@[book_ref "p10-ant-thm-pnt"]
theorem chebyshev_psi_theta_gap {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x :=
  Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx

/-- Abel summation expresses the prime counting function in terms of `θ`. -/
@[book_ref "p10-ant-thm-pnt"]
theorem primeCounting_abel_formula {x : ℝ} (hx : 2 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ = Chebyshev.theta x / Real.log x +
      ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) :=
  Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

/-- The nonnegative trigonometric polynomial used in the zero-free-line argument. -/
@[book_ref "p10-ant-key-pipeline"]
theorem hadamard_trigonometric_identity (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

end

end AlgebraicGeometryAndNumberTheory.AnalyticNumberTheory
