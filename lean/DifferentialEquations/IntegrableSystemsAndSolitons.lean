module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialEquations.IntegrableSystemsAndSolitons

open scoped BigOperators
noncomputable section

/-- Entrywise derivative for a finite complex matrix path. This avoids requiring a
submultiplicative norm on the matrix type: all calculus below is reduced to scalar
complex derivatives and finite sums. -/
def HasMatrixDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) (F' : Matrix ι ι ℂ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => F s i j) (F' i j) t

/-- Product rule for entrywise differentiable finite matrices. -/
theorem hasMatrixMulDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (F' G' : Matrix ι ι ℂ) (t : ℝ)
    (hF : HasMatrixDerivAt F F' t) (hG : HasMatrixDerivAt G G' t) :
    HasMatrixDerivAt (fun s => F s * G s) (F' * G t + F t * G') t := by
  intro i j
  have hsum : HasDerivAt (fun s => ∑ k, F s i k * G s k j)
      (∑ k, (F' i k * G t k j + F t i k * G' k j)) t := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hF i k).mul (hG k j)
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using hsum

/-- A matrix path with zero entrywise derivative is constant on `ℝ`. -/
theorem matrix_const_of_deriv_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) (hF : ∀ t, HasMatrixDerivAt F 0 t) (s t : ℝ) :
    F s = F t := by
  ext i j
  have hdif : Differentiable ℝ (fun r => F r i j) := fun r => (hF r i j).differentiableAt
  have hderiv : ∀ r, deriv (fun q => F q i j) r = 0 := by
    intro r
    rw [(hF r i j).deriv]
    simp
  exact is_const_of_deriv_eq_zero hdif hderiv s t

/-- The finite-matrix Lax equation `L' = [B,L]`; all derivatives are entrywise. -/
@[book_ref "p8-is-def-lax"]
def IsLaxPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L B : ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ t, HasMatrixDerivAt L (B t * L t - L t * B t) t

/-- Matrix commutator, with the convention `[A,B] = AB - BA`. -/
@[book_ref "p8-is-def-lax"]
def commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - B * A

/-- The trace of a commutator vanishes in every finite matrix algebra. -/
theorem trace_commutator_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix.trace (commutator A B) = 0 := by
  unfold commutator
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B]
  exact sub_self _

/-- The instantaneous trace-power velocity for a Lax tangent `L'=[B,L]` is zero.
For a differentiable matrix path, cyclicity of trace identifies the derivative of
`tr (L^(k+1))` with `(k+1)` times this expression. -/
@[book_ref "p8-is-thm-isospectral"]
theorem lax_trace_velocity_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L B : Matrix ι ι ℂ) (k : ℕ) :
    Matrix.trace (L ^ k * commutator B L) = 0 := by
  unfold commutator
  rw [Matrix.mul_sub, Matrix.trace_sub]
  have hleft : Matrix.trace (L ^ k * (B * L)) = Matrix.trace (L ^ (k + 1) * B) := by
    calc
      Matrix.trace (L ^ k * (B * L)) = Matrix.trace ((L ^ k * B) * L) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (L * (L ^ k * B)) := Matrix.trace_mul_comm (L ^ k * B) L
      _ = Matrix.trace ((L * L ^ k) * B) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (L ^ (k + 1) * B) := by rw [← pow_succ']
  have hright : Matrix.trace (L ^ k * (L * B)) = Matrix.trace (L ^ (k + 1) * B) := by
    calc
      Matrix.trace (L ^ k * (L * B)) = Matrix.trace ((L ^ k * L) * B) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (L ^ (k + 1) * B) := by rw [pow_succ]
  rw [hleft, hright]
  exact sub_self _

/-- Conjugation of a matrix by mutually inverse finite matrices. -/
@[book_ref "p8-is-thm-isospectral"]
def conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X V : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * V

/-- Trace powers are unchanged by finite-dimensional similarity. -/
@[book_ref "p8-is-thm-isospectral"]
theorem trace_power_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V L : Matrix ι ι ℂ) (hVU : V * U = 1) (hUV : U * V = 1) (k : ℕ) :
    Matrix.trace ((conjugate U L V) ^ k) = Matrix.trace (L ^ k) := by
  have hp : ∀ m : ℕ, (conjugate U L V) ^ m = U * L ^ m * V := by
    intro m
    induction m with
    | zero => simp [conjugate, hUV]
    | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [conjugate]
        calc
          U * L ^ m * V * (U * L * V) = U * L ^ m * (V * U) * L * V := by noncomm_ring
          _ = U * L ^ m * L * V := by rw [hVU]; simp [Matrix.mul_assoc]
          _ = U * L ^ (m + 1) * V := by rw [pow_succ]; noncomm_ring
  rw [hp k]
  calc
    Matrix.trace (U * L ^ k * V) = Matrix.trace (L ^ k * V * U) := by
      simpa [Matrix.mul_assoc] using (Matrix.trace_mul_comm U (L ^ k * V))
    _ = Matrix.trace (L ^ k) := by simp [Matrix.mul_assoc, hVU]

/-- If `U' = B U`, `V' = -V B`, and `L'=[B,L]`, then `VLU` is constant.
This componentwise product-rule lemma is the analytic core of finite-matrix
isospectral conjugation. -/
theorem lax_conjugated_derivative_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L B U V : ℝ → Matrix ι ι ℂ) (t : ℝ)
    (hL : HasMatrixDerivAt L (B t * L t - L t * B t) t)
    (hU : HasMatrixDerivAt U (B t * U t) t)
    (hV : HasMatrixDerivAt V (-V t * B t) t) :
    HasMatrixDerivAt (fun s => V s * L s * U s) 0 t := by
  have hVL := hasMatrixMulDerivAt V L (-V t * B t) (B t * L t - L t * B t) t hV hL
  have hAll := hasMatrixMulDerivAt (fun s => V s * L s) U
    ((-V t * B t) * L t + V t * (B t * L t - L t * B t)) (B t * U t) t hVL hU
  have hcancel :
      ((-V t * B t) * L t + V t * (B t * L t - L t * B t)) * U t +
        (V t * L t) * (B t * U t) = 0 := by
    noncomm_ring
  rw [hcancel] at hAll
  exact hAll

/-- Finite-dimensional isospectral conjugation for a Lax pair.  The data include
an inverse frame `V` with its derivative; this is the algebraic content of the
fundamental matrix solution and its inverse. The theorem proves both conjugation
identities and conservation of every trace power. -/
@[book_ref "p8-is-thm-isospectral"]
theorem lax_isospectral_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L B U V : ℝ → Matrix ι ι ℂ) (L0 : Matrix ι ι ℂ)
    (hL : IsLaxPair L B)
    (hU : ∀ t, HasMatrixDerivAt U (B t * U t) t)
    (hV : ∀ t, HasMatrixDerivAt V (-V t * B t) t)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1) (hL0 : L 0 = L0)
    (hVU : ∀ t, V t * U t = 1) (hUV : ∀ t, U t * V t = 1) :
    ∀ t, V t * L t * U t = L0 ∧ L t = U t * L0 * V t ∧
      ∀ k, Matrix.trace (L t ^ k) = Matrix.trace (L0 ^ k) := by
  let M : ℝ → Matrix ι ι ℂ := fun t => V t * L t * U t
  have hM : ∀ t, HasMatrixDerivAt M 0 t := by
    intro t
    simpa [M] using lax_conjugated_derivative_zero L B U V t (hL t) (hU t) (hV t)
  intro t
  have hconst := matrix_const_of_deriv_zero M hM t 0
  have hconj : V t * L t * U t = L0 := by
    calc
      V t * L t * U t = M t := rfl
      _ = M 0 := hconst
      _ = L0 := by simp [M, hV0, hL0, hU0]
  have hform : L t = U t * L0 * V t := by
    calc
      L t = (U t * V t) * L t * (U t * V t) := by simp [hUV t]
      _ = U t * (V t * L t * U t) * V t := by noncomm_ring
      _ = U t * L0 * V t := by rw [hconj]
  refine ⟨hconj, hform, ?_⟩
  intro k
  have htrace := trace_power_conjugate (U t) (V t) L0 (hVU t) (hUV t) k
  rw [hform]
  simpa [conjugate] using htrace

/-- Real hyperbolic secant, defined as the reciprocal of `cosh`. -/
@[book_ref "p8-is-prop-kdv"]
def sechReal (x : ℝ) : ℝ := (Real.cosh x)⁻¹

/-- Real hyperbolic tangent in quotient form. -/
@[book_ref "p8-is-prop-kdv"]
def tanhReal (x : ℝ) : ℝ := Real.sinh x / Real.cosh x

/-- A one-soliton value and its derivative witness in the normalized sech/tanh variables. -/
@[book_ref "p8-is-prop-kdv"]
def solitonValue (κ s : ℝ) : ℝ := -2 * κ ^ 2 * s ^ 2

@[book_ref "p8-is-prop-kdv"]
def solitonSlope (κ s t : ℝ) : ℝ := 4 * κ ^ 3 * s ^ 2 * t

/-- The KdV one-soliton profile `-2 κ² sech²(κ ξ)`. -/
@[book_ref "p8-is-prop-kdv"]
def solitonProfile (κ ξ : ℝ) : ℝ := solitonValue κ (sechReal (κ * ξ))

/-- The derivative of the exact one-soliton profile is
`4 κ³ sech²(κ ξ) tanh(κ ξ)`. -/
theorem kdv_one_soliton_profile_derivative (κ ξ : ℝ) :
    HasDerivAt (fun z => solitonProfile κ z)
      (solitonSlope κ (sechReal (κ * ξ)) (tanhReal (κ * ξ))) ξ := by
  have harg : HasDerivAt (fun z : ℝ => κ * z) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have hcosh : HasDerivAt (fun z : ℝ => Real.cosh (κ * z))
      (Real.sinh (κ * ξ) * κ) ξ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (κ * ξ)).comp ξ harg
  have hsech := hcosh.inv (ne_of_gt (Real.cosh_pos (κ * ξ)))
  have hsquare := hsech.pow 2
  have hprofile := hsquare.const_mul (-2 * κ ^ 2)
  apply hprofile.congr_deriv
  unfold solitonSlope sechReal tanhReal
  have hc : Real.cosh (κ * ξ) ≠ 0 := ne_of_gt (Real.cosh_pos (κ * ξ))
  simp only [Pi.inv_apply, Nat.cast_ofNat]
  field_simp [hc]
  simp [mul_assoc, hc]
  ring

/-- Hyperbolic identity relating the normalized variables used by the soliton. -/
theorem tanhReal_sq_eq_one_sub_sechReal_sq (x : ℝ) :
    tanhReal x ^ 2 = 1 - sechReal x ^ 2 := by
  unfold tanhReal sechReal
  have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  field_simp [hc]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

/-- Algebraic core of the exact KdV one-soliton identity.  Here `s = sech(κ ξ)`,
`t = tanh(κ ξ)`, and `t^2 = 1-s^2`; `solitonSlope` is the derivative obtained
from the standard derivative of `sech`. The scope is a pointwise finite-real
identity, not a formalization of the KdV PDE on function spaces. -/
@[book_ref "p8-is-prop-kdv"]
theorem kdv_one_soliton_energy_identity {κ s t : ℝ}
    (ht : t ^ 2 = 1 - s ^ 2) :
    solitonSlope κ s t ^ 2 = 4 * κ ^ 2 * solitonValue κ s ^ 2 +
      2 * solitonValue κ s ^ 3 := by
  simp only [solitonSlope, solitonValue]
  ring_nf
  rw [ht]
  ring

/-- Pointwise derivative identity for the exact profile `f(ξ)=-2κ² sech²(κξ)`.
The velocity is `c=4κ²`, as in the traveling-wave reduction of KdV. -/
@[book_ref "p8-is-prop-kdv"]
theorem kdv_one_soliton_profile_identity (κ ξ : ℝ) :
    (deriv (fun z => solitonProfile κ z) ξ) ^ 2 =
      4 * κ ^ 2 * solitonProfile κ ξ ^ 2 + 2 * solitonProfile κ ξ ^ 3 := by
  rw [(kdv_one_soliton_profile_derivative κ ξ).deriv]
  simpa [solitonProfile] using
    (kdv_one_soliton_energy_identity
      (κ := κ) (s := sechReal (κ * ξ)) (t := tanhReal (κ * ξ))
      (tanhReal_sq_eq_one_sub_sechReal_sq (κ * ξ)))

abbrev ThreeSites := Fin 3

/-- Permutation action on the finite three-site coordinate module. -/
@[book_ref "p8-is-def-ybe"]
def permuteSites (σ : Equiv.Perm ThreeSites) (x : ThreeSites → ℂ) : ThreeSites → ℂ :=
  fun i => x (σ i)

def swap12 : Equiv.Perm ThreeSites := Equiv.swap 0 1
def swap13 : Equiv.Perm ThreeSites := Equiv.swap 0 2
def swap23 : Equiv.Perm ThreeSites := Equiv.swap 1 2

/-- The rational Yang operator `R(u)=u I+cP` in the finite permutation representation. -/
@[book_ref "p8-is-def-ybe"]
def yangR (u c : ℂ) (σ : Equiv.Perm ThreeSites) (x : ThreeSites → ℂ) : ThreeSites → ℂ :=
  u • x + c • permuteSites σ x

/-- Spectral-parameter YBE for the three transpositions in the finite permutation
representation of `S₃`. This is the algebraic `R(u)=uI+cP` Yang equation. -/
@[book_ref "p8-is-def-ybe"]
def spectralYangBaxter (u v c : ℂ) : Prop :=
  (fun x => yangR (u-v) c swap12 (yangR u c swap13 (yangR v c swap23 x))) =
    (fun x => yangR v c swap23 (yangR u c swap13 (yangR (u-v) c swap12 x)) )

/-- Yang's rational R-matrix solves the spectral-parameter Yang–Baxter equation
in the explicit finite permutation representation. -/
@[book_ref "p8-is-exer-yang-r"]
theorem yang_rational_satisfies_ybe (u v c : ℂ) : spectralYangBaxter u v c := by
  funext x i
  fin_cases i <;> simp [yangR, permuteSites, swap12, swap13, swap23, Equiv.swap_apply_def] <;> ring

/-- Algebraic data for taking an auxiliary trace of an RTT relation.  The
`traceConjugation` and `factor*` fields state precisely the partial-trace cyclicity
and factorization used in the finite-dimensional transfer-matrix argument. -/
@[book_ref "p8-is-thm-transfer"]
structure RTTTraceData (Q : Type*) [Semiring Q] where
  transferU : Q
  transferV : Q
  R : Q
  Rinv : Q
  monodromyUV : Q
  monodromyVU : Q
  pairTrace : Q → Q
  rtt : R * monodromyUV = monodromyVU * R
  rightInverse : R * Rinv = 1
  traceConjugation : ∀ X, pairTrace (R * X * Rinv) = pairTrace X
  factorUV : pairTrace monodromyUV = transferU * transferV
  factorVU : pairTrace monodromyVU = transferV * transferU

/-- The RTT relation, after conjugating by the inverse R-matrix and applying
auxiliary trace cyclicity, forces the transfer matrices to commute. -/
@[book_ref "p8-is-thm-transfer"]
theorem transfer_commute_of_rtt {Q : Type*} [Semiring Q] (D : RTTTraceData Q) :
    D.transferU * D.transferV = D.transferV * D.transferU := by
  have htrace : D.pairTrace D.monodromyUV = D.pairTrace D.monodromyVU := by
    calc
      D.pairTrace D.monodromyUV = D.pairTrace (D.R * D.monodromyUV * D.Rinv) :=
        (D.traceConjugation D.monodromyUV).symm
      _ = D.pairTrace D.monodromyVU := congrArg D.pairTrace (by
        calc
          D.R * D.monodromyUV * D.Rinv = (D.R * D.monodromyUV) * D.Rinv := rfl
          _ = (D.monodromyVU * D.R) * D.Rinv := by rw [D.rtt]
          _ = D.monodromyVU * (D.R * D.Rinv) := by rw [mul_assoc]
          _ = D.monodromyVU := by rw [D.rightInverse, mul_one])
  calc
    D.transferU * D.transferV = D.pairTrace D.monodromyUV := D.factorUV.symm
    _ = D.pairTrace D.monodromyVU := htrace
    _ = D.transferV * D.transferU := D.factorVU

end
end DifferentialEquations.IntegrableSystemsAndSolitons
