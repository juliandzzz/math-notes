module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace ComplexHarmonicAnalysis.MicrolocalAnalysis

noncomputable section

/-!
This module records the elementary coordinate calculations from the chapter's
microlocal-calculus exercises. Wavefront-set and Sobolev-space constructions are
not supplied by the local formalization library, so the analytic conclusions
depending on those constructions are left as explicit gaps.
-/

abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-! ### Translation canonical relation -/

/-- The translation phase's stationary and covector-matching equations. -/
def translationPhaseRelation {n : ℕ} (v : Coordinates n) (t : ℝ) :
    Set ((Coordinates n × Coordinates n) × (Coordinates n × Coordinates n)) :=
  {q | ∀ j, q.1.1 j - q.2.1 j - t * v j = 0 ∧ q.1.2 j = q.2.2 j}

/-- The stationary relation of the translation phase is the graph
`(y, η) ↦ (y + t v, η)`. -/
@[book_ref "cha-noteC-ex-translation"]
theorem translation_phase_relation_graph {n : ℕ} (v : Coordinates n) (t : ℝ)
    (x ξ y η : Coordinates n) :
    ((x, ξ), (y, η)) ∈ translationPhaseRelation v t ↔
      x = y + t • v ∧ ξ = η := by
  constructor
  · intro h
    have hx : x = y + t • v := by
      funext j
      have hj := (h j).1
      change x j = y j + t * v j
      linarith
    have hξ : ξ = η := funext fun j => (h j).2
    exact ⟨hx, hξ⟩
  · intro h j
    rcases h with ⟨hx, hξ⟩
    constructor
    · have hxj := congrFun hx j
      change x j = y j + t * v j at hxj
      linarith
    · exact congrFun hξ j

/-! ### The first Kohn--Nirenberg composition correction -/

structure Symbol (n : ℕ) where
  toFun : Coordinates n → Coordinates n → ℂ
  smooth : ContDiff ℝ ⊤ (fun p : Coordinates n × Coordinates n => toFun p.1 p.2)

instance {n : ℕ} : CoeFun (Symbol n) (fun _ => Coordinates n → Coordinates n → ℂ) where
  coe := Symbol.toFun

/-- Coordinate partial derivatives of a symbol, defined as ordinary derivatives
along the corresponding coordinate line. -/
def symbolPartialX {n : ℕ} (a : Symbol n) (x ξ : Coordinates n) (j : Fin n) : ℂ :=
  deriv (fun r : ℝ => a (Function.update x j r) ξ) (x j)

def symbolPartialXi {n : ℕ} (a : Symbol n) (x ξ : Coordinates n) (j : Fin n) : ℂ :=
  deriv (fun r : ℝ => a x (Function.update ξ j r)) (ξ j)

/-- The first correction in the Kohn--Nirenberg composition formula. -/
@[book_ref "cha-noteC-ex-composition"]
def compositionFirstCorrection {n : ℕ} (a b : Symbol n) (x ξ : Coordinates n) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∑ j : Fin n, symbolPartialXi a x ξ j * symbolPartialX b x ξ j

theorem symbolPartialXi_eq_zero_of_independent {n : ℕ} (a : Symbol n)
    (ha : ∀ x ξ ξ', a x ξ = a x ξ') (x ξ : Coordinates n) (j : Fin n) :
    symbolPartialXi a x ξ j = 0 := by
  unfold symbolPartialXi
  have hconst : (fun r : ℝ => a x (Function.update ξ j r)) = fun _ => a x ξ := by
    funext r
    exact ha x _ _
  rw [hconst, deriv_const]

theorem symbolPartialX_eq_zero_of_independent {n : ℕ} (b : Symbol n)
    (hb : ∀ x x' ξ, b x ξ = b x' ξ) (x ξ : Coordinates n) (j : Fin n) :
    symbolPartialX b x ξ j = 0 := by
  unfold symbolPartialX
  have hconst : (fun r : ℝ => b (Function.update x j r) ξ) = fun _ => b x ξ := by
    funext r
    exact hb _ _ _
  rw [hconst, deriv_const]

/-- The correction vanishes when the left symbol is independent of frequency. -/
@[book_ref "cha-noteC-ex-composition"]
theorem compositionFirstCorrection_eq_zero_of_a_independent_of_xi {n : ℕ}
    (a b : Symbol n) (ha : ∀ x ξ ξ', a x ξ = a x ξ') (x ξ : Coordinates n) :
    compositionFirstCorrection a b x ξ = 0 := by
  unfold compositionFirstCorrection
  apply (mul_eq_zero).2
  right
  apply Finset.sum_eq_zero
  intro j hj
  simp [symbolPartialXi_eq_zero_of_independent a ha x ξ j]

/-- The correction vanishes when the right symbol is independent of position. -/
@[book_ref "cha-noteC-ex-composition"]
theorem compositionFirstCorrection_eq_zero_of_b_independent_of_x {n : ℕ}
    (a b : Symbol n) (hb : ∀ x x' ξ, b x ξ = b x' ξ) (x ξ : Coordinates n) :
    compositionFirstCorrection a b x ξ = 0 := by
  unfold compositionFirstCorrection
  apply (mul_eq_zero).2
  right
  apply Finset.sum_eq_zero
  intro j hj
  simp [symbolPartialX_eq_zero_of_independent b hb x ξ j]

/-! ### Hamilton flow of the transport symbol -/

@[ext] structure CotangentPoint (n : ℕ) where
  t : ℝ
  x : Coordinates n
  tau : ℝ
  xi : Coordinates n

@[ext] structure CotangentVector (n : ℕ) where
  dt : ℝ
  dx : Coordinates n
  dtau : ℝ
  dxi : Coordinates n

/-- The real principal symbol of the normalized transport operator. -/
def transportSymbol {n : ℕ} (v : Coordinates n) (z : CotangentPoint n) : ℝ :=
  z.tau + ∑ j : Fin n, v j * z.xi j

def symbolTimeDerivative {n : ℕ} (v : Coordinates n) (z : CotangentPoint n) : ℝ :=
  deriv (fun s : ℝ => transportSymbol v {z with t := s}) z.t

def symbolSpaceDerivative {n : ℕ} (v : Coordinates n) (z : CotangentPoint n)
    (j : Fin n) : ℝ :=
  deriv (fun s : ℝ => transportSymbol v {z with x := Function.update z.x j s}) (z.x j)

def symbolTauDerivative {n : ℕ} (v : Coordinates n) (z : CotangentPoint n) : ℝ :=
  deriv (fun s : ℝ => transportSymbol v {z with tau := s}) z.tau

def symbolXiDerivative {n : ℕ} (v : Coordinates n) (z : CotangentPoint n)
    (j : Fin n) : ℝ :=
  deriv (fun s : ℝ => transportSymbol v {z with xi := Function.update z.xi j s}) (z.xi j)

/-- Hamilton's convention in coordinates `(t,x; τ,ξ)`. -/
def hamiltonVectorField {n : ℕ} (v : Coordinates n) (z : CotangentPoint n) :
    CotangentVector n :=
  ⟨symbolTauDerivative v z, (fun j => symbolXiDerivative v z j),
    -symbolTimeDerivative v z, (fun j => -symbolSpaceDerivative v z j)⟩

/-- The coordinate differential of the transport principal symbol. -/
def transportSymbolDifferential {n : ℕ} (v : Coordinates n) (z : CotangentPoint n) :
    CotangentVector n :=
  ⟨symbolTimeDerivative v z, (fun j => symbolSpaceDerivative v z j),
    symbolTauDerivative v z, (fun j => symbolXiDerivative v z j)⟩

theorem transport_symbol_tau_derivative {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) : symbolTauDerivative v z = 1 := by
  simp [symbolTauDerivative, transportSymbol]

theorem transport_symbol_time_derivative {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) : symbolTimeDerivative v z = 0 := by
  simp [symbolTimeDerivative, transportSymbol]

theorem transport_symbol_space_derivative {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) (j : Fin n) : symbolSpaceDerivative v z j = 0 := by
  simp [symbolSpaceDerivative, transportSymbol]

theorem transport_symbol_xi_derivative {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) (i : Fin n) : symbolXiDerivative v z i = v i := by
  change deriv (fun s : ℝ => z.tau + ∑ j : Fin n, v j * (Function.update z.xi i s) j)
      (z.xi i) = v i
  have htermDiff (j : Fin n) :
      DifferentiableAt ℝ (fun s : ℝ => v j * (Function.update z.xi i s) j) (z.xi i) := by
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      fun_prop
    · have hconst : (fun s : ℝ => v j * (Function.update z.xi i s) j) =
          fun _ => v j * z.xi j := by
        funext s
        simp [hji]
      rw [hconst]
      fun_prop
  have hsumDiff : DifferentiableAt ℝ
      (fun s : ℝ => ∑ j : Fin n, v j * (Function.update z.xi i s) j) (z.xi i) := by
    convert (DifferentiableAt.sum (u := Finset.univ) (fun j hj => htermDiff j)) using 1
    ext s
    simp
  have hsum :
      deriv (fun s : ℝ => ∑ j : Fin n, v j * (Function.update z.xi i s) j) (z.xi i) =
        ∑ j : Fin n, deriv (fun s : ℝ => v j * (Function.update z.xi i s) j) (z.xi i) := by
    rw [deriv_fun_sum]
    intro j hj
    exact htermDiff j
  have hterm (j : Fin n) :
      deriv (fun s : ℝ => v j * (Function.update z.xi i s) j) (z.xi i) =
        if j = i then v j else 0 := by
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  have hsplit : (fun s : ℝ => z.tau + ∑ j : Fin n, v j * (Function.update z.xi i s) j) =
      (fun _ => z.tau) + (fun s => ∑ j : Fin n, v j * (Function.update z.xi i s) j) := by
    funext s
    rfl
  rw [hsplit, deriv_add, deriv_const, hsum]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [hterm j]
      simp [hji]
    · simp
  · fun_prop
  · exact hsumDiff

/-- The Hamilton field is `∂_t + v·∂_x`, with zero covector components. -/
@[book_ref "cha-noteC-ex-hamilton"]
theorem transport_hamilton_vector_field {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) :
    hamiltonVectorField v z = ⟨1, v, 0, fun _ => 0⟩ := by
  ext j <;> simp [hamiltonVectorField, transport_symbol_tau_derivative,
    transport_symbol_time_derivative, transport_symbol_space_derivative,
    transport_symbol_xi_derivative]

/-- The integral curve of the transport Hamilton field. -/
def transportHamiltonFlow {n : ℕ} (v : Coordinates n) (s : ℝ)
    (z : CotangentPoint n) : CotangentPoint n :=
  ⟨z.t + s, z.x + s • v, z.tau, z.xi⟩

def transportHamiltonFlowVelocity {n : ℕ} (v : Coordinates n) (s : ℝ)
    (z : CotangentPoint n) : CotangentVector n :=
  ⟨deriv (fun r : ℝ => (transportHamiltonFlow v r z).t) s,
    (fun j => deriv (fun r : ℝ => (transportHamiltonFlow v r z).x j) s),
    deriv (fun r : ℝ => (transportHamiltonFlow v r z).tau) s,
    (fun j => deriv (fun r : ℝ => (transportHamiltonFlow v r z).xi j) s)⟩

/-- The displayed translation curve solves Hamilton's equation for the transport
symbol, and hence is its Hamilton flow. -/
@[book_ref "cha-noteC-ex-hamilton"]
theorem transport_hamilton_flow_integral_curve {n : ℕ} (v : Coordinates n)
    (s : ℝ) (z : CotangentPoint n) :
    transportHamiltonFlowVelocity v s z =
      hamiltonVectorField v (transportHamiltonFlow v s z) := by
  ext j <;> simp [transportHamiltonFlowVelocity, transportHamiltonFlow,
    hamiltonVectorField, transport_symbol_tau_derivative,
    transport_symbol_time_derivative, transport_symbol_space_derivative,
    transport_symbol_xi_derivative, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The coordinate differential is `(0, 0, 1, v)`, so it is nonzero on the
characteristic set (in fact, everywhere). -/
theorem transport_symbol_differential {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) :
    transportSymbolDifferential v z = ⟨0, fun _ => 0, 1, v⟩ := by
  ext j <;> simp [transportSymbolDifferential, transport_symbol_tau_derivative,
    transport_symbol_time_derivative, transport_symbol_space_derivative,
    transport_symbol_xi_derivative]

/-- Real principal type holds at every point of the characteristic set. -/
@[book_ref "cha-noteC-ex-hamilton"]
theorem transport_symbol_is_real_principal_type {n : ℕ} (v : Coordinates n)
    (z : CotangentPoint n) (_hchar : transportSymbol v z = 0) :
    transportSymbolDifferential v z ≠ ⟨0, fun _ => 0, 0, fun _ => 0⟩ := by
  rw [transport_symbol_differential]
  intro h
  have hτ := congrArg CotangentVector.dtau h
  norm_num at hτ

end

end ComplexHarmonicAnalysis.MicrolocalAnalysis
