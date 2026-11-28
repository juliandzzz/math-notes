module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.OperatorMethods

open scoped ComplexOrder TensorProduct

universe u v

section CStarAlgebras

variable {A : Type u} [CStarAlgebra A]

/-- The C*-identity, one of the defining identities of a C*-algebra. -/
@[book_ref "co4-xg-def-cstar"]
theorem cstar_identity (a : A) : ‖star a * a‖ = ‖a‖ ^ 2 := by
  simpa [pow_two] using CStarRing.norm_star_mul_self (x := a)

end CStarAlgebras

section Representations

variable (A : Type u) (H : Type v) [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A star representation is a possibly non-unital star homomorphism into bounded operators. -/
@[book_ref "co4-xg-def-representation"]
abbrev StarRepresentation := A →⋆ₙₐ[ℂ] (H →L[ℂ] H)

/-- Nondegeneracy means the algebraic span of the represented orbit is dense. -/
@[book_ref "co4-xg-def-representation"]
def IsNondegenerateRepresentation (π : StarRepresentation A H) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 p.2) : Set H)

end Representations

section States

variable {A : Type u} [CStarAlgebra A]

/-- Positivity of a complex-linear functional, tested on elements of the form `a† a`. -/
@[book_ref "co4-xg-def-state"]
def IsPositiveFunctional (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ a : A, 0 ≤ ω (star a * a)

/-- A state is a positive linear functional taking the unit to one. -/
@[book_ref "co4-xg-def-state"]
def IsState (ω : A →ₗ[ℂ] ℂ) : Prop :=
  IsPositiveFunctional ω ∧ ω 1 = 1

end States

section PositiveFunctionalCauchySchwarz

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Cauchy--Schwarz for a positive functional, in modulus-squared form. -/
@[book_ref "co4-xg-lem-cs"]
theorem positive_functional_cauchy_schwarz (ω : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖ω (star b * a)‖ ^ 2 ≤ ‖ω (star a * a)‖ * ‖ω (star b * b)‖ := by
  calc
    ‖ω (star b * a)‖ ^ 2 ≤ ‖ω (star b * b)‖ * ‖ω (star a * a)‖ :=
      PositiveLinearMap.norm_map_star_mul_sq_le ω b a
    _ = ‖ω (star a * a)‖ * ‖ω (star b * b)‖ := by ring

end PositiveFunctionalCauchySchwarz

section GNS

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The GNS construction supplies the unital representation component for a state.
The cyclic vector and uniqueness clauses of the textbook theorem are not part of this result. -/
@[book_ref "co4-xg-thm-gns"]
theorem gns_unital_representation_exists (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (A →⋆ₐ[ℂ] (H →L[ℂ] H)) := by
  let H := ω.GNS
  have _normalization : ω 1 = 1 := hω
  exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨ω.gnsStarAlgHom⟩⟩

end GNS

section Commutants

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The commutant consists of bounded operators commuting with every operator in the set. -/
@[book_ref "co4-xg-def-commutant"]
def operatorCommutant (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∀ A ∈ S, T * A = A * T}

end Commutants

section TensorProducts

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The tensor-product inner product on pure tensors is the product of the factor inner products. -/
@[book_ref "co4-xg-def-tensor"]
theorem inner_tmul_tmul (x x' : H) (y y' : K) :
    inner ℂ (x ⊗ₜ[ℂ] y) (x' ⊗ₜ[ℂ] y') = inner ℂ x x' * inner ℂ y y' :=
  TensorProduct.inner_tmul ℂ x x' y y'

end TensorProducts

end RealAnalysis.OperatorMethods
