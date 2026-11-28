module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.LieAlgebraRepresentations

/-- The trivial representation: every group element acts by the identity. -/
@[book_ref "co4-xe-ex-basic-reps"]
abbrev trivialRepresentation {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] : Representation K G V :=
  _root_.Representation.trivial K G V

/-- The standard representation of the general linear group on its vector space. -/
@[book_ref "co4-xe-ex-basic-reps"]
def standardRepresentation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Representation K (V ≃ₗ[K] V) V where
  toFun g := g.toLinearMap
  map_one' := by ext v; rfl
  map_mul' g h := by ext v; rfl

/-- The dual action induced by a group representation. -/
@[book_ref "co4-xe-ex-basic-reps"]
abbrev dualRepresentation {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    Representation K G (Module.Dual K V) :=
  _root_.Representation.dual ρ

/-- On the dual, `g` acts by precomposition with the action of `g⁻¹`. -/
@[book_ref "co4-xe-ex-basic-reps"]
theorem dualRepresentation_apply {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) (g : G) :
    dualRepresentation ρ g = Module.Dual.transpose (ρ g⁻¹) := rfl

/-- The matrix coefficient associated to a vector and a linear functional. -/
@[book_ref "co4-xe-def-matrix-coefficients"]
def matrixCoefficient {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) (v : V)
    (ξ : Module.Dual K V) : G → K := fun g => ξ (ρ g v)

/-- In a basis and its dual basis, matrix coefficients are the matrix entries. -/
@[book_ref "co4-xe-def-matrix-coefficients"]
theorem matrixCoefficient_basis_eq_toMatrix {K G V ι : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
    (ρ : Representation K G V) (b : Module.Basis ι K V) (g : G) (i j : ι) :
    matrixCoefficient ρ (b j) (b.dualBasis i) g =
      LinearMap.toMatrix b b (ρ g) i j := by
  rw [matrixCoefficient, Module.Basis.dualBasis_apply, LinearMap.toMatrix_apply]

/-- A Lie algebra representation, encoded by Mathlib's compatible Lie-module structure. -/
@[book_ref "co4-xe-def-alg-rep"]
abbrev LieAlgebraRepresentation (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] := LieModule K L V

/-- Morphisms of Lie algebra representations are the equivariant linear maps. -/
@[book_ref "co4-xe-def-alg-rep"]
abbrev LieAlgebraIntertwiner {K L V W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W] :=
  V →ₗ⁅K,L⁆ W

/-- The Lie-module morphism condition is exactly equivariance of the action. -/
@[book_ref "co4-xe-def-alg-rep"]
theorem lieAlgebraIntertwiner_commutes {K L V W : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    (A : V →ₗ⁅K,L⁆ W) (x : L) (v : V) : A ⁅x, v⁆ = ⁅x, A v⁆ := A.map_lie x v

/-- The universal enveloping algebra is Mathlib's tensor-algebra quotient by the Lie relations. -/
@[book_ref "co4-xe-def-ug"]
abbrev universalEnvelopingAlgebra (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :=
  UniversalEnvelopingAlgebra K L

section UniversalProperty

local instance {A : Type*} [Ring A] : LieRing A := LieRing.ofAssociativeRing

/-- Its universal property identifies algebra maps out with Lie algebra maps out. -/
@[book_ref "co4-xe-def-ug"]
def universalEnvelopingProperty {K L A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Ring A] [Algebra K A] :
    (UniversalEnvelopingAlgebra K L →ₐ[K] A) ≃ (L →ₗ⁅K⁆ A) :=
  (UniversalEnvelopingAlgebra.lift K).symm

end UniversalProperty

end DifferentialGeometry.LieAlgebraRepresentations
