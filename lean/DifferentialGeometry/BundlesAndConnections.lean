module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.BundlesAndConnections

open Matrix
open Bundle NormedSpace
open scoped Manifold ContDiff Topology

/-- Smooth rank-finite vector bundles, represented by their fibers over the base:
`FiberBundle` supplies local trivializations, `VectorBundle` requires them to be
linear, and `ContMDiffVectorBundle` requires smooth transition maps. -/
@[book_ref "dg-def-vector-bundle"]
def SmoothVectorBundle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] : Prop :=
  ContMDiffVectorBundle ∞ F V I

/-- A smooth connection, expressed as a one-form-valued derivative on sections.
This is Mathlib's bundled formulation: the pointwise continuous-linear-map output
encodes linearity in the vector-field argument, while the Leibniz condition is
the defining condition in the section argument. -/
@[book_ref "dg-def-connection"]
def SmoothConnection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I]
    (cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)) : Prop :=
  IsCovariantDerivativeOn F cov Set.univ ∧
    ContMDiffCovariantDerivativeOn F ∞ cov Set.univ

/-- The first constant matrix in the rank-two connection example. -/
def J₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The second constant matrix in the rank-two connection example. -/
def J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The nonzero commutator coefficient appearing in the curvature of
`A = J₁ dx + J₂ dy`. -/
@[book_ref "dg-ex-nonabelian-curvature"]
theorem constant_matrices_curvature_coefficient :
    J₁ * J₂ - J₂ * J₁ = !![0, 2; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J₁, J₂, Matrix.mul_apply]

end DifferentialGeometry.BundlesAndConnections
