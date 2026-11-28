module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.RiemannianGeometry

open Bundle
open scoped Manifold ContDiff

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

/-- A smooth Riemannian metric on a manifold is a smoothly varying positive-definite
inner product on each tangent space. This is Mathlib's bundle metric structure, specialized
to the tangent bundle. -/
@[book_ref "dg-def-riemannian-metric"]
abbrev SmoothRiemannianMetric [IsManifold I ∞ M] [FiniteDimensional ℝ E] :=
  Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)

/-- An affine connection on the tangent bundle, represented as a covariant derivative. -/
@[book_ref "dg-def-levi-civita"]
abbrev AffineConnection [IsManifold I ∞ M] [FiniteDimensional ℝ E] :=
  CovariantDerivative I E (TangentSpace I : M → Type _)

/-- A tangent-bundle connection is Levi-Civita precisely when it is metric-compatible
and torsion-free. -/
@[book_ref "dg-def-levi-civita"]
abbrev IsLeviCivitaConnection [IsManifold I ∞ M]
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  cov.IsLeviCivitaConnection

/-- Every finite-dimensional smooth Riemannian manifold has a Levi-Civita connection,
unique in its action on smooth vector fields. The final qualification reflects Mathlib's
bundling of a connection as an operator on all sections: its values on non-smooth sections
are not constrained by the connection axioms. -/
@[book_ref "dg-thm-levi-civita"]
theorem exists_levi_civita_unique_on_smooth_fields
    [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      cov.IsLeviCivitaConnection ∧
        ∀ (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)),
          cov'.IsLeviCivitaConnection →
          ∀ (Y : ∀ x : M, TangentSpace I x), MDiff (T% Y) →
            ∀ x (X₀ : TangentSpace I x), cov Y x X₀ = cov' Y x X₀ := by
  refine ⟨CovariantDerivative.leviCivitaConnection I M,
    CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I, ?_⟩
  intro cov' hcov' Y hY x X₀
  exact CovariantDerivative.IsLeviCivitaConnection.uniqueness I
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I) hcov' (hY x) X₀

end DifferentialGeometry.RiemannianGeometry
