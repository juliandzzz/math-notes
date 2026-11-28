module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.LieGroups

open scoped Manifold ContDiff LieGroup

/-- A finite-dimensional real smooth manifold whose group multiplication and inversion are smooth. -/
@[book_ref "co4-u6-def-lie-group"]
def IsLieGroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] : Prop :=
  IsManifold I ∞ G ∧ T2Space G ∧ SecondCountableTopology G ∧ LieGroup I ∞ G

/-- A Lie-group homomorphism is smooth and preserves multiplication. -/
@[book_ref "co4-u6-def-lie-group"]
def IsLieGroupHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
    {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace H' K] (φ : G → K) : Prop :=
  IsLieGroup I (G := G) ∧ IsLieGroup J (G := K) ∧ ContMDiff I J ∞ φ ∧
    ∀ g h, φ (g * h) = φ g * φ h

/-- The real line with addition is a smooth additive Lie group. -/
@[book_ref "co4-u6-ex-classical"]
theorem real_line_is_additive_lie_group :
    IsManifold (𝓘(ℝ)) ∞ ℝ ∧ T2Space ℝ ∧ SecondCountableTopology ℝ ∧
      LieAddGroup (𝓘(ℝ)) ∞ ℝ := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A one-dimensional real Lie algebra is abelian: any bracket is forced to vanish by alternation. -/
@[book_ref "co4-u6-ex-r-s1"]
theorem one_dimensional_real_lie_algebra_is_abelian {L : Type*}
    [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 1) ℝ L) : ∀ x y : L, ⁅x, y⁆ = 0 := by
  intro x y
  have hx : x = (b.repr x 0) • b 0 := by
    simpa using (b.sum_repr x).symm
  have hy : y = (b.repr y 0) • b 0 := by
    simpa using (b.sum_repr y).symm
  rw [hx, hy, smul_lie, lie_smul, lie_self]
  simp

/-- The adjoint action of a diagonal matrix acts entrywise by eigenvalue differences. -/
@[book_ref "co4-u6-ex-adjoint-matrices"]
theorem diagonal_adjoint_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eigenvalues : ι → ℝ) (Y : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.diagonal eigenvalues * Y - Y * Matrix.diagonal eigenvalues) i j = (eigenvalues i - eigenvalues j) * Y i j := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- A diagonal matrix with pairwise distinct entries has diagonal centralizer. -/
@[book_ref "co4-u6-ex-adjoint-matrices"]
theorem diagonal_centralizer_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eigenvalues : ι → ℝ) (heigenvalues : Function.Injective eigenvalues) (Y : Matrix ι ι ℝ) :
    Matrix.diagonal eigenvalues * Y = Y * Matrix.diagonal eigenvalues ↔
      ∀ i j, i ≠ j → Y i j = 0 := by
  constructor
  · intro h i j hij
    have he : eigenvalues i * Y i j = Y i j * eigenvalues j := by
      have hEntry := congrArg (fun M : Matrix ι ι ℝ => M i j) h
      simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using hEntry
    have hzero : (eigenvalues i - eigenvalues j) * Y i j = 0 := by
      calc
        (eigenvalues i - eigenvalues j) * Y i j = eigenvalues i * Y i j - Y i j * eigenvalues j := by ring
        _ = 0 := sub_eq_zero.mpr he
    have hcoeff : eigenvalues i - eigenvalues j ≠ 0 :=
      sub_ne_zero.mpr (fun hEq => hij (heigenvalues hEq))
    exact (mul_eq_zero.mp hzero).resolve_left hcoeff
  · intro hY
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    · have hzero := hY i j hij
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hzero]
      simp

end DifferentialGeometry.LieGroups
