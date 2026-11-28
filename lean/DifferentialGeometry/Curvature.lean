module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.Curvature

open Bundle
open scoped Manifold ContDiff Topology

/-- The curvature of a tangent-bundle connection, in the sign convention
`∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
@[book_ref "dg-def-riemann-curvature"]
noncomputable def riemannCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : ∀ x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  cov (fun y => cov Z y (Y y)) x (X x) -
    cov (fun y => cov Z y (X y)) x (Y x) -
      cov Z x (VectorField.mlieBracket I X Y x)

/-- Skewness in the first pair follows directly from the curvature commutator formula. -/
@[book_ref "dg-prop-curvature-symmetries"]
theorem riemannCurvature_skew_first_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : ∀ x : M, TangentSpace I x) (x : M) :
    riemannCurvature I cov X Y Z x = -riemannCurvature I cov Y X Z x := by
  unfold riemannCurvature
  rw [VectorField.mlieBracket_swap (I := I) (V := Y) (W := X)]
  simp only [Pi.neg_apply, map_neg]
  abel

/-- The covariant curvature tensor obtained by lowering the output slot with the Riemannian metric. -/
@[book_ref "dg-def-riemann-curvature"]
noncomputable def covariantRiemannCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z W : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  inner ℝ (riemannCurvature I cov X Y Z x) (W x)

/-- The sectional curvature formula at a point, with `R` the covariant curvature tensor and
`u`, `v` a linearly independent pair of tangent vectors. -/
@[book_ref "dg-def-sectional-curvature"]
noncomputable def sectionalCurvature {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u v : V) (_h : LinearIndependent ℝ ![u, v]) : ℝ :=
  R u v v u / (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)

noncomputable def polarChristoffel (r _θ : ℝ) (upper lower₁ lower₂ : Fin 2) : ℝ :=
  if upper = 0 ∧ lower₁ = 1 ∧ lower₂ = 1 then -r
  else if upper = 1 ∧ ((lower₁ = 0 ∧ lower₂ = 1) ∨ (lower₁ = 1 ∧ lower₂ = 0)) then r⁻¹
  else 0

noncomputable def partialR (f : ℝ × ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun r' : ℝ => f (r', θ)) r

noncomputable def partialTheta (f : ℝ × ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun θ' : ℝ => f (r, θ')) θ

noncomputable def polarRiemannComponent (r θ : ℝ) : ℝ :=
  partialR (fun p => polarChristoffel p.1 p.2 0 1 1) r θ -
    partialTheta (fun p => polarChristoffel p.1 p.2 0 0 1) r θ +
    ∑ m : Fin 2, (polarChristoffel r θ 0 0 m * polarChristoffel r θ m 1 1 -
      polarChristoffel r θ 0 1 m * polarChristoffel r θ m 0 1)

/-- The displayed polar-coordinate curvature component vanishes: the derivative `-1` is
cancelled by the quadratic Christoffel term `+1`. -/
@[book_ref "dg-ex-polar-flat"]
theorem polar_coordinate_curvature_component_eq_zero {r θ : ℝ} (hr : 0 < r) :
    polarRiemannComponent r θ = 0 := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  simp [polarRiemannComponent, partialR, partialTheta, polarChristoffel]
  field_simp
  ; ring

/-- The spherical scalar Jacobi profile in the constant-curvature example solves `j'' + j = 0`,
with the stated initial data and its next zero at `π`. -/
@[book_ref "dg-ex-jacobi-constant-k"]
theorem sphere_jacobi_scalar_profile :
    (∀ t : ℝ, deriv (deriv Real.sin) t + Real.sin t = 0) ∧
      Real.sin 0 = 0 ∧ deriv Real.sin 0 = 1 ∧ Real.sin Real.pi = 0 := by
  constructor
  · intro t
    simp [Real.deriv_sin, Real.deriv_cos]
  constructor <;> simp [Real.deriv_sin]

/-- The Euclidean scalar Jacobi profile solves `j'' = 0` with initial data `(0, 1)`. -/
@[book_ref "dg-ex-jacobi-constant-k"]
theorem euclidean_jacobi_scalar_profile :
    (∀ t : ℝ, deriv (deriv (fun x : ℝ => x)) t = 0) ∧
      (fun x : ℝ => x) 0 = 0 ∧ deriv (fun x : ℝ => x) 0 = 1 := by
  constructor
  · intro t
    simp [deriv_id'', deriv_const]
  constructor <;> simp [deriv_id'']

/-- The hyperbolic scalar Jacobi profile solves `j'' - j = 0` with initial data `(0, 1)`. -/
@[book_ref "dg-ex-jacobi-constant-k"]
theorem hyperbolic_jacobi_scalar_profile :
    (∀ t : ℝ, deriv (deriv Real.sinh) t - Real.sinh t = 0) ∧
      Real.sinh 0 = 0 ∧ deriv Real.sinh 0 = 1 := by
  constructor
  · intro t
    simp [Real.deriv_sinh, Real.deriv_cosh]
  constructor <;> simp [Real.deriv_sinh]

/-- The scalar profile used for the great-circle index form has zero index integral. -/
@[book_ref "dg-ex-index-form-sphere"]
theorem sphere_index_form_profile_integral :
    ∫ t in (0 : ℝ)..Real.pi, (Real.cos t) ^ 2 - (Real.sin t) ^ 2 = 0 := by
  rw [integral_cos_sq_sub_sin_sq]
  simp

/-- In Euclidean space the index-form integrand is a squared norm, hence its integral on an
oriented interval is nonnegative for every smooth endpoint-vanishing field. -/
@[book_ref "dg-ex-index-form-euclidean"]
theorem euclidean_index_form_nonnegative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (a b : ℝ) (V : ℝ → E) (_smooth : ContDiff ℝ ∞ V)
    (_hstart : V a = 0) (_hend : V b = 0) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, ‖deriv V t‖ ^ 2 := by
  exact intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)

end DifferentialGeometry.Curvature
