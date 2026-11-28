module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.ProjectiveSchemes

universe u

open Module

/-- Classical projective `n`-space over a field, represented by nonzero vectors modulo nonzero scaling. -/
@[book_ref "ag-c8-def-projective-space"]
abbrev ProjectiveSpace (k : Type u) [Field k] (n : ℕ) :=
  Projectivization k (Fin (n + 1) → k)

/-- The projective point represented by a specified nonzero homogeneous coordinate vector. -/
@[book_ref "ag-c8-def-projective-space"]
def projectivePoint {k : Type u} [Field k] {n : ℕ} (x : Fin (n + 1) → k) (hx : x ≠ 0) :
    ProjectiveSpace k n := Projectivization.mk k x hx

/-- Equality of projective points is exactly equality up to a nonzero common scalar. -/
@[book_ref "ag-c8-def-projective-space"]
theorem projectivePoint_eq_iff {k : Type u} [Field k] {n : ℕ}
    (p q : ProjectiveSpace k n) :
    p = q ↔ ∃ a : k, a ≠ 0 ∧ a • q.rep = p.rep := by
  constructor
  · intro hpq
    have hmk : Projectivization.mk k p.rep p.rep_nonzero =
        Projectivization.mk k q.rep q.rep_nonzero := by
      rw [Projectivization.mk_rep, Projectivization.mk_rep]
      exact hpq
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨a, h⟩ := hmk
    refine ⟨a, ?_, h⟩
    intro ha
    have hzero : (0 : Fin (n + 1) → k) = p.rep := by simpa [ha] using h
    exact p.rep_nonzero hzero.symm
  · rintro ⟨a, ha, h⟩
    have hmk : Projectivization.mk k p.rep p.rep_nonzero =
        Projectivization.mk k q.rep q.rep_nonzero := by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨a, h⟩
    calc
      p = Projectivization.mk k p.rep p.rep_nonzero := (Projectivization.mk_rep p).symm
      _ = Projectivization.mk k q.rep q.rep_nonzero := hmk
      _ = q := Projectivization.mk_rep q

/-- Projective points are equivalent to one-dimensional linear subspaces. -/
@[book_ref "ag-c8-def-projective-space"]
noncomputable def projectiveSpaceSubmoduleEquiv {k : Type u} [Field k] (n : ℕ) :
    ProjectiveSpace k n ≃ {H : Submodule k (Fin (n + 1) → k) // finrank k H = 1} :=
  Projectivization.equivSubmodule k (Fin (n + 1) → k)

/-- A nonzero scalar multiple represents the same projective point. -/
@[book_ref "ag-c8-ex-points"]
theorem scalar_multiples_same_point {k : Type u} [Field k] {n : ℕ}
    (x : Fin (n + 1) → k) (hx : x ≠ 0) (a : k) (ha : a ≠ 0) :
    projectivePoint (a • x) (by simpa [ha] using hx) = projectivePoint x hx := by
  apply (Projectivization.mk_eq_mk_iff' k (a • x) x _ _).2
  exact ⟨a, by simp⟩

/-- The projective line over `𝔽₂` has exactly three classical points. -/
@[book_ref "ag-c8-ex-points"]
theorem projectiveLine_f2_card : Nat.card (ProjectiveSpace (ZMod 2) 1) = 3 := by
  have hdim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp
  rw [Projectivization.card_of_finrank_two (ZMod 2) (Fin 2 → ZMod 2) hdim]
  norm_num

/-- The standard affine chart where the `i`th homogeneous coordinate is nonzero. -/
@[book_ref "ag-c8-def-charts"]
def standardChart {k : Type u} [Field k] (n : ℕ) (i : Fin (n + 1)) :
    Set (ProjectiveSpace k n) := {p | p.rep i ≠ 0}

/-- Each standard chart has a representative normalized to have coordinate `1` at its index. -/
@[book_ref "ag-c8-def-charts"]
theorem standardChart_normalized_rep {k : Type u} [Field k] {n : ℕ}
    (p : ProjectiveSpace k n) (i : Fin (n + 1)) (hi : p.rep i ≠ 0) :
    ∃ x : Fin (n + 1) → k, ∃ (hx : x ≠ 0), x i = 1 ∧ Projectivization.mk k x hx = p := by
  let x : Fin (n + 1) → k := (p.rep i)⁻¹ • p.rep
  have hxi : x i = 1 := by simp [x, hi]
  have hx : x ≠ 0 := by
    intro hzero
    have hzeroi : x i = 0 := by simp [hzero]
    exact one_ne_zero (hxi.symm.trans hzeroi)
  refine ⟨x, hx, hxi, ?_⟩
  calc
    Projectivization.mk k x hx = projectivePoint x hx := rfl
    _ = projectivePoint p.rep p.rep_nonzero :=
      scalar_multiples_same_point p.rep p.rep_nonzero ((p.rep i)⁻¹) (inv_ne_zero hi)
    _ = p := Projectivization.mk_rep p

/-- The standard charts cover projective space. -/
@[book_ref "ag-c8-def-charts"]
theorem standardChart_cover {k : Type u} [Field k] (n : ℕ) :
    (⋃ i : Fin (n + 1), standardChart (k := k) n i) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, standardChart, Set.mem_ofPred_eq, Set.mem_univ]
  constructor
  · intro _
    trivial
  · intro _
    by_contra h
    push Not at h
    apply p.rep_nonzero
    funext i
    exact h i

/-- The `j`th affine coordinate in the `i`th standard chart is the ratio `x_j / x_i`. -/
@[book_ref "ag-c8-def-charts"]
noncomputable def chartCoordinate {k : Type u} [Field k] {n : ℕ}
    (p : ProjectiveSpace k n) (i j : Fin (n + 1)) : k := p.rep j / p.rep i

/-- Chart transitions are given by dividing the old coordinate ratios by the old `j`th ratio. -/
@[book_ref "ag-c8-def-charts"]
theorem chartCoordinate_transition {k : Type u} [Field k] {n : ℕ}
    (p : ProjectiveSpace k n) (i j l : Fin (n + 1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    chartCoordinate p j l = chartCoordinate p i l / chartCoordinate p i j := by
  simp only [chartCoordinate]
  field_simp [hi, hj]

/-- The projective line in `P²` cut out by the third homogeneous coordinate. -/
@[book_ref "ag-c8-ex-line"]
def projectiveLineZ0 {k : Type u} [Field k] : Set (ProjectiveSpace k 2) :=
  {p | p.rep 2 = 0}

/-- The two standard affine charts cover the line `X₂ = 0`. -/
@[book_ref "ag-c8-ex-line"]
theorem projectiveLineZ0_twoCharts_cover {k : Type u} [Field k]
    (p : ProjectiveSpace k 2) (hp : p ∈ projectiveLineZ0 (k := k)) :
    p ∈ standardChart (k := k) 2 0 ∨ p ∈ standardChart (k := k) 2 1 := by
  change p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0
  have hpz : p.rep 2 = 0 := hp
  by_cases h0 : p.rep 0 ≠ 0
  · exact Or.inl h0
  · by_cases h1 : p.rep 1 ≠ 0
    · exact Or.inr h1
    · have h00 : p.rep 0 = 0 := by
        by_contra hne
        exact h0 hne
      have h11 : p.rep 1 = 0 := by
        by_contra hne
        exact h1 hne
      have hzero : p.rep = 0 := by
        funext i
        fin_cases i <;> simp [h00, h11, hpz]
      exact False.elim (p.rep_nonzero hzero)


/-- The overlap transition for the two affine charts of `P¹` is `s = 1/t`. -/
@[book_ref "ag-c8-ex-projective-line"]
theorem projective_line_transition {k : Type u} [Field k]
    (p : ProjectiveSpace k 1) (_h0 : p.rep 0 ≠ 0) (_h1 : p.rep 1 ≠ 0) :
    chartCoordinate p 1 0 = 1 / chartCoordinate p 0 1 := by
  simp [chartCoordinate]

/-- On the `U₁ ∩ U₀` overlap in `P²`, the standard chart coordinates transform by division. -/
@[book_ref "ag-c8-ex-foundational"]
theorem foundational_chart_transition {k : Type u} [Field k]
    (p : ProjectiveSpace k 2) (h0 : p.rep 0 ≠ 0) (h1 : p.rep 1 ≠ 0) :
    chartCoordinate p 0 1 = 1 / chartCoordinate p 1 0 ∧
      chartCoordinate p 0 2 = chartCoordinate p 1 2 / chartCoordinate p 1 0 := by
  constructor
  · have ht := chartCoordinate_transition p 1 0 1 h1 h0
    simp [chartCoordinate]
  · exact chartCoordinate_transition p 1 0 2 h1 h0

/-- The subset `X₂ = 0` has the same reciprocal transition on its two standard opens. -/
@[book_ref "ag-c8-ex-line"]
theorem projective_line_in_P2_transition {k : Type u} [Field k]
    (p : ProjectiveSpace k 2) (_hline : p.rep 2 = 0)
    (_h0 : p.rep 0 ≠ 0) (_h1 : p.rep 1 ≠ 0) :
    chartCoordinate p 1 0 = 1 / chartCoordinate p 0 1 := by
  simp [chartCoordinate]

/-- Solving both homogenized equations for distinct parallel affine lines forces their common point to infinity. -/
@[book_ref "ag-c8-ex-parallel-lines"]
theorem parallel_line_coordinate_solution {k : Type u} [Field k]
    (m b₁ b₂ x y z : k) (hb : b₁ ≠ b₂)
    (h₁ : y = m * x + b₁ * z) (h₂ : y = m * x + b₂ * z) :
    z = 0 ∧ y = m * x := by
  have hz : (b₁ - b₂) * z = 0 := by
    calc
      (b₁ - b₂) * z = (m * x + b₁ * z) - (m * x + b₂ * z) := by ring
      _ = y - y := by rw [← h₁, ← h₂]
      _ = 0 := sub_self y
  have hdiff : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
  have hz0 : z = 0 := (mul_eq_zero.mp hz).resolve_left hdiff
  refine ⟨hz0, ?_⟩
  rw [h₁, hz0]
  ring

/-- The displayed conic coordinates all rescale by the same square. -/
@[book_ref "ag-c8-thm-conic"]
theorem conic_coordinates_scale {k : Type u} [Field k] (a s t : k) :
    (a * s) ^ 2 = a ^ 2 * s ^ 2 ∧
      (a * s) * (a * t) = a ^ 2 * (s * t) ∧
      (a * t) ^ 2 = a ^ 2 * t ^ 2 := by
  constructor <;> [ring; constructor <;> ring]

/-- The equation `X₀² + X₁X₂ = 0` is unchanged as a vanishing condition under common nonzero scaling. -/
@[book_ref "ag-c8-ex-homogeneous"]
theorem homogeneous_quad_scale {k : Type u} [Field k] (a x₀ x₁ x₂ : k) (ha : a ≠ 0) :
    (a * x₀) ^ 2 + (a * x₁) * (a * x₂) = 0 ↔ x₀ ^ 2 + x₁ * x₂ = 0 := by
  have hscale : (a * x₀) ^ 2 + (a * x₁) * (a * x₂) =
      a ^ 2 * (x₀ ^ 2 + x₁ * x₂) := by ring
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  constructor
  · intro h
    rw [hscale] at h
    exact (mul_eq_zero.mp h).resolve_left ha2
  · intro h
    rw [hscale, h]
    simp

/-- The common zeros of the two extremal conic coordinates are only the zero vector. -/
@[book_ref "ag-c8-ex-base-locus"]
theorem conic_base_locus_raw {k : Type u} [Field k] (s t : k) :
    s ^ 2 = 0 ∧ t ^ 2 = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · rintro ⟨hs, ht⟩
    constructor
    · have hs' : s * s = 0 := by simpa [pow_two] using hs
      rcases mul_eq_zero.mp hs' with h | h <;> assumption
    · have ht' : t * t = 0 := by simpa [pow_two] using ht
      rcases mul_eq_zero.mp ht' with h | h <;> assumption
  · rintro ⟨rfl, rfl⟩
    simp

/-- The formula `[x:y] ↦ [x²:xy]` has its common zero condition exactly at `x = 0`. -/
@[book_ref "ag-c8-ex-base-locus"]
theorem removable_base_locus_raw {k : Type u} [Field k] (x y : k) :
    x ^ 2 = 0 ∧ x * y = 0 ↔ x = 0 := by
  constructor
  · rintro ⟨hx, _⟩
    have hx' : x * x = 0 := by simpa [pow_two] using hx
    rcases mul_eq_zero.mp hx' with h | h <;> assumption
  · rintro rfl
    simp

/-- On the overlap `XZ ≠ 0` of the conic, the two inverse coordinate pairs differ by the scalar `Y/X`. -/
@[book_ref "ag-c8-ex-conic"]
theorem conic_inverse_overlap_scalars {k : Type u} [Field k]
    (X Y Z : k) (hX : X ≠ 0) (_hZ : Z ≠ 0) (hXZ : X * Z = Y ^ 2) :
    (Y / X) * X = Y ∧ (Y / X) * Y = Z := by
  constructor
  · field_simp [hX]
  · field_simp [hX]
    rw [pow_two]
    simpa [pow_two] using hXZ.symm

/-- A monomial of degree `d` rescales by `a^d`, while one of degree `e` rescales by `a^e`. -/
@[book_ref "ag-c8-rem-domain"]
theorem distinct_degree_monomial_scaling {k : Type u} [CommSemiring k]
    (a s t : k) (d e : ℕ) :
    (a * s) ^ d = a ^ d * s ^ d ∧ (a * t) ^ e = a ^ e * t ^ e := by
  simp only [mul_pow]
  trivial

/-- For the exercise's tuple `(xz, yz, z²)`, the common zero condition is exactly `z = 0`. -/
@[book_ref "ag-c8-exer-base-locus"]
theorem exercise_base_locus_raw {k : Type u} [Field k] (x y z : k) :
    x * z = 0 ∧ y * z = 0 ∧ z ^ 2 = 0 ↔ z = 0 := by
  constructor
  · rintro ⟨_, _, hz⟩
    have hz' : z * z = 0 := by simpa [pow_two] using hz
    rcases mul_eq_zero.mp hz' with h | h <;> assumption
  · rintro rfl
    simp

/-- In `P²`, the exercise's common zero condition is exactly the line `X₂ = 0`. -/
@[book_ref "ag-c8-exer-base-locus"]
theorem exercise_base_locus_projective {k : Type u} [Field k] (p : ProjectiveSpace k 2) :
    p.rep 0 * p.rep 2 = 0 ∧ p.rep 1 * p.rep 2 = 0 ∧ (p.rep 2) ^ 2 = 0 ↔ p.rep 2 = 0 := by
  exact exercise_base_locus_raw (p.rep 0) (p.rep 1) (p.rep 2)

/-- The projective formula `(XZ, YZ, Z²)` is defined precisely on the chart `U₂`. -/
@[book_ref "ag-c8-exer-base-locus"]
theorem exercise_base_locus_domain {k : Type u} [Field k] (p : ProjectiveSpace k 2) :
    ¬ (p.rep 0 * p.rep 2 = 0 ∧ p.rep 1 * p.rep 2 = 0 ∧ (p.rep 2) ^ 2 = 0) ↔
      p ∈ standardChart (k := k) 2 2 := by
  rw [exercise_base_locus_projective]
  simp [standardChart]


/-- A multivariate polynomial is homogeneous of degree `d` when each occurring monomial has total degree `d`. -/
@[book_ref "ag-c8-def-equations"]
def IsHomogeneousOfDegree {k : Type u} [Field k] {n : ℕ}
    (d : ℕ) (f : MvPolynomial (Fin (n + 1)) k) : Prop :=
  ∀ m ∈ f.support, m.sum (fun _ e => e) = d

/-- Homogeneity with some common total degree. -/
@[book_ref "ag-c8-def-equations"]
def IsHomogeneousPolynomial {k : Type u} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) : Prop :=
  ∃ d, IsHomogeneousOfDegree d f

/-- The common zero locus of homogeneous equations on classical projective points.
The quantification over all representatives makes the definition independent of a chosen representative. -/
@[book_ref "ag-c8-def-equations"]
def projectiveZeroLocus {k : Type u} [Field k] {n : ℕ}
    (equations : Set (MvPolynomial (Fin (n + 1)) k)) : Set (ProjectiveSpace k n) :=
  {p | ∀ f ∈ equations, ∀ x (hx : x ≠ 0), Projectivization.mk k x hx = p → MvPolynomial.eval x f = 0}

/-- A projective algebraic set is a common zero locus of homogeneous polynomials. -/
@[book_ref "ag-c8-def-equations"]
def IsProjectiveAlgebraicSet {k : Type u} [Field k] {n : ℕ}
    (X : Set (ProjectiveSpace k n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin (n + 1)) k),
    (∀ f ∈ equations, IsHomogeneousPolynomial f) ∧ projectiveZeroLocus equations = X

/-- The ideal generated by homogeneous polynomials vanishing on every point of `X`. -/
@[book_ref "ag-c8-def-equations"]
noncomputable def homogeneousVanishingIdeal {k : Type u} [Field k] {n : ℕ}
    (X : Set (ProjectiveSpace k n)) : Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span {f | IsHomogeneousPolynomial f ∧
    ∀ p ∈ X, ∀ x (hx : x ≠ 0), Projectivization.mk k x hx = p → MvPolynomial.eval x f = 0}

/-- The homogeneous coordinate ring is the polynomial ring modulo the homogeneous vanishing ideal. -/
@[book_ref "ag-c8-def-equations"]
abbrev homogeneousCoordinateRing {k : Type u} [Field k] {n : ℕ}
    (X : Set (ProjectiveSpace k n)) :=
  MvPolynomial (Fin (n + 1)) k ⧸ homogeneousVanishingIdeal X

/-- A tuple of homogeneous polynomials with one common degree, as used for projective formulas. -/
@[book_ref "ag-c8-def-polynomial-map"]
structure HomogeneousPolynomialTuple {k : Type u} [Field k] (n m : ℕ) where
  degree : ℕ
  coordinate : Fin (m + 1) → MvPolynomial (Fin (n + 1)) k
  homogeneous : ∀ i, IsHomogeneousOfDegree degree (coordinate i)

/-- The base locus of a homogeneous polynomial tuple on a projective subset. -/
@[book_ref "ag-c8-def-polynomial-map"]
def projectiveBaseLocus {k : Type u} [Field k] {n m : ℕ}
    (X : Set (ProjectiveSpace k n)) (F : HomogeneousPolynomialTuple (k := k) n m) : Set (ProjectiveSpace k n) :=
  {p | p ∈ X ∧ ∀ i x (hx : x ≠ 0), Projectivization.mk k x hx = p →
    MvPolynomial.eval x (F.coordinate i) = 0}

end AlgebraicGeometryAndNumberTheory.ProjectiveSchemes
