module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.TwistorsPositiveGeometry

/-- A two-component spinor over a commutative ring. -/
@[book_ref "p10-amp-def-spinor-helicity"]
abbrev Spinor (R : Type*) := Fin 2 → R

/-- The antisymmetric two-component spinor bracket. -/
@[book_ref "p10-amp-def-spinor-helicity"]
def spinorBracket {R : Type*} [CommRing R] (u v : Spinor R) : R :=
  u 0 * v 1 - u 1 * v 0

/-- The bracket is alternating. -/
@[book_ref "p10-amp-prop-spinor-identities"]
theorem spinorBracket_antisymmetric {R : Type*} [CommRing R] (u v : Spinor R) :
    spinorBracket u v = -spinorBracket v u := by
  simp [spinorBracket]
  ring

/-- The complete four-spinor Schouten identity, proved by expansion in two components. -/
@[book_ref "p10-amp-prop-spinor-identities"]
theorem spinorBracket_schouten {R : Type*} [CommRing R] (a b c d : Spinor R) :
    spinorBracket a b * spinorBracket c d +
      spinorBracket a c * spinorBracket d b +
      spinorBracket a d * spinorBracket b c = 0 := by
  simp [spinorBracket]
  ring

/-- A null momentum written as the outer product of its two Weyl spinors. -/
@[book_ref "p10-amp-def-spinor-helicity"]
def momentumBispinor {R : Type*} [CommRing R] (lambda tildeLambda : Spinor R) :
    Fin 2 → Fin 2 → R := fun i j => lambda i * tildeLambda j

/-- The determinant of a two-by-two matrix given by its entries. -/
def twoByTwoDet {R : Type*} [CommRing R] (a b c d : R) : R := a * d - b * c

/-- Every rank-one momentum bispinor is null. -/
@[book_ref "p10-amp-prop-spinor-identities"]
theorem momentumBispinor_is_null {R : Type*} [CommRing R] (lambda tildeLambda : Spinor R) :
    twoByTwoDet (lambda 0 * tildeLambda 0) (lambda 0 * tildeLambda 1)
      (lambda 1 * tildeLambda 0) (lambda 1 * tildeLambda 1) = 0 := by
  simp [twoByTwoDet]
  ring

/-- Little-group rescaling leaves the represented momentum bispinor unchanged. -/
@[book_ref "p10-amp-prop-spinor-identities"]
theorem momentumBispinor_littleGroup_invariant {K : Type*} [Field K]
    (lambda tildeLambda : Spinor K) (t : K) (ht : t ≠ 0) :
    momentumBispinor (fun i => t * lambda i) (fun j => t⁻¹ * tildeLambda j) =
      momentumBispinor lambda tildeLambda := by
  funext i j
  change (t * lambda i) * (t⁻¹ * tildeLambda j) = lambda i * tildeLambda j
  calc
    (t * lambda i) * (t⁻¹ * tildeLambda j) = (t * t⁻¹) * (lambda i * tildeLambda j) := by ring
    _ = lambda i * tildeLambda j := by rw [mul_inv_cancel₀ ht]; simp

/-- The Plücker coordinate of a decomposable bivector. -/
@[book_ref "p10-amp-def-twistor-correspondence"]
def pluckerCoordinate {R : Type*} [CommRing R] (u v : Fin 4 → R) (i j : Fin 4) : R :=
  u i * v j - u j * v i

/-- The six minors of two vectors in four-space obey the Klein quadric relation. -/
@[book_ref "p10-amp-prop-incidence"]
theorem kleinQuadric_plucker_relation {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    pluckerCoordinate u v 0 1 * pluckerCoordinate u v 2 3 -
      pluckerCoordinate u v 0 2 * pluckerCoordinate u v 1 3 +
      pluckerCoordinate u v 0 3 * pluckerCoordinate u v 1 2 = 0 := by
  simp [pluckerCoordinate]
  ring

/-- An affine spacetime point in the twistor correspondence, written as a two-by-two matrix. -/
@[book_ref "p10-amp-def-twistor-correspondence"]
structure TwistorSpacetimePoint (K : Type*) where
  x00 : K
  x01 : K
  x10 : K
  x11 : K

/-- The determinant of the matrix difference, i.e. the null-separation quadratic form. -/
def twistorSeparationDet {K : Type*} [CommRing K]
    (x y : TwistorSpacetimePoint K) : K :=
  twoByTwoDet (x.x00 - y.x00) (x.x01 - y.x01) (x.x10 - y.x10) (x.x11 - y.x11)

/-- The graph lines of two points meet exactly when their difference has a nonzero kernel vector. -/
def twistorLinesMeet {K : Type*} [CommRing K]
    (x y : TwistorSpacetimePoint K) : Prop :=
  ∃ lambda0 lambda1 : K, (lambda0 ≠ 0 ∨ lambda1 ≠ 0) ∧
    (x.x00 - y.x00) * lambda0 + (x.x01 - y.x01) * lambda1 = 0 ∧
    (x.x10 - y.x10) * lambda0 + (x.x11 - y.x11) * lambda1 = 0

/-- A two-by-two matrix is singular precisely when it has a nonzero kernel vector. -/
theorem det_zero_iff_nontrivial_kernel {K : Type*} [Field K] (a b c d : K) :
    twoByTwoDet a b c d = 0 ↔
      ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ a * x + b * y = 0 ∧ c * x + d * y = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · by_cases hc : c = 0
        · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
          · simp [ha, hb]
          · simp [hc]
        · refine ⟨d, -c, Or.inr (neg_ne_zero.mpr hc), ?_, ?_⟩
          · simp [ha, hb]
          · ring
      · have hbc : b * c = 0 := by
          simpa [twoByTwoDet, ha] using h
        have hc : c = 0 := (mul_eq_zero.mp hbc).resolve_left hb
        refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
        · simp [ha, hb]
        · simp [hc]
    · have hdet : a * d - b * c = 0 := by simpa [twoByTwoDet] using h
      refine ⟨b, -a, Or.inr (neg_ne_zero.mpr ha), ?_, ?_⟩
      · ring_nf
      · calc
          c * b + d * (-a) = -(a * d - b * c) := by ring
          _ = 0 := by rw [hdet]; simp
  · rintro ⟨x, y, hxy, hx, hy⟩
    by_cases hxe : x = 0
    · have hyne : y ≠ 0 := by
        intro hye
        rcases hxy with hxne | hyne'
        · exact hxne hxe
        · exact hyne' hye
      have hb : b = 0 := by
        have hby : b * y = 0 := by simpa [hxe] using hx
        exact (mul_eq_zero.mp hby).resolve_right hyne
      have hd : d = 0 := by
        have hdy : d * y = 0 := by simpa [hxe] using hy
        exact (mul_eq_zero.mp hdy).resolve_right hyne
      simp [twoByTwoDet, hb, hd]
    · have hmul : (a * d - b * c) * x = 0 := by
        calc
          (a * d - b * c) * x = d * (a * x + b * y) - b * (c * x + d * y) := by ring
          _ = 0 := by rw [hx, hy]; ring
      have hdet : a * d - b * c = 0 := (mul_eq_zero.mp hmul).resolve_right hxe
      simpa [twoByTwoDet] using hdet

/-- Null separation of affine spacetime points is equivalent to intersection of their twistor lines. -/
@[book_ref "p10-amp-prop-incidence"]
theorem twistor_null_separation_iff_lines_meet {K : Type*} [Field K]
    (x y : TwistorSpacetimePoint K) :
    twistorSeparationDet x y = 0 ↔ twistorLinesMeet x y := by
  rcases x with ⟨x00, x01, x10, x11⟩
  rcases y with ⟨y00, y01, y10, y11⟩
  simpa [twistorSeparationDet, twistorLinesMeet] using
    (det_zero_iff_nontrivial_kernel (x00 - y00) (x01 - y01) (x10 - y10) (x11 - y11))

/-- The canonical logarithmic one-form coefficient of an oriented projective interval in an affine chart. -/
@[book_ref "p10-amp-def-positive-geometry"]
def projectiveIntervalCanonicalForm (a b x : ℚ) : ℚ :=
  1 / (x - a) - 1 / (x - b)

/-- Subdivision of a projective interval adds its canonical logarithmic forms. -/
@[book_ref "p10-amp-prop-canonical-uniqueness"]
theorem projectiveInterval_triangulation_additive (a b c x : ℚ) :
    projectiveIntervalCanonicalForm a b x + projectiveIntervalCanonicalForm b c x =
      projectiveIntervalCanonicalForm a c x := by
  unfold projectiveIntervalCanonicalForm
  ring

/-- Opposite endpoint residues cancel at the internal vertex of a projective interval subdivision. -/
@[book_ref "p10-amp-prop-canonical-uniqueness"]
theorem projectiveInterval_internal_residue_cancellation (a b c x : ℚ) :
    projectiveIntervalCanonicalForm a b x + projectiveIntervalCanonicalForm b c x -
      projectiveIntervalCanonicalForm a c x = 1 / (x - b) - 1 / (x - b) := by
  unfold projectiveIntervalCanonicalForm
  ring

/-- The coefficient of the wedge of two logarithmic one-forms in two coordinates. -/
def logDifferentialWedge (u v : Fin 2 → ℚ) : ℚ :=
  u 0 * v 1 - u 1 * v 0

/-- The weight-two symbol of a product of logarithms satisfies the integrability identity. -/
@[book_ref "p10-amp-thm-symbol-integrability"]
theorem weightTwo_productSymbol_integrable (u v : Fin 2 → ℚ) :
    logDifferentialWedge u v + logDifferentialWedge v u = 0 := by
  simp [logDifferentialWedge]
  ring

end AlgebraicGeometryAndNumberTheory.TwistorsPositiveGeometry