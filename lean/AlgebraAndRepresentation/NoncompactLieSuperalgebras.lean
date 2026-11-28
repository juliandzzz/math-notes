module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraAndRepresentation.NoncompactLieSuperalgebras


/-- The usual quadratic `sl₂` Casimir, in the normalization of the chapter. -/
def sl2Casimir {R : Type*} [Ring R] (H E F : R) : R := H * H + 2 * H + 4 * (F * E)

/-- The quadratic `sl₂` Casimir commutes with the Cartan generator under the `H,E` and `H,F` relations. -/
@[book_ref "p4-nls-lem-casimir-norms"]
theorem sl2Casimir_commutes_with_H {R : Type*} [Ring R] (H E F : R)
    (hHE : H * E = E * H + 2 * E)
    (hHF : H * F = F * H - 2 * F) :
    sl2Casimir H E F * H = H * sl2Casimir H E F := by
  have hHFE : H * (F * E) = (F * E) * H := by
    calc
      H * (F * E) = (H * F) * E := by rw [← mul_assoc]
      _ = (F * H - 2 * F) * E := by rw [hHF]
      _ = F * (H * E) - 2 * (F * E) := by noncomm_ring
      _ = F * (E * H + 2 * E) - 2 * (F * E) := by rw [hHE]
      _ = (F * E) * H := by noncomm_ring
  unfold sl2Casimir
  calc
    (H * H + 2 * H + 4 * (F * E)) * H = (H * H + 2 * H) * H + 4 * ((F * E) * H) := by noncomm_ring
    _ = (H * H + 2 * H) * H + 4 * (H * (F * E)) := by rw [← hHFE]
    _ = H * (H * H + 2 * H + 4 * (F * E)) := by noncomm_ring

/-- The quadratic `sl₂` Casimir commutes with the raising generator under the `H,E` and `E,F` relations. -/
@[book_ref "p4-nls-lem-casimir-norms"]
theorem sl2Casimir_commutes_with_E {R : Type*} [Ring R] (H E F : R)
    (hHE : H * E = E * H + 2 * E)
    (hEF : E * F = F * E + H) :
    sl2Casimir H E F * E = E * sl2Casimir H E F := by
  have hH2E : (H * H) * E = E * (H * H) + 2 * (E * H) + 2 * (H * E) := by
    calc
      (H * H) * E = H * (H * E) := by rw [← mul_assoc]
      _ = H * (E * H + 2 * E) := by rw [hHE]
      _ = (H * E) * H + 2 * (H * E) := by noncomm_ring
      _ = (E * H + 2 * E) * H + 2 * (H * E) := by rw [hHE]
      _ = E * (H * H) + 2 * (E * H) + 2 * (H * E) := by noncomm_ring
  have hEFE : E * (F * E) = (F * E) * E + H * E := by
    calc
      E * (F * E) = (E * F) * E := by rw [← mul_assoc]
      _ = (F * E + H) * E := by rw [hEF]
      _ = (F * E) * E + H * E := by noncomm_ring
  unfold sl2Casimir
  calc
    (H * H + 2 * H + 4 * (F * E)) * E = (H * H) * E + 2 * (H * E) + 4 * ((F * E) * E) := by noncomm_ring
    _ = E * (H * H) + 2 * (E * H) + 4 * (H * E) + 4 * ((F * E) * E) := by rw [hH2E]; noncomm_ring
    _ = E * (H * H) + 2 * (E * H) + 4 * ((F * E) * E + H * E) := by noncomm_ring
    _ = E * (H * H) + 2 * (E * H) + 4 * (E * (F * E)) := by rw [← hEFE]
    _ = E * (H * H + 2 * H + 4 * (F * E)) := by noncomm_ring

/-- The quadratic `sl₂` Casimir commutes with the lowering generator under the `H,F` and `E,F` relations. -/
@[book_ref "p4-nls-lem-casimir-norms"]
theorem sl2Casimir_commutes_with_F {R : Type*} [Ring R] (H E F : R)
    (hHF : H * F = F * H - 2 * F)
    (hEF : E * F = F * E + H) :
    sl2Casimir H E F * F = F * sl2Casimir H E F := by
  have hH2F : (H * H) * F = F * (H * H) - 2 * (F * H) - 2 * (H * F) := by
    calc
      (H * H) * F = H * (H * F) := by rw [← mul_assoc]
      _ = H * (F * H - 2 * F) := by rw [hHF]
      _ = (H * F) * H - 2 * (H * F) := by noncomm_ring
      _ = (F * H - 2 * F) * H - 2 * (H * F) := by rw [hHF]
      _ = F * (H * H) - 2 * (F * H) - 2 * (H * F) := by noncomm_ring
  have hFEF : (F * E) * F = (F * F) * E + F * H := by
    calc
      (F * E) * F = F * (E * F) := by rw [mul_assoc]
      _ = F * (F * E + H) := by rw [hEF]
      _ = (F * F) * E + F * H := by noncomm_ring
  unfold sl2Casimir
  calc
    (H * H + 2 * H + 4 * (F * E)) * F = (H * H) * F + 2 * (H * F) + 4 * ((F * E) * F) := by noncomm_ring
    _ = F * (H * H) - 2 * (F * H) - 2 * (H * F) + 2 * (H * F) + 4 * ((F * E) * F) := by rw [hH2F]
    _ = F * (H * H) - 2 * (F * H) + 4 * ((F * E) * F) := by noncomm_ring
    _ = F * (H * H) - 2 * (F * H) + 4 * ((F * F) * E + F * H) := by rw [hFEF]
    _ = F * (H * H) + 2 * (F * H) + 4 * ((F * F) * E) := by noncomm_ring
    _ = F * (H * H + 2 * H + 4 * (F * E)) := by noncomm_ring

noncomputable def sl2RaisingNormSq (n lambda normSq : ℝ) : ℝ := (n * (n + 2) / 4 - lambda) * normSq
noncomputable def sl2LoweringNormSq (n lambda normSq : ℝ) : ℝ := (n * (n - 2) / 4 - lambda) * normSq

/-- Positivity of a nonzero weight vector's raising-step norm forces the Casimir bound. -/
@[book_ref "p4-nls-lem-casimir-norms"]
theorem sl2_raising_norm_positivity {n lambda normSq : ℝ} (hNorm : 0 < normSq)
    (hStep : 0 ≤ sl2RaisingNormSq n lambda normSq) :
    lambda ≤ n * (n + 2) / 4 := by
  unfold sl2RaisingNormSq at hStep
  nlinarith

/-- Positivity of a nonzero weight vector's lowering-step norm forces the Casimir bound. -/
@[book_ref "p4-nls-lem-casimir-norms"]
theorem sl2_lowering_norm_positivity {n lambda normSq : ℝ} (hNorm : 0 < normSq)
    (hStep : 0 ≤ sl2LoweringNormSq n lambda normSq) :
    lambda ≤ n * (n - 2) / 4 := by
  unfold sl2LoweringNormSq at hStep
  nlinarith

/-- The lowest-weight discrete-series parameter makes the downward step null. -/
@[book_ref "p4-nls-thm-bargmann"]
theorem discreteSeries_lowest_step_is_null (k : ℝ) :
    sl2LoweringNormSq k (k * (k - 2) / 4) 1 = 0 := by
  unfold sl2LoweringNormSq
  ring

/-- The principal-series Casimir threshold makes every real-weight step nonnegative. -/
@[book_ref "p4-nls-thm-bargmann"]
theorem principalSeries_step_norm_nonnegative {n lambda normSq : ℝ} (hNorm : 0 ≤ normSq)
    (hLambda : lambda ≤ -(1 / 4 : ℝ)) :
    0 ≤ sl2RaisingNormSq n lambda normSq ∧ 0 ≤ sl2LoweringNormSq n lambda normSq := by
  constructor
  · unfold sl2RaisingNormSq
    have hCoefficient : 0 ≤ n * (n + 2) / 4 - lambda := by
      nlinarith [sq_nonneg (n + 1)]
    exact mul_nonneg hCoefficient hNorm
  · unfold sl2LoweringNormSq
    have hCoefficient : 0 ≤ n * (n - 2) / 4 - lambda := by
      nlinarith [sq_nonneg (n - 1)]
    exact mul_nonneg hCoefficient hNorm

/-- The quadratic Casimir eigenvalue on rank-`ell` symmetric traceless tensors, in expanded form. -/
def soSymmetricTracelessCasimir (d ell : ℝ) : ℝ := ell ^ 2 + (d - 2) * ell

/-- The primary conformal Casimir as the sum of dilatation and rotation contributions. -/
def dilationCasimir (d Delta : ℝ) : ℝ := Delta ^ 2 - d * Delta
def conformalPrimaryCasimir (d Delta ell : ℝ) : ℝ :=
  dilationCasimir d Delta + soSymmetricTracelessCasimir d ell

/-- The rotation contribution is the symmetric-traceless `so(d)` Casimir eigenvalue. -/
@[book_ref "p4-nls-lem-sod-casimir"]
theorem so_symmetric_traceless_casimir_eigenvalue (d ell : ℝ) :
    soSymmetricTracelessCasimir d ell = ell * (ell + d - 2) := by
  unfold soSymmetricTracelessCasimir
  ring

/-- The conformal Casimir eigenvalue on a primary of dimension `Delta` and spin `ell`. -/
@[book_ref "p4-nls-lem-sod-casimir"]
theorem conformal_primary_casimir_eigenvalue (d Delta ell : ℝ) :
    conformalPrimaryCasimir d Delta ell = Delta * (Delta - d) + ell * (ell + d - 2) := by
  unfold conformalPrimaryCasimir dilationCasimir soSymmetricTracelessCasimir
  ring

noncomputable def scalarLevelTwoNorm (d Delta : ℝ) : ℝ := 8 * d * Delta * (Delta - (d - 2) / 2)

/-- Positivity of the level-two scalar norm for a nonidentity primary gives its unitarity bound. -/
@[book_ref "p4-nls-thm-unitarity-bounds"]
theorem scalar_unitarity_bound_of_level_two_positivity {d Delta : ℝ} (hd : 0 < d)
    (hDelta : 0 < Delta) (hNorm : 0 ≤ scalarLevelTwoNorm d Delta) :
    (d - 2) / 2 ≤ Delta := by
  unfold scalarLevelTwoNorm at hNorm
  have hFactor : 0 < 8 * d * Delta := by positivity
  by_contra hBound
  have hNegative : Delta - (d - 2) / 2 < 0 := by linarith
  nlinarith

/-- Level-one divergence norm for the spin-`ell` descendant subspace. -/
def spinDivergenceLevelOneNorm (d ell Delta normSq : ℝ) : ℝ :=
  2 * (Delta - (ell + d - 2)) * normSq

/-- Positivity of a nonzero divergence descendant gives the spin unitarity bound. -/
@[book_ref "p4-nls-thm-unitarity-bounds"]
theorem spin_unitarity_bound_of_divergence_positivity {d ell Delta normSq : ℝ}
    (hNorm : 0 < normSq)
    (hDescendant : 0 ≤ spinDivergenceLevelOneNorm d ell Delta normSq) :
    ell + d - 2 ≤ Delta := by
  unfold spinDivergenceLevelOneNorm at hDescendant
  nlinarith

/-- The supercommutator in an associative algebra for homogeneous elements of degrees `p` and `q`. -/
def supercommutator {R : Type*} [Ring R] (p q : Bool) (x y : R) : R :=
  x * y - (if p && q then -1 else 1) * (y * x)

/-- The supercommutator of any `Z/2Z`-graded associative algebra satisfies super-Jacobi. -/
@[book_ref "p4-nls-def-superalg"]
theorem supercommutator_jacobi {R : Type*} [Ring R] (p q r : Bool) (x y z : R) :
    supercommutator p (q != r) x (supercommutator q r y z) =
      supercommutator (p != q) r (supercommutator p q x y) z +
        (if p && q then -1 else 1) * supercommutator q (p != r) y (supercommutator p r x z) := by
  cases p <;> cases q <;> cases r <;>
    simp [supercommutator] <;> noncomm_ring

/-- A scalar `1|1` block matrix, with its four usual matrix entries. -/
structure ScalarBlockMatrix (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving Repr

namespace ScalarBlockMatrix

/-- Block multiplication for scalar `1|1` supermatrices. -/
def mul [Semiring R] (X Y : ScalarBlockMatrix R) : ScalarBlockMatrix R where
  a := X.a * Y.a + X.b * Y.c
  b := X.a * Y.b + X.b * Y.d
  c := X.c * Y.a + X.d * Y.c
  d := X.c * Y.b + X.d * Y.d

/-- The supertrace of a `1|1` block matrix. -/
def supertrace [Sub R] (X : ScalarBlockMatrix R) : R := X.a - X.d

def Homogeneous [Zero R] (X : ScalarBlockMatrix R) (odd : Bool) : Prop :=
  if odd then X.a = 0 ∧ X.d = 0 else X.b = 0 ∧ X.c = 0

def scale [Mul R] (r : R) (X : ScalarBlockMatrix R) : ScalarBlockMatrix R where
  a := r * X.a
  b := r * X.b
  c := r * X.c
  d := r * X.d

def sub [Sub R] (X Y : ScalarBlockMatrix R) : ScalarBlockMatrix R where
  a := X.a - Y.a
  b := X.b - Y.b
  c := X.c - Y.c
  d := X.d - Y.d

/-- The graded commutator of homogeneous block matrices. -/
def superBracket [Ring R] (p q : Bool) (X Y : ScalarBlockMatrix R) : ScalarBlockMatrix R :=
  sub (mul X Y) (scale (if p && q then -1 else 1) (mul Y X))

/-- The block-matrix supertrace of a homogeneous supercommutator vanishes. -/
@[book_ref "p4-nls-prop-str-ber"]
theorem supertrace_superBracket_eq_zero {R : Type*} [CommRing R] (p q : Bool)
    (X Y : ScalarBlockMatrix R) (hX : Homogeneous X p) (hY : Homogeneous Y q) :
    supertrace (superBracket p q X Y) = 0 := by
  cases p <;> cases q <;>
    simp_all [Homogeneous, supertrace, superBracket, scale, sub, mul] <;> ring

noncomputable def berezinian (X : ScalarBlockMatrix ℝ) : ℝ :=
  (X.a - X.b * X.d⁻¹ * X.c) / X.d



/-- The scalar Schur-complement Berezinian expands as the determinant quotient. -/
@[book_ref "p4-nls-prop-str-ber"]
theorem berezinian_schur_complement_identity (X : ScalarBlockMatrix ℝ) (hd : X.d ≠ 0) :
    berezinian X = (X.a * X.d - X.b * X.c) / X.d ^ 2 := by
  unfold berezinian
  field_simp [hd]

@[book_ref "p4-nls-prop-str-ber"]
theorem berezinian_upper_triangular (X : ScalarBlockMatrix ℝ) (hc : X.c = 0) :
    berezinian X = X.a / X.d := by
  unfold berezinian
  rw [hc]
  simp

@[book_ref "p4-nls-prop-str-ber"]
theorem berezinian_lower_triangular (X : ScalarBlockMatrix ℝ) (hb : X.b = 0) :
    berezinian X = X.a / X.d := by
  unfold berezinian
  rw [hb]
  simp

/-- Berezinian multiplicativity for upper-triangular scalar supermatrices. -/
@[book_ref "p4-nls-prop-str-ber"]
theorem berezinian_upper_mul (X Y : ScalarBlockMatrix ℝ)
    (hX : X.c = 0) (hY : Y.c = 0) (hdX : X.d ≠ 0) (hdY : Y.d ≠ 0) :
    berezinian (mul X Y) = berezinian X * berezinian Y := by
  have hProductLower : (mul X Y).c = 0 := by simp [mul, hX, hY]
  have hProductDiagonal : (mul X Y).d ≠ 0 := by
    change X.c * Y.b + X.d * Y.d ≠ 0
    rw [hX]
    simpa using mul_ne_zero hdX hdY
  rw [berezinian_upper_triangular _ hProductLower,
    berezinian_upper_triangular _ hX, berezinian_upper_triangular _ hY]
  calc
    (mul X Y).a / (mul X Y).d = (X.a * Y.a) / (X.d * Y.d) := by simp [mul, hX, hY]
    _ = (X.a / X.d) * (Y.a / Y.d) := by field_simp [hdX, hdY]

/-- Berezinian multiplicativity for lower-triangular scalar supermatrices. -/
@[book_ref "p4-nls-prop-str-ber"]
theorem berezinian_lower_mul (X Y : ScalarBlockMatrix ℝ)
    (hX : X.b = 0) (hY : Y.b = 0) (hdX : X.d ≠ 0) (hdY : Y.d ≠ 0) :
    berezinian (mul X Y) = berezinian X * berezinian Y := by
  have hProductUpper : (mul X Y).b = 0 := by simp [mul, hX, hY]
  have hProductDiagonal : (mul X Y).d ≠ 0 := by
    change X.c * Y.b + X.d * Y.d ≠ 0
    rw [hY]
    simpa using mul_ne_zero hdX hdY
  rw [berezinian_lower_triangular _ hProductUpper,
    berezinian_lower_triangular _ hX, berezinian_lower_triangular _ hY]
  calc
    (mul X Y).a / (mul X Y).d = (X.a * Y.a) / (X.d * Y.d) := by simp [mul, hX, hY]
    _ = (X.a / X.d) * (Y.a / Y.d) := by field_simp [hdX, hdY]

/-- The special-linear condition for `sl(n|n)`, expressed through equal diagonal traces. -/
def isSLnnSupertraceZero (traceEven traceOdd : ℝ) : Prop := traceEven = traceOdd

/-- The defining supertrace of every `sl(n|n)` element vanishes. -/
@[book_ref "p4-nls-def-basic-classical"]
theorem sl_nn_supertrace_vanishes {traceEven traceOdd : ℝ}
    (h : isSLnnSupertraceZero traceEven traceOdd) : traceEven - traceOdd = 0 := by
  unfold isSLnnSupertraceZero at h
  linarith

/-- The standard super-Killing coefficient is the superdimension of the defining module. -/
def superKillingValue (m n : ℕ) (pairing : ℝ) : ℝ := 2 * ((m : ℝ) - n) * pairing

/-- The super-Killing form of `sl(n|n)` vanishes because its defining superdimension is zero. -/
@[book_ref "p4-nls-thm-kac-class"]
theorem sl_nn_superKilling_vanishes (n : ℕ) (pairing : ℝ) : superKillingValue n n pairing = 0 := by
  simp [superKillingValue]

end ScalarBlockMatrix

end AlgebraAndRepresentation.NoncompactLieSuperalgebras