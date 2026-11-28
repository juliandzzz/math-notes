module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.FurtherGeometricStructures

/-- Coordinates on the cotangent bundle of `ℝ^n`: the first component is the base point `q`, and the second is the covector with coordinate coefficients `p_i`. -/
abbrev CotangentCoordinates (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The tautological one-form on `T* ℝ^n`, evaluated in cotangent coordinates. -/
@[book_ref "dg-extC-ex-cotangent"]
def tautologicalOneFormInCoordinates {n : ℕ} (x v : CotangentCoordinates n) : ℝ :=
  ∑ i : Fin n, x.2 i * v.1 i

/-- The pointwise canonical symplectic pairing in cotangent coordinates. -/
def canonicalSymplecticPairing {n : ℕ} (v w : CotangentCoordinates n) : ℝ :=
  ∑ i : Fin n, (v.1 i * w.2 i - v.2 i * w.1 i)

/-- The canonical two-form on `T* ℝ^n` in cotangent coordinates. -/
@[book_ref "dg-extC-ex-cotangent"]
def canonicalSymplecticFormInCoordinates {n : ℕ} (_x : CotangentCoordinates n)
    (v w : CotangentCoordinates n) : ℝ := canonicalSymplecticPairing v w

/-- The canonical pairing is alternating, as required of a two-form. -/
theorem canonicalSymplecticPairing_self (n : ℕ) (v : CotangentCoordinates n) :
    canonicalSymplecticPairing v v = 0 := by
  simp [canonicalSymplecticPairing, mul_comm]

/-- The canonical pairing is additive in its first tangent vector. -/
theorem canonicalSymplecticPairing_add_left (n : ℕ) (u v w : CotangentCoordinates n) :
    canonicalSymplecticPairing (u + v) w =
      canonicalSymplecticPairing u w + canonicalSymplecticPairing v w := by
  change
    (∑ i : Fin n, ((u.1 i + v.1 i) * w.2 i - (u.2 i + v.2 i) * w.1 i)) =
      (∑ i : Fin n, (u.1 i * w.2 i - u.2 i * w.1 i)) +
        (∑ i : Fin n, (v.1 i * w.2 i - v.2 i * w.1 i))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Swapping the arguments of the canonical pairing changes its sign. -/
theorem canonicalSymplecticPairing_swap (n : ℕ) (v w : CotangentCoordinates n) :
    canonicalSymplecticPairing v w = -canonicalSymplecticPairing w v := by
  simp only [canonicalSymplecticPairing]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- In each cotangent fiber, the canonical form is nondegenerate. -/
@[book_ref "dg-extC-ex-cotangent"]
theorem canonicalSymplecticFormInCoordinates_nondegenerate (n : ℕ)
    (x v : CotangentCoordinates n)
    (h : ∀ w, canonicalSymplecticFormInCoordinates x v w = 0) : v = 0 := by
  have hq : v.1 = 0 := by
    funext i
    have hi := h (0, Pi.single i (1 : ℝ))
    simpa [canonicalSymplecticFormInCoordinates, canonicalSymplecticPairing,
      Pi.single_apply, Finset.sum_ite_eq'] using hi
  have hp : v.2 = 0 := by
    funext i
    have hi := h (Pi.single i (1 : ℝ), 0)
    simpa [canonicalSymplecticFormInCoordinates, canonicalSymplecticPairing,
      Pi.single_apply, Finset.sum_ite_eq'] using hi
  exact Prod.ext hq hp

/-- The exercise's kernel criterion is the nondegeneracy of the canonical cotangent form. -/
@[book_ref "dg-extC-exercise-symplectic"]
theorem exercise_canonical_form_nondegenerate (n : ℕ)
    (x v : CotangentCoordinates n)
    (h : ∀ w, canonicalSymplecticFormInCoordinates x v w = 0) : v = 0 :=
  canonicalSymplecticFormInCoordinates_nondegenerate n x v h

end DifferentialGeometry.FurtherGeometricStructures
