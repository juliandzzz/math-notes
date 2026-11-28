module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.ClassFieldTheoryLanglands

open NumberField

/-- The product formula for a number field, expressed in Mathlib's normalized local absolute values. -/
@[book_ref "p10-cfl-prop-product-formula"]
theorem numberFieldProductFormula {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0) :
    (∏ v : NumberField.InfinitePlace K, v x ^ v.mult) *
      ∏ᶠ v : NumberField.FinitePlace K, v x = 1 := by
  exact NumberField.prod_abs_eq_one hx

/-- The idelic norm of a principal idele is one. -/
@[book_ref "p10-cfl-prop-product-formula"]
theorem principalIdeleNorm_eq_one {K : Type*} [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) :
    ‖algebraMap K (NumberField.AdeleRing (𝓞 K) K) x‖ = 1 := by
  exact NumberField.AdeleRing.norm_algebraMap_eq_one_of_ne_zero hx

/-- The multiplicative formal group law, evaluated on a commutative semiring. -/
def multiplicativeFormalGroupLaw (R : Type*) [CommSemiring R] (X Y : R) : R :=
  X + Y + X * Y

@[book_ref "p10-cfl-prop-lubin-tate"]
theorem multiplicativeFormalGroupLaw_comm (R : Type*) [CommSemiring R] (X Y : R) :
    multiplicativeFormalGroupLaw R X Y = multiplicativeFormalGroupLaw R Y X := by
  unfold multiplicativeFormalGroupLaw
  ring

@[book_ref "p10-cfl-prop-lubin-tate"]
theorem multiplicativeFormalGroupLaw_zero_left (R : Type*) [CommSemiring R] (X : R) :
    multiplicativeFormalGroupLaw R 0 X = X := by
  simp [multiplicativeFormalGroupLaw]

@[book_ref "p10-cfl-prop-lubin-tate"]
theorem multiplicativeFormalGroupLaw_zero_right (R : Type*) [CommSemiring R] (X : R) :
    multiplicativeFormalGroupLaw R X 0 = X := by
  simp [multiplicativeFormalGroupLaw]

@[book_ref "p10-cfl-prop-lubin-tate"]
theorem multiplicativeFormalGroupLaw_assoc (R : Type*) [CommSemiring R] (X Y Z : R) :
    multiplicativeFormalGroupLaw R (multiplicativeFormalGroupLaw R X Y) Z =
      multiplicativeFormalGroupLaw R X (multiplicativeFormalGroupLaw R Y Z) := by
  unfold multiplicativeFormalGroupLaw
  ring

/-- A Lubin--Tate polynomial reduces to its Frobenius term modulo the uniformizer. -/
@[book_ref "p10-cfl-prop-lubin-tate"]
theorem lubinTatePolynomial_mod_uniformizer {R : Type*} [CommRing R] (I : Ideal R)
    (π : R) (hπ : π ∈ I) (q : ℕ) :
    (Polynomial.C π * Polynomial.X + Polynomial.X ^ q).map (Ideal.Quotient.mk I) =
      Polynomial.X ^ q := by
  have hπbar : Ideal.Quotient.mk I π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  simp [hπbar]

/-- Iterated addition in the multiplicative formal group. -/
def multiplicativeFormalIterate {R : Type*} [CommSemiring R] (X : R) : ℕ → R
  | 0 => 0
  | n + 1 => multiplicativeFormalGroupLaw R (multiplicativeFormalIterate X n) X

@[book_ref "p10-cfl-prop-lubin-tate"]
theorem one_add_multiplicativeFormalIterate {R : Type*} [CommSemiring R] (X : R) (n : ℕ) :
    1 + multiplicativeFormalIterate X n = (1 + X) ^ n := by
  induction n with
  | zero => simp [multiplicativeFormalIterate]
  | succ n ih =>
      calc
        1 + multiplicativeFormalIterate X (n + 1) =
            (1 + multiplicativeFormalIterate X n) * (1 + X) := by
              simp [multiplicativeFormalIterate, multiplicativeFormalGroupLaw]
              ring
        _ = (1 + X) ^ n * (1 + X) := by rw [ih]
        _ = (1 + X) ^ (n + 1) := by rw [pow_succ]

/-- In characteristic `p`, the `[p]`-series of the multiplicative formal group is `X^p`. -/
@[book_ref "p10-cfl-prop-lubin-tate"]
theorem multiplicativeFormalIterate_prime_eq_pow {R : Type*} [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (X : R) :
    multiplicativeFormalIterate X p = X ^ p := by
  have hiter := one_add_multiplicativeFormalIterate X p
  have hchar : (1 + X) ^ p = (1 : R) + X ^ p := by
    simpa using (add_pow_char (x := (1 : R)) (y := X) (p := p))
  calc
    multiplicativeFormalIterate X p = (1 + multiplicativeFormalIterate X p) - 1 := by ring
    _ = (1 + X) ^ p - 1 := by rw [hiter]
    _ = X ^ p := by rw [hchar]; ring

/-- The degree-two spherical Hecke polynomial attached to trace and determinant data. -/
noncomputable def satakeHeckePolynomial {R : Type*} [CommRing R] (a q : R) : Polynomial R :=
  1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2

@[book_ref "p10-cfl-thm-satake"]
theorem satakeHeckePolynomial_factorization {R : Type*} [CommRing R] (α β : R) :
    satakeHeckePolynomial (α + β) (α * β) =
      (1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X) := by
  simp only [satakeHeckePolynomial, map_add, map_mul]
  ring

@[book_ref "p10-cfl-thm-satake"]
theorem satakeHeckePolynomial_traceCoefficient {R : Type*} [CommRing R] (α β : R) :
    Polynomial.coeff (satakeHeckePolynomial (α + β) (α * β)) 1 = -(α + β) := by
  simp only [satakeHeckePolynomial, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
  norm_num <;> ring

@[book_ref "p10-cfl-thm-satake"]
theorem satakeHeckePolynomial_determinantCoefficient {R : Type*} [CommRing R] (α β : R) :
    Polynomial.coeff (satakeHeckePolynomial (α + β) (α * β)) 2 = α * β := by
  simp only [satakeHeckePolynomial, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
  norm_num <;> ring

end AlgebraicGeometryAndNumberTheory.ClassFieldTheoryLanglands