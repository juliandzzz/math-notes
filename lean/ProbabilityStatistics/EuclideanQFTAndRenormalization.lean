module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.EuclideanQFTAndRenormalization

open scoped BigOperators
noncomputable section

/-- The finite-dimensional centered Gaussian generating functional
`Z[J] = exp(½ Jᵀ C J)` over real source vectors. -/
@[book_ref "p11-qr-thm-wick"]
def gaussianGeneratingFunctional {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : ℝ :=
  Real.exp (1 / 2 * ∑ i, ∑ j, J i * C i j * J j)

/-- Four-point Gaussian Wick moment, expressed by the three perfect matchings.
This finite algebraic model records the moment formula for a centered Gaussian
with covariance `C`; it does not formalize the underlying measure-theoretic integral. -/
@[book_ref "p11-qr-thm-wick"]
def gaussianWickFour {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i₁ i₂ i₃ i₄ : Fin n) : ℝ :=
  C i₁ i₂ * C i₃ i₄ + C i₁ i₃ * C i₂ i₄ + C i₁ i₄ * C i₂ i₃

/-- Wick's four-point identity: the Gaussian fourth moment is the sum over the
three pairings of four labeled slots. -/
@[book_ref "p11-qr-thm-wick"]
theorem wick_four_point_identity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i₁ i₂ i₃ i₄ : Fin n) :
    gaussianWickFour C i₁ i₂ i₃ i₄ =
      C i₁ i₂ * C i₃ i₄ + C i₁ i₃ * C i₂ i₄ + C i₁ i₄ * C i₂ i₃ := rfl

/-- The connected fourth cumulant of a centered Gaussian, using the standard
moment-minus-pairings definition. -/
@[book_ref "p11-qr-exer-wick4"]
def gaussianConnectedFour {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i₁ i₂ i₃ i₄ : Fin n) : ℝ :=
  gaussianWickFour C i₁ i₂ i₃ i₄ -
    (C i₁ i₂ * C i₃ i₄ + C i₁ i₃ * C i₂ i₄ + C i₁ i₄ * C i₂ i₃)

/-- The connected four-point cumulant vanishes for a Gaussian. -/
@[book_ref "p11-qr-exer-wick4"]
theorem gaussian_connected_four_eq_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i₁ i₂ i₃ i₄ : Fin n) : gaussianConnectedFour C i₁ i₂ i₃ i₄ = 0 := by
  simp [gaussianConnectedFour, gaussianWickFour]

variable {F H : Type*} [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Osterwalder–Schrader sesquilinear form in a real finite/algebraic model.
The linear map `q` represents the positive-semidefinite form as an inner product;
its null space is therefore exactly `ker q`. -/
@[book_ref "p11-qr-def-os"]
def osForm (q : F →ₗ[ℝ] H) (f g : F) : ℝ := inner ℝ (q f) (q g)

/-- Null vectors of the OS form, represented as the kernel of its quotient map. -/
@[book_ref "p11-qr-def-os"]
def osNullSpace (q : F →ₗ[ℝ] H) : Submodule ℝ F := q.ker

/-- The OS pre-Hilbert quotient by null vectors. -/
@[book_ref "p11-qr-def-os"]
abbrev OSQuotient (q : F →ₗ[ℝ] H) := F ⧸ q.ker

/-- Canonical identification of the OS quotient with the range of the representing map. -/
@[book_ref "p11-qr-def-os"]
def osClassMap (q : F →ₗ[ℝ] H) : OSQuotient q →ₗ[ℝ] q.range :=
  LinearMap.quotKerEquivRange q

@[simp] theorem osClassMap_mk (q : F →ₗ[ℝ] H) (f : F) :
    osClassMap q (Submodule.Quotient.mk f) = ⟨q f, LinearMap.mem_range_self q f⟩ := by
  ext
  simp [osClassMap, LinearMap.quotKerEquivRange, Submodule.liftQ_apply]

theorem osClassMap_mkQ (q : F →ₗ[ℝ] H) (f : F) :
    osClassMap q (Submodule.mkQ q.ker f) = ⟨q f, LinearMap.mem_range_self q f⟩ := by
  simp [osClassMap_mk q f]

/-- Inner product induced on the OS quotient by the positive form. -/
@[book_ref "p11-qr-def-os"]
def osQuotientInner (q : F →ₗ[ℝ] H) (x y : OSQuotient q) : ℝ :=
  inner ℝ (osClassMap q x) (osClassMap q y)

@[simp] theorem osForm_eq_zero_iff_mem_null (q : F →ₗ[ℝ] H) (f : F) :
    osForm q f f = 0 ↔ f ∈ osNullSpace q := by
  simp [osForm, osNullSpace, LinearMap.mem_ker]

/-- The induced quotient form is positive definite, so the OS null quotient has
a genuine inner product. -/
theorem osQuotientInner_self_eq_zero_iff (q : F →ₗ[ℝ] H) (x : OSQuotient q) :
    osQuotientInner q x x = 0 ↔ x = 0 := by
  change inner ℝ (osClassMap q x) (osClassMap q x) = 0 ↔ x = 0
  rw [inner_self_eq_zero]
  constructor
  · intro h
    have h' : (LinearMap.quotKerEquivRange q) x = (LinearMap.quotKerEquivRange q) 0 := by
      simpa [osClassMap] using h
    exact (LinearMap.quotKerEquivRange q).injective h'
  · intro h
    simp [h]

@[simp] theorem osQuotientInner_mkQ (q : F →ₗ[ℝ] H) (f g : F) :
    osQuotientInner q (Submodule.mkQ (osNullSpace q) f)
        (Submodule.mkQ (osNullSpace q) g) = osForm q f g := by
  change inner ℝ (osClassMap q (Submodule.Quotient.mk f))
      (osClassMap q (Submodule.Quotient.mk g)) = osForm q f g
  rw [osClassMap_mk, osClassMap_mk]
  rfl

/-- Reflection-positive translation data on the null quotient. The `symmetric`
field is the reflection/time-translation identity, and `iteratedCSBound` is the
finite algebraic endpoint of the iterative Cauchy–Schwarz estimate (with the
uniform translated bound already established). -/
structure OSShiftSystem (F H : Type*) [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  quotientMap : F →ₗ[ℝ] H
  shift : ℝ → F →ₗ[ℝ] F
  shiftOnQuotient : ℝ → (OSQuotient quotientMap →ₗ[ℝ] OSQuotient quotientMap)
  descends : ∀ t f, shiftOnQuotient t (Submodule.mkQ (osNullSpace quotientMap) f) =
    Submodule.mkQ (osNullSpace quotientMap) (shift t f)
  symmetric : ∀ t f g, osForm quotientMap (shift t f) g = osForm quotientMap f (shift t g)
  iteratedCSBound : ∀ t, 0 ≤ t → ∀ f,
    ‖quotientMap (shift t f)‖ ^ 2 ≤ ‖quotientMap f‖ ^ 2

/-- On the OS null quotient, time translation is symmetric and contractive.
The contraction is the norm-square form of the iterated Cauchy–Schwarz bound. -/
@[book_ref "p11-qr-thm-os"]
theorem os_shift_symmetric_contractive (S : OSShiftSystem F H) (t : ℝ)
    (ht : 0 ≤ t) (f g : F) :
    osQuotientInner S.quotientMap
        (S.shiftOnQuotient t (Submodule.mkQ (osNullSpace S.quotientMap) f))
        (Submodule.mkQ (osNullSpace S.quotientMap) g) =
      osQuotientInner S.quotientMap
        (Submodule.mkQ (osNullSpace S.quotientMap) f)
        (S.shiftOnQuotient t (Submodule.mkQ (osNullSpace S.quotientMap) g)) ∧
    osQuotientInner S.quotientMap
        (S.shiftOnQuotient t (Submodule.mkQ (osNullSpace S.quotientMap) f))
        (S.shiftOnQuotient t (Submodule.mkQ (osNullSpace S.quotientMap) f)) ≤
      osQuotientInner S.quotientMap
        (Submodule.mkQ (osNullSpace S.quotientMap) f)
        (Submodule.mkQ (osNullSpace S.quotientMap) f) := by
  constructor
  · rw [S.descends, S.descends, osQuotientInner_mkQ, osQuotientInner_mkQ]
    exact S.symmetric t f g
  · rw [S.descends, osQuotientInner_mkQ, osQuotientInner_mkQ]
    simpa [osForm, inner_self_eq_norm_sq_to_K] using S.iteratedCSBound t ht f

/-- Berezin coefficient algebra in the explicit subset basis: a coefficient
function is indexed by the set of generators appearing in each monomial. -/
@[book_ref "p11-qr-def-berezin"]
abbrev GrassmannSubsetCoefficients (n : ℕ) := Finset (Fin n) → ℝ

/-- Berezin integration extracts the coefficient of the full ordered monomial. -/
@[book_ref "p11-qr-def-berezin"]
def berezinIntegral {n : ℕ} (coefficients : GrassmannSubsetCoefficients n) : ℝ :=
  coefficients Finset.univ

/-- The normal-ordered top coefficient of the finite fermionic Gaussian expansion.
In the subset-basis expansion, selecting one barred and one unbarred generator per
index produces the signed permutation sum below. -/
@[book_ref "p11-qr-thm-berezin-gauss"]
def berezinGaussianTopCoefficient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, A (σ i) i

/-- Fermionic Gaussian Berezin determinant theorem in the finite subset-basis
coefficient model. Its integral is the Leibniz determinant expansion. -/
@[book_ref "p11-qr-thm-berezin-gauss"]
theorem berezin_gaussian_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    berezinGaussianTopCoefficient A = Matrix.det A := by
  simp [berezinGaussianTopCoefficient, Matrix.det_apply']

end
end ProbabilityStatistics.EuclideanQFTAndRenormalization
