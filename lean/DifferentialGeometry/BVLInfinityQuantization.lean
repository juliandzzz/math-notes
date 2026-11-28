module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialGeometry.BVLInfinityQuantization

noncomputable section

/-- The commutative, even-input specialization of a BV Laplacian.  The seven-term
identity says precisely that `delta` has differential order at most two; the
square-zero field records the BV differential condition. -/
structure SecondOrderBVOperator (A : Type*) [CommRing A] where
  delta : A →+ A
  delta_sq_zero : ∀ a, delta (delta a) = 0
  seven_term : ∀ a b c,
    delta (a * b * c) =
      delta (a * b) * c + delta (a * c) * b + delta (b * c) * a
        - delta a * b * c - delta b * a * c - delta c * a * b

/-- The failure of a second-order BV Laplacian to be a derivation. -/
def bvAntibracket {A : Type*} [CommRing A] (D : SecondOrderBVOperator A) (a b : A) : A :=
  D.delta (a * b) - D.delta a * b - a * D.delta b

/-- In the all-even sector, the degree-one BV antibracket is symmetric. -/
@[book_ref "p9-bvq-thm-bv-algebra"]
theorem bvAntibracket_symmetric {A : Type*} [CommRing A]
    (D : SecondOrderBVOperator A) (a b : A) :
    bvAntibracket D a b = bvAntibracket D b a := by
  unfold bvAntibracket
  rw [mul_comm a b]
  ring

/-- The seven-term identity makes the derived bracket a derivation in its
second argument (the even-input specialization of the graded Leibniz rule). -/
@[book_ref "p9-bvq-thm-bv-algebra"]
theorem bvAntibracket_right_leibniz {A : Type*} [CommRing A]
    (D : SecondOrderBVOperator A) (a b c : A) :
    bvAntibracket D a (b * c) =
      bvAntibracket D a b * c + b * bvAntibracket D a c := by
  unfold bvAntibracket
  rw [← mul_assoc a b c, D.seven_term a b c]
  ring

/-- Symmetry and the right Leibniz rule also give the left Leibniz rule. -/
@[book_ref "p9-bvq-thm-bv-algebra"]
theorem bvAntibracket_left_leibniz {A : Type*} [CommRing A]
    (D : SecondOrderBVOperator A) (a b c : A) :
    bvAntibracket D (a * b) c =
      a * bvAntibracket D b c + bvAntibracket D a c * b := by
  rw [bvAntibracket_symmetric D (a * b) c, bvAntibracket_right_leibniz D c a b,
    bvAntibracket_symmetric D c a, bvAntibracket_symmetric D c b]
  ring


/-- The perturbation of a differential is a differential exactly when its
mixed and quadratic terms satisfy the usual perturbation equation. -/
def perturbedDifferential {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (d δ : V →ₗ[R] V) : V →ₗ[R] V := d + δ

@[book_ref "p9-bvq-lem-hpl"]
theorem perturbedDifferential_sq_zero {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (d δ : V →ₗ[R] V) (d_sq_zero : d.comp d = 0)
    (perturbation_eq : d.comp δ + δ.comp d + δ.comp δ = 0) :
    (perturbedDifferential d δ).comp (perturbedDifferential d δ) = 0 := by
  ext v
  simp only [perturbedDifferential, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.map_add]
  have hdd : d (d v) = 0 := by
    simpa using congrArg (fun f : V →ₗ[R] V => f v) d_sq_zero
  have hperturb : d (δ v) + δ (d v) + δ (δ v) = 0 := by
    simpa using congrArg (fun f : V →ₗ[R] V => f v) perturbation_eq
  rw [hdd]
  simpa [add_assoc, add_comm, add_left_comm] using hperturb

@[book_ref "p9-bvq-lem-hpl"]
theorem perturbedDifferential_sq_zero_iff {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (d δ : V →ₗ[R] V) (d_sq_zero : d.comp d = 0) :
    (perturbedDifferential d δ).comp (perturbedDifferential d δ) = 0 ↔
      d.comp δ + δ.comp d + δ.comp δ = 0 := by
  constructor
  · intro hperturbed
    ext v
    have hdd : d (d v) = 0 := by
      simpa using congrArg (fun f : V →ₗ[R] V => f v) d_sq_zero
    have htotal : d (d v) + d (δ v) + δ (d v) + δ (δ v) = 0 := by
      have h := congrArg (fun f : V →ₗ[R] V => f v) hperturbed
      simpa [perturbedDifferential, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.map_add, add_assoc, add_comm, add_left_comm] using h
    rw [hdd] at htotal
    change d (δ v) + δ (d v) + δ (δ v) = 0
    simpa [add_assoc, add_comm, add_left_comm] using htotal
  · exact perturbedDifferential_sq_zero d δ d_sq_zero


/-- The canonical commutator on polynomial wavefunctions: multiplication by the
position variable and momentum `-i ℏ d/dx` satisfy `[x,p] = i ℏ`. -/
def positionOperator (f : Polynomial ℂ) : Polynomial ℂ := Polynomial.X * f

def momentumOperator (hbar : ℂ) (f : Polynomial ℂ) : Polynomial ℂ :=
  -(Polynomial.C (Complex.I * hbar) * Polynomial.derivative f)

def operatorCommutator {V : Type*} [Sub V] (A B : V → V) (v : V) : V :=
  A (B v) - B (A v)

@[book_ref "p9-bvq-ex-harmonic-osc"]
theorem weylHeisenberg_commutator (hbar : ℂ) :
    operatorCommutator positionOperator (momentumOperator hbar) =
      fun f => Polynomial.C (Complex.I * hbar) * f := by
  funext f
  simp [operatorCommutator, positionOperator, momentumOperator,
    Polynomial.derivative_mul]
  ring

/-- Algebraic data for the second-order Moyal expansion.  The first contraction is
the Poisson bracket; the second contraction is symmetric. -/
structure MoyalSecondOrderData (A : Type*) [CommRing A] [Algebra ℂ A] where
  poisson : A → A → A
  secondContraction : A → A → A
  poisson_skew : ∀ f g, poisson f g = -poisson g f
  second_symmetric : ∀ f g, secondContraction f g = secondContraction g f

def moyalStarUpToSecondOrder {A : Type*} [CommRing A] [Algebra ℂ A]
    (M : MoyalSecondOrderData A) (hbar : ℂ) (f g : A) : A :=
  f * g + (Complex.I * hbar / 2) • M.poisson f g -
    (hbar ^ 2 / 8) • M.secondContraction f g

/-- The symmetric `ℏ²` term cancels, so the second-order Moyal commutator is
`i ℏ` times the Poisson bracket. -/
@[book_ref "p9-bvq-thm-moyal"]
theorem moyalSecondOrder_commutator {A : Type*} [CommRing A] [Algebra ℂ A]
    (M : MoyalSecondOrderData A) (hbar : ℂ) (f g : A) :
    moyalStarUpToSecondOrder M hbar f g - moyalStarUpToSecondOrder M hbar g f =
      (Complex.I * hbar) • M.poisson f g := by
  unfold moyalStarUpToSecondOrder
  rw [mul_comm g f, M.poisson_skew g f, M.second_symmetric g f]
  module


/-- Commutator of complex-linear operators. -/
def linearOperatorCommutator {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B : M →ₗ[ℂ] M) : M →ₗ[ℂ] M := A.comp B - B.comp A

/-- Bilinearity of the commutator in a common scalar multiple of both sums. -/
theorem linearOperatorCommutator_smul_add {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (A B C D : M →ₗ[ℂ] M) :
    linearOperatorCommutator (c • A + B) (c • C + D) =
      c ^ 2 • linearOperatorCommutator A C +
        c • linearOperatorCommutator A D +
        c • linearOperatorCommutator B C +
        linearOperatorCommutator B D := by
  ext v
  simp [linearOperatorCommutator, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.map_add,
    add_assoc, add_comm, add_left_comm]
  module

/-- Algebraic prequantization data: the curvature and Hamiltonian-action identities
are the operator forms of `F_∇(X_f,X_g) = (i/ℏ){f,g}` and `X_f(g) = -{f,g}`. -/
structure KostantSouriauData (A M : Type*) [AddCommGroup M] [Module ℂ M] where
  hbar : ℂ
  hbar_ne_zero : hbar ≠ 0
  poisson : A → A → A
  connection : A → M →ₗ[ℂ] M
  multiplication : A → M →ₗ[ℂ] M
  curvature_identity : ∀ f g,
    linearOperatorCommutator (connection f) (connection g) =
      -(connection (poisson f g)) +
        (Complex.I / hbar) • multiplication (poisson f g)
  connection_multiplication : ∀ f g,
    linearOperatorCommutator (connection f) (multiplication g) =
      -(multiplication (poisson f g))
  multiplication_connection : ∀ f g,
    linearOperatorCommutator (multiplication f) (connection g) =
      -(multiplication (poisson f g))
  multiplication_operators_commute : ∀ f g,
    linearOperatorCommutator (multiplication f) (multiplication g) = 0

def prequantumOperator {A M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : KostantSouriauData A M) (f : A) : M →ₗ[ℂ] M :=
  (-Complex.I * P.hbar) • P.connection f + P.multiplication f

/-- The curvature cancellation yields the Kostant--Souriau commutator law. -/
@[book_ref "p9-bvq-prop-ks-rep"]
theorem kostantSouriau_commutator {A M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : KostantSouriauData A M) (f g : A) :
    linearOperatorCommutator (prequantumOperator P f) (prequantumOperator P g) =
      (Complex.I * P.hbar) • prequantumOperator P (P.poisson f g) := by
  let c : ℂ := -Complex.I * P.hbar
  have hcoeffD : -(c ^ 2) = (Complex.I * P.hbar) * c := by
    dsimp [c]
    ring
  have hcoeffM : c ^ 2 * (Complex.I / P.hbar) + (-c + -c) = Complex.I * P.hbar := by
    dsimp [c]
    field_simp [P.hbar_ne_zero]
    rw [Complex.I_sq]
    ring
  calc
    linearOperatorCommutator (prequantumOperator P f) (prequantumOperator P g) =
        c ^ 2 • linearOperatorCommutator (P.connection f) (P.connection g) +
          c • linearOperatorCommutator (P.connection f) (P.multiplication g) +
          c • linearOperatorCommutator (P.multiplication f) (P.connection g) +
          linearOperatorCommutator (P.multiplication f) (P.multiplication g) := by
      simpa [prequantumOperator, c] using
        linearOperatorCommutator_smul_add c (P.connection f) (P.multiplication f)
          (P.connection g) (P.multiplication g)
    _ = (Complex.I * P.hbar) • prequantumOperator P (P.poisson f g) := by
      rw [P.curvature_identity f g, P.connection_multiplication f g,
        P.multiplication_connection f g, P.multiplication_operators_commute f g]
      ext v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        LinearMap.zero_apply, smul_add, smul_neg, smul_smul]
      simp only [← neg_smul]
      rw [hcoeffD]
      have hM (m : M) :
          (c ^ 2 * (Complex.I / P.hbar)) • m + ((-c) • m + (-c) • m) =
            (Complex.I * P.hbar) • m := by
        rw [← add_smul, ← add_smul, hcoeffM]
      simp only [prequantumOperator, LinearMap.add_apply, LinearMap.smul_apply,
        smul_add, smul_smul]
      simp only [add_assoc, add_zero]
      rw [hM (P.multiplication (P.poisson f g) v)]


/-- Algebraic KKS pairing on a coadjoint orbit, evaluated on fundamental
directions represented by Lie algebra elements. -/
structure LieBracketData (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] where
  bracket : L →ₗ[R] L →ₗ[R] L
  skew : ∀ x y, bracket x y = -bracket y x
  jacobi : ∀ x y z,
    bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0

def kksPairing {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (g : LieBracketData R L) (ξ : L →ₗ[R] R) (x y : L) : R :=
  ξ (g.bracket x y)

/-- The KKS pairing is alternating in the fundamental directions. -/
@[book_ref "p9-bvq-thm-kks"]
theorem kksPairing_skew {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (g : LieBracketData R L) (ξ : L →ₗ[R] R) (x y : L) :
    kksPairing g ξ x y = -kksPairing g ξ y x := by
  change ξ (g.bracket x y) = -ξ (g.bracket y x)
  rw [g.skew x y]
  simp

/-- The KKS pairing is a Lie-algebra 2-cocycle; this is the closedness
identity on the fundamental vector fields of the coadjoint orbit. -/
@[book_ref "p9-bvq-thm-kks"]
theorem kksPairing_closed {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (g : LieBracketData R L) (ξ : L →ₗ[R] R) (x y z : L) :
    kksPairing g ξ x (g.bracket y z) +
      kksPairing g ξ y (g.bracket z x) +
      kksPairing g ξ z (g.bracket x y) = 0 := by
  change ξ (g.bracket x (g.bracket y z)) +
      ξ (g.bracket y (g.bracket z x)) +
      ξ (g.bracket z (g.bracket x y)) = 0
  simpa using congrArg ξ (g.jacobi x y z)

end

end DifferentialGeometry.BVLInfinityQuantization

