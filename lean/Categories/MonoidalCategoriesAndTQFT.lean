module
public import Mathlib
public meta import WebMeta

@[expose] public section

namespace Categories.MonoidalCategoriesAndTQFT

open CategoryTheory
open scoped BigOperators MonoidalCategory

/-- The first adjacent crossing on a right-associated triple tensor product. -/
@[book_ref "p2-mt-def-monoidal"]
def crossFirst {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z : C) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

/-- The second adjacent crossing on a right-associated triple tensor product. -/
@[book_ref "p2-mt-def-monoidal"]
def crossSecond {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z : C) : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Z ⊗ Y) :=
  X ◁ (β_ Y Z).hom

/-- The Yang--Baxter braid relation. Associators are displayed explicitly; in a strict
monoidal category they disappear, giving the strictified relation in the note. -/
@[book_ref "p2-mt-prop-ybe"]
theorem braided_yang_baxter {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z : C) :
    crossFirst X Y Z ≫ crossSecond Y X Z ≫ crossFirst Y Z X =
      crossSecond X Y Z ≫ crossFirst X Z Y ≫ crossSecond Z X Y := by
  apply (cancel_mono (α_ Z Y X).inv).1
  dsimp [crossFirst, crossSecond]
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, BraidedCategory.braiding_tensor_right_hom] using
    (BraidedCategory.braiding_naturality_right X (β_ Y Z).hom).symm

/-- Mathlib's braided monoidal category package: a monoidal category equipped with a natural
isomorphism satisfying the two hexagon identities. The coherence axioms, including pentagon and
triangle, are carried by `MonoidalCategory`; the braid theorem below works without strictifying
the ambient category. -/
@[book_ref "p2-mt-def-monoidal"]
abbrev BraidedMonoidalCategory (C : Type*) [Category C] [MonoidalCategory C] :=
  BraidedCategory C

/-- Finite fusion-ring and modular `S`-matrix data in the exact spectral form used by
Verlinde's formula. `symmetric` and `unitary` encode the symmetric unitary `S`-matrix,
`eigencharacter` records simultaneous diagonalization, and `unitColumn_ne` is the required nonzero
denominator. This abstracts away
the categorical construction of the `S`-matrix and explicitly assumes those finite-dimensional
spectral facts. -/
@[book_ref "p2-mt-def-mtc"]
structure VerlindeData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  unit : ι
  S : ι → ι → ℂ
  fusion : ι → ι → ι → ℕ
  symmetric : ∀ a b, S a b = S b a
  unitColumn_ne : ∀ x, S unit x ≠ 0
  unitary : ∀ c d, ∑ x, S c x * star (S d x) = if c = d then 1 else 0
  eigencharacter : ∀ a b x,
    ∑ c, (fusion a b c : ℂ) * S c x = (S a x / S unit x) * S b x

/-- Verlinde's formula from the common-eigenvector and unitarity hypotheses. -/
@[book_ref "p2-mt-thm-verlinde"]
theorem verlinde_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : VerlindeData ι) (a b c : ι) :
    ∑ x, (D.S a x * D.S b x * star (D.S c x)) / D.S D.unit x =
      (D.fusion a b c : ℂ) := by
  have hpoint (x : ι) :
      (D.S a x * D.S b x * star (D.S c x)) / D.S D.unit x =
        (∑ d, (D.fusion a b d : ℂ) * D.S d x) * star (D.S c x) := by
    rw [D.eigencharacter a b x]
    field_simp [D.unitColumn_ne x]
  calc
    ∑ x, (D.S a x * D.S b x * star (D.S c x)) / D.S D.unit x =
        ∑ x, (∑ d, (D.fusion a b d : ℂ) * D.S d x) * star (D.S c x) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpoint x
    _ = ∑ d, ∑ x, ((D.fusion a b d : ℂ) * D.S d x) * star (D.S c x) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ d, (D.fusion a b d : ℂ) * ∑ x, D.S d x * star (D.S c x) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ d, (D.fusion a b d : ℂ) * (if d = c then 1 else 0) := by
      simp_rw [D.unitary]
    _ = (D.fusion a b c : ℂ) := by simp
/-- The Fibonacci quantum dimension `(1 + √5)/2`. -/
@[book_ref "p2-mt-ex-anyons"]
noncomputable def fibonacciGoldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- The total quantum dimension `√(1 + φ²)` for the two Fibonacci charges. -/
@[book_ref "p2-mt-ex-anyons"]
noncomputable def fibonacciTotalDimension : ℝ := Real.sqrt (1 + fibonacciGoldenRatio ^ 2)

/-- The real, symmetric Fibonacci `S`-matrix, indexed by `0` (the tensor unit) and `1` (`τ`).
All entries are real, so complex conjugation in Verlinde's formula acts trivially. -/
@[book_ref "p2-mt-ex-anyons"]
noncomputable def fibonacciSMatrixRaw (φ D : ℝ) (a b : Fin 2) : ℝ :=
  if a = 0 then if b = 0 then 1 / D else φ / D else if b = 0 then φ / D else -1 / D

/-- The concrete normalized Fibonacci `S`-matrix `D⁻¹ [[1, φ], [φ, -1]]`. -/
@[book_ref "p2-mt-ex-anyons"]
noncomputable def fibonacciSMatrix (a b : Fin 2) : ℝ :=
  fibonacciSMatrixRaw fibonacciGoldenRatio fibonacciTotalDimension a b

lemma fibonacciGoldenRatio_sq : fibonacciGoldenRatio ^ 2 = fibonacciGoldenRatio + 1 := by
  unfold fibonacciGoldenRatio
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma fibonacciGoldenRatio_pos : 0 < fibonacciGoldenRatio := by
  unfold fibonacciGoldenRatio
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  positivity

lemma fibonacciTotalDimension_sq : fibonacciTotalDimension ^ 2 = 1 + fibonacciGoldenRatio ^ 2 := by
  unfold fibonacciTotalDimension
  exact Real.sq_sqrt (by positivity)

lemma fibonacciTotalDimension_pos : 0 < fibonacciTotalDimension := by
  unfold fibonacciTotalDimension
  apply Real.sqrt_pos.2
  positivity

/-- The two Verlinde sums for `τ × τ = 1 + τ`; real entries make the conjugation harmless. -/
@[book_ref "p2-mt-exer-fib-verlinde"]
noncomputable def fibonacciTauSquaredVerlindeSum (c : Fin 2) : ℝ :=
  ((fibonacciSMatrix 1 0) ^ 2 * fibonacciSMatrix c 0) / fibonacciSMatrix 0 0 +
    ((fibonacciSMatrix 1 1) ^ 2 * fibonacciSMatrix c 1) / fibonacciSMatrix 0 1

@[book_ref "p2-mt-exer-fib-verlinde"]
theorem fibonacci_tau_squared_verlinde :
    fibonacciTauSquaredVerlindeSum 0 = 1 ∧ fibonacciTauSquaredVerlindeSum 1 = 1 := by
  have hφ : fibonacciGoldenRatio ^ 2 = fibonacciGoldenRatio + 1 := fibonacciGoldenRatio_sq
  have hD : fibonacciTotalDimension ^ 2 = 1 + fibonacciGoldenRatio ^ 2 :=
    fibonacciTotalDimension_sq
  have hD0 : fibonacciTotalDimension ≠ 0 := ne_of_gt fibonacciTotalDimension_pos
  have hφ0 : fibonacciGoldenRatio ≠ 0 := ne_of_gt fibonacciGoldenRatio_pos
  constructor
  · simp [fibonacciTauSquaredVerlindeSum, fibonacciSMatrix, fibonacciSMatrixRaw]
    field_simp [hD0, hφ0]
    nlinarith [hφ, hD]
  · simp [fibonacciTauSquaredVerlindeSum, fibonacciSMatrix, fibonacciSMatrixRaw]
    field_simp [hD0, hφ0]
    nlinarith [hφ, hD]
/-- The Fibonacci fusion coefficients: `1` is the tensor unit, and `τ × τ = 1 + τ`. -/
@[book_ref "p2-mt-ex-anyons"]
def fibonacciFusionCoefficient (a b c : Fin 2) : ℕ :=
  if a = 0 then
    if b = 0 then if c = 0 then 1 else 0 else if c = b then 1 else 0
  else if b = 0 then if c = a then 1 else 0 else 1

@[book_ref "p2-mt-ex-anyons"]
theorem fibonacci_tau_fusion_rule (c : Fin 2) : fibonacciFusionCoefficient 1 1 c = 1 := by
  fin_cases c <;> norm_num [fibonacciFusionCoefficient]

/-- The Fibonacci `S`-matrix is symmetric. -/
@[book_ref "p2-mt-ex-anyons"]
theorem fibonacciSMatrix_symmetric (a b : Fin 2) :
    fibonacciSMatrix a b = fibonacciSMatrix b a := by
  fin_cases a <;> fin_cases b <;> simp [fibonacciSMatrix, fibonacciSMatrixRaw]

/-- Orthogonality of the rows of the normalized Fibonacci `S`-matrix. Since the matrix is
real and symmetric, this is its unitarity condition. -/
@[book_ref "p2-mt-ex-anyons"]
theorem fibonacciSMatrix_orthogonal (a b : Fin 2) :
    ∑ x : Fin 2, fibonacciSMatrix a x * fibonacciSMatrix b x = if a = b then 1 else 0 := by
  have hD : fibonacciTotalDimension ^ 2 = 1 + fibonacciGoldenRatio ^ 2 :=
    fibonacciTotalDimension_sq
  have hD0 : fibonacciTotalDimension ≠ 0 := ne_of_gt fibonacciTotalDimension_pos
  fin_cases a <;> fin_cases b <;>
    simp [fibonacciSMatrix, fibonacciSMatrixRaw] <;>
    field_simp [hD0] <;>
    nlinarith [hD, fibonacciGoldenRatio_sq]

@[book_ref "p2-mt-exer-fib-verlinde"]
theorem fibonacci_tau_squared_verlinde_matches_fusion (c : Fin 2) :
    fibonacciTauSquaredVerlindeSum c = (fibonacciFusionCoefficient 1 1 c : ℝ) := by
  fin_cases c
  · simpa [fibonacciFusionCoefficient] using fibonacci_tau_squared_verlinde.1
  · simpa [fibonacciFusionCoefficient] using fibonacci_tau_squared_verlinde.2

/-- Algebraic package for the oriented two-dimensional TQFT classification: a commutative
`k`-algebra and `k`-coalgebra satisfying the Frobenius equation. Over a field, Mathlib's
`Coalgebra.IsFrobenius` proves finite dimensionality from these hypotheses. This names the
algebraic side of the Atiyah--Segal correspondence; it does not package the cobordism category
or prove an equivalence of functor categories. -/
@[book_ref "p2-mt-thm-2d-tqft"]
abbrev CommutativeFrobeniusAlgebra (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [Coalgebra k A] : Prop :=
  Coalgebra.IsFrobenius k A

/-- In a commutative Frobenius algebra over a field, the module is finite-dimensional; this is
the finite-dimensionality required for the 2D TQFT state space. -/
@[book_ref "p2-mt-thm-2d-tqft"]
theorem frobenius_algebra_finiteDimensional {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Coalgebra k A] [CommutativeFrobeniusAlgebra k A] : FiniteDimensional k A :=
  inferInstance

/-- The handle operator `H = μ ∘ Δ`, with the tensor-product multiplication `μ` and coalgebra
comultiplication `Δ`. -/
@[book_ref "p2-mt-exer-genus-g"]
def handleOperator (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Coalgebra k A] : A →ₗ[k] A :=
  (LinearMap.mul' k A).comp (Coalgebra.comul (R := k) (A := A))

/-- The genus-`g` partition function of the algebraic 2D TQFT. -/
@[book_ref "p2-mt-exer-genus-g"]
def genusPartitionFunction (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Coalgebra k A] [CommutativeFrobeniusAlgebra k A] (g : ℕ) : k :=
  Coalgebra.counit (R := k) (A := A) (((handleOperator k A) ^ g) (1 : A))

/-- Unfolding the handle operator gives `Z(Σ_g) = ε(H^g(1))`. -/
@[book_ref "p2-mt-exer-genus-g"]
theorem genus_partition_function_formula (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [Coalgebra k A] [CommutativeFrobeniusAlgebra k A] (g : ℕ) :
    genusPartitionFunction k A g =
      Coalgebra.counit (R := k) (A := A) (((handleOperator k A) ^ g) (1 : A)) := rfl

/-- The standard genus trace calculation isolates two consequences of Frobenius duality: the
handle is multiplication by its Euler element, and the trace of multiplication by `a` is
`ε(H(a))`. These properties are included explicitly as data here rather than silently assumed.
They are the finite-dimensional input to the trace expression for a genus-`g` surface. -/
@[book_ref "p2-mt-exer-genus-g"]
structure FrobeniusTraceData (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Coalgebra k A] [CommutativeFrobeniusAlgebra k A] : Prop where
  handle_eq_euler : ∀ a, handleOperator k A a = handleOperator k A 1 * a
  trace_mul_left : ∀ a,
    LinearMap.trace k A (LinearMap.mulLeft k a) =
      Coalgebra.counit (R := k) (A := A) (handleOperator k A a)

private theorem handle_pow_eq_mulLeft_pow {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Coalgebra k A] [CommutativeFrobeniusAlgebra k A]
    (hH : ∀ a, handleOperator k A a = handleOperator k A 1 * a) (n : ℕ) :
    (handleOperator k A) ^ n =
      LinearMap.mulLeft k ((handleOperator k A 1) ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext x
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
      rw [hH x]
      simp [pow_succ, mul_assoc]

/-- The genus formula with the linear-operator trace, for `g ≥ 1`, under the explicit
finite-dimensional Frobenius trace identities. -/
@[book_ref "p2-mt-exer-genus-g"]
theorem genus_partition_eq_trace (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Coalgebra k A] [CommutativeFrobeniusAlgebra k A] (F : FrobeniusTraceData k A)
    (g : ℕ) (hg : 1 ≤ g) :
    genusPartitionFunction k A g = LinearMap.trace k A ((handleOperator k A) ^ (g - 1)) := by
  let e : A := handleOperator k A 1
  have hpow := handle_pow_eq_mulLeft_pow F.handle_eq_euler
  have heuler : e ^ g = e * e ^ (g - 1) := by
    have hg' : g - 1 + 1 = g := Nat.sub_add_cancel hg
    calc
      e ^ g = e ^ (g - 1 + 1) := by rw [hg']
      _ = e ^ (g - 1) * e := by rw [pow_succ]
      _ = e * e ^ (g - 1) := mul_comm _ _
  calc
    genusPartitionFunction k A g =
        Coalgebra.counit (R := k) (A := A) (((handleOperator k A) ^ g) (1 : A)) := rfl
    _ = Coalgebra.counit (R := k) (A := A) (e ^ g) := by
      rw [hpow g]
      simp [e, LinearMap.mulLeft_apply]
    _ = Coalgebra.counit (R := k) (A := A) (handleOperator k A (e ^ (g - 1))) := by
      rw [heuler]
      simpa [e] using congrArg (Coalgebra.counit (R := k) (A := A))
        (F.handle_eq_euler (e ^ (g - 1))).symm
    _ = LinearMap.trace k A (LinearMap.mulLeft k (e ^ (g - 1))) :=
      (F.trace_mul_left (e ^ (g - 1))).symm
    _ = LinearMap.trace k A ((handleOperator k A) ^ (g - 1)) := by
      rw [hpow (g - 1)]
end Categories.MonoidalCategoriesAndTQFT
