module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.CalculusOfVariations

open Set
open scoped Interval InnerProductSpace

/-!
# Variational calculus and optimal control

The declarations below formalize the concrete definitions and operational first/second
directional derivatives from the chapter. Deep analytic implications are deliberately left
out when they require results not established here.
-/

universe u

/-- Ambient representatives of paths with values in a real normed space. All path
conditions and integrals below are restricted to the indicated closed interval. -/
abbrev VariationalPath (E : Type u) := ℝ → E

/-- A path is `C¹` on the closed interval in the sense of `ContDiffOn`. -/
def IsC1OnInterval {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (y : VariationalPath E) : Prop :=
  ContDiffOn ℝ 1 y (Set.Icc a b)

/-- The integral functional associated with a continuous Lagrangian on `[a,b]`.
The path and Lagrangian smoothness hypotheses are explicit inputs to the definition. -/
@[book_ref "de-var-def-admissible"]
noncomputable def IntegralFunctional {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (_hab : a < b) (L : ℝ → E → E → ℝ)
    (_hL : ContinuousOn (fun z : ℝ × (E × E) => L z.1 z.2.1 z.2.2)
      (Set.Icc a b ×ˢ (Set.univ : Set (E × E))))
    (y : VariationalPath E) (_hy : IsC1OnInterval a b y) : ℝ :=
  ∫ t in a..b, L t (y t) (deriv y t)

/-- Fixed-endpoint and free-endpoint `C¹` admissible classes. An absent endpoint
value means that endpoint is free. -/
@[book_ref "de-var-def-admissible"]
def AdmissiblePathClass {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (_hab : a < b) (left right : Option E) : Set (VariationalPath E) :=
  {y | IsC1OnInterval a b y ∧ (∀ A, left = some A → y a = A) ∧
    (∀ B, right = some B → y b = B)}

/-- Variations vanish exactly at the endpoints whose values are prescribed. -/
@[book_ref "de-var-def-admissible"]
def AdmissibleVariationClass {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (_hab : a < b) (left right : Option E) : Set (VariationalPath E) :=
  {η | IsC1OnInterval a b η ∧ (left = none ∨ η a = 0) ∧
    (right = none ∨ η b = 0)}

/-- A variation is admissible at `y` when the whole sufficiently small symmetric
line segment stays in the admissible class. -/
@[book_ref "de-var-def-stationary"]
def AdmissibleVariation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set (VariationalPath E)) (y η : VariationalPath E) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (-ε₀) ε₀, y + ε • η ∈ A

/-- The first variation exists with value `d` precisely when the directional
functional `ε ↦ J[y + εη]` has derivative `d` at zero. -/
@[book_ref "de-var-def-stationary"]
def HasFirstVariation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : VariationalPath E → ℝ) (y η : VariationalPath E) (d : ℝ) : Prop :=
  HasDerivAt (fun ε : ℝ => J (y + ε • η)) d 0

/-- Stationarity relative to `A` means that every admissible direction has a
first variation, and that derivative is zero. -/
@[book_ref "de-var-def-stationary"]
def StationaryPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : VariationalPath E → ℝ) (A : Set (VariationalPath E))
    (y : VariationalPath E) : Prop :=
  y ∈ A ∧ ∀ η, AdmissibleVariation A y η →
    ∃ d : ℝ, HasFirstVariation J y η d ∧ d = 0

/-- The second directional derivative, represented by its derivative relation so
existence is not silently assumed. -/
@[book_ref "de-var-def-second-var"]
def HasSecondVariation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : VariationalPath E → ℝ) (y η : VariationalPath E) (d : ℝ) : Prop :=
  ∃ d₁ : ℝ, HasFirstVariation J y η d₁ ∧
    HasDerivAt
      (fun ε : ℝ => deriv (fun δ : ℝ => J (y + (ε + δ) • η)) 0) d 0

abbrev Configuration (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An isoperimetric constraint is an integral functional fixed to the prescribed
value `C`. -/
@[book_ref "de-var-def-constraints"]
noncomputable def IsoperimetricConstraint {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (_hab : a < b) (G : ℝ → E → E → ℝ)
    (_hG : ContDiffOn ℝ 2 (fun z : ℝ × (E × E) => G z.1 z.2.1 z.2.2)
      (Set.Icc a b ×ˢ (Set.univ : Set (E × E))))
    (y : VariationalPath E) (_hy : IsC1OnInterval a b y) (C : ℝ) : Prop :=
  ∫ t in a..b, G t (y t) (deriv y t) = C

/-- A regular holonomic constraint along `y`: the pointwise equation holds and
the state derivative is onto, which is the full-row-rank condition in finite dimensions. -/
@[book_ref "de-var-def-constraints"]
def HolonomicConstraint (a b : ℝ) (_hab : a < b) (n m : ℕ) (_hmn : m < n)
    (Φ : ℝ → Configuration n → Configuration m)
    (_hΦ : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × Configuration n => Φ z.1 z.2)
      (Set.Icc a b ×ˢ (Set.univ : Set (Configuration n))))
    (y : VariationalPath (Configuration n))
    (_hy : IsC1OnInterval a b y) : Prop :=
  ∀ t ∈ Set.Icc a b, Φ t (y t) = 0 ∧
    Function.Surjective (fderiv ℝ (fun z : Configuration n => Φ t z) (y t))

/-- The action of a `C²` Lagrangian along a `C²` configuration path. -/
@[book_ref "de-var-def-energy"]
noncomputable def MechanicalAction {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (t₀ t₁ : ℝ) (_ht : t₀ < t₁)
    (L : ℝ → E → E → ℝ)
    (_hL : ContDiffOn ℝ 2 (fun z : ℝ × (E × E) => L z.1 z.2.1 z.2.2)
      (Set.Icc t₀ t₁ ×ˢ (Set.univ : Set (E × E))))
    (q : VariationalPath E) (_hq : ContDiffOn ℝ 2 q (Set.Icc t₀ t₁)) : ℝ :=
  ∫ t in t₀..t₁, L t (q t) (deriv q t)

/-- Conjugate momentum, identified with the gradient of the Lagrangian in its
velocity variable. -/
@[book_ref "de-var-def-energy"]
noncomputable def ConjugateMomentum {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ → E → E → ℝ) (t : ℝ) (q v : E)
    (_hLv : ContDiff ℝ 2 (L t q)) : E :=
  gradient (L t q) v

/-- Mechanical energy `q' · ∇ᵥL − L`, evaluated at a time, configuration, and velocity. -/
@[book_ref "de-var-def-energy"]
noncomputable def MechanicalEnergy {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ → E → E → ℝ) (t : ℝ) (q v : E)
    (hLv : ContDiff ℝ 2 (L t q)) : ℝ :=
  ⟪v, ConjugateMomentum L t q v hLv⟫_ℝ - L t q v

abbrev ControlInput (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Control Hamiltonian in the minimization convention, with a nonnegative
abnormal scalar and controls restricted to `U`. -/
@[book_ref "de-var-def-control"]
noncomputable def ControlHamiltonian {n m : ℕ} (U : Set (ControlInput m))
    (f : ℝ → Configuration n → ControlInput m → Configuration n)
    (ell : ℝ → Configuration n → ControlInput m → ℝ)
    (t : ℝ) (x : Configuration n) (u : U) (p : Configuration n)
    (lambda₀ : {r : ℝ // 0 ≤ r}) : ℝ :=
  ⟪p, f t x u.1⟫_ℝ + lambda₀.1 * ell t x u.1

end DifferentialEquations.CalculusOfVariations
