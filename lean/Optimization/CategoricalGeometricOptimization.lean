module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace Optimization.CategoricalGeometricOptimization

open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## Legendre–Fenchel conjugation

The pairing is real-valued, while functions may take either extended-real endpoint. This makes the conjugate formula well-defined and the Galois connection below unconditional. The addition-form Fenchel–Young and weak-duality inequalities are stated for proper functions, excluding `-∞` values and requiring at least one finite value. -/

/-- The Legendre–Fenchel conjugate of an extended-real function for a real-valued pairing. -/
@[book_ref "p14-cgo-def-fenchel"]
def fenchelConjugate {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal) (y : Y) : EReal :=
  ⨆ x, (pair x y : EReal) - f x

/-- The conjugate in the reverse direction of the pairing. -/
@[book_ref "p14-cgo-def-fenchel"]
def fenchelConjugateDual {X Y : Type*} (pair : X → Y → ℝ) (g : Y → EReal) (x : X) : EReal :=
  ⨆ y, (pair x y : EReal) - g y

private theorem ereal_sub_le_swap (r : ℝ) (a b : EReal) :
    (r : EReal) - a ≤ b ↔ (r : EReal) - b ≤ a := by
  cases a with
  | bot => cases b <;> simp [← EReal.coe_sub]
  | coe a =>
    cases b with
    | bot => simp [← EReal.coe_sub]
    | coe b =>
      norm_cast
      constructor <;> intro h <;> linarith
    | top => simp
  | top => cases b <;> simp

/-- Properness for the EReal convention: no value is `-∞`, and some value is finite. -/
def FenchelProper {X : Type*} (f : X → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- The conjugate of a proper function never takes the value `-∞`. -/
theorem fenchelConjugate_ne_bot {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal)
    (hf : FenchelProper f) (y : Y) : fenchelConjugate pair f y ≠ ⊥ := by
  rcases hf.2 with ⟨x, hxTop⟩
  have hterm : (pair x y : EReal) - f x ≠ ⊥ := by
    cases hfx : f x with
    | bot => exact (hf.1 x hfx).elim
    | coe r => simp [← EReal.coe_sub]
    | top => exact (hxTop hfx).elim
  exact ne_bot_of_le_ne_bot hterm
    (le_iSup (fun x' => (pair x' y : EReal) - f x') x)

/-- The defining supremum gives the subtraction-form Fenchel–Young inequality without side conditions. -/
@[book_ref "p14-cgo-cor-biconjugate"]
theorem fenchelYoung_sub {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal)
    (x : X) (y : Y) : (pair x y : EReal) - f x ≤ fenchelConjugate pair f y :=
  le_iSup (fun x' => (pair x' y : EReal) - f x') x

/-- The subtraction-form conjugate inequality is symmetric in its two function values. -/
@[book_ref "p14-cgo-thm-galois"]
theorem fenchel_galois {X Y : Type*} (pair : X → Y → ℝ)
    (f : X → EReal) (g : Y → EReal) :
    fenchelConjugate pair f ≤ g ↔ fenchelConjugateDual pair g ≤ f := by
  constructor
  · intro h x
    apply iSup_le
    intro y
    have hxy : (pair x y : EReal) - f x ≤ g y :=
      (le_iSup (fun x' => (pair x' y : EReal) - f x') x).trans (h y)
    exact (ereal_sub_le_swap (pair x y) (f x) (g y)).mp hxy
  · intro h y
    apply iSup_le
    intro x
    have hxy : (pair x y : EReal) - g y ≤ f x :=
      (le_iSup (fun y' => (pair x y' : EReal) - g y') y).trans (h x)
    exact (ereal_sub_le_swap (pair x y) (f x) (g y)).mpr hxy

/-- As a map out of the order dual, conjugation is a Galois connection. -/
theorem fenchel_galois_connection {X Y : Type*} (pair : X → Y → ℝ) :
    GaloisConnection
      (fun f : (X → EReal)ᵒᵈ => fenchelConjugate pair f)
      (fun g : Y → EReal => fenchelConjugateDual pair g) := by
  intro f g
  exact fenchel_galois pair f g

/-- A proper function has a conjugate that is bounded below by a finite term, so its conjugate is not `-∞`. -/
private theorem fenchel_conjugate_ne_bot_of_proper {X Y : Type*} (pair : X → Y → ℝ)
    (f : X → EReal) (hf : FenchelProper f) (y : Y) : fenchelConjugate pair f y ≠ ⊥ :=
  fenchelConjugate_ne_bot pair f hf y

/-- Under properness, the addition-form Fenchel–Young inequality is valid in EReal. -/
@[book_ref "p14-cgo-cor-biconjugate"]
theorem fenchelYoung {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal)
    (hf : FenchelProper f) (x : X) (y : Y) :
    (pair x y : EReal) ≤ f x + fenchelConjugate pair f y := by
  have hne := fenchel_conjugate_ne_bot_of_proper pair f hf y
  have hterm := fenchelYoung_sub pair f x y
  by_cases htop : f x = ⊤
  · rw [htop, EReal.top_add_of_ne_bot hne]
    exact le_top
  · have h := (EReal.sub_le_iff_le_add (Or.inl (hf.1 x)) (Or.inl htop)).1 hterm
    simpa [add_comm] using h

/-- Pointwise order reversal of the Fenchel conjugate. -/
@[book_ref "p14-cgo-cor-biconjugate"]
theorem fenchelConjugate_order_reversal {X Y : Type*} (pair : X → Y → ℝ)
    {f₁ f₂ : X → EReal} (h : f₁ ≤ f₂) : fenchelConjugate pair f₂ ≤ fenchelConjugate pair f₁ := by
  intro y
  apply iSup_le
  intro x
  exact (EReal.sub_le_sub le_rfl (h x)).trans
    (le_iSup (fun x' => (pair x' y : EReal) - f₁ x') x)

/-- The biconjugate is the composition of the two conjugations. -/
def fenchelBiconjugate {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal) : X → EReal :=
  fenchelConjugateDual pair (fenchelConjugate pair f)

/-- The triconjugate is the conjugate of the biconjugate. -/
def fenchelTriconjugate {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal) : Y → EReal :=
  fenchelConjugate pair (fenchelBiconjugate pair f)

/-- Biconjugation is below the identity, directly by the Galois connection. -/
@[book_ref "p14-cgo-cor-biconjugate"]
theorem fenchelBiconjugate_le {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal) :
    fenchelBiconjugate pair f ≤ f := by
  exact (fenchel_galois pair f (fenchelConjugate pair f)).mp le_rfl

/-- Conjugation is idempotent after three applications. -/
@[book_ref "p14-cgo-cor-biconjugate"]
theorem fenchelTriconjugate_eq {X Y : Type*} (pair : X → Y → ℝ) (f : X → EReal) :
    fenchelTriconjugate pair f = fenchelConjugate pair f := by
  apply le_antisymm
  · have h := fenchelBiconjugate_le (fun y x => pair x y) (fenchelConjugate pair f)
    change fenchelTriconjugate pair f ≤ fenchelConjugate pair f at h
    exact h
  · have h := fenchelConjugate_order_reversal pair (fenchelBiconjugate_le pair f)
    change fenchelConjugate pair f ≤ fenchelTriconjugate pair f at h
    exact h

/-- Fenchel weak duality, for proper extended-real functions and a negative adjoint pairing identity.
The hypothesis `hadj` states `⟪x, -A^* z⟫ = -⟪A x, z⟫`; it is the dual-pairing law needed for cancellation. -/
@[book_ref "p14-cgo-cor-biconjugate"]
theorem fenchelWeakDuality {X Y Z W : Type*} [Neg Y]
    (pairXY : X → Y → ℝ) (pairZW : Z → W → ℝ)
    (A : X → Z) (Astar : W → Y)
    (hadj : ∀ x z, pairXY x (-Astar z) = -pairZW (A x) z)
    (f : X → EReal) (g : Z → EReal)
    (hf : FenchelProper f) (hg : FenchelProper g) :
    (⨆ z : W, -(fenchelConjugate pairXY f (-Astar z)) - fenchelConjugate pairZW g z)
      ≤ ⨅ x : X, f x + g (A x) := by
  apply iSup_le
  intro z
  apply le_iInf
  intro x
  let fs := fenchelConjugate pairXY f (-Astar z)
  let gs := fenchelConjugate pairZW g z
  change -fs - gs ≤ f x + g (A x)
  have hfsbot : fs ≠ ⊥ := by
    simpa [fs] using fenchelConjugate_ne_bot pairXY f hf (-Astar z)
  have hgsbot : gs ≠ ⊥ := by
    simpa [gs] using fenchelConjugate_ne_bot pairZW g hg z
  have hF := fenchelYoung_sub pairXY f x (-Astar z)
  have hG := fenchelYoung_sub pairZW g (A x) z
  change (pairXY x (-Astar z) : EReal) - f x ≤ fs at hF
  change (pairZW (A x) z : EReal) - g (A x) ≤ gs at hG
  have hPair : (pairXY x (-Astar z) : EReal) = -(pairZW (A x) z : EReal) := by
    rw [hadj, EReal.coe_neg]
  by_cases hfsTop : fs = ⊤
  · simp [fs, hfsTop]
  by_cases hgsTop : gs = ⊤
  · simp [gs, hgsTop]
  by_cases hfTop : f x = ⊤
  · simp [hfTop, EReal.top_add_of_ne_bot (hg.1 (A x))]
  by_cases hgTop : g (A x) = ⊤
  · simp [EReal.add_top_of_ne_bot (hf.1 x), hgTop]
  lift f x to ℝ using ⟨hfTop, hf.1 x⟩ with fx
  lift g (A x) to ℝ using ⟨hgTop, hg.1 (A x)⟩ with gx
  lift fs to ℝ using ⟨hfsTop, hfsbot⟩ with fstar
  lift gs to ℝ using ⟨hgsTop, hgsbot⟩ with gstar
  change (pairXY x (-Astar z) : EReal) - (fx : EReal) ≤ (fstar : EReal) at hF
  change (pairZW (A x) z : EReal) - (gx : EReal) ≤ (gstar : EReal) at hG
  change (-(fstar : EReal)) - (gstar : EReal) ≤ (fx : EReal) + (gx : EReal)
  norm_cast at hF hG hPair ⊢
  linarith

/-! ## Tropical dynamic programming

The supported Mathlib representation of the min-plus semiring is `MinTropical (WithTop ℝ)`: tropical addition is minimum and tropical multiplication is extended-real addition. Matrix multiplication is inherited from its `CommSemiring` instance. -/

/-- Min-plus costs, represented by Mathlib's `MinTropical (WithTop ℝ)`. -/
@[book_ref "p14-cgo-def-tropical"]
abbrev MinPlus := MinTropical (WithTop ℝ)

private theorem minPlus_sum_inf {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    MinTropical.untrop (∑ i ∈ s, (MinTropical.trop (f i) : MinPlus)) = s.inf f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.inf_insert, MinTropical.untrop_add,
      MinTropical.untrop_trop, ih]

/-- Tropical matrix-vector multiplication is the finite infimum of edge cost plus value. -/
@[book_ref "p14-cgo-thm-bellman-tropical"]
theorem minPlus_mulVec_eq_inf {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι MinPlus) (V : ι → MinPlus) (i : ι) :
    Matrix.mulVec C V i = MinTropical.trop
      (Finset.univ.inf' Finset.univ_nonempty
        (fun j => MinTropical.untrop (C i j) + MinTropical.untrop (V j))) := by
  classical
  have hval : MinTropical.untrop (Matrix.mulVec C V i) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j => MinTropical.untrop (C i j) + MinTropical.untrop (V j)) := by
    rw [Finset.inf'_eq_inf]
    rw [Matrix.mulVec_apply]
    change MinTropical.untrop (dotProduct (C i) V) = _
    simp only [dotProduct]
    have hprod (j : ι) : C i j * V j =
        MinTropical.trop (MinTropical.untrop (C i j) + MinTropical.untrop (V j)) := by
      rw [← MinTropical.trop_untrop (C i j * V j), MinTropical.untrop_mul]
    simp_rw [hprod]
    exact minPlus_sum_inf Finset.univ _
  apply MinTropical.untrop_injective
  rw [MinTropical.untrop_trop]
  exact hval

/-- Associativity of tropical matrix multiplication follows from ordinary matrix multiplication. -/
@[book_ref "p14-cgo-exer-tropical"]
theorem minPlus_matrix_mul_assoc {ι : Type*} [Fintype ι]
    (A B C : Matrix ι ι MinPlus) : (A * B) * C = A * (B * C) :=
  Matrix.mul_assoc A B C

/-- The tropical identity matrix has zero on its diagonal and `+∞` elsewhere. -/
@[book_ref "p14-cgo-exer-tropical"]
theorem minPlus_matrix_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι MinPlus) :
    (1 : Matrix ι ι MinPlus) * A = A ∧ A * (1 : Matrix ι ι MinPlus) = A := by
  constructor
  · exact Matrix.one_mul A
  · exact Matrix.mul_one A

/-- Apply the tropical Bellman operator `T` times to a terminal value function. -/
def bellmanIteration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι MinPlus) : ℕ → (ι → MinPlus) → (ι → MinPlus)
  | 0, V => V
  | T + 1, V => Matrix.mulVec C (bellmanIteration C T V)

/-- Finite-horizon backward induction is multiplication by the `T`th tropical matrix power. -/
@[book_ref "p14-cgo-thm-bellman-tropical"]
theorem finite_horizon_bellman {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι MinPlus) (T : ℕ) (V_T : ι → MinPlus) :
    bellmanIteration C T V_T = Matrix.mulVec (C ^ T) V_T := by
  induction T with
  | zero => simp [bellmanIteration]
  | succ T ih =>
    simp only [bellmanIteration]
    rw [ih]
    rw [Matrix.mulVec_mulVec V_T C (C ^ T)]
    rw [← pow_succ']

/-- The finite min-plus Kleene star, containing all path-cost matrices of lengths `< n`. -/
def tropicalKleeneStar {n : ℕ} (C : Matrix (Fin n) (Fin n) MinPlus) : ℕ → Matrix (Fin n) (Fin n) MinPlus
  | 0 => 0
  | k + 1 => tropicalKleeneStar C k + C ^ k

/-- Finite cycle-pruning condition: every `n`-edge walk costs at least as much as some walk of length `< n`. -/
def NoNegativeCycles {n : ℕ} (C : Matrix (Fin n) (Fin n) MinPlus) (nSteps : ℕ) : Prop :=
  ∀ i j, tropicalKleeneStar C nSteps i j ≤ (C ^ nSteps) i j

/-- Under the finite cycle-pruning condition, the Kleene star is a fixed point of the Bellman map. -/
@[book_ref "p14-cgo-thm-bellman-tropical"]
theorem tropicalKleeneStar_fixedPoint {n : ℕ} (C : Matrix (Fin n) (Fin n) MinPlus) (nSteps : ℕ)
    (hNoNegativeCycles : NoNegativeCycles C nSteps) :
    tropicalKleeneStar C nSteps = 1 + C * tropicalKleeneStar C nSteps := by
  have hstep (k : ℕ) : tropicalKleeneStar C (k + 1) = 1 + C * tropicalKleeneStar C k := by
    induction k with
    | zero => simp [tropicalKleeneStar]
    | succ k ih =>
      change tropicalKleeneStar C (k + 1) + C ^ (k + 1) =
        1 + C * (tropicalKleeneStar C k + C ^ k)
      rw [ih, Matrix.mul_add, ← pow_succ']
      simp [add_assoc]
  have hadd : tropicalKleeneStar C nSteps + C ^ nSteps = tropicalKleeneStar C nSteps := by
    ext i j
    exact MinTropical.add_eq_left (hNoNegativeCycles i j)
  calc
    tropicalKleeneStar C nSteps = tropicalKleeneStar C nSteps + C ^ nSteps := hadd.symm
    _ = tropicalKleeneStar C (nSteps + 1) := rfl
    _ = 1 + C * tropicalKleeneStar C nSteps := hstep nSteps

/-! ## Autonomous Hamiltonian conservation

For a Euclidean state space, the derivative of an autonomous Hamiltonian is represented by its state and costate gradients. Along Hamilton's equations the chain-rule derivative is the sum of two opposite inner products, hence zero; the mean value theorem then gives time-constancy. -/

abbrev HamiltonianState (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The chain-rule derivative of an autonomous Hamiltonian vanishes along Hamilton's equations. -/
@[book_ref "p14-cgo-prop-symplectic-pmp"]
theorem hamiltonian_derivative_zero {n : ℕ}
    (H : HamiltonianState n × HamiltonianState n → ℝ)
    (x p : ℝ → HamiltonianState n)
    (gradX gradP : HamiltonianState n → HamiltonianState n → HamiltonianState n)
    (hH : ∀ t, ∃ D : (HamiltonianState n × HamiltonianState n) →L[ℝ] ℝ,
      HasFDerivAt H D (x t, p t) ∧
      ∀ u v, D (u, v) = ⟪gradX (x t) (p t), u⟫_ℝ + ⟪gradP (x t) (p t), v⟫_ℝ)
    (hx : ∀ t, HasDerivAt x (gradP (x t) (p t)) t)
    (hp : ∀ t, HasDerivAt p (-gradX (x t) (p t)) t) :
    ∀ t, HasDerivAt (fun s => H (x s, p s)) 0 t := by
  intro t
  rcases hH t with ⟨D, hD, hrepr⟩
  have hcurve : HasDerivAt (fun s => (x s, p s))
      (gradP (x t) (p t), -gradX (x t) (p t)) t :=
    (hx t).prodMk (hp t)
  have hchain := hD.comp_hasDerivAt t hcurve
  have hcancel : D (gradP (x t) (p t), -gradX (x t) (p t)) = 0 := by
    rw [hrepr]
    rw [inner_neg_right, real_inner_comm (gradP (x t) (p t)) (gradX (x t) (p t))]
    exact add_neg_cancel _
  change HasDerivAt (fun s => H (x s, p s))
    (D (gradP (x t) (p t), -gradX (x t) (p t))) t at hchain
  exact hchain.congr_deriv hcancel

/-- The autonomous Hamiltonian is constant along every smooth Hamiltonian solution. -/
@[book_ref "p14-cgo-exer-ham"]
theorem hamiltonian_conserved {n : ℕ}
    (H : HamiltonianState n × HamiltonianState n → ℝ)
    (x p : ℝ → HamiltonianState n)
    (gradX gradP : HamiltonianState n → HamiltonianState n → HamiltonianState n)
    (hH : ∀ t, ∃ D : (HamiltonianState n × HamiltonianState n) →L[ℝ] ℝ,
      HasFDerivAt H D (x t, p t) ∧
      ∀ u v, D (u, v) = ⟪gradX (x t) (p t), u⟫_ℝ + ⟪gradP (x t) (p t), v⟫_ℝ)
    (hx : ∀ t, HasDerivAt x (gradP (x t) (p t)) t)
    (hp : ∀ t, HasDerivAt p (-gradX (x t) (p t)) t)
    (s t : ℝ) : H (x s, p s) = H (x t, p t) := by
  let F : ℝ → ℝ := fun q => H (x q, p q)
  have hderiv : ∀ q, HasDerivAt F 0 q := by
    intro q
    simpa [F] using hamiltonian_derivative_zero H x p gradX gradP hH hx hp q
  have hdiff : Differentiable ℝ F := fun q => (hderiv q).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun q => (hderiv q).deriv) s t

end

end Optimization.CategoricalGeometricOptimization
