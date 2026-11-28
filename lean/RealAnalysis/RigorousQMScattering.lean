module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace RealAnalysis.RigorousQMScattering
open scoped InnerProductSpace


/-- The commutator with a positive power, derived by induction from the base CCR. -/
lemma commutator_pow_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q P : H →L[ℂ] H) (c : ℂ)
    (h : Q * P - P * Q = c • (1 : H →L[ℂ] H)) (n : ℕ) :
    Q * P ^ (n + 1) - P ^ (n + 1) * Q = ((((n + 1 : ℕ) : ℂ) * c) • P ^ n) := by
  induction n with
  | zero =>
      simpa using h
  | succ n ih =>
      calc
        Q * P ^ (n + 1 + 1) - P ^ (n + 1 + 1) * Q
            = (Q * P ^ (n + 1) - P ^ (n + 1) * Q) * P +
                P ^ (n + 1) * (Q * P - P * Q) := by
                  rw [pow_succ]
                  noncomm_ring
        _ = (((n + 1 + 1 : ℕ) : ℂ) * c) • P ^ (n + 1) := by
              rw [ih, h]
              rw [smul_mul_assoc, mul_smul_comm]
              simp only [mul_one, pow_succ]
              rw [← add_smul]
              congr 1
              push_cast
              ring_nf

/--
Wintner--Wielandt obstruction: two bounded operators on a nonzero complex normed space
cannot have a nonzero scalar as their commutator. The proof uses the power-commutator
identity and the norm inequality, so it rules out bounded realizations of the infinitesimal CCR.
-/
@[book_ref "p6-qms-def-weyl"]
theorem wintner_wielandt_no_bounded_commutator
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (Q P : H →L[ℂ] H) (c : ℂ) (hc : c ≠ 0) :
    Q * P - P * Q ≠ c • (1 : H →L[ℂ] H) := by
  intro h
  have hpow : ∀ n : ℕ, P ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        intro hnil
        have hcomm := commutator_pow_succ Q P c h n
        have hzero :
            Q * P ^ (n + 1) - P ^ (n + 1) * Q = 0 := by
          rw [hnil]
          simp
        have hsmul : (((n + 1 : ℕ) : ℂ) * c) • P ^ n = 0 := by
          calc
            (((n + 1 : ℕ) : ℂ) * c) • P ^ n =
                Q * P ^ (n + 1) - P ^ (n + 1) * Q := hcomm.symm
            _ = 0 := hzero
        have hcoeff : (((n + 1 : ℕ) : ℂ) * c) ≠ 0 := by
          exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hc
        exact ih ((smul_eq_zero.mp hsmul).resolve_left hcoeff)
  have hnormBound (n : ℕ) :
      (((n + 1 : ℕ) : ℝ) * ‖c‖) * ‖P ^ n‖ ≤
        (2 * ‖Q‖ * ‖P‖) * ‖P ^ n‖ := by
    have hcommNorm :
        ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤
          ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ := by
      calc
        ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤
            ‖Q * P ^ (n + 1)‖ + ‖P ^ (n + 1) * Q‖ := norm_sub_le _ _
        _ ≤ ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    have hpowNorm : ‖P ^ (n + 1)‖ ≤ ‖P ^ n‖ * ‖P‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    have hterm : ‖Q‖ * ‖P ^ (n + 1)‖ ≤ ‖Q‖ * (‖P ^ n‖ * ‖P‖) :=
      mul_le_mul_of_nonneg_left hpowNorm (norm_nonneg Q)
    have hterm' : ‖P ^ (n + 1)‖ * ‖Q‖ ≤ (‖P ^ n‖ * ‖P‖) * ‖Q‖ := by
      simpa [mul_comm] using hterm
    have hupper :
        ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ ≤
          (2 * ‖Q‖ * ‖P‖) * ‖P ^ n‖ := by
      calc
        _ ≤ ‖Q‖ * (‖P ^ n‖ * ‖P‖) + (‖P ^ n‖ * ‖P‖) * ‖Q‖ :=
            add_le_add hterm hterm'
        _ = (2 * ‖Q‖ * ‖P‖) * ‖P ^ n‖ := by ring
    have hcommEq := commutator_pow_succ Q P c h n
    have hnormLower :
        ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ =
          (((n + 1 : ℕ) : ℝ) * ‖c‖) * ‖P ^ n‖ := by
      rw [hcommEq, norm_smul, norm_mul]
      rw [Complex.norm_natCast]
    calc
      (((n + 1 : ℕ) : ℝ) * ‖c‖) * ‖P ^ n‖ =
          ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ := hnormLower.symm
      _ ≤ ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ := hcommNorm
      _ ≤ (2 * ‖Q‖ * ‖P‖) * ‖P ^ n‖ := hupper
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖ / ‖c‖)
  have hn' : 2 * ‖Q‖ * ‖P‖ < (n : ℝ) * ‖c‖ :=
    (div_lt_iff₀ hcpos).mp hn
  have hpowPos : 0 < ‖P ^ n‖ := norm_pos_iff.mpr (hpow n)
  have hcancel :
      (((n + 1 : ℕ) : ℝ) * ‖c‖) ≤ 2 * ‖Q‖ * ‖P‖ :=
    le_of_mul_le_mul_right (hnormBound n) hpowPos
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
  rw [hcast] at hcancel
  have hstrict :
      (n : ℝ) * ‖c‖ < ((n : ℝ) + 1) * ‖c‖ := by
    nlinarith
  linarith [hn', hcancel, hstrict]

/-- The complex phase `exp (i t)` as a nonzero scalar, hence as a group element. -/
noncomputable def expPhaseUnit (t : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.I * (t : ℂ))) (Complex.exp_ne_zero _)

@[simp] theorem expPhaseUnit_zero : expPhaseUnit 0 = 1 := by
  apply Units.ext
  simp [expPhaseUnit]

theorem expPhaseUnit_add (x y : ℝ) :
    expPhaseUnit (x + y) = expPhaseUnit x * expPhaseUnit y := by
  apply Units.ext
  change Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) =
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (y : ℂ))
  rw [← Complex.exp_add (Complex.I * (x : ℂ)) (Complex.I * (y : ℂ))]
  congr 1
  push_cast
  ring

/--
An algebraic Weyl system in a group of unitary operators. The field `scalar` represents
nonzero complex phases centrally; `ccr` is the Weyl relation with phase `exp (-i hbar a b)`.
The group-valued formulation isolates the exact algebraic content from representation theory.
-/
structure WeylSystem (E G : Type*) [AddCommGroup E] [Group G] where
  hbar : ℝ
  hbar_pos : 0 < hbar
  pairing : E → E → ℝ
  pairing_add_left : ∀ a a' b, pairing (a + a') b = pairing a b + pairing a' b
  pairing_add_right : ∀ a b b', pairing a (b + b') = pairing a b + pairing a b'
  scalar : ℂˣ →* G
  scalar_central : ∀ z g, scalar z * g = g * scalar z
  U : E → G
  V : E → G
  U_zero : U 0 = 1
  V_zero : V 0 = 1
  U_add : ∀ a a', U (a + a') = U a * U a'
  V_add : ∀ b b', V (b + b') = V b * V b'
  ccr : ∀ a b,
    U a * V b = scalar (expPhaseUnit (-(hbar * pairing a b))) * V b * U a

namespace WeylSystem

variable {E G : Type*} [AddCommGroup E] [Group G]

noncomputable def phase (W : WeylSystem E G) (t : ℝ) : G :=
  W.scalar (expPhaseUnit t)

theorem phase_add (W : WeylSystem E G) (x y : ℝ) :
    W.phase (x + y) = W.phase x * W.phase y := by
  change W.scalar (expPhaseUnit (x + y)) =
    W.scalar (expPhaseUnit x) * W.scalar (expPhaseUnit y)
  rw [expPhaseUnit_add, map_mul]

@[simp] theorem phase_zero (W : WeylSystem E G) : W.phase 0 = 1 := by
  change W.scalar (expPhaseUnit 0) = 1
  rw [expPhaseUnit_zero, map_one]

theorem phase_commute (W : WeylSystem E G) (t : ℝ) (g : G) :
    W.phase t * g = g * W.phase t :=
  W.scalar_central _ _

/-- Reverse ordering in the Weyl CCR, obtained by inverting its scalar phase. -/
theorem ccr_flip (W : WeylSystem E G) (a b : E) :
    W.V b * W.U a = W.phase (W.hbar * W.pairing a b) * W.U a * W.V b := by
  let θ := W.hbar * W.pairing a b
  have hccr : W.U a * W.V b = W.phase (-θ) * W.V b * W.U a := by
    simpa [θ, phase] using W.ccr a b
  have hphase : W.phase θ * W.phase (-θ) = 1 := by
    rw [← W.phase_add θ (-θ), add_neg_cancel, W.phase_zero]
  calc
    W.V b * W.U a = 1 * (W.V b * W.U a) := by simp
    _ = (W.phase θ * W.phase (-θ)) * (W.V b * W.U a) := by rw [hphase]
    _ = W.phase θ * (W.phase (-θ) * W.V b * W.U a) := by simp [mul_assoc]
    _ = W.phase θ * (W.U a * W.V b) := by rw [← hccr]
    _ = W.phase θ * W.U a * W.V b := by simp [mul_assoc]

/-- The Weyl operators and their projective group multiplication law. -/
noncomputable def weyl (W : WeylSystem E G) (a b : E) : G :=
  W.phase (W.hbar / 2 * W.pairing a b) * W.U a * W.V b

@[book_ref "p6-qms-def-weyl"]
theorem weyl_mul (W : WeylSystem E G) (a b a' b' : E) :
    W.weyl a b * W.weyl a' b' =
      W.phase (W.hbar / 2 * (W.pairing a' b - W.pairing a b')) *
        W.weyl (a + a') (b + b') := by
  let θ₁ := W.hbar / 2 * W.pairing a b
  let θ₂ := W.hbar / 2 * W.pairing a' b'
  let δ := W.hbar * W.pairing a' b
  let θout := W.hbar / 2 * (W.pairing a' b - W.pairing a b')
  let θnew := W.hbar / 2 * W.pairing (a + a') (b + b')
  have hflip := W.ccr_flip a' b
  have hproduct :
      (W.phase θ₁ * W.U a * W.V b) * (W.phase θ₂ * W.U a' * W.V b') =
        W.phase θ₁ * W.phase θ₂ * W.phase δ *
          (W.U a * W.U a' * W.V b * W.V b') := by
    calc
      (W.phase θ₁ * W.U a * W.V b) * (W.phase θ₂ * W.U a' * W.V b')
          = W.phase θ₁ * W.U a * (W.V b * W.phase θ₂) * W.U a' * W.V b' := by
              simp [mul_assoc]
      _ = W.phase θ₁ * W.U a * (W.phase θ₂ * W.V b) * W.U a' * W.V b' := by
            rw [← W.phase_commute θ₂ (W.V b)]
      _ = W.phase θ₁ * (W.U a * W.phase θ₂) * W.V b * W.U a' * W.V b' := by
            simp [mul_assoc]
      _ = W.phase θ₁ * (W.phase θ₂ * W.U a) * W.V b * W.U a' * W.V b' := by
            rw [← W.phase_commute θ₂ (W.U a)]
      _ = W.phase θ₁ * W.phase θ₂ * W.U a * W.V b * W.U a' * W.V b' := by
            simp [mul_assoc]
      _ = W.phase θ₁ * W.phase θ₂ * W.U a * (W.V b * W.U a') * W.V b' := by
            simp [mul_assoc]
      _ = W.phase θ₁ * W.phase θ₂ * W.U a *
            (W.phase δ * W.U a' * W.V b) * W.V b' := by
              rw [hflip]
      _ = W.phase θ₁ * W.phase θ₂ * (W.U a * W.phase δ) *
            W.U a' * W.V b * W.V b' := by
              simp [mul_assoc]
      _ = W.phase θ₁ * W.phase θ₂ * (W.phase δ * W.U a) *
            W.U a' * W.V b * W.V b' := by
              rw [← W.phase_commute δ (W.U a)]
      _ = W.phase θ₁ * W.phase θ₂ * W.phase δ *
            (W.U a * W.U a' * W.V b * W.V b') := by
              simp [mul_assoc]
  have hpair :
      W.pairing (a + a') (b + b') =
        W.pairing a b + W.pairing a b' + W.pairing a' b + W.pairing a' b' := by
    rw [W.pairing_add_left, W.pairing_add_right, W.pairing_add_right]
    ring
  have hangle : θ₁ + θ₂ + δ = θout + θnew := by
    dsimp [θ₁, θ₂, δ, θout, θnew]
    rw [hpair]
    ring
  calc
    W.weyl a b * W.weyl a' b' =
        W.phase θ₁ * W.phase θ₂ * W.phase δ *
          (W.U a * W.U a' * W.V b * W.V b') := by
            simpa [weyl, θ₁, θ₂] using hproduct
    _ = W.phase (θ₁ + θ₂ + δ) *
          (W.U a * W.U a' * W.V b * W.V b') := by
            rw [← W.phase_add θ₁ θ₂, ← W.phase_add (θ₁ + θ₂) δ]
    _ = W.phase (θout + θnew) *
          (W.U a * W.U a' * W.V b * W.V b') := by rw [hangle]
    _ = W.phase θout * W.phase θnew *
          (W.U (a + a') * W.V (b + b')) := by
            rw [← W.phase_add θout θnew]
            simp [mul_assoc, W.U_add, W.V_add]
    _ = W.phase (W.hbar / 2 * (W.pairing a' b - W.pairing a b')) *
          W.weyl (a + a') (b + b') := by
            simp [weyl, θout, θnew, mul_assoc]

end WeylSystem

/--
An isometric linear embedding into a larger Hilbert space, represented by its map laws.
In the scattering application the domain is the absolutely-continuous subspace, so this is
the partial-isometry restriction of a wave operator to its initial space.
-/
structure IsometricEmbedding (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  toFun : X → Y
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ c : ℂ, ∀ x, toFun (c • x) = c • toFun x
  map_norm : ∀ x, ‖toFun x‖ = ‖x‖

namespace IsometricEmbedding

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem injective (e : IsometricEmbedding X Y) : Function.Injective e.toFun := by
  intro x y h
  have hneg : e.toFun (-y) = -e.toFun y := by
    simpa using e.map_smul (-1 : ℂ) y
  have hsub : e.toFun (x - y) = e.toFun x - e.toFun y := by
    rw [sub_eq_add_neg, e.map_add, hneg]
    simp [sub_eq_add_neg]
  have hzero : e.toFun (x - y) = 0 := by
    rw [hsub, h]
    simp
  have hnorm : ‖x - y‖ = 0 := by
    calc
      ‖x - y‖ = ‖e.toFun (x - y)‖ := (e.map_norm _).symm
      _ = 0 := by rw [hzero]; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

noncomputable def preimage (e : IsometricEmbedding X Y) (y : Y)
    (hy : y ∈ Set.range e.toFun) : X :=
  Classical.choose hy

theorem preimage_spec (e : IsometricEmbedding X Y) (y : Y)
    (hy : y ∈ Set.range e.toFun) : e.toFun (e.preimage y hy) = y :=
  Classical.choose_spec hy

end IsometricEmbedding

/--
Two wave operators restricted to the absolutely-continuous free subspace, together with
the intertwining assumptions supplied by the dynamics. Equality of their ranges makes
the scattering map `OmegaPlus⁻¹ * OmegaMinus` a unitary map on the initial space.
-/
structure IsometricWavePair (H₀ H : Type*)
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  omegaPlus : IsometricEmbedding H₀ H
  omegaMinus : IsometricEmbedding H₀ H
  equal_range : Set.range omegaPlus.toFun = Set.range omegaMinus.toFun
  freeEvolution : ℝ → H₀ → H₀
  fullEvolution : ℝ → H → H
  omegaPlus_intertwines : ∀ s x,
    omegaPlus.toFun (freeEvolution s x) = fullEvolution s (omegaPlus.toFun x)
  omegaMinus_intertwines : ∀ s x,
    omegaMinus.toFun (freeEvolution s x) = fullEvolution s (omegaMinus.toFun x)

namespace IsometricWavePair

variable {H₀ H : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem omegaMinus_mem_plus (D : IsometricWavePair H₀ H) (x : H₀) :
    D.omegaMinus.toFun x ∈ Set.range D.omegaPlus.toFun := by
  rw [D.equal_range]
  exact ⟨x, rfl⟩

theorem omegaPlus_mem_minus (D : IsometricWavePair H₀ H) (x : H₀) :
    D.omegaPlus.toFun x ∈ Set.range D.omegaMinus.toFun := by
  rw [← D.equal_range]
  exact ⟨x, rfl⟩

/-- The scattering operator is the inverse of `OmegaPlus` on the common range,
which is exactly `OmegaPlus* OmegaMinus` for isometric wave operators. -/
noncomputable def scattering (D : IsometricWavePair H₀ H) (x : H₀) : H₀ :=
  D.omegaPlus.preimage (D.omegaMinus.toFun x) (D.omegaMinus_mem_plus x)

theorem omegaPlus_scattering (D : IsometricWavePair H₀ H) (x : H₀) :
    D.omegaPlus.toFun (D.scattering x) = D.omegaMinus.toFun x :=
  D.omegaPlus.preimage_spec _ _

noncomputable def scatteringAdjoint (D : IsometricWavePair H₀ H) (x : H₀) : H₀ :=
  D.omegaMinus.preimage (D.omegaPlus.toFun x) (D.omegaPlus_mem_minus x)

theorem omegaMinus_scatteringAdjoint (D : IsometricWavePair H₀ H) (x : H₀) :
    D.omegaMinus.toFun (D.scatteringAdjoint x) = D.omegaPlus.toFun x :=
  D.omegaMinus.preimage_spec _ _

theorem scattering_leftInverse (D : IsometricWavePair H₀ H) (x : H₀) :
    D.scattering (D.scatteringAdjoint x) = x := by
  apply D.omegaPlus.injective
  calc
    D.omegaPlus.toFun (D.scattering (D.scatteringAdjoint x)) =
        D.omegaMinus.toFun (D.scatteringAdjoint x) := D.omegaPlus_scattering _
    _ = D.omegaPlus.toFun x := D.omegaMinus_scatteringAdjoint x

theorem scattering_rightInverse (D : IsometricWavePair H₀ H) (x : H₀) :
    D.scatteringAdjoint (D.scattering x) = x := by
  apply D.omegaMinus.injective
  calc
    D.omegaMinus.toFun (D.scatteringAdjoint (D.scattering x)) =
        D.omegaPlus.toFun (D.scattering x) := D.omegaMinus_scatteringAdjoint _
    _ = D.omegaMinus.toFun x := D.omegaPlus_scattering x

theorem scattering_injective (D : IsometricWavePair H₀ H) :
    Function.Injective D.scattering := by
  intro x y h
  apply D.omegaMinus.injective
  calc
    D.omegaMinus.toFun x = D.omegaPlus.toFun (D.scattering x) :=
      (D.omegaPlus_scattering x).symm
    _ = D.omegaPlus.toFun (D.scattering y) := congrArg D.omegaPlus.toFun h
    _ = D.omegaMinus.toFun y := D.omegaPlus_scattering y

theorem scattering_surjective (D : IsometricWavePair H₀ H) :
    Function.Surjective D.scattering := by
  intro y
  exact ⟨D.scatteringAdjoint y, D.scattering_leftInverse y⟩

theorem scattering_bijective (D : IsometricWavePair H₀ H) :
    Function.Bijective D.scattering := ⟨D.scattering_injective, D.scattering_surjective⟩

theorem scattering_map_add (D : IsometricWavePair H₀ H) (x y : H₀) :
    D.scattering (x + y) = D.scattering x + D.scattering y := by
  apply D.omegaPlus.injective
  calc
    D.omegaPlus.toFun (D.scattering (x + y)) = D.omegaMinus.toFun (x + y) :=
      D.omegaPlus_scattering _
    _ = D.omegaMinus.toFun x + D.omegaMinus.toFun y := D.omegaMinus.map_add _ _
    _ = D.omegaPlus.toFun (D.scattering x) + D.omegaPlus.toFun (D.scattering y) := by
      rw [D.omegaPlus_scattering x, D.omegaPlus_scattering y]
    _ = D.omegaPlus.toFun (D.scattering x + D.scattering y) :=
      (D.omegaPlus.map_add _ _).symm

theorem scattering_map_smul (D : IsometricWavePair H₀ H) (c : ℂ) (x : H₀) :
    D.scattering (c • x) = c • D.scattering x := by
  apply D.omegaPlus.injective
  calc
    D.omegaPlus.toFun (D.scattering (c • x)) = D.omegaMinus.toFun (c • x) :=
      D.omegaPlus_scattering _
    _ = c • D.omegaMinus.toFun x := D.omegaMinus.map_smul c x
    _ = c • D.omegaPlus.toFun (D.scattering x) := by rw [D.omegaPlus_scattering x]
    _ = D.omegaPlus.toFun (c • D.scattering x) :=
      (D.omegaPlus.map_smul c _).symm

theorem scattering_map_norm (D : IsometricWavePair H₀ H) (x : H₀) :
    ‖D.scattering x‖ = ‖x‖ := by
  calc
    ‖D.scattering x‖ = ‖D.omegaPlus.toFun (D.scattering x)‖ :=
      (D.omegaPlus.map_norm _).symm
    _ = ‖D.omegaMinus.toFun x‖ := by rw [D.omegaPlus_scattering x]
    _ = ‖x‖ := D.omegaMinus.map_norm x

/-- A unitary linear isometry of the absolutely-continuous free subspace. -/
def IsUnitaryScatteringMap (D : IsometricWavePair H₀ H) : Prop :=
  (∀ x y, D.scattering (x + y) = D.scattering x + D.scattering y) ∧
  (∀ c : ℂ, ∀ x, D.scattering (c • x) = c • D.scattering x) ∧
  (∀ x, ‖D.scattering x‖ = ‖x‖) ∧ Function.Bijective D.scattering

@[book_ref "p6-qms-prop-intertwining"]
theorem scattering_is_unitary (D : IsometricWavePair H₀ H) :
    IsUnitaryScatteringMap D := by
  exact ⟨D.scattering_map_add, D.scattering_map_smul, D.scattering_map_norm,
    D.scattering_bijective⟩

@[book_ref "p6-qms-prop-intertwining"]
theorem scattering_intertwines (D : IsometricWavePair H₀ H) (s : ℝ) (x : H₀) :
    D.scattering (D.freeEvolution s x) = D.freeEvolution s (D.scattering x) := by
  apply D.omegaPlus.injective
  calc
    D.omegaPlus.toFun (D.scattering (D.freeEvolution s x)) =
        D.omegaMinus.toFun (D.freeEvolution s x) := D.omegaPlus_scattering _
    _ = D.fullEvolution s (D.omegaMinus.toFun x) := D.omegaMinus_intertwines s x
    _ = D.fullEvolution s (D.omegaPlus.toFun (D.scattering x)) := by
      rw [← D.omegaPlus_scattering x]
    _ = D.omegaPlus.toFun (D.freeEvolution s (D.scattering x)) :=
      (D.omegaPlus_intertwines s _).symm

end IsometricWavePair

/--
Algebraic hydrogen-form data: `state` is `u`, `gradient` is `∇u`, and `radialState` models
`(x/|x|)u`. The norm identity and integration-by-parts cross-term are the analytic inputs;
the completed-square identity and lower bound below are proved from real inner-product algebra.
-/
structure HydrogenQuadraticData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Z : ℝ) where
  state : E
  gradient : E
  radialState : E
  radialState_norm : ‖radialState‖ = ‖state‖
  coulomb : ℝ
  integrationByParts : coulomb = -⟪gradient, radialState⟫_ℝ

namespace HydrogenQuadraticData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Z : ℝ}

noncomputable def completedSquare (q : HydrogenQuadraticData E Z) : ℝ :=
  ⟪q.gradient + (Z / 2) • q.radialState, q.gradient + (Z / 2) • q.radialState⟫_ℝ

theorem completedSquare_nonneg (q : HydrogenQuadraticData E Z) :
    0 ≤ q.completedSquare := by
  exact real_inner_self_nonneg

theorem completedSquare_eq (q : HydrogenQuadraticData E Z) :
    q.completedSquare = ‖q.gradient‖ ^ 2 - Z * q.coulomb +
      (Z ^ 2 / 4) * ‖q.state‖ ^ 2 := by
  dsimp [completedSquare]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm q.gradient q.radialState]
  simp only [real_inner_self_eq_norm_sq]
  have hcross : ⟪q.gradient, q.radialState⟫_ℝ = -q.coulomb := by
    linarith [q.integrationByParts]
  have hrad : ‖q.radialState‖ ^ 2 = ‖q.state‖ ^ 2 := by
    rw [q.radialState_norm]
  rw [hcross, hrad]
  ring

end HydrogenQuadraticData

/-- Completing the square proves the sharp hydrogen ground-state form bound. -/
@[book_ref "p6-qms-cor-hydrogen-esa"]
theorem hydrogen_quadratic_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℝ} (q : HydrogenQuadraticData E Z) :
    -(Z ^ 2 / 4) * ‖q.state‖ ^ 2 ≤ ‖q.gradient‖ ^ 2 - Z * q.coulomb := by
  have hnonneg := q.completedSquare_nonneg
  rw [q.completedSquare_eq] at hnonneg
  nlinarith [hnonneg]

/-- The `n`th hydrogen energy level has angular degeneracy `n²`. -/
@[book_ref "p6-qms-prop-hydrogen-spectrum"]
theorem hydrogen_angular_multiplicity (n : ℕ) :
    (∑ l ∈ Finset.range n, (2 * l + 1)) = n ^ 2 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end RealAnalysis.RigorousQMScattering