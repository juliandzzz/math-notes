module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.BooleanFourierAnalysis

open scoped BigOperators InnerProductSpace

/-- The Boolean cube, represented as the additive group `(ZMod 2)^n`. -/
@[book_ref "p16-bf-def-fourier"]
abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- The nontrivial sign character of `ZMod 2`. -/
noncomputable def zmod2SignChar : AddChar (ZMod 2) ℂ where
  toFun z := (-1 : ℂ) ^ z.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add]
    have ha : a.val < 2 := a.val_lt
    have hb : b.val < 2 := b.val_lt
    interval_cases a.val <;> interval_cases b.val <;> norm_num

/-- The character that reads one coordinate of the Boolean cube. -/
noncomputable def coordinateChar {n : ℕ} (i : Fin n) : AddChar (Cube n) ℂ :=
  zmod2SignChar.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod 2) i)

/-- The parity character indexed by a set of coordinates. -/
@[book_ref "p16-bf-def-fourier"]
noncomputable def parityChar {n : ℕ} (s : Finset (Fin n)) : AddChar (Cube n) ℂ :=
  ∏ i ∈ s, coordinateChar i

@[simp] theorem parityChar_apply {n : ℕ} (s : Finset (Fin n)) (x : Cube n) :
    parityChar s x = ∏ i ∈ s, (-1 : ℂ) ^ (x i).val := by
  simp [parityChar, coordinateChar, zmod2SignChar]

/-- The unnormalized finite-group Fourier transform. -/
noncomputable def fourierTransform {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * χ (-x)

/-- Normalized Fourier-Walsh coefficient, indexed by a character (equivalently a parity subset). -/
@[book_ref "p16-bf-def-fourier"]
noncomputable def fourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  fourierTransform f χ / (Fintype.card G : ℂ)

/-- In the exponent-two cube, every additive character is its own inverse. -/
theorem cube_neg_eq_self {n : ℕ} (x : Cube n) : -x = x := by
  funext i
  change -(x i) = x i
  calc
    -(x i) = (-1 : ZMod 2) * x i := by ring
    _ = (1 : ZMod 2) * x i := by rw [show (-1 : ZMod 2) = 1 by decide]
    _ = x i := by ring

theorem cube_char_inv_eq_self {n : ℕ} (χ : AddChar (Cube n) ℂ) : χ⁻¹ = χ := by
  ext x
  simp [cube_neg_eq_self]

/-- Character orthogonality for the uniform inner product on the cube. -/
@[book_ref "p16-bf-prop-parseval"]
theorem character_orthonormality {n : ℕ} (χ ψ : AddChar (Cube n) ℂ) :
    ⟪(χ : Cube n → ℂ), ψ⟫ₙ_[ℂ] = if χ = ψ then 1 else 0 := by
  exact AddChar.wInner_cWeight_eq_boole χ ψ

/-- The Boolean cube has `2^n` points. -/
theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

/-- The finite-group bilinear Parseval identity before normalization. -/
theorem fourier_parseval_bilinear {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, fourierTransform f χ * fourierTransform g χ⁻¹) =
      (Fintype.card G : ℂ) * ∑ x : G, f x * g x := by
  classical
  have hcombine (χ : AddChar G ℂ) (x y : G) :
      χ (-x) * χ y = χ (y - x) := by
    calc
      χ (-x) * χ y = χ (-x + y) := (AddChar.map_add_eq_mul χ (-x) y).symm
      _ = χ (y - x) := by congr 1; abel
  calc
    (∑ χ : AddChar G ℂ, fourierTransform f χ * fourierTransform g χ⁻¹) =
        ∑ χ : AddChar G ℂ, ∑ x : G, ∑ y : G, f x * χ (-x) * (g y * χ y) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp [fourierTransform, Finset.sum_mul_sum, AddChar.inv_apply, neg_neg]
    _ = ∑ x : G, ∑ χ : AddChar G ℂ, ∑ y : G, f x * χ (-x) * (g y * χ y) := by
      simpa using (Finset.sum_comm
        (s := (Finset.univ : Finset (AddChar G ℂ))) (t := (Finset.univ : Finset G))
        (f := fun χ x => ∑ y : G, f x * χ (-x) * (g y * χ y)))
    _ = ∑ x : G, ∑ y : G, ∑ χ : AddChar G ℂ, f x * χ (-x) * (g y * χ y) := by
      apply Finset.sum_congr rfl
      intro x _
      simpa using (Finset.sum_comm
        (s := (Finset.univ : Finset (AddChar G ℂ))) (t := (Finset.univ : Finset G))
        (f := fun χ y => f x * χ (-x) * (g y * χ y)))
    _ = ∑ x : G, ∑ y : G, (f x * g y) * ∑ χ : AddChar G ℂ, χ (y - x) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        ∑ χ : AddChar G ℂ, f x * χ (-x) * (g y * χ y) =
            ∑ χ : AddChar G ℂ, (f x * g y) * χ (y - x) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [show f x * χ (-x) * (g y * χ y) = (f x * g y) * (χ (-x) * χ y) by ring]
          rw [hcombine]
        _ = (f x * g y) * ∑ χ : AddChar G ℂ, χ (y - x) :=
          (Finset.mul_sum _ _ _).symm
    _ = ∑ x : G, f x * (g x * (Fintype.card G : ℂ)) := by
      simp_rw [AddChar.sum_apply_eq_ite]
      simp [sub_eq_zero, eq_comm, mul_assoc]
    _ = (Fintype.card G : ℂ) * ∑ x : G, f x * g x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Normalized bilinear Plancherel/Parseval for a finite abelian group. -/
@[book_ref "p16-bf-prop-parseval"]
theorem normalized_parseval_bilinear {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, fourierCoeff f χ * fourierCoeff g χ⁻¹) =
      (∑ x : G, f x * g x) / (Fintype.card G : ℂ) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ χ : AddChar G ℂ, (fourierTransform f χ / (Fintype.card G : ℂ)) *
      (fourierTransform g χ⁻¹ / (Fintype.card G : ℂ))) = _
  calc
    (∑ χ : AddChar G ℂ, (fourierTransform f χ / (Fintype.card G : ℂ)) *
        (fourierTransform g χ⁻¹ / (Fintype.card G : ℂ))) =
      (∑ χ : AddChar G ℂ, fourierTransform f χ * fourierTransform g χ⁻¹) /
        (Fintype.card G : ℂ) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro χ hχ
      ring
    _ = (∑ x : G, f x * g x) / (Fintype.card G : ℂ) := by
      rw [fourier_parseval_bilinear]
      field_simp [hN]

/-- Parseval on the Boolean cube, with frequencies indexed by all parity characters. -/
@[book_ref "p16-bf-prop-parseval"]
theorem cube_parseval (n : ℕ) (f g : Cube n → ℂ) :
    (∑ χ : AddChar (Cube n) ℂ, fourierCoeff f χ * fourierCoeff g χ) =
      (∑ x : Cube n, f x * g x) / (2 ^ n : ℂ) := by
  calc
    (∑ χ : AddChar (Cube n) ℂ, fourierCoeff f χ * fourierCoeff g χ) =
        ∑ χ : AddChar (Cube n) ℂ, fourierCoeff f χ * fourierCoeff g χ⁻¹ := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [cube_char_inv_eq_self]
    _ = (∑ x : Cube n, f x * g x) / (2 ^ n : ℂ) := by
      simpa [cube_card] using normalized_parseval_bilinear f g

/-- Parity characters on the one-bit Boolean cube; `false` indexes the empty set. -/
@[book_ref "p16-bf-def-fourier"]
def parity1 (s x : Bool) : ℝ := if s && x then -1 else 1

/-- The normalized one-bit Fourier--Walsh coefficient. -/
@[book_ref "p16-bf-def-fourier"]
noncomputable def fourier1 (f : Bool → ℝ) (s : Bool) : ℝ :=
  (f false * parity1 s false + f true * parity1 s true) / 2

noncomputable def average1 (f : Bool → ℝ) : ℝ := (f false + f true) / 2

/-- Variance on the one-bit cube. -/
@[book_ref "p16-bf-prop-parseval"]
noncomputable def variance1 (f : Bool → ℝ) : ℝ :=
  average1 (fun x => (f x - average1 f) ^ 2)

/-- Coordinate influence on the one-bit cube, as a uniform probability. -/
@[book_ref "p16-bf-def-influence"]
noncomputable def coordinateInfluence1 (f : Bool → ℝ) : ℝ :=
  average1 (fun x => if f x ≠ f (!x) then 1 else 0)

/-- Total influence in dimension one is its unique coordinate influence. -/
@[book_ref "p16-bf-def-influence"]
noncomputable def totalInfluence1 (f : Bool → ℝ) : ℝ := coordinateInfluence1 f

/-- Dirichlet energy with the conventional `1/4` normalization. -/
@[book_ref "p16-bf-prop-poincare"]
noncomputable def dirichlet1 (f : Bool → ℝ) : ℝ :=
  average1 (fun x => (f x - f (!x)) ^ 2) / 4

/-- The one-bit noise operator, diagonal in the Walsh basis. -/
@[book_ref "p16-bf-def-noise"]
noncomputable def noiseOperator1 (ρ : ℝ) (f : Bool → ℝ) (x : Bool) : ℝ :=
  fourier1 f false + ρ * fourier1 f true * parity1 true x

/-- One-bit noise stability as the uniform correlation with the noise operator. -/
@[book_ref "p16-bf-def-noise"]
noncomputable def noiseStability1 (ρ : ℝ) (f : Bool → ℝ) : ℝ :=
  average1 (fun x => f x * noiseOperator1 ρ f x)

theorem fourier1_is_expect (f : Bool → ℝ) (s : Bool) :
    fourier1 f s = Finset.univ.expect (fun x : Bool => f x * parity1 s x) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [fourier1, parity1]
  ring

theorem fourier1_nontrivial (f : Bool → ℝ) :
    fourier1 f true = (f false - f true) / 2 := by
  simp [fourier1, parity1]
  ring

theorem variance1_fourier (f : Bool → ℝ) : variance1 f = fourier1 f true ^ 2 := by
  unfold variance1 average1
  simp [fourier1, parity1]
  ring

theorem dirichlet1_fourier (f : Bool → ℝ) : dirichlet1 f = fourier1 f true ^ 2 := by
  unfold dirichlet1 average1
  simp [fourier1, parity1]
  ring

/-- Dimension-one spectral Poincare identity: variance equals the degree-weighted spectrum. -/
@[book_ref "p16-bf-prop-poincare"]
theorem variance1_totalInfluence (f : Bool → ℝ) :
    variance1 f = ∑ s : Bool, (if s then 1 else 0) * fourier1 f s ^ 2 := by
  rw [variance1_fourier]
  simp

/-- In dimension one the Dirichlet form is exactly the variance. -/
@[book_ref "p16-bf-prop-poincare"]
theorem boolean_poincare_1d (f : Bool → ℝ) : variance1 f = dirichlet1 f := by
  rw [variance1_fourier, dirichlet1_fourier]

/-- Fourier degree of a frequency on the Boolean cube, counted by nontrivial coordinates. -/
@[book_ref "p16-bf-def-influence"]
noncomputable def frequencyDegree {n : ℕ} (χ : AddChar (Cube n) ℂ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => χ (Pi.single i (1 : ZMod 2)) ≠ 1).card

/-- Every element of `ZMod 2` is either zero or one. -/
theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have hzval : z.val ≠ 0 := (ZMod.val_ne_zero z).mpr hz
    have hlt : z.val < 2 := ZMod.val_lt z
    have hval : z.val = 1 := by omega
    apply ZMod.val_injective 2
    change z.val = 1
    exact hval

/-- A nontrivial Boolean-cube character is nontrivial on some coordinate. -/
theorem frequencyDegree_pos_of_ne_one {n : ℕ} (χ : AddChar (Cube n) ℂ) (hχ : χ ≠ 1) :
    0 < frequencyDegree χ := by
  classical
  by_contra hpos
  have hdeg : frequencyDegree χ = 0 := by omega
  have hempty :
      (Finset.univ.filter fun i : Fin n => χ (Pi.single i (1 : ZMod 2)) ≠ 1) = ∅ :=
    Finset.card_eq_zero.mp hdeg
  have hcoord (i : Fin n) : χ (Pi.single i (1 : ZMod 2)) = 1 := by
    by_contra hne
    have hi : i ∈ (Finset.univ.filter fun j : Fin n => χ (Pi.single j (1 : ZMod 2)) ≠ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hempty] at hi
    simp at hi
  have hsingle (i : Fin n) (z : ZMod 2) : χ (Pi.single i z) = 1 := by
    rcases zmod2_eq_zero_or_one z with hz | hz
    · simp [hz]
    · simpa [hz] using hcoord i
  have hx (x : Cube n) : x = ∑ i : Fin n, Pi.single i (x i) := by
    funext j
    simp [Fintype.sum_pi_single]
  have hsum (s : Finset (Fin n)) (x : Cube n) :
      χ (∑ i ∈ s, Pi.single i (x i)) = ∏ i ∈ s, χ (Pi.single i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]
  have hchar : ∀ x : Cube n, χ x = 1 := by
    intro x
    rw [hx x, hsum Finset.univ x]
    simp [hsingle]
  apply hχ
  ext x
  exact hchar x

/-- Poincare's spectral weight inequality for any real coefficient family on cube frequencies. -/
@[book_ref "p16-bf-prop-poincare"]
theorem spectral_poincare_core {n : ℕ} (c : AddChar (Cube n) ℂ → ℝ) :
    (∑ χ : AddChar (Cube n) ℂ, if χ = 1 then 0 else c χ ^ 2) ≤
      ∑ χ : AddChar (Cube n) ℂ, (frequencyDegree χ : ℝ) * c χ ^ 2 := by
  classical
  apply Finset.sum_le_sum
  intro χ hχ
  by_cases htriv : χ = 1
  · simp [htriv, frequencyDegree]
  · have hdeg := frequencyDegree_pos_of_ne_one χ htriv
    have hdegR : (1 : ℝ) ≤ (frequencyDegree χ : ℝ) := by exact_mod_cast hdeg
    have hsq : 0 ≤ c χ ^ 2 := sq_nonneg (c χ)
    simp [htriv]
    nlinarith [mul_le_mul_of_nonneg_right hdegR hsq]

/-- Away from level one, the Kalai stability weight is strictly larger than `-1/3`. -/
theorem arrow_level_weight_pos {d : ℕ} (hd : d ≠ 1) :
    0 < (-1 / 3 : ℝ) ^ d + 1 / 3 := by
  by_cases h0 : d = 0
  · simp [h0]
    norm_num
  · have hd2 : 2 ≤ d := by omega
    have habs : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    have hpow : |(-1 / 3 : ℝ) ^ d| ≤ 1 / 9 := by
      calc
        |(-1 / 3 : ℝ) ^ d| = |(-1 / 3 : ℝ)| ^ d := by rw [abs_pow]
        _ = (1 / 3 : ℝ) ^ d := by rw [habs]
        _ ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
        _ = 1 / 9 := by norm_num
    have hlow : -(1 / 9 : ℝ) ≤ (-1 / 3 : ℝ) ^ d := by
      calc
        -(1 / 9 : ℝ) ≤ -|(-1 / 3 : ℝ) ^ d| := by nlinarith [hpow]
        _ ≤ (-1 / 3 : ℝ) ^ d := neg_abs_le _
    nlinarith

/-- Kalai's key Fourier equality case: if a real spectrum has unit total mass and
`(-1/3)`-noise stability `-1/3`, every coefficient outside level one vanishes.
This is the spectral rigidity step of the Arrow argument; it does not encode the social-choice
profile-to-stability reduction or the final dictatorship classification. -/
@[book_ref "p16-bf-thm-arrow"]
theorem arrow_stability_forces_level_one {n : ℕ}
    (c : AddChar (Cube n) ℂ → ℝ)
    (henergy : (∑ χ : AddChar (Cube n) ℂ, c χ ^ 2) = 1)
    (hstab : (∑ χ : AddChar (Cube n) ℂ, (-1 / 3 : ℝ) ^ frequencyDegree χ * c χ ^ 2) = -1 / 3) :
    ∀ χ, frequencyDegree χ ≠ 1 → c χ = 0 := by
  classical
  have hsplit :
      (∑ χ : AddChar (Cube n) ℂ, ((-1 / 3 : ℝ) ^ frequencyDegree χ + 1 / 3) * c χ ^ 2) =
        (∑ χ : AddChar (Cube n) ℂ, (-1 / 3 : ℝ) ^ frequencyDegree χ * c χ ^ 2) +
          (1 / 3 : ℝ) * (∑ χ : AddChar (Cube n) ℂ, c χ ^ 2) := by
    calc
      _ = (∑ χ : AddChar (Cube n) ℂ, (-1 / 3 : ℝ) ^ frequencyDegree χ * c χ ^ 2) +
            ∑ χ : AddChar (Cube n) ℂ, (1 / 3 : ℝ) * c χ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro χ hχ
        ring
      _ = _ := by
        congr 1
        rw [← Finset.mul_sum]
  have hzero :
      (∑ χ : AddChar (Cube n) ℂ, ((-1 / 3 : ℝ) ^ frequencyDegree χ + 1 / 3) * c χ ^ 2) = 0 := by
    rw [hsplit, hstab, henergy]
    norm_num
  have hnonneg (χ : AddChar (Cube n) ℂ) (hχ : χ ∈ Finset.univ) :
      0 ≤ ((-1 / 3 : ℝ) ^ frequencyDegree χ + 1 / 3) * c χ ^ 2 := by
    by_cases hd : frequencyDegree χ = 1
    · norm_num [hd]
    · exact mul_nonneg (le_of_lt (arrow_level_weight_pos hd)) (sq_nonneg (c χ))
  intro χ hdegree
  by_contra hc
  have htermPos : 0 < ((-1 / 3 : ℝ) ^ frequencyDegree χ + 1 / 3) * c χ ^ 2 :=
    mul_pos (arrow_level_weight_pos hdegree) (sq_pos_of_ne_zero hc)
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ χ)
  rw [hzero] at hle
  linarith

/-- The full-cube noise operator, defined by its diagonal action on Fourier characters. -/
@[book_ref "p16-bf-def-noise"]
noncomputable def cubeNoiseOperator {n : ℕ} (ρ : ℝ) (f : Cube n → ℂ) (x : Cube n) : ℂ :=
  ∑ χ : AddChar (Cube n) ℂ, (ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x

/-- Noise stability on the cube, using the uniform average inner product. -/
@[book_ref "p16-bf-def-noise"]
noncomputable def cubeNoiseStability {n : ℕ} (ρ : ℝ) (f : Cube n → ℂ) : ℂ :=
  (∑ x : Cube n, f x * cubeNoiseOperator ρ f x) / (Fintype.card (Cube n) : ℂ)

theorem cube_noise_stability_fourier {n : ℕ} (ρ : ℝ) (f : Cube n → ℂ) :
    cubeNoiseStability ρ f =
      ∑ χ : AddChar (Cube n) ℂ, (ρ : ℂ) ^ frequencyDegree χ * (fourierCoeff f χ) ^ 2 := by
  classical
  let N : ℂ := (Fintype.card (Cube n) : ℂ)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast Fintype.card_ne_zero
  have hcoef (χ : AddChar (Cube n) ℂ) :
      (∑ x : Cube n, f x * χ x) = N * fourierCoeff f χ := by
    unfold fourierCoeff fourierTransform N
    simp_rw [cube_neg_eq_self]
    field_simp [hN]
  have hsum :
      (∑ x : Cube n, f x * cubeNoiseOperator ρ f x) =
        ∑ χ : AddChar (Cube n) ℂ, N * ((ρ : ℂ) ^ frequencyDegree χ * (fourierCoeff f χ) ^ 2) := by
    unfold cubeNoiseOperator
    calc
      (∑ x : Cube n, f x *
          ∑ χ : AddChar (Cube n) ℂ, (ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x) =
          ∑ x : Cube n, ∑ χ : AddChar (Cube n) ℂ,
            f x * ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
      _ = ∑ χ : AddChar (Cube n) ℂ, ∑ x : Cube n,
            f x * ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x) := by
        exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun x χ => f x * ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x))
      _ = ∑ χ : AddChar (Cube n) ℂ,
            N * ((ρ : ℂ) ^ frequencyDegree χ * (fourierCoeff f χ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro χ hχ
        calc
          (∑ x : Cube n, f x * ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x)) =
              ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ) *
                ∑ x : Cube n, f x * χ x := by
            calc
              (∑ x : Cube n, f x * ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ * χ x)) =
                  ∑ x : Cube n, ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ) * (f x * χ x) := by
                apply Finset.sum_congr rfl
                intro x hx
                ring
              _ = ((ρ : ℂ) ^ frequencyDegree χ * fourierCoeff f χ) *
                    ∑ x : Cube n, f x * χ x := by rw [Finset.mul_sum]
          _ = N * ((ρ : ℂ) ^ frequencyDegree χ * (fourierCoeff f χ) ^ 2) := by
            rw [hcoef χ]
            ring
  unfold cubeNoiseStability
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ hχ
  field_simp [hN]
  simp [N]
  ring


/-- Spectral noise stability identity on the one-bit cube. -/
@[book_ref "p16-bf-def-noise"]
theorem noise_stability1_fourier (ρ : ℝ) (f : Bool → ℝ) :
    noiseStability1 ρ f = fourier1 f false ^ 2 + ρ * fourier1 f true ^ 2 := by
  unfold noiseStability1 average1 noiseOperator1
  simp [fourier1, parity1]
  ring

def xor1 (x y : Bool) : Bool := Bool.xor x y

/-- The one-bit BLR correlation equals the sum of the cubes of the two Fourier coefficients. -/
@[book_ref "p16-bf-exer-blr"]
noncomputable def blrCorrelation1 (f : Bool → ℝ) : ℝ :=
  (∑ x : Bool, ∑ y : Bool, f x * f y * f (xor1 x y)) / 4

@[book_ref "p16-bf-exer-blr"]
theorem blr_fourier_identity1 (f : Bool → ℝ) :
    blrCorrelation1 f = fourier1 f false ^ 3 + fourier1 f true ^ 3 := by
  simp [blrCorrelation1, xor1, fourier1, parity1]
  ring

/-- The one-bit `(2,4)` Bonami--Beckner inequality in fourth-moment form.
For `f(x)=a+bx`, applying noise of correlation `ρ` contracts the fourth moment
whenever `ρ² ≤ 1/3`. -/
@[book_ref "p16-bf-thm-hypercontractivity"]
theorem one_bit_bonami_beckner (a b ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3) :
    ((a + ρ * b) ^ 4 + (a - ρ * b) ^ 4) / 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hab : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hρ4 : ρ ^ 4 ≤ 1 := by
    calc
      ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
      _ ≤ (1 / 3 : ℝ) * ρ ^ 2 := mul_le_mul_of_nonneg_right hρ hρ2
      _ ≤ (1 / 3 : ℝ) * (1 / 3) := mul_le_mul_of_nonneg_left hρ (by norm_num)
      _ ≤ 1 := by norm_num
  have hcross : 6 * ρ ^ 2 * a ^ 2 * b ^ 2 ≤ 2 * a ^ 2 * b ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hρ hab]
  have hlast : ρ ^ 4 * b ^ 4 ≤ b ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hρ4 (sq_nonneg (b ^ 2))
    nlinarith [h]
  nlinarith [hcross, hlast]

end TheoreticalComputerScience.BooleanFourierAnalysis
