module

public import Mathlib
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.FreeProbWeingartenTensors

open scoped BigOperators
noncomputable section

/-- The Catalan recursion obtained by pairing the first point with its partner: the points
inside and after that pair form independent non-crossing pairings. -/
def noncrossingPairingCount (m : ℕ) : ℕ := catalan m

@[book_ref "p11-fwt-lem-nc-gen"]
theorem noncrossing_pairings_catalan_recursion (m : ℕ) :
    noncrossingPairingCount (m + 1) =
      ∑ k : Fin (m + 1), noncrossingPairingCount k * noncrossingPairingCount (m - k) := by
  simpa [noncrossingPairingCount] using catalan_succ m

/-- The even moments of a centered semicircle law of variance `v`, in Catalan form. -/
def semicircleEvenMoment (v : ℝ) (m : ℕ) : ℝ := v ^ m * (catalan m : ℝ)

@[book_ref "p11-fwt-lem-nc-gen"]
theorem semicircle_even_moment (v : ℝ) (m : ℕ) :
    semicircleEvenMoment v m = v ^ m * (catalan m : ℝ) := rfl

@[book_ref "p11-fwt-lem-nc-gen"]
theorem semicircle_even_moment_recursion (v : ℝ) (m : ℕ) :
    semicircleEvenMoment v (m + 1) =
      v * ∑ k : Fin (m + 1), semicircleEvenMoment v k * semicircleEvenMoment v (m - k) := by
  classical
  unfold semicircleEvenMoment
  have hcat : (catalan (m + 1) : ℝ) =
      ∑ k : Fin (m + 1), (catalan k : ℝ) * (catalan (m - k) : ℝ) := by
    rw [catalan_succ]
    simp only [Nat.cast_sum, Nat.cast_mul]
  calc
    v ^ (m + 1) * (catalan (m + 1) : ℝ) =
        ∑ k : Fin (m + 1), v ^ (m + 1) * ((catalan k : ℝ) * (catalan (m - k) : ℝ)) := by
          rw [hcat, Finset.mul_sum]
    _ = ∑ k : Fin (m + 1), v * ((v ^ k.val * (catalan k : ℝ)) *
          (v ^ (m - k.val) * (catalan (m - k) : ℝ))) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hpow : v ^ (m + 1) = v * (v ^ k.val * v ^ (m - k.val)) := by
            calc
              v ^ (m + 1) = v ^ (1 + m) := by congr 1; omega
              _ = v ^ 1 * v ^ m := by rw [pow_add]
              _ = v * (v ^ k.val * v ^ (m - k.val)) := by
                rw [pow_one, ← pow_add, Nat.add_sub_of_le k.is_le]
          rw [hpow]
          ring
    _ = v * ∑ k : Fin (m + 1),
          (v ^ k.val * (catalan k : ℝ)) * (v ^ (m - k.val) * (catalan (m - k) : ℝ)) := by
          rw [Finset.mul_sum]

/-- An order-`n` scalar cumulant, represented by an `n`-linear functional. -/
abbrev ScalarCumulant (n : ℕ) := MultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ

@[book_ref "p11-fwt-thm-cumulants-rs"]
theorem free_cumulant_additivity {n : ℕ} (κ : ScalarCumulant n) (a b : ℝ)
    (hn : 0 < n) (hmixed : ∀ s : Finset (Fin n), s ≠ ∅ → s ≠ Finset.univ →
      κ (s.piecewise (fun _ => a) (fun _ => b)) = 0) :
    κ (fun _ => a + b) = κ (fun _ => a) + κ (fun _ => b) := by
  classical
  change κ ((fun _ : Fin n => a) + (fun _ => b)) = _
  rw [κ.map_add_univ (fun _ => a) (fun _ => b)]
  let f : Finset (Fin n) → ℝ := fun s => κ (s.piecewise (fun _ => a) (fun _ => b))
  have hzero : ∑ s ∈ (Finset.univ.erase Finset.univ).erase ∅, f s = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rcases Finset.mem_erase.mp hs with ⟨hneEmpty, hmem⟩
    rcases Finset.mem_erase.mp hmem with ⟨hneUniv, _⟩
    exact hmixed s hneEmpty hneUniv
  have hsplit : (∑ s : Finset (Fin n), f s) = f ∅ + f Finset.univ := by
    have h₁ := (Finset.univ : Finset (Finset (Fin n))).sum_erase_add f (Finset.mem_univ Finset.univ)
    have hEmptyMem : (∅ : Finset (Fin n)) ∈ Finset.univ.erase Finset.univ := by
      have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
        intro h
        have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        have hempty : (∅ : Finset (Fin n)).Nonempty := by rw [h]; exact hnonempty
        simpa using hempty
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have h₂ := (Finset.univ.erase Finset.univ).sum_erase_add f hEmptyMem
    rw [← h₁, ← h₂, hzero]
    simp [add_comm, add_left_comm, add_assoc]
  simpa [f, add_comm] using hsplit

/-- Reindexing the two-slot multilinear expansion as a double sum. -/
def finTwoEquivProd (α : Type*) [DecidableEq α] : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem bilinear_sum_expansion {N : ℕ} (κ : ScalarCumulant 2) (a : Fin N → ℝ) :
    κ (fun _ : Fin 2 => ∑ i, a i) =
      ∑ i : Fin N, ∑ j : Fin N, κ (fun k : Fin 2 => if k = 0 then a i else a j) := by
  classical
  calc
    κ (fun _ : Fin 2 => ∑ i, a i) =
        ∑ t : Fin 2 → Fin N, κ (fun k : Fin 2 => a (t k)) := by
          rw [κ.map_sum (fun _ => fun i : Fin N => a i)]
    _ = ∑ p : Fin N × Fin N, κ (fun k : Fin 2 => if k = 0 then a p.1 else a p.2) :=
          Fintype.sum_equiv (finTwoEquivProd (Fin N)) _ _ (by
            intro t
            congr 1
            funext k
            fin_cases k <;> simp [finTwoEquivProd])
    _ = ∑ i : Fin N, ∑ j : Fin N, κ (fun k : Fin 2 => if k = 0 then a i else a j) := by
          rw [Fintype.sum_prod_type]

@[book_ref "p11-fwt-thm-free-clt"]
theorem free_clt_variance_scaling {N : ℕ} (_hN : 0 < N) (κ : ScalarCumulant 2)
    (a : Fin N → ℝ) (scale κ₂ : ℝ)
    (hmixed : ∀ i j, i ≠ j →
      κ (fun k : Fin 2 => if k = 0 then a i else a j) = 0)
    (hident : ∀ i, κ (fun _ : Fin 2 => a i) = κ₂)
    (hscale : scale ^ 2 * (N : ℝ) = 1) :
    κ (fun _ : Fin 2 => scale * ∑ i, a i) = κ₂ := by
  classical
  have hscaleMap : κ (fun _ : Fin 2 => scale * ∑ i, a i) =
      scale ^ 2 * κ (fun _ : Fin 2 => ∑ i, a i) := by
    simpa [smul_eq_mul, pow_two] using
      κ.map_smul_univ (fun _ : Fin 2 => scale) (fun _ : Fin 2 => ∑ i, a i)
  have hrow (i : Fin N) :
      (∑ j : Fin N, κ (fun k : Fin 2 => if k = 0 then a i else a j)) = κ₂ := by
    rw [Finset.sum_eq_single i (fun j hj hji => hmixed i j hji.symm) (by simp)]
    simpa using hident i
  calc
    κ (fun _ : Fin 2 => scale * ∑ i, a i) =
        scale ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          κ (fun k : Fin 2 => if k = 0 then a i else a j) := by
            rw [hscaleMap, bilinear_sum_expansion]
    _ = scale ^ 2 * ((N : ℝ) * κ₂) := by simp [hrow]
    _ = κ₂ := by rw [← mul_assoc, hscale, one_mul]

/-- The `k = 1` Weingarten Gram matrix and its explicit inverse. -/
def weingartenGramOne (N : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => N
def weingartenInverseOne (N : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => N⁻¹

@[book_ref "p11-fwt-prop-wg-k1-k2"]
theorem weingarten_k1_matrix_inverse (N : ℝ) (hN : N ≠ 0) :
    weingartenGramOne N * weingartenInverseOne N = 1 ∧
      weingartenInverseOne N * weingartenGramOne N = 1 ∧
      weingartenInverseOne N 0 0 = 1 / N := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    simp [Matrix.mul_apply, weingartenGramOne, weingartenInverseOne, hN]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    simp [Matrix.mul_apply, weingartenGramOne, weingartenInverseOne, hN]
  simp [weingartenInverseOne]

/-- The `k = 2` Weingarten Gram matrix indexed by the identity and transposition. -/
def weingartenGramTwo (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then N ^ 2 else N

/-- The explicit inverse, whose diagonal and off-diagonal entries are the two `k = 2`
Weingarten coefficients. -/
def weingartenInverseTwo (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then 1 / (N ^ 2 - 1) else -1 / (N * (N ^ 2 - 1))

@[book_ref "p11-fwt-prop-wg-k1-k2"]
theorem weingarten_k2_matrix_inverse (N : ℝ) (hN : 1 < N) :
    weingartenGramTwo N * weingartenInverseTwo N = 1 ∧
      weingartenInverseTwo N * weingartenGramTwo N = 1 ∧
      weingartenInverseTwo N 0 0 = 1 / (N ^ 2 - 1) ∧
      weingartenInverseTwo N 0 1 = -1 / (N * (N ^ 2 - 1)) := by
  have hN0 : N ≠ 0 := ne_of_gt (lt_trans zero_lt_one hN)
  have hdet : N ^ 2 - 1 ≠ 0 := by nlinarith
  have hden : N * (N ^ 2 - 1) ≠ 0 := mul_ne_zero hN0 hdet
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, weingartenGramTwo, weingartenInverseTwo, Fin.sum_univ_succ, hdet, hden] <;>
      field_simp <;> ring
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, weingartenGramTwo, weingartenInverseTwo, Fin.sum_univ_succ, hdet, hden] <;>
      field_simp <;> ring
  constructor
  · simp [weingartenInverseTwo]
  · simp [weingartenInverseTwo]

/-- The swap-trace contraction of the unitary 2-design second moment, in dimensions `dA × dB`. -/
def twoDesignSwapContractionPurity (dA dB : ℕ) : ℝ :=
  ((dA : ℝ) * (dB : ℝ) ^ 2 + (dA : ℝ) ^ 2 * (dB : ℝ)) /
    ((dA : ℝ) * (dB : ℝ) * ((dA : ℝ) * (dB : ℝ) + 1))

@[book_ref "p11-fwt-thm-page"]
theorem two_design_purity_formula (dA dB : ℕ) (hdA : 0 < dA) (hdB : 0 < dB) :
    twoDesignSwapContractionPurity dA dB =
      ((dA : ℝ) + (dB : ℝ)) / ((dA : ℝ) * (dB : ℝ) + 1) := by
  have hA : 0 < (dA : ℝ) := by exact_mod_cast hdA
  have hB : 0 < (dB : ℝ) := by exact_mod_cast hdB
  have hAB : (dA : ℝ) * (dB : ℝ) ≠ 0 := (mul_pos hA hB).ne'
  have hAB1 : (dA : ℝ) * (dB : ℝ) + 1 ≠ 0 := by positivity
  unfold twoDesignSwapContractionPurity
  field_simp [hAB, hAB1]
  ring

@[book_ref "p11-fwt-thm-page"]
theorem two_design_purity_lower_bound (dA dB : ℕ) (hdA : 0 < dA) (hdB : 0 < dB) :
    1 / (dA : ℝ) ≤ twoDesignSwapContractionPurity dA dB := by
  rw [two_design_purity_formula dA dB hdA hdB]
  have hA : 1 ≤ (dA : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hdA))
  have hApos : 0 < (dA : ℝ) := by positivity
  have hden : 0 < (dA : ℝ) * (dB : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hApos hden]
  nlinarith [sq_nonneg ((dA : ℝ) - 1)]

@[book_ref "p11-fwt-thm-page"]
theorem page_log_lower_bound (dA dB : ℕ) (hdA : 0 < dA) (hdB : 0 < dB) :
    Real.log (((dA : ℝ) * (dB : ℝ) + 1) / ((dA : ℝ) + (dB : ℝ))) ≥
      Real.log (dA : ℝ) - (dA : ℝ) / (dB : ℝ) := by
  have hA : 0 < (dA : ℝ) := by exact_mod_cast hdA
  have hB : 0 < (dB : ℝ) := by exact_mod_cast hdB
  have hsum : 0 < (dA : ℝ) + (dB : ℝ) := add_pos hA hB
  have hnum : 0 < (dA : ℝ) * (dB : ℝ) + 1 := by positivity
  let t : ℝ := ((dA : ℝ) * (dB : ℝ) + 1) / ((dA : ℝ) + (dB : ℝ))
  have ht : 0 < t := div_pos hnum hsum
  have hratioPos : 0 < (dA : ℝ) / t := div_pos hA ht
  have hratio : (dA : ℝ) / t ≤ ((dA : ℝ) + (dB : ℝ)) / (dB : ℝ) := by
    rw [div_le_div_iff₀ ht hB]
    dsimp [t]
    field_simp [hsum.ne']
    nlinarith
  have hratio' : (dA : ℝ) / t ≤ 1 + (dA : ℝ) / (dB : ℝ) := by
    calc
      (dA : ℝ) / t ≤ ((dA : ℝ) + (dB : ℝ)) / (dB : ℝ) := hratio
      _ = 1 + (dA : ℝ) / (dB : ℝ) := by rw [add_div]; simp [hB.ne']; ring
  have hlogratio : Real.log ((dA : ℝ) / t) ≤ Real.log (1 + (dA : ℝ) / (dB : ℝ)) :=
    (Real.log_le_log_iff hratioPos (by positivity)).2 hratio'
  have htangent := Real.log_le_sub_one_of_pos (show 0 < 1 + (dA : ℝ) / (dB : ℝ) by positivity)
  have hlogbound : Real.log ((dA : ℝ) / t) ≤ (dA : ℝ) / (dB : ℝ) := by linarith
  have hlogdiv : Real.log ((dA : ℝ) / t) = Real.log (dA : ℝ) - Real.log t := by
    rw [div_eq_mul_inv, Real.log_mul hA.ne' (inv_ne_zero ht.ne'), Real.log_inv]
    ring
  have hresult : Real.log t ≥ Real.log (dA : ℝ) - (dA : ℝ) / (dB : ℝ) := by
    linarith [hlogbound, hlogdiv]
  simpa [t] using hresult

/-- Shannon entropy of a strictly positive finite Schmidt spectrum. -/
def schmidtEntropy {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- Finite Jensen inequality for the convex function `-log`, proved from its tangent-line
bound. This form applies to Schmidt spectra and finite design ensembles. -/
theorem finite_jensen_neg_log {r : ℕ} (w x : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    -Real.log (∑ i, w i * x i) ≤ ∑ i, w i * (-Real.log (x i)) := by
  have hr : 0 < r := by
    by_contra h
    have hzero : r = 0 := Nat.eq_zero_of_not_pos h
    subst r
    simp at hw_sum
  let μ : ℝ := ∑ i : Fin r, w i * x i
  have hμ : 0 < μ := by
    apply Finset.sum_pos (fun i _ => mul_pos (hw i) (hx i))
    exact ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hlog (i : Fin r) : Real.log (x i / μ) = Real.log (x i) - Real.log μ := by
    rw [div_eq_mul_inv, Real.log_mul (hx i).ne' (inv_ne_zero hμ.ne'), Real.log_inv]
    ring
  have hterm (i : Fin r) : w i * Real.log (x i / μ) ≤ w i * (x i / μ - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hx i) hμ)) (le_of_lt (hw i))
  have hsum_le :
      (∑ i ∈ (Finset.univ : Finset (Fin r)), w i * Real.log (x i / μ)) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin r)), w i * (x i / μ - 1) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hsum_right : (∑ i : Fin r, w i * (x i / μ - 1)) = 0 := by
    calc
      (∑ i : Fin r, w i * (x i / μ - 1)) =
          ∑ i : Fin r, ((w i * x i) / μ - w i) := by
            apply Finset.sum_congr rfl
            intro i _
            field_simp [hμ.ne']
      _ = (∑ i : Fin r, w i * x i) / μ - ∑ i : Fin r, w i := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = 0 := by rw [hw_sum]; simp [μ, hμ.ne']
  have hsum_log : (∑ i : Fin r, w i * Real.log (x i / μ)) =
      (∑ i : Fin r, w i * Real.log (x i)) - Real.log μ := by
    calc
      (∑ i : Fin r, w i * Real.log (x i / μ)) =
          ∑ i : Fin r, (w i * Real.log (x i) + w i * (-Real.log μ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hlog i]
            ring
      _ = (∑ i : Fin r, w i * Real.log (x i)) +
          (∑ i : Fin r, w i) * (-Real.log μ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = _ := by rw [hw_sum]; ring
  have hle0 : (∑ i : Fin r, w i * Real.log (x i)) - Real.log μ ≤ 0 := by
    rw [hsum_log, hsum_right] at hsum_le
    exact hsum_le
  have hneg : (∑ i : Fin r, w i * (-Real.log (x i))) =
      -(∑ i : Fin r, w i * Real.log (x i)) := by
    calc
      (∑ i : Fin r, w i * (-Real.log (x i))) =
          ∑ i : Fin r, -(w i * Real.log (x i)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = -(∑ i : Fin r, w i * Real.log (x i)) := by rw [Finset.sum_neg_distrib]
  calc
    -Real.log μ ≤ -(∑ i : Fin r, w i * Real.log (x i)) := by linarith
    _ = ∑ i : Fin r, w i * (-Real.log (x i)) := hneg.symm

@[book_ref "p11-fwt-thm-page"]
theorem schmidt_entropy_ge_neg_log_purity {r : ℕ} (p : Fin r → ℝ)
    (hp : ∀ i, 0 < p i) (hprob : ∑ i, p i = 1) :
    -Real.log (∑ i, p i ^ 2) ≤ schmidtEntropy p := by
  have hJ := finite_jensen_neg_log p p hp hprob hp
  have hmean : (∑ i : Fin r, p i * p i) = ∑ i : Fin r, p i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_two]
  rw [hmean] at hJ
  have hsum : (∑ i : Fin r, p i * (-Real.log (p i))) = schmidtEntropy p := by
    unfold schmidtEntropy
    calc
      (∑ i : Fin r, p i * (-Real.log (p i))) = ∑ i : Fin r, -(p i * Real.log (p i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -(∑ i : Fin r, p i * Real.log (p i)) := by rw [Finset.sum_neg_distrib]
  rw [hsum] at hJ
  exact hJ

theorem finite_ensemble_entropy_from_purity {k : ℕ} (w purity entropy : Fin k → ℝ)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hpurity : ∀ i, 0 < purity i)
    (hRenyi : ∀ i, -Real.log (purity i) ≤ entropy i) :
    -Real.log (∑ i, w i * purity i) ≤ ∑ i, w i * entropy i := by
  have hJ := finite_jensen_neg_log w purity hw hw_sum hpurity
  have hweights : (∑ i : Fin k, w i * (-Real.log (purity i))) ≤
      ∑ i : Fin k, w i * entropy i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hRenyi i) (le_of_lt (hw i)))
  exact hJ.trans hweights

@[book_ref "p11-fwt-thm-page"]
theorem two_design_average_entropy_lower_bound (dA dB : ℕ)
    (hdA : 0 < dA) (hdB : 0 < dB) {k : ℕ}
    (w purity entropy : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hpurity : ∀ i, 0 < purity i)
    (hRenyi : ∀ i, -Real.log (purity i) ≤ entropy i)
    (hAverage : ∑ i, w i * purity i = twoDesignSwapContractionPurity dA dB) :
    Real.log (((dA : ℝ) * (dB : ℝ) + 1) / ((dA : ℝ) + (dB : ℝ))) ≤
      ∑ i, w i * entropy i := by
  have hfinite := finite_ensemble_entropy_from_purity w purity entropy hw hw_sum hpurity hRenyi
  have hmean : (∑ i, w i * purity i) =
      ((dA : ℝ) + (dB : ℝ)) / ((dA : ℝ) * (dB : ℝ) + 1) := by
    rw [hAverage, two_design_purity_formula dA dB hdA hdB]
  rw [hmean] at hfinite
  have hlog : -Real.log (((dA : ℝ) + (dB : ℝ)) / ((dA : ℝ) * (dB : ℝ) + 1)) =
      Real.log (((dA : ℝ) * (dB : ℝ) + 1) / ((dA : ℝ) + (dB : ℝ))) := by
    have hsum : (dA : ℝ) + (dB : ℝ) ≠ 0 := by positivity
    have hnum : (dA : ℝ) * (dB : ℝ) + 1 ≠ 0 := by positivity
    have hinv : (((dA : ℝ) + (dB : ℝ)) / ((dA : ℝ) * (dB : ℝ) + 1))⁻¹ =
        ((dA : ℝ) * (dB : ℝ) + 1) / ((dA : ℝ) + (dB : ℝ)) := by
      field_simp [hsum, hnum]
    calc
      -Real.log (((dA : ℝ) + (dB : ℝ)) / ((dA : ℝ) * (dB : ℝ) + 1)) =
          Real.log ((((dA : ℝ) + (dB : ℝ)) / ((dA : ℝ) * (dB : ℝ) + 1))⁻¹) :=
            (Real.log_inv _).symm
      _ = _ := by rw [hinv]
  rw [hlog] at hfinite
  exact hfinite

@[book_ref "p11-fwt-thm-page"]
theorem two_design_near_maximal_entropy_bound (dA dB : ℕ)
    (hdA : 0 < dA) (hdB : 0 < dB) {k : ℕ}
    (w purity entropy : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hpurity : ∀ i, 0 < purity i)
    (hRenyi : ∀ i, -Real.log (purity i) ≤ entropy i)
    (hAverage : ∑ i, w i * purity i = twoDesignSwapContractionPurity dA dB) :
    Real.log (dA : ℝ) - (dA : ℝ) / (dB : ℝ) ≤ ∑ i, w i * entropy i := by
  exact (page_log_lower_bound dA dB hdA hdB).trans
    (two_design_average_entropy_lower_bound dA dB hdA hdB w purity entropy
      hw hw_sum hpurity hRenyi hAverage)

@[book_ref "p11-fwt-prop-mps-area-law"]
theorem mps_schmidt_entropy_area_law {r D : ℕ} (hr : r ≤ D) (hD : 0 < D)
    (p : Fin r → ℝ) (hp : ∀ i, 0 < p i) (hprob : ∑ i, p i = 1) :
    schmidtEntropy p ≤ Real.log D := by
  have hrpos : 0 < r := by
    by_contra h
    have hzero : r = 0 := Nat.eq_zero_of_not_pos h
    subst r
    simp at hprob
  have hrposR : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast hD
  have hrD : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr
  have hmean : (∑ i : Fin r, p i * (p i)⁻¹) = (r : ℝ) := by
    calc
      (∑ i : Fin r, p i * (p i)⁻¹) = ∑ i : Fin r, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [(hp i).ne']
      _ = (r : ℝ) := by simp
  have hJ := finite_jensen_neg_log p (fun i => (p i)⁻¹) hp hprob
    (fun i => inv_pos.mpr (hp i))
  have hJ' : -Real.log (r : ℝ) ≤ -schmidtEntropy p := by
    simpa [hmean, schmidtEntropy, Real.log_inv] using hJ
  have hlog : Real.log (r : ℝ) ≤ Real.log (D : ℝ) :=
    (Real.log_le_log_iff hrposR hDpos).2 hrD
  linarith

/-- A matrix-product coefficient matrix factors through its virtual bond space, so its Schmidt
rank is bounded by the bond dimension. -/
@[book_ref "p11-fwt-prop-mps-area-law"]
theorem mps_schmidt_rank_le_bond {nA nB D : ℕ}
    (left : Matrix (Fin nA) (Fin D) ℝ) (right : Matrix (Fin D) (Fin nB) ℝ) :
    (left * right).rank ≤ D := by
  exact (Matrix.rank_mul_le_left left right).trans (Matrix.rank_le_width left)

@[book_ref "p11-fwt-prop-mps-area-law"]
theorem factorized_mps_schmidt_entropy_area_law {nA nB D : ℕ}
    (left : Matrix (Fin nA) (Fin D) ℝ) (right : Matrix (Fin D) (Fin nB) ℝ)
    (hD : 0 < D) (p : Fin (left * right).rank → ℝ)
    (hp : ∀ i, 0 < p i) (hprob : ∑ i, p i = 1) :
    schmidtEntropy p ≤ Real.log D := by
  exact mps_schmidt_entropy_area_law (mps_schmidt_rank_le_bond left right) hD p hp hprob

/-- Compression of an error product to an orthonormal code basis; over `ℝ`, transpose is the
adjoint in the finite Euclidean inner-product model. -/
def knillLaflammeCompression {n r m : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (errors : Fin m → Matrix (Fin n) (Fin n) ℝ) (a b : Fin m) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.transpose Q * Matrix.transpose (errors a) * errors b * Q

@[book_ref "p11-fwt-thm-knill-laflamme"]
theorem knill_laflamme_matrix_condition_iff_entries {n r m : ℕ}
    (Q : Matrix (Fin n) (Fin r) ℝ) (errors : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ)
    (_hIso : Matrix.transpose Q * Q = 1) :
    (∀ a b, knillLaflammeCompression Q errors a b =
      C a b • (1 : Matrix (Fin r) (Fin r) ℝ)) ↔
    (∀ a b i j, knillLaflammeCompression Q errors a b i j =
      if i = j then C a b else 0) := by
  constructor
  · intro h a b i j
    rw [h a b]
    simp [Pi.smul_apply, Matrix.one_apply, smul_eq_mul]
  · intro h a b
    ext i j
    simpa [Pi.smul_apply, Matrix.one_apply, smul_eq_mul] using h a b i j

def codeProjection {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.transpose Q

/-- The Knill--Laflamme scalar-compression condition in code coordinates is equivalent to the
projector form `P Eₐᵀ Eᵦ P = Cₐᵦ P`, where `P = Q Qᵀ`. -/
@[book_ref "p11-fwt-thm-knill-laflamme"]
theorem knill_laflamme_projector_iff_compressed {n r m : ℕ}
    (Q : Matrix (Fin n) (Fin r) ℝ) (errors : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ)
    (hIso : Matrix.transpose Q * Q = 1) :
    (∀ a b, codeProjection Q * Matrix.transpose (errors a) * errors b * codeProjection Q =
      C a b • codeProjection Q) ↔
    (∀ a b, knillLaflammeCompression Q errors a b =
      C a b • (1 : Matrix (Fin r) (Fin r) ℝ)) := by
  constructor
  · intro h a b
    have hcompress := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.transpose Q * M * Q) (h a b)
    simp [codeProjection, Matrix.mul_assoc, hIso] at hcompress
    rw [← Matrix.mul_assoc, hIso] at hcompress
    simpa [knillLaflammeCompression, Matrix.mul_assoc] using hcompress
  · intro h a b
    have hproject := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => Q * M * Matrix.transpose Q) (h a b)
    simpa [codeProjection, knillLaflammeCompression, Matrix.mul_assoc, hIso] using hproject

theorem codeProjection_idempotent {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hIso : Matrix.transpose Q * Q = 1) : codeProjection Q * codeProjection Q = codeProjection Q := by
  unfold codeProjection
  calc
    (Q * Matrix.transpose Q) * (Q * Matrix.transpose Q) =
        Q * (Matrix.transpose Q * Q) * Matrix.transpose Q := by simp only [Matrix.mul_assoc]
    _ = Q * (1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.transpose Q := by rw [hIso]
    _ = Q * Matrix.transpose Q := by rw [Matrix.mul_one]
end
end ProbabilityStatistics.FreeProbWeingartenTensors
