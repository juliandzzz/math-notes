module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AsymptoticMethods.ScalesAndUniformity

open Asymptotics Filter Set
open scoped Topology

/-- The filter describing a positive real parameter tending to zero. -/
def atZeroPlus : Filter ℝ := nhdsWithin 0 (Ioi 0)

instance atZeroPlus_neBot : NeBot atZeroPlus := by
  unfold atZeroPlus
  exact nhdsGT_neBot_of_exists_gt ⟨1, by norm_num⟩

variable {𝕂 : Type*} [NormedField 𝕂]

/-- The denominator condition used in the chapter's order symbols. -/
def eventuallyNonzeroAtZero (g : ℝ → 𝕂) : Prop := ∀ᶠ ε in atZeroPlus, g ε ≠ 0

/-- Little-o at zero, including the chapter's eventual nonvanishing denominator condition. -/
@[book_ref "am15-u1-def-order"]
def littleOAtZero (f g : ℝ → 𝕂) : Prop :=
  eventuallyNonzeroAtZero g ∧ f =o[atZeroPlus] g

/-- Big-O at zero, including the chapter's eventual nonvanishing denominator condition. -/
@[book_ref "am15-u1-def-order"]
def bigOAtZero (f g : ℝ → 𝕂) : Prop :=
  eventuallyNonzeroAtZero g ∧ f =O[atZeroPlus] g

/-- Ratio convergence to a nonzero leading constant, as in asymptotic equivalence. -/
@[book_ref "am15-u1-def-order"]
def equivalentAtZeroTo (c : 𝕂) (f g : ℝ → 𝕂) : Prop :=
  c ≠ 0 ∧ eventuallyNonzeroAtZero g ∧
    Tendsto (fun ε => f ε / g ε) atZeroPlus (𝓝 c)

@[book_ref "am15-u1-def-order"]
theorem littleOAtZero_iff_ratio_tendsto (f g : ℝ → 𝕂) :
    littleOAtZero f g ↔
      eventuallyNonzeroAtZero g ∧
        Tendsto (fun ε => f ε / g ε) atZeroPlus (𝓝 0) := by
  constructor
  · rintro ⟨hg, hfg⟩
    have hzero : ∀ᶠ ε in atZeroPlus, g ε = 0 → f ε = 0 :=
      hg.mono fun ε hε hgz => (hε hgz).elim
    exact ⟨hg, (isLittleO_iff_tendsto' hzero).mp hfg⟩
  · rintro ⟨hg, hlim⟩
    have hzero : ∀ᶠ ε in atZeroPlus, g ε = 0 → f ε = 0 :=
      hg.mono fun ε hε hgz => (hε hgz).elim
    exact ⟨hg, (isLittleO_iff_tendsto' hzero).mpr hlim⟩

@[book_ref "am15-u1-def-order"]
theorem bigOAtZero_iff_positive_bound (f g : ℝ → 𝕂) :
    bigOAtZero f g ↔
      eventuallyNonzeroAtZero g ∧ ∃ C : ℝ, 0 < C ∧
        ∀ᶠ ε in atZeroPlus, ‖f ε‖ ≤ C * ‖g ε‖ := by
  constructor
  · rintro ⟨hg, hfg⟩
    exact ⟨hg, (isBigO_iff' (g := g)).mp hfg⟩
  · rintro ⟨hg, C, hC, hbound⟩
    exact ⟨hg, (isBigO_iff' (g := g)).mpr ⟨C, hC, hbound⟩⟩

@[book_ref "am15-u1-lem-equivalence-algebra"]
theorem equivalentAtZeroTo_one_iff_diff_littleO (f g : ℝ → 𝕂) :
    equivalentAtZeroTo (1 : 𝕂) f g ↔
      eventuallyNonzeroAtZero g ∧ (fun ε => f ε - g ε) =o[atZeroPlus] g := by
  constructor
  · rintro ⟨_, hg, hlim⟩
    have hdiff :
        Tendsto (fun ε => (f ε - g ε) / g ε) atZeroPlus (𝓝 0) := by
      have hsub := hlim.sub_const (1 : 𝕂)
      have heq :
          (fun ε => (f ε - g ε) / g ε) =ᶠ[atZeroPlus]
            (fun ε => f ε / g ε - 1) := by
        filter_upwards [hg] with ε hε
        field_simp [hε]
      simpa using hsub.congr' heq.symm
    exact ⟨hg, (littleOAtZero_iff_ratio_tendsto (fun ε => f ε - g ε) g).2 ⟨hg, hdiff⟩ |>.2⟩
  · rintro ⟨hg, hdiff⟩
    have hdiff_lim : Tendsto (fun ε => (f ε - g ε) / g ε) atZeroPlus (𝓝 0) :=
      ((littleOAtZero_iff_ratio_tendsto (fun ε => f ε - g ε) g).mp ⟨hg, hdiff⟩).2
    have hlim : Tendsto (fun ε => 1 + (f ε - g ε) / g ε) atZeroPlus (𝓝 (1 : 𝕂)) := by
      simpa using (tendsto_const_nhds (x := (1 : 𝕂))).add hdiff_lim
    have heq :
        (fun ε => f ε / g ε) =ᶠ[atZeroPlus]
          (fun ε => 1 + (f ε - g ε) / g ε) := by
      filter_upwards [hg] with ε hε
      field_simp [hε]
      ring
    exact ⟨one_ne_zero, hg, hlim.congr' heq.symm⟩

@[book_ref "am15-u1-lem-equivalence-algebra"]
theorem equivalentAtZeroTo_one_mul {f g u v : ℝ → 𝕂}
    (hfg : equivalentAtZeroTo (1 : 𝕂) f g)
    (huv : equivalentAtZeroTo (1 : 𝕂) u v) :
    equivalentAtZeroTo 1 (fun ε => f ε * u ε) (fun ε => g ε * v ε) := by
  have hg := hfg.2.1
  have hv := huv.2.1
  have hden : eventuallyNonzeroAtZero (fun ε => g ε * v ε) :=
    (hg.and hv).mono fun ε hε => mul_ne_zero hε.1 hε.2
  have hlim : Tendsto (fun ε => f ε / g ε * (u ε / v ε)) atZeroPlus (𝓝 (1 : 𝕂)) := by
    simpa using hfg.2.2.mul huv.2.2
  have heq :
      (fun ε => (f ε * u ε) / (g ε * v ε)) =ᶠ[atZeroPlus]
        (fun ε => f ε / g ε * (u ε / v ε)) := by
    filter_upwards [hg, hv] with ε hgε hvε
    field_simp [hgε, hvε]
  exact ⟨one_ne_zero, hden, hlim.congr' heq.symm⟩

@[book_ref "am15-u1-lem-equivalence-algebra"]
theorem equivalentAtZeroTo_one_div {f g u v : ℝ → 𝕂}
    (hfg : equivalentAtZeroTo (1 : 𝕂) f g)
    (huv : equivalentAtZeroTo (1 : 𝕂) u v)
    (hu : eventuallyNonzeroAtZero u) :
    equivalentAtZeroTo 1 (fun ε => f ε / u ε) (fun ε => g ε / v ε) := by
  have hg := hfg.2.1
  have hv := huv.2.1
  have hden : eventuallyNonzeroAtZero (fun ε => g ε / v ε) :=
    (hg.and hv).mono fun ε hε => div_ne_zero hε.1 hε.2
  have hlim :
      Tendsto ((fun ε => f ε / g ε) / fun ε => u ε / v ε) atZeroPlus (𝓝 (1 : 𝕂)) := by
    simpa using hfg.2.2.div huv.2.2 one_ne_zero
  have heq :
      (fun ε => (f ε / u ε) / (g ε / v ε)) =ᶠ[atZeroPlus]
        ((fun ε => f ε / g ε) / fun ε => u ε / v ε) := by
    filter_upwards [hg, hv, hu] with ε hgε hvε huε
    change (f ε / u ε) / (g ε / v ε) = (f ε / g ε) / (u ε / v ε)
    field_simp [hgε, hvε, huε]
  exact ⟨one_ne_zero, hden, hlim.congr' heq.symm⟩

@[book_ref "am15-u1-lem-equivalence-algebra"]
theorem equivalentAtZeroTo_one_add_littleO {f g h : ℝ → 𝕂}
    (hfg : equivalentAtZeroTo (1 : 𝕂) f g) (hh : littleOAtZero h g) :
    equivalentAtZeroTo 1 (fun ε => f ε + h ε) g := by
  have hg := hfg.2.1
  have hfg_lim := hfg.2.2
  have hh_lim := (littleOAtZero_iff_ratio_tendsto h g).mp hh |>.2
  have hlim : Tendsto (fun ε => f ε / g ε + h ε / g ε) atZeroPlus (𝓝 (1 : 𝕂)) := by
    simpa using hfg_lim.add hh_lim
  have heq :
      (fun ε => (f ε + h ε) / g ε) =ᶠ[atZeroPlus]
        (fun ε => f ε / g ε + h ε / g ε) := by
    filter_upwards [hg] with ε hgε
    field_simp [hgε]
  exact ⟨one_ne_zero, hg, hlim.congr' heq.symm⟩

@[book_ref "am15-u1-def-scale"]
def IsAsymptoticScale (φ : ℕ → ℝ → 𝕂) : Prop :=
  ∀ n, eventuallyNonzeroAtZero (φ n) ∧ φ (n + 1) =o[atZeroPlus] φ n

/-- The finite partial sum with exactly `n` terms, indexed from zero. -/
def partialSum (a : ℕ → 𝕂) (φ : ℕ → ℝ → 𝕂) (n : ℕ) (ε : ℝ) : 𝕂 :=
  ∑ k ∈ Finset.range n, a k * φ k ε

theorem partialSum_succ (a : ℕ → 𝕂) (φ : ℕ → ℝ → 𝕂) (n : ℕ) (ε : ℝ) :
    partialSum a φ (n + 1) ε = partialSum a φ n ε + a n * φ n ε := by
  simp [partialSum, Finset.sum_range_succ]

@[book_ref "am15-u1-def-poincare"]
def HasPoincareExpansion (φ : ℕ → ℝ → 𝕂) (f : ℝ → 𝕂) (a : ℕ → 𝕂) : Prop :=
  IsAsymptoticScale φ ∧
    ∀ N, (fun ε => f ε - partialSum a φ (N + 1) ε) =o[atZeroPlus] φ N

@[book_ref "am15-u1-thm-uniqueness"]
theorem poincare_coefficient_limit {φ : ℕ → ℝ → 𝕂} {f : ℝ → 𝕂} {a : ℕ → 𝕂}
    (h : HasPoincareExpansion φ f a) (m : ℕ) :
    Tendsto (fun ε => (f ε - partialSum a φ m ε) / φ m ε) atZeroPlus (𝓝 (a m)) := by
  have hrem : (fun ε => f ε - partialSum a φ (m + 1) ε) =o[atZeroPlus] φ m := h.2 m
  have hrem_lim :
      Tendsto (fun ε => (f ε - partialSum a φ (m + 1) ε) / φ m ε) atZeroPlus (𝓝 0) :=
    hrem.tendsto_div_nhds_zero
  have hsum_lim :
      Tendsto (fun ε => a m + (f ε - partialSum a φ (m + 1) ε) / φ m ε)
        atZeroPlus (𝓝 (a m)) := by
    simpa using (tendsto_const_nhds (x := a m)).add hrem_lim
  have heq :
      (fun ε => (f ε - partialSum a φ m ε) / φ m ε) =ᶠ[atZeroPlus]
        (fun ε => a m + (f ε - partialSum a φ (m + 1) ε) / φ m ε) := by
    filter_upwards [h.1 m |>.1] with ε hφ
    rw [partialSum_succ]
    field_simp [hφ]
    ring
  exact hsum_lim.congr' heq.symm

@[book_ref "am15-u1-thm-uniqueness"]
theorem poincare_coefficients_unique {φ : ℕ → ℝ → 𝕂} {f : ℝ → 𝕂} {a b : ℕ → 𝕂}
    (ha : HasPoincareExpansion φ f a) (hb : HasPoincareExpansion φ f b) : a = b := by
  have hcoeff : ∀ m, a m = b m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hsum : partialSum a φ m = partialSum b φ m := by
        funext ε
        unfold partialSum
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih i (Finset.mem_range.mp hi)]
      have hquot :
          (fun ε => (f ε - partialSum a φ m ε) / φ m ε) =
            (fun ε => (f ε - partialSum b φ m ε) / φ m ε) := by
        funext ε
        rw [hsum]
      have hb' :
          Tendsto (fun ε => (f ε - partialSum a φ m ε) / φ m ε) atZeroPlus (𝓝 (b m)) := by
        simpa only [hquot] using poincare_coefficient_limit hb m
      exact tendsto_nhds_unique (poincare_coefficient_limit ha m) hb'
  funext m
  exact hcoeff m

@[book_ref "am15-u1-cor-truncation"]
def HasPoincareExpansionThrough (φ : ℕ → ℝ → 𝕂) (f : ℝ → 𝕂)
    (a : ℕ → 𝕂) (N : ℕ) : Prop :=
  IsAsymptoticScale φ ∧
    ∀ n, n ≤ N → (fun ε => f ε - partialSum a φ (n + 1) ε) =o[atZeroPlus] φ n

@[book_ref "am15-u1-cor-truncation"]
theorem poincare_truncation_remainder {φ : ℕ → ℝ → 𝕂} {f : ℝ → 𝕂} {a : ℕ → 𝕂}
    (h : HasPoincareExpansionThrough φ f a N) :
    (fun ε => f ε - partialSum a φ (N + 1) ε) =o[atZeroPlus] φ N := h.2 N le_rfl

@[book_ref "am15-u1-cor-truncation"]
theorem poincare_truncation_bigO_of_eventual_bound
    {φ : ℕ → ℝ → 𝕂} {f : ℝ → 𝕂} {a : ℕ → 𝕂}
    (h : HasPoincareExpansionThrough φ f a N) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ ε in atZeroPlus,
      ‖f ε - partialSum a φ (N + 1) ε‖ ≤ C * ‖φ (N + 1) ε‖) :
    bigOAtZero (fun ε => f ε - partialSum a φ (N + 1) ε) (φ (N + 1)) := by
  refine ⟨(h.1 (N + 1)).1, ?_⟩
  exact (isBigO_iff').2 ⟨C, hC, hbound⟩

variable {α : Type*}

@[book_ref "am15-u1-def-uniform-order"]
def uniformLittleOOn (K : Set α) (r g : ℝ → α → 𝕂) : Prop :=
  K.Nonempty ∧
    (∀ᶠ ε in atZeroPlus, ∀ x ∈ K, g ε x ≠ 0) ∧
    ∀ ⦃c : ℝ⦄, 0 < c → ∀ᶠ ε in atZeroPlus,
      ∀ x ∈ K, ‖r ε x‖ ≤ c * ‖g ε x‖

@[book_ref "am15-u1-def-uniform-order"]
def uniformBigOOn (K : Set α) (r g : ℝ → α → 𝕂) : Prop :=
  K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in atZeroPlus,
    (∀ x ∈ K, g ε x ≠ 0) ∧ ∀ x ∈ K, ‖r ε x‖ ≤ C * ‖g ε x‖

@[book_ref "am15-u1-lem-error-bound"]
theorem finite_geometric_error_estimate {α : Type*} {K : Set α}
    (f S R : ℝ → α → 𝕂) (N : ℕ) {ε₀ C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hdecomp : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ K, f ε x = S ε x + R ε x)
    (hR : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ K, ‖R ε x‖ ≤ C * ε ^ (N + 1))
    (hbelow : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ K, c ≤ ‖f ε x‖) :
    ∀ ε, 0 < ε → ε < ε₀ →
      sSup ((fun x => ‖f ε x - S ε x‖) '' K) ≤ C * ε ^ (N + 1) ∧
        sSup ((fun x => ‖f ε x - S ε x‖ / ‖f ε x‖) '' K) ≤
          (C / c) * ε ^ (N + 1) := by
  intro ε hε hεlt
  have habs : ∀ x ∈ K, ‖f ε x - S ε x‖ ≤ C * ε ^ (N + 1) := by
    intro x hx
    calc
      ‖f ε x - S ε x‖ = ‖R ε x‖ := by
        rw [hdecomp ε hε hεlt x hx, add_sub_cancel_left]
      _ ≤ C * ε ^ (N + 1) := hR ε hε hεlt x hx
  have hrel : ∀ x ∈ K, ‖f ε x - S ε x‖ / ‖f ε x‖ ≤ (C / c) * ε ^ (N + 1) := by
    intro x hx
    have hden : 0 < ‖f ε x‖ := lt_of_lt_of_le hc (hbelow ε hε hεlt x hx)
    rw [div_le_iff₀ hden]
    calc
      ‖f ε x - S ε x‖ ≤ C * ε ^ (N + 1) := habs x hx
      _ = (C / c) * ε ^ (N + 1) * c := by
        field_simp [ne_of_gt hc]
      _ ≤ (C / c) * ε ^ (N + 1) * ‖f ε x‖ :=
        mul_le_mul_of_nonneg_left (hbelow ε hε hεlt x hx) (by positivity)
  constructor
  · apply Real.sSup_le
    · rintro y ⟨x, hx, rfl⟩
      exact habs x hx
    · positivity
  · apply Real.sSup_le
    · rintro y ⟨x, hx, rfl⟩
      exact hrel x hx
    · positivity

noncomputable def geometricRemainder (ε x : ℝ) (N : ℕ) : ℝ :=
  (-ε * x) ^ (N + 1) / (1 + ε * x)

@[book_ref "am15-u1-ex-uniform-geometric"]
theorem finite_geometric_expansion_identity (x : ℝ) (N : ℕ) (hx : 0 ≤ x) :
    1 / (1 + x) = (∑ k ∈ Finset.range (N + 1), (-x) ^ k) +
      (-x) ^ (N + 1) / (1 + x) := by
  have hden : 1 + x ≠ 0 := by linarith
  have hgeom : (∑ k ∈ Finset.range (N + 1), (-x) ^ k) * (1 + x) =
      1 - (-x) ^ (N + 1) := by
    simpa only [sub_neg_eq_add] using geom_sum_mul_neg (-x) (N + 1)
  field_simp [hden]
  nlinarith [hgeom]

@[book_ref "am15-u1-ex-uniform-geometric"]
theorem geometricRemainder_bound_on_bounded_interval {M ε x : ℝ} (N : ℕ)
    (hε : 0 ≤ ε) (hMx : 0 ≤ x ∧ x ≤ M) :
    |geometricRemainder ε x N| ≤ (M * ε) ^ (N + 1) := by
  have hbase : 0 ≤ ε * x := mul_nonneg hε hMx.1
  have hbase_le : ε * x ≤ ε * M := mul_le_mul_of_nonneg_left hMx.2 hε
  have hden : 1 ≤ 1 + ε * x := by nlinarith [hbase]
  rw [geometricRemainder, abs_div, abs_pow]
  have hnum : |(-ε * x)| = ε * x := by
    rw [show -ε * x = -(ε * x) by ring, abs_neg, abs_of_nonneg hbase]
  rw [hnum, abs_of_nonneg (by positivity : 0 ≤ 1 + ε * x)]
  calc
    (ε * x) ^ (N + 1) / (1 + ε * x) ≤ (ε * x) ^ (N + 1) :=
      div_le_self (pow_nonneg hbase _) hden
    _ ≤ (ε * M) ^ (N + 1) := pow_le_pow_left₀ hbase hbase_le _
    _ = (M * ε) ^ (N + 1) := by rw [mul_comm ε M]

@[book_ref "am15-u1-ex-nonuniform"]
theorem geometric_pointwise_error_stays_half (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 0 ≤ x ∧ |1 / (1 + ε * x) - 1| = (1 : ℝ) / 2 := by
  refine ⟨ε⁻¹, by positivity, ?_⟩
  rw [mul_inv_cancel₀ (ne_of_gt hε)]
  norm_num

@[book_ref "am15-u1-exer-uniform"]
theorem exp_neg_error_le_eps_mul_M {M ε x : ℝ} (hε : 0 ≤ ε)
    (hx : 0 ≤ x ∧ x ≤ M) : |Real.exp (-(ε * x)) - 1| ≤ ε * M := by
  have hy : 0 ≤ ε * x := mul_nonneg hε hx.1
  have hexp_le_one : Real.exp (-(ε * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hlinear : 1 - ε * x ≤ Real.exp (-(ε * x)) := by
    have h := Real.add_one_le_exp (-(ε * x))
    linarith
  calc
    |Real.exp (-(ε * x)) - 1| = 1 - Real.exp (-(ε * x)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le_one)]
      ring
    _ ≤ ε * x := by linarith
    _ ≤ ε * M := mul_le_mul_of_nonneg_left hx.2 hε

@[book_ref "am15-u1-exer-uniform"]
theorem exp_neg_uniform_on_bounded_interval (M : ℝ) (hM : 0 ≤ M) :
    ∀ δ, 0 < δ → ∃ η, 0 < η ∧ ∀ ε, 0 < ε → ε < η →
      ∀ x ∈ Icc (0 : ℝ) M, |Real.exp (-(ε * x)) - 1| ≤ δ := by
  intro δ hδ
  refine ⟨δ / (M + 1), by positivity, ?_⟩
  intro ε hε hεη x hx
  have hmul : ε * (M + 1) < δ := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hεη
  have hbound : ε * M < δ := by nlinarith [hmul, hε]
  exact (exp_neg_error_le_eps_mul_M (le_of_lt hε) hx).trans (le_of_lt hbound)

@[book_ref "am15-u1-exer-uniform"]
theorem exp_neg_error_has_moving_witness :
    ∃ δ, 0 < δ ∧ ∀ ε, 0 < ε → ∃ x ∈ Ici (0 : ℝ),
      δ ≤ |Real.exp (-(ε * x)) - 1| := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hδ : 0 < |Real.exp (-1) - 1| :=
    abs_pos.mpr (ne_of_lt (sub_lt_zero.mpr hlt))
  refine ⟨|Real.exp (-1) - 1|, hδ, ?_⟩
  intro ε hε
  refine ⟨ε⁻¹, ?_, ?_⟩
  · change 0 ≤ ε⁻¹
    positivity
  rw [mul_inv_cancel₀ (ne_of_gt hε)]

end AsymptoticMethods.ScalesAndUniformity
