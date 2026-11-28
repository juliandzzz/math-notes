module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.EllipticCurvesAndArithmetic

open scoped MatrixGroups
open UpperHalfPlane Filter
open scoped Topology Manifold

/-- A short Weierstrass equation over a field of characteristic different from `2` and `3`, with nonzero discriminant. -/
@[book_ref "p10-ec-def-weierstrass"]
structure ShortWeierstrassCurve (K : Type*) [Field K] [NeZero (2 : K)] [NeZero (3 : K)] where
  /-- The coefficient of `x` in the short Weierstrass equation. -/
  A : K
  /-- The constant coefficient in the short Weierstrass equation. -/
  B : K
  /-- Nonvanishing of the short Weierstrass discriminant. -/
  smooth : (-16 : K) * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0

namespace ShortWeierstrassCurve

variable {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]

/-- The discriminant `-16 (4 A^3 + 27 B^2)` of the short Weierstrass equation. -/
@[book_ref "p10-ec-def-weierstrass"]
def discriminant (E : ShortWeierstrassCurve K) : K :=
  (-16 : K) * (4 * E.A ^ 3 + 27 * E.B ^ 2)

/-- The short model as a Mathlib `WeierstrassCurve`, using coefficients `(0,0,0,A,B)`. -/
@[book_ref "p10-ec-def-weierstrass"]
def toMathlibModel (E : ShortWeierstrassCurve K) : WeierstrassCurve K :=
  ⟨0, 0, 0, E.A, E.B⟩

/-- Mathlib's Weierstrass discriminant agrees with the short-form formula. -/
@[book_ref "p10-ec-def-weierstrass"]
theorem toMathlibModel_discriminant (E : ShortWeierstrassCurve K) :
    E.toMathlibModel.Δ = E.discriminant := by
  simp [toMathlibModel, discriminant, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

/-- A short Weierstrass curve is non-singular by its defining discriminant hypothesis. -/
@[book_ref "p10-ec-def-weierstrass"]
theorem discriminant_ne_zero (E : ShortWeierstrassCurve K) : E.discriminant ≠ 0 := E.smooth

/-- The Mathlib ellipticity structure induced by the nonzero discriminant. -/
@[book_ref "p10-ec-def-weierstrass"]
theorem toMathlibIsElliptic (E : ShortWeierstrassCurve K) :
    E.toMathlibModel.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [E.toMathlibModel_discriminant]
  exact E.discriminant_ne_zero

/-- The short-form `j`-invariant. -/
@[book_ref "p10-ec-def-weierstrass"]
noncomputable def jInvariant (E : ShortWeierstrassCurve K) : K :=
  (1728 : K) * (4 * E.A ^ 3) / (4 * E.A ^ 3 + 27 * E.B ^ 2)

/-- For a short equation, the displayed formula agrees with Mathlib's Weierstrass `j`-invariant. -/
@[book_ref "p10-ec-def-weierstrass"]
theorem jInvariant_eq_mathlib (E : ShortWeierstrassCurve K) :
    @WeierstrassCurve.j K _ E.toMathlibModel E.toMathlibIsElliptic = E.jInvariant := by
  have hc₄ : E.toMathlibModel.c₄ = -48 * E.A := by
    simp [toMathlibModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hD : 4 * E.A ^ 3 + 27 * E.B ^ 2 ≠ 0 := by
    intro hzero
    apply E.smooth
    rw [hzero]
    simp
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = (2 : K) ^ 4 by norm_num]
    exact pow_ne_zero 4 (NeZero.ne (2 : K))
  have hD' : 64 * E.A ^ 3 + 432 * E.B ^ 2 ≠ 0 := by
    have hfactor : 64 * E.A ^ 3 + 432 * E.B ^ 2 = 16 * (4 * E.A ^ 3 + 27 * E.B ^ 2) := by ring
    rw [hfactor]
    exact mul_ne_zero h16 hD
  rw [@WeierstrassCurve.j_eq K _ E.toMathlibModel E.toMathlibIsElliptic,
    E.toMathlibModel_discriminant, hc₄]
  dsimp [jInvariant, discriminant]
  field_simp [hD, hD']
  ring

/-- The nonsingular points of the Mathlib model carry the chord-and-tangent abelian group law. -/
@[book_ref "p10-ec-prop-group-law", instance_reducible]
noncomputable def points_form_abelian_group (E : ShortWeierstrassCurve K) :
    AddCommGroup (WeierstrassCurve.Affine.Point E.toMathlibModel) := by
  classical
  letI := E.toMathlibIsElliptic
  infer_instance

end ShortWeierstrassCurve

/-- The Weierstrass `℘`-function associated to a Mathlib period lattice. -/
@[book_ref "p10-ec-def-weierstrass-p"]
noncomputable def weierstrassP (L : PeriodPair) (z : ℂ) : ℂ := L.weierstrassP z

/-- The lattice Eisenstein series `G_k = ∑_{ω ≠ 0} ω^{-k}` in Mathlib's lattice model. -/
@[book_ref "p10-ec-def-weierstrass-p"]
noncomputable def latticeEisensteinSeries (L : PeriodPair) (k : ℕ) : ℂ := L.G k

/-- Mathlib's Weierstrass `℘`-function satisfies its cubic differential equation. -/
@[book_ref "p10-ec-def-weierstrass-p", book_ref "p10-ec-thm-uniformization"]
theorem weierstrassP_differential_equation (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = 4 * (weierstrassP L z) ^ 3 -
      60 * latticeEisensteinSeries L 4 * weierstrassP L z - 140 * latticeEisensteinSeries L 6 := by
  simpa [weierstrassP, latticeEisensteinSeries, PeriodPair.g₂, PeriodPair.g₃] using
    L.derivWeierstrassP_sq z hz

/-- The Mathlib space of full-level modular forms of integral weight. -/
@[book_ref "p10-ec-def-modular-form"]
abbrev FullLevelModularForm (k : ℤ) : Type := ModularForm 𝒮ℒ k

/-- Every full-level modular form is holomorphic on the upper half-plane. -/
@[book_ref "p10-ec-def-modular-form"]
theorem fullLevelModularForm_holomorphic {k : ℤ} (f : FullLevelModularForm k) :
    MDiff (f : ℍ → ℂ) := f.holo'

/-- The quadratic-form inequality underlying the algebraic core of Hasse's bound. -/
@[book_ref "p10-ec-thm-hasse"]
theorem hasseBoundFromQuadraticForm (q : ℕ) (a : ℤ)
    (hform : ∀ r s : ℤ, 0 ≤ (r : ℝ) ^ 2 * (q : ℝ) - (r : ℝ) * (s : ℝ) * (a : ℝ) + (s : ℝ) ^ 2) :
    |(a : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
  have hsq : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
    have hqform := hform 2 a
    ring_nf at hqform
    nlinarith [hqform]
  apply (sq_le_sq₀ (abs_nonneg (a : ℝ)) (by positivity)).mp
  rw [sq_abs, show (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]]
  exact hsq

/-- The multiplicative height of a rational number in lowest terms. -/
@[book_ref "p10-ec-def-height"]
def rationalMultiplicativeHeight (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- The logarithmic height `log(max(|num x|, den x))` of a rational number. -/
@[book_ref "p10-ec-def-height"]
noncomputable def naiveRationalHeight (x : ℚ) : ℝ :=
  Real.log (rationalMultiplicativeHeight x : ℝ)

/-- The logarithmic rational height is nonnegative. -/
@[book_ref "p10-ec-def-height"]
theorem naiveRationalHeight_nonneg (x : ℚ) : 0 ≤ naiveRationalHeight x := by
  unfold naiveRationalHeight
  apply Real.log_nonneg
  have hNat : 1 ≤ rationalMultiplicativeHeight x := by
    dsimp [rationalMultiplicativeHeight]
    exact le_trans (Nat.succ_le_of_lt x.den_pos) (Nat.le_max_right _ _)
  exact_mod_cast hNat

/-- The normalized height sequence used to define a canonical height. -/
@[book_ref "p10-ec-def-height"]
noncomputable def normalizedHeightSequence {A : Type*} (h : A → ℝ) (double : A → A) (P : A) : ℕ → ℝ :=
  fun n => (1 / 4 : ℝ) ^ n * h (double^[n] P)

/-- The canonical height is the filter limit of the normalized doubling-height sequence. -/
@[book_ref "p10-ec-def-height"]
noncomputable def canonicalHeight {A : Type*} (h : A → ℝ) (double : A → A) (P : A) : ℝ :=
  Filter.limUnder atTop (normalizedHeightSequence h double P)

/-- A uniform bounded doubling error implies existence of the canonical-height limit. -/
@[book_ref "p10-ec-def-height"]
theorem canonicalHeight_exists_of_bounded_doubling_error {A : Type*} (h : A → ℝ)
    (double : A → A) (C : ℝ) (P : A)
    (herror : ∀ x, |h (double x) - 4 * h x| ≤ C) :
    Tendsto (normalizedHeightSequence h double P) atTop (𝓝 (canonicalHeight h double P)) := by
  let u : ℕ → ℝ := normalizedHeightSequence h double P
  have hstep : ∀ n, dist (u n) (u (n + 1)) ≤ (C / 4) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hscale : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) := by positivity
    have hdiff : u (n + 1) - u n = (1 / 4 : ℝ) ^ (n + 1) *
        (h (double (double^[n] P)) - 4 * h (double^[n] P)) := by
      dsimp [u, normalizedHeightSequence]
      rw [Nat.add_one, pow_succ]
      have hiter : double^[n] (double P) = double (double^[n] P) := by
        calc
          double^[n] (double P) = double^[n.succ] P :=
            (Function.iterate_succ_apply (f := double) n P).symm
          _ = double (double^[n] P) := Function.iterate_succ_apply' (f := double) n P
      rw [hiter]
      ring
    have hdist : dist (u n) (u (n + 1)) = |u (n + 1) - u n| := by
      rw [Real.dist_eq, abs_sub_comm]
    rw [hdist, hdiff, abs_mul, abs_of_nonneg hscale]
    calc
      (1 / 4 : ℝ) ^ (n + 1) * |h (double (double^[n] P)) - 4 * h (double^[n] P)| ≤
          (1 / 4 : ℝ) ^ (n + 1) * C := mul_le_mul_of_nonneg_left (herror _) hscale
      _ = (C / 4) * (1 / 4 : ℝ) ^ n := by rw [pow_succ]; ring
  have hu : CauchySeq u := cauchySeq_of_le_geometric (1 / 4 : ℝ) (C / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) hstep
  simpa [u, canonicalHeight] using hu.tendsto_limUnder

/-- A finite transversal for the quotient group `A / 2A`, expressed by representatives. -/
@[book_ref "p10-ec-thm-mordell-weil"]
def IsDoubleCosetTransversal {A : Type*} [AddCommGroup A] (Q : Finset A) : Prop :=
  0 ∈ Q ∧ ∀ x : A, ∃ q ∈ Q, ∃ y : A, x = q + y + y

/-- The abstract descent lemma: finite index modulo doubling and height axioms imply finite generation. -/
@[book_ref "p10-ec-thm-mordell-weil"]
theorem abstractDescentLemma {A : Type*} [AddCommGroup A] (h c : A → ℝ) (C₂ : ℝ)
    (Q : Finset A) (hQ : IsDoubleCosetTransversal Q)
    (hNonneg : ∀ x, 0 ≤ h x)
    (hFinite : ∀ B : ℝ, 0 < B → {x : A | h x ≤ B}.Finite)
    (hTranslate : ∀ x q, h (x + q) ≤ 2 * h x + c q)
    (hDouble : ∀ x, 4 * h x - C₂ ≤ h (x + x)) :
    ∃ S : Finset A, AddSubgroup.closure (S : Set A) = ⊤ := by
  classical
  rcases hQ with ⟨h0Q, hQrep⟩
  have hValuesNonempty : (Q.image (fun q => c (-q))).Nonempty := by
    refine ⟨c (-(0 : A)), ?_⟩
    exact Finset.mem_image.mpr ⟨0, h0Q, rfl⟩
  let C₁ : ℝ := max 0 ((Q.image (fun q => c (-q))).max' hValuesNonempty)
  let C₂' : ℝ := max 0 C₂
  have hC₁nonneg : 0 ≤ C₁ := by dsimp [C₁]; exact le_max_left _ _
  have hC₂le : C₂ ≤ C₂' := by dsimp [C₂']; exact le_max_right _ _
  have hC₁bound (q : A) (hq : q ∈ Q) : c (-q) ≤ C₁ := by
    dsimp [C₁]
    have hmem : c (-q) ∈ Q.image (fun q : A => c (-q)) :=
      Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hmax : c (-q) ≤ (Q.image (fun q : A => c (-q))).max' hValuesNonempty :=
      Finset.le_max' (Q.image (fun q : A => c (-q))) (c (-q)) hmem
    exact le_trans hmax (le_max_right _ _)
  let B : ℝ := (C₁ + C₂') / 2 + 1
  have hBpositive : 0 < B := by dsimp [B]; positivity
  have hSfinite : {x : A | h x ≤ B}.Finite := hFinite B hBpositive
  let S : Finset A := hSfinite.toFinset
  let G : AddSubgroup A := AddSubgroup.closure ((S : Set A) ∪ (Q : Set A))
  have hGtop : G = ⊤ := by
    apply (AddSubgroup.eq_top_iff' G).2
    intro P
    by_contra hPnotG
    let T : Set A := {x | h x ≤ h P ∧ x ∉ G}
    have hTfinite : T.Finite := by
      have hPplus : 0 < h P + 1 := by linarith [hNonneg P]
      apply (hFinite (h P + 1) hPplus).subset
      intro x hx
      exact hx.1.trans (by linarith)
    have hTnonempty : T.Nonempty := by
      exact ⟨P, by simp [T, hPnotG]⟩
    obtain ⟨P₀, hP₀T, hP₀min⟩ := Set.exists_min_image T h hTfinite hTnonempty
    have hmin : ∀ y, y ∉ G → h P₀ ≤ h y := by
      intro y hyG
      by_contra hnot
      have hylt : h y < h P₀ := lt_of_not_ge hnot
      have hybound : h y ≤ h P := le_trans hylt.le hP₀T.1
      have hminy := hP₀min y ⟨hybound, hyG⟩
      exact (not_le_of_gt hylt) hminy
    rcases hQrep P₀ with ⟨q, hqQ, R, hR⟩
    have hqG : q ∈ G := AddSubgroup.subset_closure (Or.inr (Finset.mem_coe.mpr hqQ))
    have hRnotG : R ∉ G := by
      intro hRG
      apply hP₀T.2
      rw [hR]
      exact G.add_mem (G.add_mem hqG hRG) hRG
    have hminR : h P₀ ≤ h R := hmin R hRnotG
    have hcalc : R + R = P₀ + -q := by
      rw [hR]
      abel
    have htranslateR : h (R + R) ≤ 2 * h P₀ + C₁ := by
      calc
        h (R + R) = h (P₀ + -q) := congrArg h hcalc
        _ ≤ 2 * h P₀ + c (-q) := hTranslate P₀ (-q)
        _ ≤ 2 * h P₀ + C₁ := by linarith [hC₁bound q hqQ]
    have hdoubleR : 4 * h R - C₂' ≤ h (R + R) := by
      linarith [hDouble R, hC₂le]
    have hP₀bound : h P₀ ≤ (C₁ + C₂') / 2 := by
      linarith [hminR, hdoubleR, htranslateR]
    have hP₀inS : P₀ ∈ (S : Set A) := hSfinite.mem_toFinset.mpr (by dsimp [B]; linarith)
    have hP₀G : P₀ ∈ G := AddSubgroup.subset_closure (Or.inl hP₀inS)
    exact hP₀T.2 hP₀G
  refine ⟨S ∪ Q, ?_⟩
  simpa only [G, Finset.coe_union] using hGtop

end AlgebraicGeometryAndNumberTheory.EllipticCurvesAndArithmetic
