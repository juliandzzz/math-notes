module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.InformationTheoryAndGeometry

noncomputable section

open Finset

structure FiniteDistribution (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  sum_mass : ∑ a, mass a = 1

def xlogx (t : ℝ) : ℝ := if t = 0 then 0 else t * Real.log t

@[book_ref "p11-ig-def-f-div"]
def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ a, xlogx (p a)

def leftMarginal {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteDistribution (α × β)) : α → ℝ :=
  fun a => ∑ b, p.mass (a, b)

def rightMarginal {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteDistribution (α × β)) : β → ℝ :=
  fun b => ∑ a, p.mass (a, b)

@[book_ref "p11-ig-def-f-div"]
def conditionalEntropy {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteDistribution (α × β)) : ℝ :=
  shannonEntropy p.mass - shannonEntropy (leftMarginal p)

@[book_ref "p11-ig-def-f-div"]
def mutualInformation {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteDistribution (α × β)) : ℝ :=
  shannonEntropy (leftMarginal p) + shannonEntropy (rightMarginal p) -
    shannonEntropy p.mass

@[book_ref "p11-ig-def-f-div"]
def AbsolutelyContinuous {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) : Prop :=
  ∀ a, q.mass a = 0 → p.mass a = 0

@[book_ref "p11-ig-def-f-div"]
def fDivergence {α : Type*} [Fintype α] (p q : FiniteDistribution α)
    (_h : AbsolutelyContinuous p q) (f : ℝ → ℝ) : ℝ :=
  ∑ a, if q.mass a = 0 then 0 else q.mass a * f (p.mass a / q.mass a)

@[book_ref "p11-ig-def-f-div"]
def klFunction (t : ℝ) : ℝ := xlogx t

@[book_ref "p11-ig-def-f-div"]
def klDivergence {α : Type*} [Fintype α] (p q : FiniteDistribution α)
    (h : AbsolutelyContinuous p q) : ℝ :=
  fDivergence p q h klFunction

theorem klFunction_eq_mul_log : klFunction = fun t => t * Real.log t := by
  funext t
  by_cases ht : t = 0 <;> simp [klFunction, xlogx, ht]

theorem klFunction_strictConvex :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) klFunction := by
  rw [klFunction_eq_mul_log]
  exact Real.strictConvexOn_mul_log

theorem klFunction_one : klFunction 1 = 0 := by
  rw [klFunction_eq_mul_log]
  simp

def binaryRelativeEntropy (p q : ℝ) : ℝ :=
  q * klFunction (p / q) + (1 - q) * klFunction ((1 - p) / (1 - q))

def binaryPinskerAuxiliary (q p : ℝ) : ℝ :=
  binaryRelativeEntropy p q - 2 * (p - q) ^ 2

def binaryPinskerAuxiliaryDerivative (q p : ℝ) : ℝ :=
  Real.log (p / q) - Real.log ((1 - p) / (1 - q)) - 4 * (p - q)

def binaryPinskerAuxiliarySecond (p : ℝ) : ℝ :=
  1 / p + 1 / (1 - p) - 4

theorem hasDerivAt_binaryRelativeEntropy {p q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x => binaryRelativeEntropy x q)
      (Real.log (p / q) - Real.log ((1 - p) / (1 - q))) p := by
  have hratio₁ : 0 < p / q := div_pos hp hq
  have hratio₂ : 0 < (1 - p) / (1 - q) :=
    div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)
  have hkl₁ : HasDerivAt klFunction (Real.log (p / q) + 1) (p / q) := by
    rw [klFunction_eq_mul_log]
    exact Real.hasDerivAt_mul_log (ne_of_gt hratio₁)
  have hmap₁ : HasDerivAt (fun x : ℝ => x / q) (1 / q) p :=
    (hasDerivAt_id p).div_const q
  have hterm₁ := (hkl₁.comp p hmap₁).const_mul q
  have hkl₂ : HasDerivAt klFunction
      (Real.log ((1 - p) / (1 - q)) + 1) ((1 - p) / (1 - q)) := by
    rw [klFunction_eq_mul_log]
    exact Real.hasDerivAt_mul_log (ne_of_gt hratio₂)
  have hmap₂ : HasDerivAt (fun x : ℝ => (1 - x) / (1 - q))
      (-1 / (1 - q)) p := by
    convert ((hasDerivAt_id p).const_sub 1).div_const (1 - q) using 1
    · ext x
      simp [div_eq_mul_inv]
  have hterm₂ := (hkl₂.comp p hmap₂).const_mul (1 - q)
  have hbinary := hterm₁.add hterm₂
  convert hbinary using 1
  · ext x
    simp [binaryRelativeEntropy, klFunction_eq_mul_log]
  · field_simp [ne_of_gt hq, ne_of_gt (sub_pos.mpr hq1)]
    ring_nf

theorem hasDerivAt_binaryPinskerAuxiliary {p q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (binaryPinskerAuxiliary q)
      (binaryPinskerAuxiliaryDerivative q p) p := by
  have hbin := hasDerivAt_binaryRelativeEntropy hq hq1 hp hp1
  have hlinear : HasDerivAt (fun x : ℝ => x - q) 1 p :=
    (hasDerivAt_id p).sub_const q
  have hsquare := hlinear.pow 2
  have hquad : HasDerivAt (fun x : ℝ => 2 * (x - q) ^ 2)
      (4 * (p - q)) p := by
    convert hsquare.const_mul 2 using 1; ring_nf
  convert hbin.sub hquad using 1
  · ext x
    simp [binaryPinskerAuxiliary]
  · rw [binaryPinskerAuxiliaryDerivative]

theorem hasDerivAt_binaryPinskerAuxiliaryDerivative {p q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (binaryPinskerAuxiliaryDerivative q)
      (binaryPinskerAuxiliarySecond p) p := by
  have hratio₁ : 0 < p / q := div_pos hp hq
  have hratio₂ : 0 < (1 - p) / (1 - q) :=
    div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)
  have hlog₁ : HasDerivAt (fun x : ℝ => Real.log (x / q)) (1 / p) p := by
    have hmap := (hasDerivAt_id p).div_const q
    convert (Real.hasDerivAt_log (ne_of_gt hratio₁)).comp p hmap using 1
    · ext x
      simp [div_eq_mul_inv]
    · field_simp [ne_of_gt hp, ne_of_gt hq]
  have hmap₂ : HasDerivAt (fun x : ℝ => (1 - x) / (1 - q))
      (-1 / (1 - q)) p := by
    convert ((hasDerivAt_id p).const_sub 1).div_const (1 - q) using 1
    · ext x
      simp [div_eq_mul_inv]
  have hlog₂ : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - q)))
      (-1 / (1 - p)) p := by
    convert (Real.hasDerivAt_log (ne_of_gt hratio₂)).comp p hmap₂ using 1
    · ext x
      simp [div_eq_mul_inv]
    · field_simp [ne_of_gt (sub_pos.mpr hp), ne_of_gt (sub_pos.mpr hq1)]
  have hlinear : HasDerivAt (fun x : ℝ => -4 * (x - q)) (-4) p := by
    convert ((hasDerivAt_id p).sub_const q).const_mul (-4) using 1
    · ext x
      simp
    · ring_nf
  convert (hlog₁.sub hlog₂).add hlinear using 1
  · ext x
    change Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q) =
      (Real.log (x / q) - Real.log ((1 - x) / (1 - q))) + -4 * (x - q)
    ring
  · rw [binaryPinskerAuxiliarySecond]
    ring

theorem binaryPinskerAuxiliarySecond_nonneg {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : 0 ≤ binaryPinskerAuxiliarySecond p := by
  have hprod : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
  have hidentity : binaryPinskerAuxiliarySecond p = (1 - 2 * p) ^ 2 / (p * (1 - p)) := by
    unfold binaryPinskerAuxiliarySecond
    field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hp1)]
    ring
  rw [hidentity]
  exact div_nonneg (sq_nonneg _) hprod.le
theorem continuous_binaryPinskerAuxiliary (q : ℝ) :
    Continuous (binaryPinskerAuxiliary q) := by
  have hkl : Continuous klFunction := by
    rw [klFunction_eq_mul_log]
    exact Real.continuous_mul_log
  have hfirst : Continuous (fun p : ℝ => klFunction (p / q)) :=
    hkl.comp (continuous_id.div_const q)
  have hsecond : Continuous (fun p : ℝ => klFunction ((1 - p) / (1 - q))) :=
    hkl.comp ((continuous_const.sub continuous_id).div_const (1 - q))
  have hsum : Continuous (fun p : ℝ =>
      q * klFunction (p / q) + (1 - q) * klFunction ((1 - p) / (1 - q))) :=
    (continuous_const.mul hfirst).add (continuous_const.mul hsecond)
  have hquad : Continuous (fun p : ℝ => 2 * (p - q) ^ 2) := by fun_prop
  change Continuous (fun p : ℝ =>
    q * klFunction (p / q) + (1 - q) * klFunction ((1 - p) / (1 - q)) - 2 * (p - q) ^ 2)
  exact hsum.sub hquad
theorem binaryPinskerAuxiliary_self_eq_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    binaryPinskerAuxiliary q q = 0 := by
  simp [binaryPinskerAuxiliary, binaryRelativeEntropy, klFunction_one,
    ne_of_gt hq, ne_of_gt (sub_pos.mpr hq1)]


theorem binaryPinskerAuxiliaryDerivative_nonneg {p q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hpq : q < p) (hp1 : p < 1) :
    0 ≤ binaryPinskerAuxiliaryDerivative q p := by
  have hdiff : DifferentiableOn ℝ (binaryPinskerAuxiliaryDerivative q) (Set.Icc q p) := by
    intro x hx
    exact (hasDerivAt_binaryPinskerAuxiliaryDerivative hq hq1
      (lt_of_lt_of_le hq hx.1) (lt_of_le_of_lt hx.2 hp1)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (binaryPinskerAuxiliaryDerivative q) (Set.Icc q p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc q p) hdiff.continuousOn
      (hdiff.mono interior_subset)
    intro x hx
    have hx' : x ∈ Set.Ioo q p := by simpa only [interior_Icc, Set.mem_Ioo] using hx
    have hx0 : 0 < x := lt_trans hq hx'.1
    have hx1 : x < 1 := lt_trans hx'.2 hp1
    rw [(hasDerivAt_binaryPinskerAuxiliaryDerivative hq hq1 hx0 hx1).deriv]
    exact binaryPinskerAuxiliarySecond_nonneg hx0 hx1
  have hzero : binaryPinskerAuxiliaryDerivative q q = 0 := by
    simp [binaryPinskerAuxiliaryDerivative, ne_of_gt hq, ne_of_gt (sub_pos.mpr hq1)]
  have hle := hmono ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le
  calc
    0 = binaryPinskerAuxiliaryDerivative q q := hzero.symm
    _ ≤ binaryPinskerAuxiliaryDerivative q p := hle

theorem binaryPinskerAuxiliary_nonneg {p q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hpq : q ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryPinskerAuxiliary q p := by
  have hcontinuous : Continuous (binaryPinskerAuxiliary q) := continuous_binaryPinskerAuxiliary q
  have hdiff : DifferentiableOn ℝ (binaryPinskerAuxiliary q) (Set.Ioo q 1) := by
    intro x hx
    have hd := hasDerivAt_binaryPinskerAuxiliary hq hq1 (lt_trans hq hx.1) hx.2
    exact hd.differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ Set.Ioo q 1,
      0 ≤ deriv (binaryPinskerAuxiliary q) x := by
    intro x hx
    have hderiv := hasDerivAt_binaryPinskerAuxiliary hq hq1 (lt_trans hq hx.1) hx.2
    rw [hderiv.deriv]
    exact binaryPinskerAuxiliaryDerivative_nonneg hq hq1 hx.1 hx.2
  have hmin : IsMinOn (binaryPinskerAuxiliary q) (Set.Icc q 1) q := by
    apply isMinOn_Icc_of_deriv
    · exact hcontinuous.continuousAt
    · exact hcontinuous.continuousAt
    · exact hcontinuous.continuousAt
    · intro x hx
      simp at hx
    · exact hdiff
    · intro x hx
      simp at hx
    · exact hderiv_nonneg
  have hineq := hmin ⟨hpq, hp1⟩
  rw [binaryPinskerAuxiliary_self_eq_zero hq hq1] at hineq
  exact hineq

theorem binaryPinsker {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : q ≤ p) (hp1 : p ≤ 1) (hac : q = 0 → p = 0) :
    2 * (p - q) ^ 2 ≤ binaryRelativeEntropy p q := by
  by_cases hqzero : q = 0
  · have hpzero : p = 0 := hac hqzero
    subst p
    subst q
    simp [binaryRelativeEntropy, klFunction_one]
  · by_cases hqone : q = 1
    · have hpone : p = 1 := le_antisymm hp1 (by simpa [hqone] using hpq)
      subst p
      subst q
      simp [binaryRelativeEntropy, klFunction_one]
    · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqzero)
      have hqlt : q < 1 := lt_of_le_of_ne hq1 hqone
      have haux := binaryPinskerAuxiliary_nonneg hqpos hqlt hpq hp1
      unfold binaryPinskerAuxiliary at haux
      linarith


@[book_ref "p11-ig-def-f-div"]
def totalVariation {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |p.mass a - q.mass a|

@[book_ref "p11-ig-def-f-div"]
theorem fDivergence_self {α : Type*} [Fintype α] (p : FiniteDistribution α)
    (f : ℝ → ℝ) (hf : f 1 = 0) :
    fDivergence p p (fun _ h => h) f = 0 := by
  unfold fDivergence
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hz : p.mass a = 0
  · simp [hz]
  · simp [hz, hf]

theorem totalVariation_nonneg {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) : 0 ≤ totalVariation p q := by
  unfold totalVariation
  apply mul_nonneg
  · norm_num
  · exact Finset.sum_nonneg fun a ha => abs_nonneg (p.mass a - q.mass a)
noncomputable def positiveDifferenceEvent {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => q.mass a ≤ p.mass a)

theorem totalVariation_eq_positiveDifferenceEvent {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) :
    totalVariation p q =
      (∑ a ∈ positiveDifferenceEvent p q, p.mass a) -
        (∑ a ∈ positiveDifferenceEvent p q, q.mass a) := by
  classical
  let A : Finset α := Finset.univ.filter (fun a => q.mass a ≤ p.mass a)
  let N : Finset α := Finset.univ.filter (fun a => ¬ q.mass a ≤ p.mass a)
  let d : α → ℝ := fun a => p.mass a - q.mass a
  have hsumdiff : ∑ a, d a = 0 := by
    calc
      ∑ a, d a = (∑ a, p.mass a) - (∑ a, q.mass a) := by
        dsimp [d]
        rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [p.sum_mass, q.sum_mass]; ring
  have hsplit : (∑ a ∈ A, d a) + (∑ a ∈ N, d a) = 0 := by
    calc
      (∑ a ∈ A, d a) + (∑ a ∈ N, d a) = ∑ a, d a := by
        simpa [A, N] using Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset α) (fun a => q.mass a ≤ p.mass a) d
      _ = 0 := hsumdiff
  have hpos : (∑ a ∈ A, |d a|) = ∑ a ∈ A, d a := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : q.mass a ≤ p.mass a := by simpa [A] using ha
    exact abs_of_nonneg (sub_nonneg.mpr ha')
  have hneg : (∑ a ∈ N, |d a|) = ∑ a ∈ N, -d a := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : ¬ q.mass a ≤ p.mass a := by simpa [N] using ha
    have hlt : p.mass a < q.mass a := lt_of_not_ge ha'
    exact abs_of_neg (sub_neg.mpr hlt)
  have habs : (∑ a, |d a|) = (∑ a ∈ A, d a) - (∑ a ∈ N, d a) := by
    calc
      (∑ a, |d a|) = (∑ a ∈ A, |d a|) + (∑ a ∈ N, |d a|) := by
        symm
        simpa [A, N] using Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset α) (fun a => q.mass a ≤ p.mass a) (fun a => |d a|)
      _ = (∑ a ∈ A, d a) - (∑ a ∈ N, d a) := by
        rw [hpos, hneg, Finset.sum_neg_distrib]
        ring
  have hnot : (∑ a ∈ N, d a) = -(∑ a ∈ A, d a) := by linarith [hsplit]
  have habs_eq : (∑ a, |d a|) = 2 * (∑ a ∈ A, d a) := by
    rw [habs, hnot]
    ring
  have habs_eq' : (∑ a, |p.mass a - q.mass a|) = 2 * (∑ a ∈ A, d a) := by
    simpa [d] using habs_eq
  have hevent : (∑ a ∈ A, p.mass a) - (∑ a ∈ A, q.mass a) =
      ∑ a ∈ A, d a := by
    dsimp [d]
    rw [Finset.sum_sub_distrib]
  have hA : A = positiveDifferenceEvent p q := by rfl
  unfold totalVariation
  rw [habs_eq', ← hevent, ← hA]
  ring


@[book_ref "p11-ig-thm-dpi"]
theorem fDivergence_nonneg {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) (h : AbsolutelyContinuous p q) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) (hf1 : f 1 = 0) :
    0 ≤ fDivergence p q h f := by
  let ratio : α → ℝ := fun a =>
    if q.mass a = 0 then 0 else p.mass a / q.mass a
  have hratio (a : α) : 0 ≤ ratio a := by
    dsimp [ratio]
    split_ifs with hz
    · exact le_rfl
    · apply div_nonneg (p.nonneg a)
      exact (lt_of_le_of_ne (q.nonneg a) (Ne.symm hz)).le
  have havg : ∑ a, q.mass a * ratio a = 1 := by
    calc
      ∑ a, q.mass a * ratio a = ∑ a, p.mass a := by
        apply Finset.sum_congr rfl
        intro a ha
        dsimp [ratio]
        split_ifs with hz
        · simp [h a hz]
        · field_simp [hz]
      _ = 1 := p.sum_mass
  have hdiv : fDivergence p q h f = ∑ a, q.mass a * f (ratio a) := by
    unfold fDivergence
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [ratio]
    by_cases hz : q.mass a = 0 <;> simp [hz]
  have hJ : f (∑ a, q.mass a * ratio a) ≤ ∑ a, q.mass a * f (ratio a) := by
    simpa only [smul_eq_mul] using
      (hf.map_sum_le (t := Finset.univ) (w := q.mass) (p := ratio)
        (fun a ha => q.nonneg a) q.sum_mass (fun a ha => hratio a))
  rw [havg, hf1] at hJ
  rw [hdiv]
  exact hJ

@[book_ref "p11-ig-thm-dpi"]
theorem klDivergence_nonneg {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) (h : AbsolutelyContinuous p q) :
    0 ≤ klDivergence p q h := by
  unfold klDivergence
  exact fDivergence_nonneg p q h klFunction
    klFunction_strictConvex.convexOn klFunction_one

@[book_ref "p11-ig-thm-dpi"]
theorem klDivergence_eq_zero_iff {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) (h : AbsolutelyContinuous p q) :
    klDivergence p q h = 0 ↔ p = q := by
  let ratio : α → ℝ := fun a =>
    if q.mass a = 0 then 0 else p.mass a / q.mass a
  have hr (a : α) : ratio a ∈ Set.Ici (0 : ℝ) := by
    dsimp [ratio]
    split_ifs with hz
    · exact le_rfl
    · exact div_nonneg (p.nonneg a) (le_of_lt (lt_of_le_of_ne (q.nonneg a) (Ne.symm hz)))
  have havg : ∑ a, q.mass a * ratio a = 1 := by
    calc
      ∑ a, q.mass a * ratio a = ∑ a, p.mass a := by
        apply Finset.sum_congr rfl
        intro a ha
        dsimp [ratio]
        split_ifs with hz
        · simp [h a hz]
        · field_simp [hz]
      _ = 1 := p.sum_mass
  have hdiv : fDivergence p q h klFunction =
      ∑ a, q.mass a * klFunction (ratio a) := by
    unfold fDivergence
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [ratio]
    by_cases hz : q.mass a = 0 <;> simp [hz]
  have hzero : klDivergence p q h = 0 →
      ∀ ⦃j⦄, j ∈ Finset.univ → q.mass j ≠ 0 →
        ∀ ⦃k⦄, k ∈ Finset.univ → q.mass k ≠ 0 → ratio j = ratio k := by
    intro hkl
    have hsumzero : ∑ a, q.mass a * klFunction (ratio a) = 0 := by
      change fDivergence p q h klFunction = 0 at hkl
      rw [hdiv] at hkl
      exact hkl
    have heq : klFunction (∑ a, q.mass a * ratio a) =
        ∑ a, q.mass a * klFunction (ratio a) := by
      rw [havg, klFunction_one, hsumzero]
    exact (klFunction_strictConvex.map_sum_eq_iff_of_nonneg
      (t := Finset.univ) (w := q.mass) (p := ratio)
      (fun a ha => q.nonneg a) q.sum_mass (fun a ha => hr a)).mp heq
  constructor
  · intro hkl
    have hanchor : ∃ a, q.mass a ≠ 0 := by
      by_contra hnone
      have hzeroEverywhere : ∀ a, q.mass a = 0 := by
        intro a
        by_contra hne
        exact hnone ⟨a, hne⟩
      have hsum : ∑ a, q.mass a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact hzeroEverywhere a
      rw [q.sum_mass] at hsum
      norm_num at hsum
    obtain ⟨a₀, ha₀⟩ := hanchor
    have hsumRatio : ∑ a, q.mass a * ratio a = ratio a₀ := by
      calc
        ∑ a, q.mass a * ratio a = ∑ a, q.mass a * ratio a₀ := by
          apply Finset.sum_congr rfl
          intro a ha
          by_cases hz : q.mass a = 0
          · simp [hz]
          · rw [hzero hkl (Finset.mem_univ a) hz (Finset.mem_univ a₀) ha₀]
        _ = (∑ a, q.mass a) * ratio a₀ := by
          rw [Finset.sum_mul]
        _ = ratio a₀ := by simp [q.sum_mass]
    have hratio₀ : ratio a₀ = 1 := by rw [← hsumRatio, havg]
    have hmass : ∀ a, p.mass a = q.mass a := by
      intro a
      by_cases hz : q.mass a = 0
      · calc
          p.mass a = 0 := h a hz
          _ = q.mass a := hz.symm
      · have hrEq := hzero hkl (Finset.mem_univ a) hz (Finset.mem_univ a₀) ha₀
        rw [hratio₀] at hrEq
        have hrValue : p.mass a / q.mass a = 1 := by simpa [ratio, hz] using hrEq
        field_simp [hz] at hrValue
        exact hrValue
    have hpq : p = q := by
      cases p with
      | mk pm pnon psum =>
        cases q with
        | mk qm qnon qsum =>
          have hmassEq : pm = qm := funext hmass
          cases hmassEq
          have hnonEq : pnon = qnon := Subsingleton.elim _ _
          cases hnonEq
          have hsumEq : psum = qsum := Subsingleton.elim _ _
          cases hsumEq
          rfl
    exact hpq
  · intro hpq
    cases hpq
    have hac : AbsolutelyContinuous p p := fun _ hz => hz
    have hh : h = hac := Subsingleton.elim _ _
    subst h
    exact fDivergence_self p klFunction klFunction_one

theorem fDivergence_eq_sum_of_pos {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) (h : AbsolutelyContinuous p q) (f : ℝ → ℝ)
    (hq : ∀ a, 0 < q.mass a) :
    fDivergence p q h f = ∑ a, q.mass a * f (p.mass a / q.mass a) := by
  unfold fDivergence
  apply Finset.sum_congr rfl
  intro a ha
  simp [ne_of_gt (hq a)]

@[book_ref "p11-ig-thm-dpi"]
def probabilityMixture {α : Type*} [Fintype α] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : FiniteDistribution α) : FiniteDistribution α where
  mass a := t * p.mass a + (1 - t) * q.mass a
  nonneg := by
    intro a
    exact add_nonneg (mul_nonneg ht0 (p.nonneg a))
      (mul_nonneg (sub_nonneg.mpr ht1) (q.nonneg a))
  sum_mass := by
    calc
      ∑ a, (t * p.mass a + (1 - t) * q.mass a) =
          t * (∑ a, p.mass a) + (1 - t) * (∑ a, q.mass a) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [p.sum_mass, q.sum_mass]; ring

@[book_ref "p11-ig-thm-dpi"]
structure FiniteMarkovKernel (α β : Type*) [Fintype α] [Fintype β] where
  transition : α → β → ℝ
  nonneg : ∀ a b, 0 ≤ transition a b
  sum_eq_one : ∀ a, ∑ b, transition a b = 1

@[book_ref "p11-ig-thm-dpi"]
def kernelMap {α β : Type*} [Fintype α] [Fintype β]
    (K : FiniteMarkovKernel α β) (p : FiniteDistribution α) : FiniteDistribution β where
  mass b := ∑ a, p.mass a * K.transition a b
  nonneg := by
    intro b
    exact Finset.sum_nonneg fun a ha => mul_nonneg (p.nonneg a) (K.nonneg a b)
  sum_mass := by
    calc
      ∑ b, ∑ a, p.mass a * K.transition a b =
          ∑ a, p.mass a * ∑ b, K.transition a b := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
      _ = ∑ a, p.mass a := by simp [K.sum_eq_one]
      _ = 1 := p.sum_mass

@[book_ref "p11-ig-thm-dpi"]
theorem kernelMap_absolutelyContinuous {α β : Type*} [Fintype α] [Fintype β]
    (K : FiniteMarkovKernel α β) (p q : FiniteDistribution α)
    (h : AbsolutelyContinuous p q) :
    AbsolutelyContinuous (kernelMap K p) (kernelMap K q) := by
  intro b hzero
  have hsum : ∑ a, q.mass a * K.transition a b = 0 := by
    change (∑ a, q.mass a * K.transition a b) = 0 at hzero
    exact hzero
  have htermQ (a : α) : q.mass a * K.transition a b = 0 := by
    have hle := Finset.single_le_sum
      (fun c hc => mul_nonneg (q.nonneg c) (K.nonneg c b)) (Finset.mem_univ a)
    rw [hsum] at hle
    exact le_antisymm hle (mul_nonneg (q.nonneg a) (K.nonneg a b))
  have htermP (a : α) : p.mass a * K.transition a b = 0 := by
    rcases mul_eq_zero.mp (htermQ a) with hq | hk
    · rw [h a hq, zero_mul]
    · rw [hk, mul_zero]
  change (∑ a, p.mass a * K.transition a b) = 0
  apply Finset.sum_eq_zero
  intro a ha
  exact htermP a

@[book_ref "p11-ig-thm-dpi"]
theorem probabilityMixture_absolutelyContinuous {α : Type*} [Fintype α]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p₁ p₂ q₁ q₂ : FiniteDistribution α)
    (h₁ : AbsolutelyContinuous p₁ q₁) (h₂ : AbsolutelyContinuous p₂ q₂) :
    AbsolutelyContinuous (probabilityMixture t ht0 ht1 p₁ p₂)
      (probabilityMixture t ht0 ht1 q₁ q₂) := by
  intro a hz
  have hterms : t * q₁.mass a = 0 ∧ (1 - t) * q₂.mass a = 0 := by
    have hsum : t * q₁.mass a + (1 - t) * q₂.mass a = 0 := by
      simpa [probabilityMixture] using hz
    constructor
    · have hnonneg₁ := mul_nonneg ht0 (q₁.nonneg a)
      have hnonneg₂ := mul_nonneg (sub_nonneg.mpr ht1) (q₂.nonneg a)
      linarith
    · have hnonneg₁ := mul_nonneg ht0 (q₁.nonneg a)
      have hnonneg₂ := mul_nonneg (sub_nonneg.mpr ht1) (q₂.nonneg a)
      linarith
  by_cases htzero : t = 0
  · have hq₂zero : q₂.mass a = 0 := by simpa [htzero] using hterms.2
    change t * p₁.mass a + (1 - t) * p₂.mass a = 0
    simp [htzero, h₂ a hq₂zero]
  · by_cases htone : t = 1
    · have hq₁zero : q₁.mass a = 0 := by simpa [htone] using hterms.1
      change t * p₁.mass a + (1 - t) * p₂.mass a = 0
      simp [htone, h₁ a hq₁zero]
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      have honeSub : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 htone)
      have hq₁zero : q₁.mass a = 0 := by
        rcases mul_eq_zero.mp hterms.1 with ht | hq
        · exact False.elim (htzero ht)
        · exact hq
      have hq₂zero : q₂.mass a = 0 := by
        rcases mul_eq_zero.mp hterms.2 with ht | hq
        · exfalso
          linarith
        · exact hq
      change t * p₁.mass a + (1 - t) * p₂.mass a = 0
      simp [h₁ a hq₁zero, h₂ a hq₂zero]

@[book_ref "p11-ig-thm-dpi"]
theorem fDivergence_joint_convex {α : Type*} [Fintype α]
    (p₁ p₂ q₁ q₂ : FiniteDistribution α)
    (h₁ : AbsolutelyContinuous p₁ q₁) (h₂ : AbsolutelyContinuous p₂ q₂)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) :
    fDivergence (probabilityMixture t ht0 ht1 p₁ p₂)
        (probabilityMixture t ht0 ht1 q₁ q₂)
        (probabilityMixture_absolutelyContinuous t ht0 ht1 p₁ p₂ q₁ q₂ h₁ h₂) f ≤
      t * fDivergence p₁ q₁ h₁ f + (1 - t) * fDivergence p₂ q₂ h₂ f := by
  let p := probabilityMixture t ht0 ht1 p₁ p₂
  let q := probabilityMixture t ht0 ht1 q₁ q₂
  let r₁ : α → ℝ := fun a => if q₁.mass a = 0 then 0 else p₁.mass a / q₁.mass a
  let r₂ : α → ℝ := fun a => if q₂.mass a = 0 then 0 else p₂.mass a / q₂.mass a
  let r : α → ℝ := fun a => if q.mass a = 0 then 0 else p.mass a / q.mass a
  have hr₁ (a : α) : r₁ a ∈ Set.Ici (0 : ℝ) := by
    dsimp [r₁]
    split_ifs with hz
    · exact le_rfl
    · exact div_nonneg (p₁.nonneg a) (le_of_lt (lt_of_le_of_ne (q₁.nonneg a) (Ne.symm hz)))
  have hr₂ (a : α) : r₂ a ∈ Set.Ici (0 : ℝ) := by
    dsimp [r₂]
    split_ifs with hz
    · exact le_rfl
    · exact div_nonneg (p₂.nonneg a) (le_of_lt (lt_of_le_of_ne (q₂.nonneg a) (Ne.symm hz)))
  have hdiv₁ : fDivergence p₁ q₁ h₁ f = ∑ a, q₁.mass a * f (r₁ a) := by
    unfold fDivergence
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [r₁]
    by_cases hz : q₁.mass a = 0 <;> simp [hz]
  have hdiv₂ : fDivergence p₂ q₂ h₂ f = ∑ a, q₂.mass a * f (r₂ a) := by
    unfold fDivergence
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [r₂]
    by_cases hz : q₂.mass a = 0 <;> simp [hz]
  have hac : AbsolutelyContinuous p q :=
    probabilityMixture_absolutelyContinuous t ht0 ht1 p₁ p₂ q₁ q₂ h₁ h₂
  have hdiv : fDivergence p q hac f = ∑ a, q.mass a * f (r a) := by
    unfold fDivergence
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [r]
    by_cases hz : q.mass a = 0 <;> simp [hz]
  have hpoint (a : α) :
      q.mass a * f (r a) ≤
        t * (q₁.mass a * f (r₁ a)) + (1 - t) * (q₂.mass a * f (r₂ a)) := by
    by_cases hqzero : q.mass a = 0
    · have hterms : t * q₁.mass a = 0 ∧ (1 - t) * q₂.mass a = 0 := by
        have hsum : t * q₁.mass a + (1 - t) * q₂.mass a = 0 := by
          simpa [q, probabilityMixture] using hqzero
        constructor
        · have hnonneg₁ := mul_nonneg ht0 (q₁.nonneg a)
          have hnonneg₂ := mul_nonneg (sub_nonneg.mpr ht1) (q₂.nonneg a)
          linarith
        · have hnonneg₁ := mul_nonneg ht0 (q₁.nonneg a)
          have hnonneg₂ := mul_nonneg (sub_nonneg.mpr ht1) (q₂.nonneg a)
          linarith
      have hright :
          t * (q₁.mass a * f (r₁ a)) + (1 - t) * (q₂.mass a * f (r₂ a)) = 0 := by
        calc
          _ = (t * q₁.mass a) * f (r₁ a) + ((1 - t) * q₂.mass a) * f (r₂ a) := by ring
          _ = 0 := by rw [hterms.1, hterms.2]; simp
      simp [r, hqzero, hright]
    · have hqpos : 0 < q.mass a := lt_of_le_of_ne (q.nonneg a) (Ne.symm hqzero)
      let w₁ := t * q₁.mass a / q.mass a
      let w₂ := (1 - t) * q₂.mass a / q.mass a
      have hw₁ : 0 ≤ w₁ := by
        dsimp [w₁]
        exact div_nonneg (mul_nonneg ht0 (q₁.nonneg a)) (le_of_lt hqpos)
      have hw₂ : 0 ≤ w₂ := by
        dsimp [w₂]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (q₂.nonneg a)) (le_of_lt hqpos)
      have hw : w₁ + w₂ = 1 := by
        have hqformula : t * q₁.mass a + (1 - t) * q₂.mass a = q.mass a := rfl
        dsimp [w₁, w₂]
        rw [← add_div, hqformula, div_self (ne_of_gt hqpos)]
      have hprod₁ : q₁.mass a * r₁ a = p₁.mass a := by
        dsimp [r₁]
        by_cases hz : q₁.mass a = 0
        · simp [hz, h₁ a hz]
        · simp [hz]
          field_simp [hz]
      have hprod₂ : q₂.mass a * r₂ a = p₂.mass a := by
        dsimp [r₂]
        by_cases hz : q₂.mass a = 0
        · simp [hz, h₂ a hz]
        · simp [hz]
          field_simp [hz]
      have hmean : w₁ * r₁ a + w₂ * r₂ a = p.mass a / q.mass a := by
        calc
          w₁ * r₁ a + w₂ * r₂ a =
              (t * (q₁.mass a * r₁ a) + (1 - t) * (q₂.mass a * r₂ a)) / q.mass a := by
            dsimp [w₁, w₂]
            field_simp [ne_of_gt hqpos]
          _ = p.mass a / q.mass a := by
            rw [hprod₁, hprod₂]
            rfl
      have hr₁a : r₁ a ∈ Set.Ici (0 : ℝ) := hr₁ a
      have hr₂a : r₂ a ∈ Set.Ici (0 : ℝ) := hr₂ a
      have hconv : f (w₁ * r₁ a + w₂ * r₂ a) ≤
          w₁ * f (r₁ a) + w₂ * f (r₂ a) := hf.2 hr₁a hr₂a hw₁ hw₂ hw
      have hcoeff₁ : q.mass a * w₁ = t * q₁.mass a := by
        dsimp [w₁]
        field_simp [ne_of_gt hqpos]
      have hcoeff₂ : q.mass a * w₂ = (1 - t) * q₂.mass a := by
        dsimp [w₂]
        field_simp [ne_of_gt hqpos]
      have hratio : r a = p.mass a / q.mass a := by simp [r, hqzero]
      rw [hratio, ← hmean]
      calc
        q.mass a * f (w₁ * r₁ a + w₂ * r₂ a) ≤
            q.mass a * (w₁ * f (r₁ a) + w₂ * f (r₂ a)) :=
          mul_le_mul_of_nonneg_left hconv (le_of_lt hqpos)
        _ = (q.mass a * w₁) * f (r₁ a) + (q.mass a * w₂) * f (r₂ a) := by ring
        _ = t * (q₁.mass a * f (r₁ a)) + (1 - t) * (q₂.mass a * f (r₂ a)) := by
          rw [hcoeff₁, hcoeff₂]
          ring
  calc
    fDivergence p q hac f = ∑ a, q.mass a * f (r a) := hdiv
    _ ≤ ∑ a, (t * (q₁.mass a * f (r₁ a)) +
        (1 - t) * (q₂.mass a * f (r₂ a))) := Finset.sum_le_sum fun a ha => hpoint a
    _ = t * fDivergence p₁ q₁ h₁ f + (1 - t) * fDivergence p₂ q₂ h₂ f := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hdiv₁, ← hdiv₂]

theorem fDivergence_eq_ratio_sum {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) (h : AbsolutelyContinuous p q) (f : ℝ → ℝ) :
    fDivergence p q h f = ∑ a, q.mass a * f (if q.mass a = 0 then 0 else p.mass a / q.mass a) := by
  unfold fDivergence
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz : q.mass a = 0 <;> simp [hz]

@[book_ref "p11-ig-thm-dpi"]
theorem fDivergence_kernelMap_le {α β : Type*} [Fintype α] [Fintype β]
    (K : FiniteMarkovKernel α β) (p q : FiniteDistribution α)
    (h : AbsolutelyContinuous p q) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) :
    fDivergence (kernelMap K p) (kernelMap K q) (kernelMap_absolutelyContinuous K p q h) f ≤
      fDivergence p q h f := by
  let pout := kernelMap K p
  let qout := kernelMap K q
  let ratio : α → ℝ := fun a =>
    if q.mass a = 0 then 0 else p.mass a / q.mass a
  let outRatio : β → ℝ := fun b =>
    if qout.mass b = 0 then 0 else pout.mass b / qout.mass b
  have hr (a : α) : ratio a ∈ Set.Ici (0 : ℝ) := by
    dsimp [ratio]
    split_ifs with hz
    · exact le_rfl
    · exact div_nonneg (p.nonneg a) (le_of_lt (lt_of_le_of_ne (q.nonneg a) (Ne.symm hz)))
  have hinput := fDivergence_eq_ratio_sum p q h f
  have houtput := fDivergence_eq_ratio_sum pout qout
    (kernelMap_absolutelyContinuous K p q h) f
  have hterm (b : β) :
      qout.mass b * f (outRatio b) ≤
        ∑ a, (q.mass a * K.transition a b) * f (ratio a) := by
    by_cases hz : qout.mass b = 0
    · have hsumzero : ∑ a, q.mass a * K.transition a b = 0 := by
        exact hz
      have htermzero (a : α) : q.mass a * K.transition a b = 0 := by
        have hle := Finset.single_le_sum
          (fun c hc => mul_nonneg (q.nonneg c) (K.nonneg c b)) (Finset.mem_univ a)
        rw [hsumzero] at hle
        exact le_antisymm hle (mul_nonneg (q.nonneg a) (K.nonneg a b))
      have hright : ∑ a, (q.mass a * K.transition a b) * f (ratio a) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [htermzero a, zero_mul]
      simp [outRatio, hz, hright]
    · have hqpos : 0 < qout.mass b := lt_of_le_of_ne (qout.nonneg b) (Ne.symm hz)
      let w : α → ℝ := fun a => q.mass a * K.transition a b / qout.mass b
      have hw (a : α) : 0 ≤ w a := by
        dsimp [w]
        exact div_nonneg (mul_nonneg (q.nonneg a) (K.nonneg a b)) (le_of_lt hqpos)
      have hwsum : ∑ a, w a = 1 := by
        dsimp [w]
        rw [← Finset.sum_div]
        have hqout : (∑ a, q.mass a * K.transition a b) = qout.mass b := rfl
        rw [hqout, div_self (ne_of_gt hqpos)]
      have hmeanPoint (a : α) :
          w a * ratio a = (p.mass a * K.transition a b) / qout.mass b := by
        dsimp [w, ratio]
        by_cases hq : q.mass a = 0
        · simp [hq, h a hq]
        · simp [hq]
          field_simp [hq, ne_of_gt hqpos]
      have hmean : ∑ a, w a * ratio a = pout.mass b / qout.mass b := by
        calc
          ∑ a, w a * ratio a = ∑ a, (p.mass a * K.transition a b) / qout.mass b := by
            apply Finset.sum_congr rfl
            intro a ha
            exact hmeanPoint a
          _ = (∑ a, p.mass a * K.transition a b) / qout.mass b := by rw [Finset.sum_div]
          _ = pout.mass b / qout.mass b := rfl
      have hJ : f (∑ a, w a * ratio a) ≤ ∑ a, w a * f (ratio a) := by
        simpa only [smul_eq_mul] using
          (hf.map_sum_le (t := Finset.univ) (w := w) (p := ratio)
            (fun a ha => hw a) hwsum (fun a ha => hr a))
      have hcoeff (a : α) : qout.mass b * w a = q.mass a * K.transition a b := by
        dsimp [w]
        field_simp [ne_of_gt hqpos]
      have hpositive : 0 ≤ qout.mass b := le_of_lt hqpos
      have houtRatio : outRatio b = pout.mass b / qout.mass b := by simp [outRatio, hz]
      rw [houtRatio, ← hmean]
      calc
        qout.mass b * f (∑ a, w a * ratio a) ≤
            qout.mass b * (∑ a, w a * f (ratio a)) :=
          mul_le_mul_of_nonneg_left hJ hpositive
        _ = ∑ a, (qout.mass b * w a) * f (ratio a) := by
          calc
            qout.mass b * (∑ a, w a * f (ratio a)) =
                ∑ a, qout.mass b * (w a * f (ratio a)) := by rw [Finset.mul_sum]
            _ = ∑ a, (qout.mass b * w a) * f (ratio a) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
        _ = ∑ a, (q.mass a * K.transition a b) * f (ratio a) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hcoeff a]
  calc
    fDivergence pout qout (kernelMap_absolutelyContinuous K p q h) f =
        ∑ b, qout.mass b * f (outRatio b) := houtput
    _ ≤ ∑ b, ∑ a, (q.mass a * K.transition a b) * f (ratio a) :=
      Finset.sum_le_sum fun b hb => hterm b
    _ = ∑ a, q.mass a * f (ratio a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      calc
        ∑ b, (q.mass a * K.transition a b) * f (ratio a) =
            ∑ b, (q.mass a * f (ratio a)) * K.transition a b := by
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = (q.mass a * f (ratio a)) * ∑ b, K.transition a b := by
          rw [← Finset.mul_sum]
        _ = q.mass a * f (ratio a) := by simp [K.sum_eq_one]
    _ = fDivergence p q h f := hinput.symm
noncomputable def indicatorKernel {α : Type*} [Fintype α] (A : Finset α) :
    FiniteMarkovKernel α Bool := by
  classical
  refine ⟨(fun a b => if b then (if a ∈ A then 1 else 0) else (if a ∈ A then 0 else 1)), ?_, ?_⟩
  · intro a b
    cases b <;> split_ifs <;> norm_num
  · intro a
    by_cases ha : a ∈ A <;> simp [ha]

theorem kernelMap_indicator_true {α : Type*} [Fintype α]
    (A : Finset α) (p : FiniteDistribution α) :
    (kernelMap (indicatorKernel A) p).mass true = ∑ a ∈ A, p.mass a := by
  classical
  simp [kernelMap, indicatorKernel]

theorem kernelMap_indicator_false {α : Type*} [Fintype α]
    (A : Finset α) (p : FiniteDistribution α) :
    (kernelMap (indicatorKernel A) p).mass false = 1 - ∑ a ∈ A, p.mass a := by
  have hsum := (kernelMap (indicatorKernel A) p).sum_mass
  have hsumBool : (kernelMap (indicatorKernel A) p).mass false +
      (kernelMap (indicatorKernel A) p).mass true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hsum
  rw [kernelMap_indicator_true] at hsumBool
  linarith

theorem klDivergence_bool_eq_binaryRelativeEntropy
    (p q : FiniteDistribution Bool) (h : AbsolutelyContinuous p q) :
    klDivergence p q h = binaryRelativeEntropy (p.mass true) (q.mass true) := by
  have hpsum : p.mass true + p.mass false = 1 := by
    simpa only [Fintype.sum_bool] using p.sum_mass
  have hqsum : q.mass true + q.mass false = 1 := by
    simpa only [Fintype.sum_bool] using q.sum_mass
  have hpfalse : p.mass false = 1 - p.mass true := by linarith
  have hqfalse : q.mass false = 1 - q.mass true := by linarith
  have htrue : (if q.mass true = 0 then 0 else
      q.mass true * klFunction (p.mass true / q.mass true)) =
      q.mass true * klFunction (p.mass true / q.mass true) := by
    by_cases hz : q.mass true = 0
    · have hpz := h true hz
      simp [hz, hpz]
    · simp [hz]
  have hfalse : (if q.mass false = 0 then 0 else
      q.mass false * klFunction (p.mass false / q.mass false)) =
      q.mass false * klFunction (p.mass false / q.mass false) := by
    by_cases hz : q.mass false = 0
    · have hpz := h false hz
      simp [hz, hpz]
    · simp [hz]
  unfold klDivergence fDivergence binaryRelativeEntropy
  simp only [Fintype.sum_bool]
  rw [htrue, hfalse, hpfalse, hqfalse]
@[book_ref "p11-ig-thm-pinsker"]
theorem klDivergence_ge_two_mul_totalVariation_sq {α : Type*} [Fintype α]
    (p q : FiniteDistribution α) (h : AbsolutelyContinuous p q) :
    2 * (totalVariation p q) ^ 2 ≤ klDivergence p q h := by
  classical
  let A := positiveDifferenceEvent p q
  let pA := ∑ a ∈ A, p.mass a
  let qA := ∑ a ∈ A, q.mass a
  let K := indicatorKernel A
  let pout := kernelMap K p
  let qout := kernelMap K q
  have hptrue : pout.mass true = pA := by
    simpa [pout, pA] using kernelMap_indicator_true A p
  have hqtrue : qout.mass true = qA := by
    simpa [qout, qA] using kernelMap_indicator_true A q
  have hpfalse : pout.mass false = 1 - pA := by
    simpa [pout, pA] using kernelMap_indicator_false A p
  have hqfalse : qout.mass false = 1 - qA := by
    simpa [qout, qA] using kernelMap_indicator_false A q
  have hpA_nonneg : 0 ≤ pA := by rw [← hptrue]; exact pout.nonneg true
  have hqA_nonneg : 0 ≤ qA := by rw [← hqtrue]; exact qout.nonneg true
  have hpA_le : pA ≤ 1 := by
    have hpf := pout.nonneg false
    rw [hpfalse] at hpf
    linarith
  have hqA_le : qA ≤ 1 := by
    have hqf := qout.nonneg false
    rw [hqfalse] at hqf
    linarith
  have hqA_le_pA : qA ≤ pA := by
    apply Finset.sum_le_sum
    intro a ha
    have ha' : q.mass a ≤ p.mass a := by simpa [A, positiveDifferenceEvent] using ha
    exact ha'
  have hzero : qA = 0 → pA = 0 := by
    intro hqzero
    change (∑ a ∈ A, p.mass a) = 0
    apply Finset.sum_eq_zero
    intro a ha
    have hqa : q.mass a = 0 := by
      have hle : q.mass a ≤ qA := by
        change q.mass a ≤ ∑ b ∈ A, q.mass b
        exact Finset.single_le_sum (fun b hb => q.nonneg b) ha
      rw [hqzero] at hle
      exact le_antisymm hle (q.nonneg a)
    exact h a hqa
  have hbinary : 2 * (pA - qA) ^ 2 ≤ binaryRelativeEntropy pA qA :=
    binaryPinsker hqA_nonneg hqA_le hqA_le_pA hpA_le hzero
  have houtput : AbsolutelyContinuous pout qout := by
    simpa [pout, qout, K] using kernelMap_absolutelyContinuous K p q h
  have houtputKL : klDivergence pout qout houtput = binaryRelativeEntropy pA qA := by
    calc
      klDivergence pout qout houtput = binaryRelativeEntropy (pout.mass true) (qout.mass true) :=
        klDivergence_bool_eq_binaryRelativeEntropy pout qout houtput
      _ = binaryRelativeEntropy pA qA := by rw [hptrue, hqtrue]
  have hDPI : klDivergence pout qout houtput ≤ klDivergence p q h := by
    have hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) klFunction := klFunction_strictConvex.convexOn
    simpa [klDivergence, pout, qout] using fDivergence_kernelMap_le K p q h klFunction hf
  have hvariation : totalVariation p q = pA - qA := by
    simpa [A, pA, qA] using totalVariation_eq_positiveDifferenceEvent p q
  have hmain : 2 * (pA - qA) ^ 2 ≤ klDivergence p q h := by
    calc
      2 * (pA - qA) ^ 2 ≤ binaryRelativeEntropy pA qA := hbinary
      _ = klDivergence pout qout houtput := houtputKL.symm
      _ ≤ klDivergence p q h := hDPI
  rw [← hvariation] at hmain
  exact hmain


@[book_ref "p11-ig-def-exp-family"]
def partitionFunction {α : Type*} [Fintype α] (T : α → ℝ) (θ : ℝ) : ℝ :=
  ∑ a, Real.exp (θ * T a)

@[book_ref "p11-ig-def-exp-family"]
def logPartition {α : Type*} [Fintype α] (T : α → ℝ) (θ : ℝ) : ℝ :=
  Real.log (partitionFunction T θ)

@[book_ref "p11-ig-def-exp-family"]
def exponentialFamilyLogDensity {α : Type*} [Fintype α]
    (T : α → ℝ) (θ : ℝ) (a : α) : ℝ :=
  θ * T a - logPartition T θ

@[book_ref "p11-ig-def-exp-family"]
def exponentialFamilyMass {α : Type*} [Fintype α]
    (T : α → ℝ) (θ : ℝ) (a : α) : ℝ :=
  Real.exp (exponentialFamilyLogDensity T θ a)

@[book_ref "p11-ig-def-exp-family"]
def expectationParameter {α : Type*} [Fintype α]
    (T : α → ℝ) (θ : ℝ) : ℝ :=
  ∑ a, exponentialFamilyMass T θ a * T a

theorem exponentialFamilyMass_sum_one {α : Type*} [Fintype α] [Nonempty α]
    (T : α → ℝ) (θ : ℝ) : ∑ a, exponentialFamilyMass T θ a = 1 := by
  have hZ : 0 < partitionFunction T θ := by
    unfold partitionFunction
    exact Finset.sum_pos (fun a ha => Real.exp_pos (θ * T a)) Finset.univ_nonempty
  unfold exponentialFamilyMass exponentialFamilyLogDensity logPartition
  calc
    ∑ a, Real.exp (θ * T a - Real.log (partitionFunction T θ)) =
        ∑ a, Real.exp (θ * T a) / partitionFunction T θ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Real.exp_sub, Real.exp_log hZ]
    _ = partitionFunction T θ / partitionFunction T θ := by
      rw [partitionFunction, Finset.sum_div]
    _ = 1 := div_self (ne_of_gt hZ)

@[book_ref "p11-ig-thm-dually-flat"]
def bregmanDivergence (ψ η : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  ψ θ₂ - ψ θ₁ - η θ₁ * (θ₂ - θ₁)

@[book_ref "p11-ig-thm-dually-flat"]
theorem bregman_three_point_identity (ψ η : ℝ → ℝ) (θ₁ θ₂ θ₃ : ℝ) :
    bregmanDivergence ψ η θ₁ θ₃ =
      bregmanDivergence ψ η θ₁ θ₂ + bregmanDivergence ψ η θ₂ θ₃ -
        (η θ₁ - η θ₂) * (θ₃ - θ₂) := by
  unfold bregmanDivergence
  ring

@[book_ref "p11-ig-thm-dually-flat"]
def exponentialFamilyKL {α : Type*} [Fintype α]
    (T : α → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  ∑ a, exponentialFamilyMass T θ₁ a *
    Real.log (exponentialFamilyMass T θ₁ a / exponentialFamilyMass T θ₂ a)

@[book_ref "p11-ig-thm-dually-flat"]
theorem exponentialFamilyKL_eq_bregman {α : Type*} [Fintype α] [Nonempty α]
    (T : α → ℝ) (θ₁ θ₂ : ℝ) :
    exponentialFamilyKL T θ₁ θ₂ =
      bregmanDivergence (logPartition T) (expectationParameter T) θ₁ θ₂ := by
  have hlog (a : α) :
      Real.log (exponentialFamilyMass T θ₁ a / exponentialFamilyMass T θ₂ a) =
        exponentialFamilyLogDensity T θ₁ a - exponentialFamilyLogDensity T θ₂ a := by
    unfold exponentialFamilyMass
    rw [← Real.exp_sub, Real.log_exp]
  have hnorm : ∑ a, exponentialFamilyMass T θ₁ a = 1 :=
    exponentialFamilyMass_sum_one T θ₁
  unfold exponentialFamilyKL bregmanDivergence expectationParameter
  simp_rw [hlog]
  unfold exponentialFamilyLogDensity
  calc
    ∑ a, exponentialFamilyMass T θ₁ a *
        ((θ₁ * T a - logPartition T θ₁) - (θ₂ * T a - logPartition T θ₂)) =
      ∑ a, ((θ₁ - θ₂) * (exponentialFamilyMass T θ₁ a * T a) +
        (logPartition T θ₂ - logPartition T θ₁) * exponentialFamilyMass T θ₁ a) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = (θ₁ - θ₂) * (∑ a, exponentialFamilyMass T θ₁ a * T a) +
        (logPartition T θ₂ - logPartition T θ₁) * ∑ a, exponentialFamilyMass T θ₁ a := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = logPartition T θ₂ - logPartition T θ₁ -
        (∑ a, exponentialFamilyMass T θ₁ a * T a) * (θ₂ - θ₁) := by
      rw [hnorm]
      ring

@[book_ref "p11-ig-key-amari"]
theorem bregman_pythagorean_iff_orthogonal (ψ η : ℝ → ℝ)
    (θ₁ θ₂ θ₃ : ℝ) :
    bregmanDivergence ψ η θ₁ θ₃ =
      bregmanDivergence ψ η θ₁ θ₂ + bregmanDivergence ψ η θ₂ θ₃ ↔
      (η θ₁ - η θ₂) * (θ₃ - θ₂) = 0 := by
  have h3 := bregman_three_point_identity ψ η θ₁ θ₂ θ₃
  rw [h3]
  constructor <;> intro h <;> linarith

end

end ProbabilityStatistics.InformationTheoryAndGeometry
