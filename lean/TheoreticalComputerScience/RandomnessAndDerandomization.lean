module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.RandomnessAndDerandomization

open scoped BigOperators

/-- Uniform probability on a nonempty finite sample set, expressed as a rational fraction. -/
noncomputable def uniformProbability {Ω : Type} (samples : Finset Ω) (event : Ω → Prop) : ℚ := by
  classical
  exact (samples.filter event).card / (samples.card : ℚ)

/-- A finite-sample BPP predicate: every input is decided correctly on at least two thirds of the random strings. -/
@[book_ref "tcs-u5-def-bpp"]
def FiniteBPP {Input Random : Type} (inputs : Finset Input) (randomStrings : Finset Random)
    (language : Input → Bool) (run : Input → Random → Bool) : Prop :=
  randomStrings.Nonempty ∧ ∀ x ∈ inputs,
    2 / 3 ≤ uniformProbability randomStrings (fun r => run x r = language x)

/-- Finite-sample one-sided-error randomized acceptance: false instances are never accepted. -/
@[book_ref "tcs-u5-def-bpp"]
def FiniteRP {Input Random : Type} (inputs : Finset Input) (randomStrings : Finset Random)
    (language : Input → Bool) (run : Input → Random → Bool) : Prop :=
  randomStrings.Nonempty ∧ ∀ x ∈ inputs,
    if language x then 1 / 2 ≤ uniformProbability randomStrings (fun r => run x r = true)
    else uniformProbability randomStrings (fun r => run x r = true) = 0

/-- coRP is RP applied to the complement language, with the same finite random-string space. -/
@[book_ref "tcs-u5-def-bpp"]
def FiniteCoRP {Input Random : Type} (inputs : Finset Input) (randomStrings : Finset Random)
    (language : Input → Bool) (run : Input → Random → Bool) : Prop :=
  FiniteRP inputs randomStrings (fun x => !language x) run

/-- The finite-sample zero-error class is the intersection RP ∩ coRP. -/
@[book_ref "tcs-u5-def-bpp"]
def FiniteZPP {Input Random : Type} (inputs : Finset Input) (randomStrings : Finset Random)
    (language : Input → Bool) (run : Input → Random → Bool) : Prop :=
  FiniteRP inputs randomStrings language run ∧ FiniteCoRP inputs randomStrings language run

/-- The exercise's zero-error class identity in the finite-sample representation. -/
@[book_ref "tcs-u5-exer-zpp"]
theorem finiteZPP_iff_RP_and_coRP {Input Random : Type} (inputs : Finset Input)
    (randomStrings : Finset Random) (language : Input → Bool) (run : Input → Random → Bool) :
    FiniteZPP inputs randomStrings language run ↔
      FiniteRP inputs randomStrings language run ∧ FiniteCoRP inputs randomStrings language run := Iff.rfl

/-- Random strings on which a finite randomized decider disagrees with the language. -/
noncomputable def badRandomStrings {Input Random : Type} [Fintype Random]
    (language : Input → Bool) (run : Input → Random → Bool) (x : Input) : Finset Random := by
  classical
  exact Finset.univ.filter fun r => run x r ≠ language x

/-- Finite Adleman union bound: total bad-string count below the sample-space size gives one universal good string. -/
@[book_ref "tcs-u5-thm-adleman"]
theorem adleman_universal_good_string {Input Random : Type} [Fintype Random] [DecidableEq Input]
    (inputs : Finset Input) (language : Input → Bool) (run : Input → Random → Bool)
    (badCount : ∑ x ∈ inputs, (badRandomStrings language run x).card < Fintype.card Random) :
    ∃ r : Random, ∀ x ∈ inputs, run x r = language x := by
  classical
  let bad := inputs.biUnion fun x => badRandomStrings language run x
  have hUnion : bad.card ≤ ∑ x ∈ inputs, (badRandomStrings language run x).card := by
    change (inputs.biUnion fun x => badRandomStrings language run x).card ≤ _
    exact Finset.card_biUnion_le
  have hSmall : bad.card < Fintype.card Random := lt_of_le_of_lt hUnion badCount
  have hComplement : (Finset.univ.filter fun r => r ∉ bad).Nonempty := by
    by_contra hEmpty
    have hCover : (Finset.univ : Finset Random) ⊆ bad := by
      intro r hr
      by_contra hrBad
      exact hEmpty ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrBad⟩⟩
    have hLarge : Fintype.card Random ≤ bad.card := by simpa using Finset.card_le_card hCover
    omega
  rcases hComplement with ⟨r, hr⟩
  have hrNotBad : r ∉ bad := (Finset.mem_filter.mp hr).2
  refine ⟨r, ?_⟩
  intro x hx
  by_contra hWrong
  have hrBad : r ∈ badRandomStrings language run x := by simp [badRandomStrings, hWrong]
  have hrUnion : r ∈ bad := Finset.mem_biUnion.mpr ⟨x, hx, hrBad⟩
  exact hrNotBad hrUnion

/-- Boolean-vector space used for affine translations in the Sipser–Gács–Lautemann argument. -/
@[book_ref "tcs-u5-thm-sgl"]
abbrev AffineVector (m : Nat) := Fin m → ZMod 2

/-- Union of all translates `A + s` for shifts in the finite set `shifts`. -/
@[book_ref "tcs-u5-thm-sgl"]
noncomputable def affineShiftUnion {m : Nat} (A shifts : Finset (AffineVector m)) : Finset (AffineVector m) := by
  classical
  exact shifts.biUnion fun s => A.image fun a => a + s

/-- A set of shifts covers the vector space when their affine translates cover every vector. -/
@[book_ref "tcs-u5-thm-sgl"]
def affineShiftCover {m : Nat} (A shifts : Finset (AffineVector m)) : Prop :=
  ∀ v, v ∈ affineShiftUnion A shifts

/-- All translations of any nonempty accepting set cover the Boolean vector space. -/
@[book_ref "tcs-u5-thm-sgl"]
theorem affine_all_shifts_cover {m : Nat} (A : Finset (AffineVector m)) (nonempty : A.Nonempty) :
    affineShiftCover A Finset.univ := by
  classical
  intro v
  rcases nonempty with ⟨a, ha⟩
  rw [affineShiftUnion, Finset.mem_biUnion]
  refine ⟨v - a, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  exact ⟨a, ha, by simp⟩

/-- Cardinality obstruction in the SGL shift argument: fewer than `|V|` translated points cannot cover `V`. -/
@[book_ref "tcs-u5-thm-sgl"]
theorem affineShiftUnion_card_le {m : Nat} (A shifts : Finset (AffineVector m)) :
    (affineShiftUnion A shifts).card ≤ shifts.card * A.card := by
  classical
  calc
    (affineShiftUnion A shifts).card ≤ ∑ s ∈ shifts, (A.image fun a => a + s).card := by
      simp only [affineShiftUnion]
      exact Finset.card_biUnion_le
    _ ≤ ∑ s ∈ shifts, A.card := by
      apply Finset.sum_le_sum
      intro s hs
      exact Finset.card_image_le
    _ = shifts.card * A.card := by simp [Nat.mul_comm]

@[book_ref "tcs-u5-thm-sgl"]
theorem affineShift_noCover_of_small_product {m : Nat} (A shifts : Finset (AffineVector m))
    (cover : affineShiftCover A shifts)
    (small : shifts.card * A.card < Fintype.card (AffineVector m)) : False := by
  classical
  have hcover : (Finset.univ : Finset (AffineVector m)) ⊆ affineShiftUnion A shifts := by
    intro v hv
    exact cover v
  have hspace : Fintype.card (AffineVector m) ≤ (affineShiftUnion A shifts).card := by
    simpa using Finset.card_le_card hcover
  have hbound := affineShiftUnion_card_le A shifts
  omega

/-- A tuple of affine shifts covers a vector when one translated accepting point reaches it. -/
@[book_ref "tcs-u5-thm-sgl"]
def affineTupleCoversAt {m k : Nat} (A : Finset (AffineVector m))
    (shifts : Fin k → AffineVector m) (v : AffineVector m) : Prop :=
  ∃ i, ∃ a, a ∈ A ∧ a + shifts i = v

/-- Tuples that fail to cover one fixed vector. -/
@[book_ref "tcs-u5-thm-sgl"]
noncomputable def missedShiftTuples {m k : Nat} (A : Finset (AffineVector m))
    (v : AffineVector m) : Finset (Fin k → AffineVector m) := by
  classical
  exact Finset.univ.filter fun shifts => ¬ affineTupleCoversAt A shifts v

/-- Finite union-bound form of the SGL covering step: if fewer than all shift tuples are missed in total, one tuple covers every vector. -/
@[book_ref "tcs-u5-thm-sgl"]
theorem sgl_covering_union_bound {m k : Nat} (A : Finset (AffineVector m))
    (missCount : ∑ v ∈ (Finset.univ : Finset (AffineVector m)), (missedShiftTuples (k := k) A v).card <
      Fintype.card (Fin k → AffineVector m)) :
    ∃ shifts : Fin k → AffineVector m, ∀ v, affineTupleCoversAt A shifts v := by
  classical
  let badTuples := (Finset.univ : Finset (AffineVector m)).biUnion fun v => missedShiftTuples (k := k) A v
  have hUnion : badTuples.card ≤
      ∑ v ∈ (Finset.univ : Finset (AffineVector m)), (missedShiftTuples (k := k) A v).card := by
    change ((Finset.univ : Finset (AffineVector m)).biUnion fun v => missedShiftTuples (k := k) A v).card ≤ _
    exact Finset.card_biUnion_le
  have hSmall : badTuples.card < Fintype.card (Fin k → AffineVector m) := lt_of_le_of_lt hUnion missCount
  have hComplement : (Finset.univ.filter fun shifts : Fin k → AffineVector m => shifts ∉ badTuples).Nonempty := by
    by_contra hEmpty
    have hCover : (Finset.univ : Finset (Fin k → AffineVector m)) ⊆ badTuples := by
      intro shifts hs
      by_contra hnot
      exact hEmpty ⟨shifts, Finset.mem_filter.mpr ⟨hs, hnot⟩⟩
    have hLarge : Fintype.card (Fin k → AffineVector m) ≤ badTuples.card := by
      simpa using Finset.card_le_card hCover
    omega
  rcases hComplement with ⟨shifts, hshifts⟩
  have hnotBad : shifts ∉ badTuples := (Finset.mem_filter.mp hshifts).2
  refine ⟨shifts, ?_⟩
  intro v
  by_contra hmiss
  have hAt : shifts ∈ missedShiftTuples (k := k) A v := by simp [missedShiftTuples, hmiss]
  exact hnotBad (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hAt⟩)

/-- Roots of a multivariate polynomial among a finite set of sample points. -/
@[book_ref "tcs-u5-lem-schwartz-zippel"]
noncomputable def polynomialRootsOn {F : Type} [Field F] {n : Nat}
    (polynomial : MvPolynomial (Fin n) F) (points : Finset (Fin n → F)) : Finset (Fin n → F) := by
  classical
  exact points.filter fun x => MvPolynomial.eval x polynomial = 0

/-- Finite Schwartz–Zippel probability conversion from the standard algebraic root-count bound on a product sample space. -/
@[book_ref "tcs-u5-lem-schwartz-zippel"]
theorem schwartz_zippel_from_root_count {F : Type} [Field F] {n : Nat}
    (polynomial : MvPolynomial (Fin n) F) (points : Finset (Fin n → F)) (S : Finset F) (degree : Nat)
    (nPositive : 0 < n) (setPositive : 0 < S.card)
    (pointsCard : points.card = S.card ^ n)
    (rootCount : (polynomialRootsOn polynomial points).card ≤ degree * S.card ^ (n - 1)) :
    ((polynomialRootsOn polynomial points).card : ℚ) / points.card ≤ (degree : ℚ) / S.card := by
  have hn : n - 1 + 1 = n := by omega
  have hpows : S.card ^ n = S.card ^ (n - 1) * S.card := by
    calc
      S.card ^ n = S.card ^ ((n - 1) + 1) := congrArg (fun t : Nat => S.card ^ t) hn.symm
      _ = S.card ^ (n - 1) * S.card := by rw [pow_succ]
  have samplesPositive : 0 < points.card := by rw [pointsCard]; exact Nat.pow_pos setPositive
  have hcount : (polynomialRootsOn polynomial points).card * S.card ≤ degree * points.card := by
    calc
      (polynomialRootsOn polynomial points).card * S.card ≤
          (degree * S.card ^ (n - 1)) * S.card := Nat.mul_le_mul_right _ rootCount
      _ = degree * points.card := by rw [pointsCard, hpows]; simp [Nat.mul_assoc]
  have hSamples : (0 : ℚ) < points.card := by exact_mod_cast samplesPositive
  have hSet : (0 : ℚ) < S.card := by exact_mod_cast setPositive
  have hRoots : ((polynomialRootsOn polynomial points).card : ℚ) * S.card ≤
      (degree : ℚ) * points.card := by exact_mod_cast hcount
  rw [div_le_div_iff₀ hSamples hSet]
  nlinarith [hRoots]

/-- The operator-power consequence of the expander estimate, with its one-step `P_B A P_B` spectral bound explicit. -/
@[book_ref "tcs-u5-thm-expander-walk"]
theorem expander_walk_power_contraction {A : Type} [NormedRing A] [NormOneClass A] (restrictedWalk : A)
    (mu lambda : ℝ) (oneStep : ‖restrictedWalk‖ ≤ mu + lambda * (1 - mu))
    (nonnegative : 0 ≤ mu + lambda * (1 - mu)) (k : Nat) :
    ‖restrictedWalk ^ k‖ ≤ (mu + lambda * (1 - mu)) ^ k := by
  induction k with
  | zero =>
      simpa only [pow_zero] using (le_of_eq (norm_one : ‖(1 : A)‖ = (1 : ℝ)))
  | succ k ih =>
      calc
        ‖restrictedWalk ^ (k + 1)‖ = ‖restrictedWalk ^ k * restrictedWalk‖ := by rw [pow_succ]
        _ ≤ ‖restrictedWalk ^ k‖ * ‖restrictedWalk‖ := norm_mul_le _ _
        _ ≤ (mu + lambda * (1 - mu)) ^ k * (mu + lambda * (1 - mu)) :=
          mul_le_mul ih oneStep (norm_nonneg _) (pow_nonneg nonnegative k)
        _ = (mu + lambda * (1 - mu)) ^ (k + 1) := by rw [pow_succ]

/-- A finite PRG fools a declared finite family of Boolean tests within additive error `epsilon`. -/
@[book_ref "tcs-u5-def-prg"]
noncomputable def FinitePRG {Seed Output : Type} (seeds : Finset Seed) (outputs : Finset Output)
    (generator : Seed → Output) (tests : Set (Output → Bool)) (epsilon : ℚ) : Prop := by
  classical
  exact seeds.Nonempty ∧ outputs.Nonempty ∧ 0 ≤ epsilon ∧ ∀ test ∈ tests,
    abs (uniformProbability seeds (fun s => test (generator s) = true) -
      uniformProbability outputs (fun x => test x = true)) ≤ epsilon

end TheoreticalComputerScience.RandomnessAndDerandomization
