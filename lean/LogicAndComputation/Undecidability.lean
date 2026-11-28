module

public meta import WebMeta
public import LogicAndComputation.Computability
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic



@[expose]
public section

namespace LogicAndComputation.Undecidability

open LogicAndComputation.Computability
open Nat.Partrec (Code)
open scoped symmDiff

/-- A model-side encoding of the axioms defining Presburger arithmetic: an ordered abelian group with a distinguished positive unit, no element strictly between zero and one, and representatives for every residue class modulo each positive natural. -/
@[book_ref "ch05-def-presburger"]
structure PresburgerModel (α : Type*) extends AddCommGroup α, LinearOrder α,
    IsOrderedAddMonoid α, One α where
  zero_lt_one : (0 : α) < 1
  no_integer_between_zero_and_one : ∀ x : α, ¬ (0 < x ∧ x < 1)
  residue_representatives : ∀ (m : ℕ), 0 < m → ∀ x : α,
    ∃ r : ℕ, r < m ∧ ∃ y : α, x + r • (1 : α) = m • y

/-- Divisibility by `m` in an additive group, written as the textbook's `D_m(x)`. -/
def PresburgerDivides (m : ℕ) (x : ℤ) : Prop := ∃ k : ℤ, x = (m : ℤ) * k

private def decodeVector {k : ℕ} (n : ℕ) : List.Vector ℕ k :=
  (Encodable.decode n).getD (List.Vector.ofFn fun _ => 0)

/-- A theory admits quantifier elimination when each formula is provably equivalent, with the same free variables, to a quantifier-free formula. `TProvablyEquivalent` represents derivability of the universal closure of that equivalence in the given theory. -/
@[book_ref "ch05-def-qe"]
def AdmitsQuantifierElimination {Formula : Type*} (QuantifierFree : Formula → Prop)
    (TProvablyEquivalent : Formula → Formula → Prop) : Prop :=
  ∀ A : Formula, ∃ A' : Formula, QuantifierFree A' ∧ TProvablyEquivalent A A'

/-- The exact integer formula in Example 145 is equivalent to divisibility of one of the two integers strictly between `y` and `y + 3`. -/
@[book_ref "ch05-ex-presburger-qe-step"]
theorem presburger_quantifier_elimination_example (y : ℤ) :
    (∃ x : ℤ, y < 2 * x ∧ 2 * x < y + 3 ∧ PresburgerDivides 3 x) ↔
      PresburgerDivides 6 (y + 1) ∨ PresburgerDivides 6 (y + 2) := by
  constructor
  · rintro ⟨x, hLower, hUpper, hDiv⟩
    rcases hDiv with ⟨k, hk⟩
    have hMultiple : 2 * x = 6 * k := by
      calc
        2 * x = 2 * (3 * k) := by
          simpa using congrArg (fun z : ℤ => 2 * z) hk
        _ = 6 * k := by ring
    have hMiddle : 2 * x = y + 1 ∨ 2 * x = y + 2 := by omega
    rcases hMiddle with hMiddle | hMiddle
    · left
      refine ⟨k, ?_⟩
      omega
    · right
      refine ⟨k, ?_⟩
      omega
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have hEq : 2 * (3 * k) = y + 1 := by
        calc
          2 * (3 * k) = 6 * k := by ring
          _ = y + 1 := hk.symm
      refine ⟨3 * k, ?_, ?_, ?_⟩
      · omega
      · omega
      · exact ⟨k, by ring⟩
    · have hEq : 2 * (3 * k) = y + 2 := by
        calc
          2 * (3 * k) = 6 * k := by ring
          _ = y + 2 := hk.symm
      refine ⟨3 * k, ?_, ?_, ?_⟩
      · omega
      · omega
      · exact ⟨k, by ring⟩

/-- The sentence from Example 146 is true in the additive ordered integers, with witness `y = x + 1`. -/
@[book_ref "ch05-ex-presburger-sentence"]
theorem presburger_sentence_decided_by_hand : ∀ x : ℤ, ∃ y : ℤ, x < y ∧ y < x + 3 := by
  intro x
  refine ⟨x + 1, ?_, ?_⟩ <;> omega

/-- Bounded existential and universal quantification preserve primitive-recursive relations, and the prime predicate is primitive recursive. Vectors represent the textbook's finite tuples. -/
@[book_ref "ch05-exer-bounded-quantifiers"]
theorem bounded_quantifiers_and_primes_primitive_recursive {k : ℕ}
    (R : ℕ → List.Vector ℕ k → Prop) [DecidableRel R] (hR : PrimrecRel R)
    (b : List.Vector ℕ k → ℕ) (hb : Primrec b) :
    PrimrecPred (fun x => ∃ i < b x, R i x) ∧
      PrimrecPred (fun x => ∀ i < b x, R i x) ∧ PrimrecPred Nat.Prime := by
  have hExistsRel : PrimrecRel (fun n : ℕ => fun x : List.Vector ℕ k => ∃ i < n, R i x) :=
    by
      change PrimrecPred (fun p : ℕ × List.Vector ℕ k => ∃ i < p.1, R i p.2)
      have hDecodeVector : Primrec (decodeVector (k := k)) := by
        unfold decodeVector
        exact Primrec₂.comp Primrec.option_getD Primrec.decode
          (Primrec.const (List.Vector.ofFn fun _ => 0))
      have hCodeR : PrimrecRel (fun i z => R i (decodeVector (k := k) z)) := by
        change PrimrecPred (fun p : ℕ × ℕ => R p.1 (decodeVector (k := k) p.2))
        have hMap : Primrec (fun p : ℕ × ℕ => (p.1, decodeVector (k := k) p.2)) :=
          Primrec.pair Primrec.fst (hDecodeVector.comp Primrec.snd)
        exact PrimrecPred.comp hR hMap
      have hCodeExists := PrimrecRel.exists_lt hCodeR
      exact (hCodeExists.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun p => by
        simp [decodeVector]
  have hForallRel : PrimrecRel (fun n : ℕ => fun x : List.Vector ℕ k => ∀ i < n, R i x) :=
    by
      change PrimrecPred (fun p : ℕ × List.Vector ℕ k => ∀ i < p.1, R i p.2)
      have hDecodeVector : Primrec (decodeVector (k := k)) := by
        unfold decodeVector
        exact Primrec₂.comp Primrec.option_getD Primrec.decode
          (Primrec.const (List.Vector.ofFn fun _ => 0))
      have hCodeR : PrimrecRel (fun i z => R i (decodeVector (k := k) z)) := by
        change PrimrecPred (fun p : ℕ × ℕ => R p.1 (decodeVector (k := k) p.2))
        have hMap : Primrec (fun p : ℕ × ℕ => (p.1, decodeVector (k := k) p.2)) :=
          Primrec.pair Primrec.fst (hDecodeVector.comp Primrec.snd)
        exact PrimrecPred.comp hR hMap
      have hCodeForall := PrimrecRel.forall_lt hCodeR
      exact (hCodeForall.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun p => by
        simp [decodeVector]
  have hExists : PrimrecPred (fun x : List.Vector ℕ k => ∃ i < b x, R i x) :=
    hExistsRel.comp hb Primrec.id
  have hForall : PrimrecPred (fun x : List.Vector ℕ k => ∀ i < b x, R i x) :=
    hForallRel.comp hb Primrec.id
  have hDiv : PrimrecPred (fun p : ℕ × ℕ => p.2 % p.1 = 0) := by
    have hMod : Primrec (fun p : ℕ × ℕ => p.2 % p.1) :=
      Primrec.nat_mod.comp Primrec.snd Primrec.fst
    exact Primrec.eq.comp hMod (Primrec.const 0)
  have hDivides : PrimrecPred (fun p : ℕ × ℕ => p.1 ∣ p.2) :=
    hDiv.of_eq fun p => by simp [Nat.dvd_iff_mod_eq_zero]
  have hLower : PrimrecPred (fun p : ℕ × ℕ => 2 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.fst
  let primeDivisor : ℕ → ℕ → Prop := fun d n => 2 ≤ d ∧ d ∣ n
  have hPrimeDivisor : PrimrecRel primeDivisor :=
    (PrimrecPred.and hLower hDivides).primrecRel.of_eq fun d n => by rfl
  have hNoPrimeDivisor : PrimrecRel (fun d n => ¬ primeDivisor d n) := hPrimeDivisor.not
  have hNoSmallDivisorRel : PrimrecRel (fun n m => ∀ d < n, ¬ primeDivisor d m) :=
    PrimrecRel.forall_lt hNoPrimeDivisor
  have hNoSmallDivisor : PrimrecPred (fun n => ∀ d < n, ¬ primeDivisor d n) :=
    hNoSmallDivisorRel.comp Primrec.id Primrec.id
  have hAtLeastTwo : PrimrecPred (fun n : ℕ => 2 ≤ n) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.id
  have hPrimeCharacterization : PrimrecPred Nat.Prime :=
    (PrimrecPred.and hAtLeastTwo hNoSmallDivisor).of_eq fun n => by
      rw [Nat.prime_def_lt']
      constructor
      · rintro ⟨hn, hNo⟩
        refine ⟨hn, ?_⟩
        intro d hLower hUpper hDiv
        exact hNo d hUpper ⟨hLower, hDiv⟩
      · rintro ⟨hn, hNo⟩
        refine ⟨hn, ?_⟩
        intro d hUpper hDiv
        exact hNo d hDiv.1 hUpper hDiv.2
  exact ⟨hExists, hForall, hPrimeCharacterization⟩

/-- Closure of decidable sets and the preimage characterization of decidability. The reverse direction is the one implemented by composition with the computable reduction map. -/
@[book_ref "ch05-exer-decidable-closure"]
theorem decidable_closure_and_preimage_characterization (A B S : Set ℕ)
    (hA : DecidableSet A) (hB : DecidableSet B) :
    DecidableSet Aᶜ ∧ DecidableSet (A ∪ B) ∧ DecidableSet (A ∩ B) ∧
      DecidableSet (A ∆ B) ∧ (∀ f : ℕ → ℕ, Computable f → DecidableSet (f ⁻¹' A)) ∧
      (∀ S : Set ℕ, S.Finite → DecidableSet S ∧ DecidableSet Sᶜ) ∧
      (DecidableSet S ↔ ∃ f : ℕ → ℕ, Computable f ∧ ∃ T : Set ℕ,
        DecidableSet T ∧ S = f ⁻¹' T) := by
  have hClosure := decidableSet_closure A B hA hB
  refine ⟨hClosure.1, hClosure.2.1, hClosure.2.2.1, hClosure.2.2.2.1,
    hClosure.2.2.2.2.1, hClosure.2.2.2.2.2, ?_⟩
  constructor
  · intro hS
    exact ⟨id, Computable.id, S, hS, by ext n; rfl⟩
  · rintro ⟨f, hf, T, hT, hEq⟩
    rw [hEq]
    simpa [DecidableSet] using ComputablePred.preimage hT f hf

/-- If both a set and its complement are computably enumerable, then the set is decidable; this is the effective condition needed for the student's proposed inference. -/
@[book_ref "ch05-exer-flawed-ce"]
theorem decidable_of_enumerating_set_and_complement (S : Set ℕ)
    (hS : ComputablyEnumerable S) (hNotS : ComputablyEnumerable Sᶜ) : DecidableSet S :=
  (decidable_iff_ce_and_coce S).2 ⟨hS, hNotS⟩

/-- A many-one reduction transfers undecidability from its source to its target; the converse implication fails, as the empty predicate reduces to diagonal halting. For the usual diagonal and full halting sets, the same transfer gives the textbook's conclusion. -/
@[book_ref "cmp-exer-reduction-direction"]
theorem reduction_direction_exercise :
    (∀ {α β : Type*} [Primcodable α] [Primcodable β] {A : α → Prop} {B : β → Prop},
      ManyOneReducible A B → ¬ ComputablePred A → ¬ ComputablePred B) ∧
      ManyOneReducible (fun _ : ℕ => False) DiagonalHalts ∧
      ComputablePred (fun _ : ℕ => False) ∧ ¬ ComputablePred DiagonalHalts ∧
      ManyOneReducible DiagonalHalts HaltsOnPair ∧ ¬ ComputablePred HaltsOnPair := by
  have hFalse : ComputablePred (fun _ : ℕ => False) := by
    apply Computable.computablePred
    exact Computable.const false
  have hDiagonalUndecidable : ¬ ComputablePred DiagonalHalts := by
    simpa [DiagonalHaltingSet, DecidableSet] using halting_not_decidable.2
  have hHaltingUndecidable : ¬ ComputablePred HaltsOnPair := by
    simpa [HaltingSet, DecidableSet] using halting_not_decidable.1
  have hDiagonalToHalting : ManyOneReducible DiagonalHalts HaltsOnPair := by
    refine ⟨fun c : Code => (c, Encodable.encode c),
      Computable.pair Computable.id Computable.encode, ?_⟩
    intro c
    rfl
  exact ⟨fun hAB hA hB => hA (ComputablePred.computable_of_manyOneReducible hAB hB),
    reduction_direction_examples.2, hFalse, hDiagonalUndecidable,
    hDiagonalToHalting, hHaltingUndecidable⟩

/-- The first hand elimination from Exercise 120 is equivalent to divisibility by two of `y + 1`; the second is divisibility by six of `y`. -/
@[book_ref "cmp-exer-presburger"]
theorem hand_quantifier_elimination_exercise :
    (∀ y : ℤ, (∃ x : ℤ, y < 2 * x ∧ 2 * x < y + 2) ↔ PresburgerDivides 2 (y + 1)) ∧
      (∀ y : ℤ, (∃ x : ℤ, y = 3 * x ∧ PresburgerDivides 2 x) ↔ PresburgerDivides 6 y) := by
  constructor
  · intro y
    constructor
    · rintro ⟨x, hLower, hUpper⟩
      have hEq : 2 * x = y + 1 := by omega
      exact ⟨x, hEq.symm⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_, ?_⟩ <;> omega
  · intro y
    constructor
    · rintro ⟨x, hEq, hDiv⟩
      rcases hDiv with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc
        y = 3 * x := hEq
        _ = 6 * k := by rw [hk]; ring
    · rintro ⟨k, hk⟩
      refine ⟨2 * k, ?_, ?_⟩
      · rw [hk]
        ring
      · exact ⟨k, by ring⟩

end LogicAndComputation.Undecidability
