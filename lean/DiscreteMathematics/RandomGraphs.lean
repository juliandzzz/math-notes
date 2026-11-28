module

public import Mathlib
public import DiscreteMathematics.GraphTheory
public import DiscreteMathematics.ProbabilisticCombinatorics
public meta import WebMeta



@[expose] public section

/-!
# Random graphs and thresholds

A finite configuration of potential edges is identified with a labeled simple graph.
The binomial model assigns an independent Bernoulli choice to each potential edge.
-/

namespace DiscreteMathematics.RandomGraphs

open Finset
open DiscreteMathematics.ProbabilisticCombinatorics
open DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace

/-- An unordered pair of distinct vertices of `Fin n`. -/
abbrev PotentialEdge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- The product Bernoulli mass of a chosen edge set, for a fixed finite edge set. -/
def configMass {E : Type*} [Fintype E] [DecidableEq E] (p q : ℝ) (S : Finset E) : ℝ :=
  ∏ e : E, if e ∈ S then p else q

/-- At parameter `1/2`, every edge configuration has the same product mass. -/
theorem configMass_fair {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) :
    configMass (E := E) (1 / 2 : ℝ) (1 / 2) S = (1 / 2) ^ Fintype.card E := by
  classical
  simp [configMass, Finset.prod_const]


theorem sum_bernoulli_configs {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (q : ℝ) :
    (∑ S : Finset E, configMass (E := E) p q S) = (p + q) ^ Fintype.card E := by
  classical
  let w : Finset E → Finset E → ℝ := fun t S => ∏ e ∈ t, if e ∈ S then p else q
  have hsum (t : Finset E) :
      (∑ S ∈ t.powerset, w t S) = (p + q) ^ t.card := by
    induction t using Finset.induction_on with
    | empty => simp [w]
    | @insert a t ha ih =>
      rw [Finset.sum_powerset_insert ha]
      have hnot (S : Finset E) (hS : S ∈ t.powerset) : a ∉ S := by
        intro has
        exact ha ((Finset.mem_powerset.mp hS) has)
      have hleft :
          (∑ S ∈ t.powerset, w (insert a t) S) =
            q * ∑ S ∈ t.powerset, w t S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        simp [w, Finset.prod_insert, ha, hnot S hS]
      have hright :
          (∑ S ∈ t.powerset, w (insert a t) (insert a S)) =
            p * ∑ S ∈ t.powerset, w t S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        have hprod :
            (∏ e ∈ t, if e = a ∨ e ∈ S then p else q) =
              ∏ e ∈ t, if e ∈ S then p else q := by
          apply Finset.prod_congr rfl
          intro e he
          have hne : e ≠ a := by
            intro hea
            exact ha (hea ▸ he)
          simp [hne]
        calc
          w (insert a t) (insert a S) =
              (if a ∈ insert a S then p else q) *
                ∏ e ∈ t, if e ∈ insert a S then p else q := by
            simp [w, Finset.prod_insert, ha]
          _ = p * w t S := by
            simp only [Finset.mem_insert]
            rw [hprod]
            rfl
      rw [hleft, hright, ih]
      rw [Finset.card_insert_of_notMem ha, pow_succ]
      ring
  have huniv := hsum (Finset.univ : Finset E)
  rw [Finset.powerset_univ] at huniv
  simpa [configMass, w, ← Finset.powerset_univ] using huniv

/-- Bernoulli product mass over a specified finite set of potential edges. -/
def configMassOn {E : Type*} [DecidableEq E] (p q : ℝ) (T S : Finset E) : ℝ :=
  ∏ e ∈ T, if e ∈ S then p else q

/-- Total Bernoulli product mass on all subsets of a finite edge set. -/
theorem bernoulliSubsetTotal {E : Type*} [DecidableEq E] (p q : ℝ) (t : Finset E) :
    (∑ S ∈ t.powerset, configMassOn p q t S) = (p + q) ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [configMassOn]
  | @insert a t ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hnot (S : Finset E) (hS : S ∈ t.powerset) : a ∉ S := by
      intro has
      exact ha ((Finset.mem_powerset.mp hS) has)
    have hleft :
        (∑ S ∈ t.powerset, configMassOn p q (insert a t) S) =
          q * ∑ S ∈ t.powerset, configMassOn p q t S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      simp [configMassOn, Finset.prod_insert, ha, hnot S hS]
    have hright :
        (∑ S ∈ t.powerset, configMassOn p q (insert a t) (insert a S)) =
          p * ∑ S ∈ t.powerset, configMassOn p q t S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hprod :
          (∏ e ∈ t, if e = a ∨ e ∈ S then p else q) =
            ∏ e ∈ t, if e ∈ S then p else q := by
        apply Finset.prod_congr rfl
        intro e he
        have hne : e ≠ a := by
          intro hea
          exact ha (hea ▸ he)
        simp [hne]
      calc
        configMassOn p q (insert a t) (insert a S) =
            (if a ∈ insert a S then p else q) *
              ∏ e ∈ t, if e ∈ insert a S then p else q := by
          simp [configMassOn, Finset.prod_insert, ha]
        _ = p * configMassOn p q t S := by
          simp only [Finset.mem_insert]
          rw [hprod]
          rfl
    rw [hleft, hright, ih]
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    ring

/-- The total product mass of configurations containing a specified edge is the
edge probability multiplied by the total mass on the remaining potential edges. -/
theorem bernoulliSubsetMassOfMem {E : Type*} [DecidableEq E]
    (p q : ℝ) (T : Finset E) (e : E) (he : e ∈ T) :
    (∑ S ∈ T.powerset, if e ∈ S then configMassOn p q T S else 0) =
      p * (p + q) ^ (T.card - 1) := by
  classical
  let U := T.erase e
  have heU : e ∉ U := by simp [U]
  have hT : insert e U = T := Finset.insert_erase he
  rw [← hT, Finset.sum_powerset_insert heU]
  have hleft :
      (∑ S ∈ U.powerset, if e ∈ S then configMassOn p q (insert e U) S else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have heS : e ∉ S := by
      intro hes
      exact heU ((Finset.mem_powerset.mp hS) hes)
    simp [heS]
  have hright :
      (∑ S ∈ U.powerset, if e ∈ insert e S then
          configMassOn p q (insert e U) (insert e S) else 0) =
        p * ∑ S ∈ U.powerset, configMassOn p q U S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hprod :
        (∏ x ∈ U, if x = e ∨ x ∈ S then p else q) =
          ∏ x ∈ U, if x ∈ S then p else q := by
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ e := by
        intro hxe
        exact heU (hxe ▸ hx)
      simp [hne]
    calc
      (if e ∈ insert e S then configMassOn p q (insert e U) (insert e S) else 0) =
          configMassOn p q (insert e U) (insert e S) := by simp
      _ = (if e ∈ insert e S then p else q) *
            ∏ x ∈ U, if x ∈ insert e S then p else q := by
          simp [configMassOn, Finset.prod_insert, heU]
      _ = p * configMassOn p q U S := by
          simp only [Finset.mem_insert]
          rw [hprod]
          rfl
  rw [hleft, hright, bernoulliSubsetTotal p q U, Finset.card_erase_of_mem he]
  simp [hT]

/-- The total mass of configurations containing every edge of a prescribed subset. -/
theorem bernoulliSubsetMassOfSuperset {E : Type*} [DecidableEq E]
    (p q : ℝ) (T F : Finset E) (hFT : F ⊆ T) :
    (∑ S ∈ T.powerset, if F ⊆ S then configMassOn p q T S else 0) =
      p ^ F.card * (p + q) ^ (T.card - F.card) := by
  classical
  induction F using Finset.induction_on generalizing T with
  | empty =>
      simp only [Finset.empty_subset, ite_true]
      rw [bernoulliSubsetTotal]
      simp
  | @insert e F heF ih =>
      have heT : e ∈ T := hFT (Finset.mem_insert_self e F)
      let U := T.erase e
      have heU : e ∉ U := by simp [U]
      have hT : insert e U = T := Finset.insert_erase heT
      have hFU : F ⊆ U := by
        intro x hx
        have hxT : x ∈ T := hFT (Finset.mem_insert_of_mem hx)
        have hxe : x ≠ e := by
          intro hxe
          exact heF (hxe ▸ hx)
        exact Finset.mem_erase.mpr ⟨hxe, hxT⟩
      rw [← hT, Finset.sum_powerset_insert heU]
      have hleft :
          (∑ S ∈ U.powerset, if insert e F ⊆ S then
              configMassOn p q (insert e U) S else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have heS : e ∉ S := by
          intro hes
          exact heU ((Finset.mem_powerset.mp hS) hes)
        have hbad : ¬ insert e F ⊆ S := by
          intro h
          exact heS (h (Finset.mem_insert_self e F))
        simp [hbad]
      have hright :
          (∑ S ∈ U.powerset, if insert e F ⊆ insert e S then
              configMassOn p q (insert e U) (insert e S) else 0) =
            p * ∑ S ∈ U.powerset, if F ⊆ S then configMassOn p q U S else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        have hsub : insert e F ⊆ insert e S ↔ F ⊆ S := by
          constructor
          · intro h x hx
            have hx' := h (Finset.mem_insert_of_mem hx)
            rcases Finset.mem_insert.mp hx' with hxe | hxS
            · exact False.elim (heF (hxe ▸ hx))
            · exact hxS
          · intro h x hx
            rcases Finset.mem_insert.mp hx with rfl | hxF
            · simp
            · exact Finset.mem_insert_of_mem (h hxF)
        have hprod :
            (∏ x ∈ U, if x = e ∨ x ∈ S then p else q) =
              ∏ x ∈ U, if x ∈ S then p else q := by
          apply Finset.prod_congr rfl
          intro x hx
          have hxe : x ≠ e := by
            intro hxe
            exact heU (hxe ▸ hx)
          simp [hxe]
        have hMass : configMassOn p q (insert e U) (insert e S) =
            p * configMassOn p q U S := by
          calc
            configMassOn p q (insert e U) (insert e S) =
                (if e ∈ insert e S then p else q) *
                  ∏ x ∈ U, if x ∈ insert e S then p else q := by
              simp [configMassOn, Finset.prod_insert, heU]
            _ = p * configMassOn p q U S := by
              simp only [Finset.mem_insert]
              rw [hprod]
              rfl
        have hcond : (insert e F ⊆ insert e S) = (F ⊆ S) := propext hsub
        simp [hcond, hMass]
      rw [hleft, hright, ih U hFU]
      rw [Finset.card_insert_of_notMem heU, Finset.card_insert_of_notMem heF]
      have hexp : U.card + 1 - (F.card + 1) = U.card - F.card := by omega
      rw [hexp, pow_succ]
      ring

/-- The binomial random graph model on the finite set of potential edges. Each outcome
is an edge set, and its mass is the product of the independent edge/non-edge factors. -/
@[book_ref "dm-rg-def-model"]
noncomputable def GnpEdgeSpace (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteProbabilitySpace (Finset (PotentialEdge n)) := by
  classical
  refine { weight := configMass p (1 - p), weight_nonneg := ?_, weight_le_one := ?_, weight_sum := ?_ }
  · intro S
    unfold configMass
    apply Finset.prod_nonneg
    intro e he
    split_ifs with h
    · exact hp
    · linarith
  · intro S
    unfold configMass
    apply Finset.prod_le_one₀
    · intro e he
      split_ifs with h
      · exact hp
      · linarith
    · intro e he
      split_ifs with h
      · exact hp1
      · linarith
  · simpa [configMass, sub_add_cancel] using
      (sum_bernoulli_configs (E := PotentialEdge n) p (1 - p))

/-- Each of the `64` graphs in `G(4,1/2)` has probability `1/64`. -/
@[book_ref "dm-rg-ex-small-model"]
theorem G4_half_outcome_mass (S : Finset (PotentialEdge 4)) :
    (GnpEdgeSpace 4 (1 / 2 : ℝ) (by norm_num) (by norm_num)).weight S = 1 / 64 := by
  classical
  have hcard : Fintype.card (PotentialEdge 4) = 6 := by
    have hcard' : Fintype.card (PotentialEdge 4) = Nat.choose 4 2 := by
      simpa [PotentialEdge, Fintype.card_fin] using
        (Sym2.card_subtype_not_diag (α := Fin 4))
    rw [hcard']
    rw [Nat.choose_two_right]
  change configMass (1 / 2 : ℝ) (1 - 1 / 2) S = 1 / 64
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, configMass_fair, hcard]
  norm_num

/-- Every possible edge is present with exactly the input probability. -/
theorem GnpEdgeSpace_edge_probability (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (e : PotentialEdge n) :
    probability (GnpEdgeSpace n p hp hp1) (fun S => e ∈ S) = p := by
  classical
  rw [FiniteProbabilitySpace.probability, ← Finset.powerset_univ]
  convert (bernoulliSubsetMassOfMem p (1 - p) (Finset.univ : Finset (PotentialEdge n)) e
    (Finset.mem_univ e)) using 1
  · apply Finset.sum_congr rfl
    intro S hS
    by_cases h : e ∈ S <;> simp [h, GnpEdgeSpace, configMass, configMassOn]
  · simp

/-- The probability that a specified finite set of edges is all present equals `p`
raised to the number of required edges. -/
theorem GnpEdgeSpace_contains_probability (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (PotentialEdge n)) :
    probability (GnpEdgeSpace n p hp hp1) (fun S => F ⊆ S) = p ^ F.card := by
  classical
  rw [FiniteProbabilitySpace.probability, ← Finset.powerset_univ]
  convert (bernoulliSubsetMassOfSuperset p (1 - p)
    (Finset.univ : Finset (PotentialEdge n)) F (Finset.subset_univ F)) using 1
  · apply Finset.sum_congr rfl
    intro S hS
    by_cases h : F ⊆ S <;> simp [h, GnpEdgeSpace, configMass, configMassOn]
  · simp


/-- Distinct edge-presence events are pairwise independent in the product model. -/
theorem Gnp_edge_events_independent (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (e f : PotentialEdge n) (hne : e ≠ f) :
    probability (GnpEdgeSpace n p hp hp1) (fun S => e ∈ S ∧ f ∈ S) =
      probability (GnpEdgeSpace n p hp hp1) (fun S => e ∈ S) *
        probability (GnpEdgeSpace n p hp hp1) (fun S => f ∈ S) := by
  classical
  have hpair : probability (GnpEdgeSpace n p hp hp1) (fun S => e ∈ S ∧ f ∈ S) = p ^ 2 := by
    have hEvent : (fun S : Finset (PotentialEdge n) => e ∈ S ∧ f ∈ S) =
        fun S => ({e, f} : Finset (PotentialEdge n)) ⊆ S := by
      funext S
      simp [Finset.subset_iff]
    rw [hEvent, GnpEdgeSpace_contains_probability]
    simp [hne]
  rw [hpair, GnpEdgeSpace_edge_probability, GnpEdgeSpace_edge_probability]
  ring

/-- The expectation of the product of two edge indicators is `p` on the diagonal
and `p^2` off the diagonal. -/
theorem Gnp_edge_indicator_product_expectation (n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (e f : PotentialEdge n) :
    expectation (GnpEdgeSpace n p hp hp1)
      (fun S => FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
        FiniteProbabilitySpace.indicator (fun S => f ∈ S) S) =
      if e = f then p else p ^ 2 := by
  classical
  let P := GnpEdgeSpace n p hp hp1
  have hprod : (fun S : Finset (PotentialEdge n) =>
      FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
        FiniteProbabilitySpace.indicator (fun S => f ∈ S) S) =
      FiniteProbabilitySpace.indicator (fun S => e ∈ S ∧ f ∈ S) := by
    funext S
    by_cases he : e ∈ S <;> by_cases hf : f ∈ S <;>
      simp [FiniteProbabilitySpace.indicator, he, hf]
  rw [hprod, ← FiniteProbabilitySpace.probability_eq_expectation_indicator]
  by_cases h : e = f
  · subst f
    simp [GnpEdgeSpace_edge_probability]
  · calc
      probability P (fun S => e ∈ S ∧ f ∈ S) =
          probability P (fun S => e ∈ S) * probability P (fun S => f ∈ S) :=
        Gnp_edge_events_independent n p hp hp1 e f h
      _ = p ^ 2 := by
        rw [GnpEdgeSpace_edge_probability, GnpEdgeSpace_edge_probability]
        ring
      _ = if e = f then p else p ^ 2 := by simp [h]


/-- The size of a finite edge configuration is the sum of its edge indicators. -/
theorem edgeCount_eq_sum_indicators {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) :
    (S.card : ℝ) = ∑ e : E, if e ∈ S then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_ite_mem_eq]
  norm_cast
  exact Finset.card_eq_sum_ones S

/-- The expected number of edges in `G(n,p)` is exactly `p * binom(n,2)`. -/
@[book_ref "dm-rg-prop-edge-concentration"]
theorem Gnp_edge_count_expectation (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (GnpEdgeSpace n p hp hp1) (fun S => (S.card : ℝ)) =
      (Nat.choose n 2 : ℝ) * p := by
  classical
  let P := GnpEdgeSpace n p hp hp1
  have hcard : (fun S : Finset (PotentialEdge n) => (S.card : ℝ)) =
      fun S => ∑ e : PotentialEdge n, if e ∈ S then (1 : ℝ) else 0 := by
    funext S
    exact edgeCount_eq_sum_indicators S
  rw [hcard, FiniteProbabilitySpace.expectation_sum P Finset.univ
    (fun e S => if e ∈ S then (1 : ℝ) else 0)]
  calc
    (∑ e : PotentialEdge n, expectation P (fun S => if e ∈ S then (1 : ℝ) else 0)) =
        ∑ e : PotentialEdge n, p := by
      apply Finset.sum_congr rfl
      intro e he
      calc
        expectation P (fun S => if e ∈ S then (1 : ℝ) else 0) =
            expectation P (FiniteProbabilitySpace.indicator (fun S => e ∈ S)) := by
          congr 1
          funext S
          simp [FiniteProbabilitySpace.indicator]
        _ = probability P (fun S => e ∈ S) :=
          (FiniteProbabilitySpace.probability_eq_expectation_indicator P _).symm
        _ = p := GnpEdgeSpace_edge_probability n p hp hp1 e
    _ = (Nat.choose n 2 : ℝ) * p := by
      have hcard : Fintype.card (PotentialEdge n) = Nat.choose n 2 := by
        simpa [PotentialEdge, Fintype.card_fin] using
          (Sym2.card_subtype_not_diag (α := Fin n))
      rw [← hcard]
      simp [Finset.sum_const, nsmul_eq_mul]

/-- The `G(3,1/2)` edge count has expectation `3/2`. -/
@[book_ref "dm-rg-ex-small-model"]
theorem G3_half_edge_count_expectation :
    expectation (GnpEdgeSpace 3 (1 / 2 : ℝ) (by norm_num) (by norm_num))
      (fun S => (S.card : ℝ)) = 3 / 2 := by
  rw [Gnp_edge_count_expectation]
  norm_num


/-- Exact second moment of the edge count, using pairwise independence of the edge
indicators. -/
theorem Gnp_edge_count_second_moment (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    secondMoment (GnpEdgeSpace n p hp hp1) (fun S => (S.card : ℝ)) =
      (Fintype.card (PotentialEdge n) : ℝ) * p +
        (Fintype.card (PotentialEdge n) : ℝ) *
          ((Fintype.card (PotentialEdge n) : ℝ) - 1) * p ^ 2 := by
  classical
  let P := GnpEdgeSpace n p hp hp1
  let E := PotentialEdge n
  have hXsq (S : Finset E) : (S.card : ℝ) ^ 2 =
      ∑ e : E, ∑ f : E,
        FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
          FiniteProbabilitySpace.indicator (fun S => f ∈ S) S := by
    rw [edgeCount_eq_sum_indicators S, pow_two, Fintype.sum_mul_sum]
    simp [FiniteProbabilitySpace.indicator]
  have hfun : (fun S : Finset E => (S.card : ℝ) ^ 2) =
      fun S => ∑ e : E, ∑ f : E,
        FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
          FiniteProbabilitySpace.indicator (fun S => f ∈ S) S := by
    funext S
    exact hXsq S
  unfold secondMoment
  rw [hfun, FiniteProbabilitySpace.expectation_sum P Finset.univ
    (fun e S => ∑ f : E,
      FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
        FiniteProbabilitySpace.indicator (fun S => f ∈ S) S)]
  calc
    (∑ e : E, expectation P (fun S => ∑ f : E,
        FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
          FiniteProbabilitySpace.indicator (fun S => f ∈ S) S)) =
        ∑ e : E, ∑ f : E, expectation P (fun S =>
          FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
            FiniteProbabilitySpace.indicator (fun S => f ∈ S) S) := by
      apply Finset.sum_congr rfl
      intro e he
      exact FiniteProbabilitySpace.expectation_sum P Finset.univ
        (fun f S => FiniteProbabilitySpace.indicator (fun S => e ∈ S) S *
          FiniteProbabilitySpace.indicator (fun S => f ∈ S) S)
    _ = ∑ e : E, ∑ f : E, if e = f then p else p ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro f hf
      exact Gnp_edge_indicator_product_expectation n p hp hp1 e f
  have hrow (e : E) : (∑ f : E, if e = f then p else p ^ 2) =
      (Fintype.card E : ℝ) * p ^ 2 + (p - p ^ 2) := by
    calc
      (∑ f : E, if e = f then p else p ^ 2) =
          ∑ f : E, (p ^ 2 + if e = f then p - p ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        by_cases h : e = f <;> simp [h]
      _ = (∑ f : E, p ^ 2) + (∑ f : E, if e = f then p - p ^ 2 else 0) :=
        Finset.sum_add_distrib
      _ = (Fintype.card E : ℝ) * p ^ 2 + (p - p ^ 2) := by
        have hdiag : (∑ f : E, if e = f then p - p ^ 2 else 0) = p - p ^ 2 := by
          rw [Finset.sum_ite_eq]
          simp
        rw [hdiag]
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ e : E, ∑ f : E, if e = f then p else p ^ 2) =
        ∑ e : E, ((Fintype.card E : ℝ) * p ^ 2 + (p - p ^ 2)) := by
      apply Finset.sum_congr rfl
      intro e he
      exact hrow e
    _ = (Fintype.card E : ℝ) * p +
        (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1) * p ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The edge-count variance is `binom(n,2) p (1-p)`. -/
@[book_ref "dm-rg-prop-edge-concentration"]
theorem Gnp_edge_count_variance (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    variance (GnpEdgeSpace n p hp hp1) (fun S => (S.card : ℝ)) =
      (Nat.choose n 2 : ℝ) * p * (1 - p) := by
  rw [variance_identity, Gnp_edge_count_second_moment,
    Gnp_edge_count_expectation]
  have hcard : (Fintype.card (PotentialEdge n) : ℝ) = Nat.choose n 2 := by
    simpa [PotentialEdge, Fintype.card_fin] using
      (Sym2.card_subtype_not_diag (α := Fin n))
  rw [hcard]
  ring


/-- Relative concentration of the edge count follows directly from Chebyshev. -/
theorem Gnp_edge_count_relative_concentration_bound (n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (hmean : 0 < (Nat.choose n 2 : ℝ) * p) :
    probability (GnpEdgeSpace n p hp hp1)
      (fun S => ε * ((Nat.choose n 2 : ℝ) * p) ≤
        |(S.card : ℝ) - (Nat.choose n 2 : ℝ) * p|) ≤
      ((Nat.choose n 2 : ℝ) * p * (1 - p)) /
        (ε * ((Nat.choose n 2 : ℝ) * p)) ^ 2 := by
  have hcheb := chebyshev_inequality
    (GnpEdgeSpace n p hp hp1) (fun S => (S.card : ℝ))
      (ε * ((Nat.choose n 2 : ℝ) * p)) (mul_pos hε hmean)
  simpa [Gnp_edge_count_expectation, Gnp_edge_count_variance] using hcheb


/-- If `n^2 p(n)` diverges, the edge count is concentrated around its mean with
probability tending to one, by the exact variance formula and Chebyshev. -/
@[book_ref "dm-rg-prop-edge-concentration"]
theorem Gnp_edge_count_concentrates (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hscale : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * p n)
      Filter.atTop Filter.atTop) (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n =>
      probability (GnpEdgeSpace n (p n) (hp n).1 (hp n).2)
        (fun S => ε * ((Nat.choose n 2 : ℝ) * p n) ≤
          |(S.card : ℝ) - (Nat.choose n 2 : ℝ) * p n|))
      Filter.atTop (nhds 0) := by
  let μ : ℕ → ℝ := fun n => (Nat.choose n 2 : ℝ) * p n
  let Q : ℕ → ℝ := fun n =>
    probability (GnpEdgeSpace n (p n) (hp n).1 (hp n).2)
      (fun S => ε * μ n ≤ |(S.card : ℝ) - μ n|)
  have hμ : Filter.Tendsto μ Filter.atTop Filter.atTop := by
    have hscale' : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * p n))
        Filter.atTop Filter.atTop := hscale.const_mul_atTop (by norm_num)
    apply Filter.tendsto_atTop_mono' Filter.atTop ?_ hscale'
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnchoose : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.cast_choose_two]
    have hp0 := (hp n).1
    have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) * p n :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hp0
    dsimp [μ]
    rw [hnchoose]
    nlinarith [hprod]
  have hμpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < μ n := by
    filter_upwards [Filter.tendsto_atTop.1 hμ (1 : ℝ)] with n hn
    linarith
  have hQbound : ∀ᶠ n : ℕ in Filter.atTop, Q n ≤ (μ n)⁻¹ / ε ^ 2 := by
    filter_upwards [hμpos] with n hn
    have hfinite := Gnp_edge_count_relative_concentration_bound n (p n)
      (hp n).1 (hp n).2 ε hε (by simpa [μ] using hn)
    have hrat : μ n * (1 - p n) / (ε * μ n) ^ 2 ≤ (μ n)⁻¹ / ε ^ 2 := by
      calc
        μ n * (1 - p n) / (ε * μ n) ^ 2 ≤ μ n / (ε * μ n) ^ 2 := by
          have hnum : μ n * (1 - p n) ≤ μ n := by
            calc
              μ n * (1 - p n) ≤ μ n * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [(hp n).1]) (le_of_lt hn)
              _ = μ n := by ring
          exact div_le_div_of_nonneg_right hnum (sq_nonneg (ε * μ n))
        _ = (μ n)⁻¹ / ε ^ 2 := by
          field_simp [ne_of_gt hn, ne_of_gt hε]
    simpa [Q, μ] using hfinite.trans hrat
  have hupper : Filter.Tendsto (fun n : ℕ => (μ n)⁻¹ / ε ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hμ).div_const (ε ^ 2)
  have hQnonneg : ∀ n, 0 ≤ Q n := by
    intro n
    classical
    dsimp [Q]
    unfold FiniteProbabilitySpace.probability
    apply Finset.sum_nonneg
    intro S hS
    split_ifs
    · exact (GnpEdgeSpace n (p n) (hp n).1 (hp n).2).weight_nonneg S
    · exact le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper (Filter.Eventually.of_forall hQnonneg) hQbound


/-- The unordered edge between two distinct labeled vertices. -/
def edgeBetween {n : ℕ} (u v : Fin n) (huv : u ≠ v) : PotentialEdge n :=
  ⟨Sym2.mk u v, by simpa using huv⟩

/-- The three potential edges determined by an ordered embedding of `K₃`. -/
def trianglePattern {n : ℕ} (f : Fin 3 ↪ Fin n) : Finset (PotentialEdge n) :=
  {edgeBetween (f 0) (f 1) (by
      intro h
      have h01 : (0 : Fin 3) = 1 := f.injective h
      norm_num at h01),
    edgeBetween (f 0) (f 2) (by
      intro h
      have h02 : (0 : Fin 3) = 2 := f.injective h
      norm_num at h02),
    edgeBetween (f 1) (f 2) (by
      intro h
      have h12 : (1 : Fin 3) = 2 := f.injective h
      norm_num at h12)}

/-- An injective labeling of `K₃` determines exactly three distinct potential edges. -/
theorem trianglePattern_card {n : ℕ} (f : Fin 3 ↪ Fin n) :
    (trianglePattern f).card = 3 := by
  have h01 : edgeBetween (f 0) (f 1) (by
      intro h
      have h01 : (0 : Fin 3) = 1 := f.injective h
      norm_num at h01) ≠ edgeBetween (f 0) (f 2) (by
      intro h
      have h02 : (0 : Fin 3) = 2 := f.injective h
      norm_num at h02) := by
    intro h
    have hv : Sym2.mk (f 0) (f 1) = Sym2.mk (f 0) (f 2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hv with ⟨_, h12⟩ | ⟨h02, _⟩
    · exact (by norm_num : (1 : Fin 3) ≠ 2) (f.injective h12)
    · exact (by norm_num : (0 : Fin 3) ≠ 2) (f.injective h02)
  have h02 : edgeBetween (f 0) (f 2) (by
      intro h
      have h02 : (0 : Fin 3) = 2 := f.injective h
      norm_num at h02) ≠ edgeBetween (f 1) (f 2) (by
      intro h
      have h12 : (1 : Fin 3) = 2 := f.injective h
      norm_num at h12) := by
    intro h
    have hv : Sym2.mk (f 0) (f 2) = Sym2.mk (f 1) (f 2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hv with ⟨h01, _⟩ | ⟨h02, _⟩
    · exact (by norm_num : (0 : Fin 3) ≠ 1) (f.injective h01)
    · exact (by norm_num : (0 : Fin 3) ≠ 2) (f.injective h02)
  have h12 : edgeBetween (f 0) (f 1) (by
      intro h
      have h01 : (0 : Fin 3) = 1 := f.injective h
      norm_num at h01) ≠ edgeBetween (f 1) (f 2) (by
      intro h
      have h12 : (1 : Fin 3) = 2 := f.injective h
      norm_num at h12) := by
    intro h
    have hv : Sym2.mk (f 0) (f 1) = Sym2.mk (f 1) (f 2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hv with ⟨h01, _⟩ | ⟨h02, _⟩
    · exact (by norm_num : (0 : Fin 3) ≠ 1) (f.injective h01)
    · exact (by norm_num : (0 : Fin 3) ≠ 2) (f.injective h02)
  simp [trianglePattern, h01, h02, h12]


/-- The number of triangle copies, represented by injective labelings of `K₃` and
divided by the six automorphisms of `K₃`. -/
noncomputable def triangleCount {n : ℕ} (S : Finset (PotentialEdge n)) : ℝ :=
  (1 / 6 : ℝ) * ∑ f : Fin 3 ↪ Fin n, if trianglePattern f ⊆ S then 1 else 0

/-- The expected number of triangles in `G(n,p)` is `(n)_3 p^3 / 6`. -/
@[book_ref "dm-rg-ex-triangles"]
theorem Gnp_triangle_count_expectation (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (GnpEdgeSpace n p hp hp1) (fun S => triangleCount S) =
      (Nat.descFactorial n 3 : ℝ) * p ^ 3 / 6 := by
  classical
  let P := GnpEdgeSpace n p hp hp1
  have hindicator (f : Fin 3 ↪ Fin n) :
      expectation P (fun S => if trianglePattern f ⊆ S then (1 : ℝ) else 0) = p ^ 3 := by
    calc
      expectation P (fun S => if trianglePattern f ⊆ S then (1 : ℝ) else 0) =
          expectation P (FiniteProbabilitySpace.indicator (fun S => trianglePattern f ⊆ S)) := by
        congr 1
        funext S
        simp [FiniteProbabilitySpace.indicator]
      _ = probability P (fun S => trianglePattern f ⊆ S) :=
        (FiniteProbabilitySpace.probability_eq_expectation_indicator P _).symm
      _ = p ^ (trianglePattern f).card := GnpEdgeSpace_contains_probability n p hp hp1 _
      _ = p ^ 3 := by rw [trianglePattern_card]
  unfold triangleCount
  rw [FiniteProbabilitySpace.expectation_smul P (1 / 6 : ℝ)]
  rw [FiniteProbabilitySpace.expectation_sum P Finset.univ
    (fun f S => if trianglePattern f ⊆ S then (1 : ℝ) else 0)]
  have hsum : (∑ f : Fin 3 ↪ Fin n,
      expectation P (fun S => if trianglePattern f ⊆ S then (1 : ℝ) else 0)) =
      (Fintype.card (Fin 3 ↪ Fin n) : ℝ) * p ^ 3 := by
    simp_rw [hindicator]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : Fintype.card (Fin 3 ↪ Fin n) = Nat.descFactorial n 3 := by
    simp [Fintype.card_fin]
  calc
    (1 / 6 : ℝ) * ∑ f : Fin 3 ↪ Fin n,
        expectation P (fun S => if trianglePattern f ⊆ S then (1 : ℝ) else 0) =
      (1 / 6 : ℝ) * (Fintype.card (Fin 3 ↪ Fin n) : ℝ) * p ^ 3 := by
        rw [hsum]
        ring
    _ = (Nat.descFactorial n 3 : ℝ) * p ^ 3 / 6 := by
      rw [hcard]
      ring


/-- Equivalently, the triangle expectation is `binom(n,3) p^3`. -/
@[book_ref "dm-rg-ex-triangles"]
theorem Gnp_triangle_count_expectation_choose (n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (GnpEdgeSpace n p hp hp1) (fun S => triangleCount S) =
      (Nat.choose n 3 : ℝ) * p ^ 3 := by
  rw [Gnp_triangle_count_expectation]
  have hNat : Nat.descFactorial n 3 = 6 * Nat.choose n 3 := by
    calc
      Nat.descFactorial n 3 = Nat.factorial 3 * Nat.choose n 3 :=
        Nat.descFactorial_eq_factorial_mul_choose n 3
      _ = 6 * Nat.choose n 3 := by norm_num
  have hReal : (Nat.descFactorial n 3 : ℝ) = 6 * Nat.choose n 3 := by
    exact_mod_cast hNat
  rw [hReal]
  ring


/-- On three vertices there is one possible triangle, so its expected count is `p^3`. -/
@[book_ref "dm-rg-ex-small-model"]
theorem G3_triangle_count_expectation (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (GnpEdgeSpace 3 p hp hp1) (fun S => triangleCount S) = p ^ 3 := by
  simpa [Nat.descFactorial] using Gnp_triangle_count_expectation 3 p hp hp1


/-- Exact first-moment formula for a finite family of distinct fixed edge patterns, all
having the same number of edges. -/
theorem Gnp_pattern_family_expectation (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (patterns : Finset (Finset (PotentialEdge n))) (k : ℕ)
    (hcard : ∀ F ∈ patterns, F.card = k) :
    expectation (GnpEdgeSpace n p hp hp1)
      (fun S => ((patterns.filter fun F => F ⊆ S).card : ℝ)) =
        (patterns.card : ℝ) * p ^ k := by
  classical
  let P := GnpEdgeSpace n p hp hp1
  have hcount (S : Finset (PotentialEdge n)) :
      ((patterns.filter fun F => F ⊆ S).card : ℝ) =
        ∑ F ∈ patterns, if F ⊆ S then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    norm_cast
  have hfun : (fun S : Finset (PotentialEdge n) =>
      ((patterns.filter fun F => F ⊆ S).card : ℝ)) =
        fun S => ∑ F ∈ patterns, if F ⊆ S then (1 : ℝ) else 0 := by
    funext S
    exact hcount S
  rw [hfun, FiniteProbabilitySpace.expectation_sum P patterns
    (fun F S => if F ⊆ S then (1 : ℝ) else 0)]
  calc
    (∑ F ∈ patterns, expectation P (fun S => if F ⊆ S then (1 : ℝ) else 0)) =
        ∑ F ∈ patterns, p ^ k := by
      apply Finset.sum_congr rfl
      intro F hF
      calc
        expectation P (fun S => if F ⊆ S then (1 : ℝ) else 0) =
            expectation P (FiniteProbabilitySpace.indicator (fun S => F ⊆ S)) := by
          congr 1
          funext S
          simp [FiniteProbabilitySpace.indicator]
        _ = probability P (fun S => F ⊆ S) :=
          (FiniteProbabilitySpace.probability_eq_expectation_indicator P _).symm
        _ = p ^ F.card := GnpEdgeSpace_contains_probability n p hp hp1 F
        _ = p ^ k := by rw [hcard F hF]
    _ = (patterns.card : ℝ) * p ^ k := by simp [Finset.sum_const, nsmul_eq_mul]


/-- Interpret a finite set of potential edges as a simple graph on the labeled vertices. -/
def graphOfConfig {n : ℕ} (S : Finset (PotentialEdge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ he : ¬ e.IsDiag, (⟨e, he⟩ : PotentialEdge n) ∈ S}

/-- Adjacency in the graph represented by an edge configuration is exactly membership
of the corresponding unordered pair in the configuration. -/
theorem graphOfConfig_adj_iff {n : ℕ} (S : Finset (PotentialEdge n)) (u v : Fin n) :
    (graphOfConfig S).Adj u v ↔ u ≠ v ∧
      ∃ he : ¬ (Sym2.mk u v).IsDiag, (⟨Sym2.mk u v, he⟩ : PotentialEdge n) ∈ S := by
  simp [graphOfConfig, SimpleGraph.fromEdgeSet_adj]

/-- A graph property on each labeled vertex set, invariant under graph isomorphism. -/
@[book_ref "dm-rg-def-threshold"]
def IsGraphProperty (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n (G H : SimpleGraph (Fin n)), G ≃g H → (P n G ↔ P n H)

/-- An increasing graph property is preserved when edges are added on the same vertices. -/
@[book_ref "dm-rg-def-threshold"]
def IsIncreasingProperty (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n (G H : SimpleGraph (Fin n)), G ≤ H → P n G → P n H

/-- The probability that a fixed graph property holds in the finite binomial model. -/
noncomputable def graphPropertyProbability (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  probability (GnpEdgeSpace n p hp hp1) (fun S => P (graphOfConfig S))

/-- A sequence of graph properties holds with high probability if its probabilities
in the corresponding binomial models tend to one. -/
@[book_ref "dm-rg-def-threshold"]
def HoldsWhp (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (p : ℕ → ℝ) : Prop :=
  ∃ hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1,
    Filter.Tendsto (fun n => graphPropertyProbability n (p n) (hp n).1 (hp n).2 (P n))
      Filter.atTop (nhds 1)

/-- The maximum density of an edge-containing subgraph, expressed as the supremum of
the finite family of subgraph densities. -/
@[book_ref "dm-rg-def-density"]
noncomputable def maximumSubgraphDensity {n : ℕ} (H : SimpleGraph (Fin n))
    (_hE : H.edgeSet.Nonempty) : ℝ :=
  sSup {r : ℝ | ∃ J : H.Subgraph, 0 < J.edgeSet.ncard ∧
    r = (J.edgeSet.ncard : ℝ) / (J.verts.ncard : ℝ)}

/-- The threshold-function definition: a positive scale with both zero and one
statements for every valid edge-probability sequence. -/
@[book_ref "dm-rg-def-threshold"]
def IsThresholdFunction (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (pc : ℕ → ℝ) : Prop :=
  IsIncreasingProperty P ∧ (∀ n, 0 < pc n) ∧
    ∀ p : ℕ → ℝ, (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (Filter.Tendsto (fun n => p n / pc n) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => graphPropertyProbability n (p n) (hp n).1 (hp n).2 (P n))
          Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun n => p n / pc n) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n => graphPropertyProbability n (p n) (hp n).1 (hp n).2 (P n))
          Filter.atTop (nhds 1))

/-!
## Honest formalization scope

The finite product model, exact edge marginals, expected edge count, variance, and the
asymptotic relative-concentration conclusion are formalized. The expected triangle count is
proved by counting ordered embeddings of `K₃` and dividing by its six automorphisms; the
`G(3,p)` expected-triangle and `G(3,1/2)` edge-mean cases and the uniform `G(4,1/2)`
outcome weights are also formalized. Definitions for graph properties, whp, thresholds, and
density are included.

Still unformalized: the remaining `G(3,p)` path/connectedness hand checks; the unbalanced-core
and three-scale finite density calculations; the automorphism-quotiented general fixed-
subgraph count; the fixed-subgraph threshold theorem; exercise 404's limiting-expectation
interpretation; isolated-vertex moments and the sharp connectivity window; and the giant-
component/coexistence results and transition exercise. The finite examples need explicit
subgraph/copy-class enumerations; the asymptotic results require overlap-counting, Poisson, cut
union-bound, or branching-process infrastructure.
-/

end DiscreteMathematics.RandomGraphs
