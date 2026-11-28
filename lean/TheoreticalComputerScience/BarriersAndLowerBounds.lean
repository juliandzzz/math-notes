module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.BarriersAndLowerBounds

open scoped BigOperators
noncomputable section

/-! # Bounded oracle query separation -/

/-- A length-`n` Boolean string, represented as a finite assignment to its coordinates. -/
@[book_ref "p16-bl-thm-bgs"]
abbrev BooleanInput (n : Nat) := Fin n → Bool

/-- A transcript records the query and its oracle answer at every step. -/
@[book_ref "p16-bl-thm-bgs"]
abbrev OracleTranscript (n : Nat) := List (BooleanInput n × Bool)

/-- The next action of a deterministic adaptive oracle algorithm. -/
@[book_ref "p16-bl-thm-bgs"]
inductive QueryAction (Input Output : Type*) where
  | query : Input → QueryAction Input Output
  | output : Output → QueryAction Input Output
deriving Repr

/-- A deterministic algorithm chooses its next query or output from its full transcript. -/
@[book_ref "p16-bl-thm-bgs"]
abbrev AdaptiveAlgorithm (n : Nat) (Output : Type*) :=
  OracleTranscript n → QueryAction (BooleanInput n) Output

/-- Execute an adaptive algorithm for at most `fuel` queries, returning its output and new trace. -/
@[book_ref "p16-bl-thm-bgs"]
def runAlgorithm {n : Nat} {Output : Type*}
    (algorithm : AdaptiveAlgorithm n Output) (oracle : BooleanInput n → Bool) :
    Nat → OracleTranscript n → Option (Output × OracleTranscript n)
  | 0, _ => none
  | fuel + 1, transcript =>
      match algorithm transcript with
      | .output result => some (result, [])
      | .query input =>
          match runAlgorithm algorithm oracle fuel
              (transcript ++ [(input, oracle input)]) with
          | none => none
          | some (result, rest) => some (result, (input, oracle input) :: rest)

/-- The ordered query list in a returned trace, with repeats retained. -/
@[book_ref "p16-bl-thm-bgs"]
def queriedInputs {n : Nat} (trace : OracleTranscript n) : List (BooleanInput n) :=
  trace.map Prod.fst

/-- Number of distinct inputs in a finite oracle trace. -/
@[book_ref "p16-bl-thm-bgs"]
def distinctQueryCount {n : Nat} (trace : OracleTranscript n) : Nat :=
  (queriedInputs trace).toFinset.card

/-- The empty language oracle answers false to every length-`n` query. -/
@[book_ref "p16-bl-thm-bgs"]
def emptyOracle {n : Nat} : BooleanInput n → Bool := fun _ => false

/-- The singleton oracle whose only positive input is `selected`. -/
@[book_ref "p16-bl-thm-bgs"]
def singletonOracle {n : Nat} (selected : BooleanInput n) : BooleanInput n → Bool :=
  fun input => decide (input = selected)

/-- There is an unqueried length-`n` input whenever fewer than `2^n` distinct inputs occur. -/
@[book_ref "p16-bl-thm-bgs"]
theorem exists_unqueried_input {n : Nat} (trace : OracleTranscript n)
    (hsmall : distinctQueryCount trace < 2 ^ n) :
    ∃ input : BooleanInput n, input ∉ queriedInputs trace := by
  classical
  let seen := (queriedInputs trace).toFinset
  have hseen : seen.card < Fintype.card (BooleanInput n) := by
    simpa [seen, distinctQueryCount, BooleanInput] using hsmall
  by_contra hexists
  push Not at hexists
  have hfull : seen = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro input
    simpa [seen] using hexists input
  have hbad : Fintype.card (BooleanInput n) < Fintype.card (BooleanInput n) := by
    simpa [seen, hfull, Finset.card_univ] using hseen
  exact (Nat.lt_irrefl _ hbad)

/-- If an input is absent from the empty-oracle trace, its singleton oracle gives the identical run. -/
@[book_ref "p16-bl-thm-bgs"]
theorem singleton_oracle_same_trace {n : Nat} {Output : Type*}
    (algorithm : AdaptiveAlgorithm n Output) (fuel : Nat)
    (initial : OracleTranscript n) (result : Output)
    (trace : OracleTranscript n) (selected : BooleanInput n)
    (hempty : runAlgorithm algorithm emptyOracle fuel initial = some (result, trace))
    (hselected : selected ∉ queriedInputs trace) :
    runAlgorithm algorithm (singletonOracle selected) fuel initial = some (result, trace) := by
  induction fuel generalizing initial result trace with
  | zero => simp [runAlgorithm] at hempty
  | succ fuel ih =>
      cases haction : algorithm initial with
      | output answer => simp_all [runAlgorithm]
      | query input =>
          simp [runAlgorithm, haction, emptyOracle] at hempty
          cases hrec : runAlgorithm algorithm emptyOracle fuel
              (initial ++ [(input, false)]) with
          | none => simp [hrec] at hempty
          | some pair =>
              rcases pair with ⟨answer, rest⟩
              have heq : (answer, (input, false) :: rest) = (result, trace) := by
                simpa [hrec] using hempty
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              have hsplit : selected ≠ input ∧ selected ∉ queriedInputs rest := by
                simpa [queriedInputs] using hselected
              have hanswer : singletonOracle selected input = false := by
                simp [singletonOracle, Ne.symm hsplit.1]
              have hnext : runAlgorithm algorithm (singletonOracle selected) fuel
                  (initial ++ [(input, false)]) = some (answer, rest) :=
                ih (initial := initial ++ [(input, false)]) (result := answer)
                  (trace := rest) hrec hsplit.2
              simpa [runAlgorithm, haction, hanswer, hnext]

/-- BGS query-separation core: a finite deterministic run using fewer than `2^n` distinct
queries on the empty oracle has an unqueried length-`n` input whose singleton oracle produces
exactly the same output and transcript. This formalizes the local indistinguishability step,
not the full staged construction of a separating oracle. -/
@[book_ref "p16-bl-thm-bgs"]
theorem bgs_query_separation {n : Nat} {Output : Type*}
    (algorithm : AdaptiveAlgorithm n Output) (fuel : Nat)
    (result : Output) (trace : OracleTranscript n)
    (hempty : runAlgorithm algorithm emptyOracle fuel [] = some (result, trace))
    (hsmall : distinctQueryCount trace < 2 ^ n) :
    ∃ selected : BooleanInput n, selected ∉ queriedInputs trace ∧
      runAlgorithm algorithm (singletonOracle selected) fuel [] = some (result, trace) := by
  obtain ⟨selected, hselected⟩ := exists_unqueried_input trace hsmall
  exact ⟨selected, hselected, singleton_oracle_same_trace algorithm fuel [] result trace
    selected hempty hselected⟩

/-! # Parity restrictions and decision-tree depth -/

/-- The parity value of one Boolean bit, embedded in the field `ZMod 2`. -/
@[book_ref "p16-bl-thm-hastad"]
def parityWeight (bit : Bool) : ZMod 2 := if bit then 1 else 0

/-- Parity accumulated over a finite set of Boolean coordinates. -/
@[book_ref "p16-bl-thm-hastad"]
def parityOn {α : Type*} (coordinates : Finset α) (assignment : α → Bool) : ZMod 2 :=
  ∑ i ∈ coordinates, parityWeight (assignment i)

/-- Parity of an assignment on a finite type, represented by its sum in `ZMod 2`. -/
@[book_ref "p16-bl-thm-hastad"]
def parity {α : Type*} [Fintype α] (assignment : α → Bool) : ZMod 2 :=
  parityOn Finset.univ assignment

/-- A restriction fixes coordinates outside `survivors` and leaves the survivor coordinates free. -/
@[book_ref "p16-bl-thm-hastad"]
structure BooleanRestriction (n : Nat) where
  survivors : Finset (Fin n)
  fixed : Fin n → Bool

/-- Apply a Boolean restriction to a total assignment; values on surviving coordinates remain free. -/
@[book_ref "p16-bl-thm-hastad"]
def applyRestriction {n : Nat} (restriction : BooleanRestriction n)
    (assignment : BooleanInput n) : BooleanInput n :=
  fun i => if i ∈ restriction.survivors then assignment i else restriction.fixed i

/-- The parity contributed by the surviving coordinates under an assignment. -/
@[book_ref "p16-bl-thm-hastad"]
def survivorParity {n : Nat} (restriction : BooleanRestriction n)
    (assignment : BooleanInput n) : ZMod 2 :=
  parityOn restriction.survivors assignment

/-- The constant parity contributed by the coordinates fixed by a restriction. -/
@[book_ref "p16-bl-thm-hastad"]
def fixedParity {n : Nat} (restriction : BooleanRestriction n) : ZMod 2 :=
  parityOn restriction.survivorsᶜ restriction.fixed

/-- The Boolean parity after applying a restriction, valued in `ZMod 2`. -/
@[book_ref "p16-bl-thm-hastad"]
def restrictedParity {n : Nat} (restriction : BooleanRestriction n)
    (assignment : BooleanInput n) : ZMod 2 :=
  parity (applyRestriction restriction assignment)

/-- Every restriction is parity on the surviving variables plus a fixed bit in `ZMod 2`;
the constant is zero for parity and one for its negation. -/
@[book_ref "p16-bl-thm-hastad"]
theorem parity_restriction_decomposition {n : Nat} (restriction : BooleanRestriction n)
    (assignment : BooleanInput n) :
    restrictedParity restriction assignment =
      survivorParity restriction assignment + fixedParity restriction := by
  classical
  have hpartition : restriction.survivors ∪ restriction.survivorsᶜ =
      (Finset.univ : Finset (Fin n)) := by
    ext i
    simp
  have hdisjoint : Disjoint restriction.survivors restriction.survivorsᶜ := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hnot
    exact (Finset.mem_compl.mp hnot) hi
  unfold restrictedParity parity survivorParity fixedParity parityOn applyRestriction
  rw [← hpartition, Finset.sum_union hdisjoint]
  have hfree : (∑ i ∈ restriction.survivors, parityWeight
      (if i ∈ restriction.survivors then assignment i else restriction.fixed i)) =
      ∑ i ∈ restriction.survivors, parityWeight (assignment i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  have hfixed : (∑ i ∈ restriction.survivorsᶜ, parityWeight
      (if i ∈ restriction.survivors then assignment i else restriction.fixed i)) =
      ∑ i ∈ restriction.survivorsᶜ, parityWeight (restriction.fixed i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_compl.mp hi]
  rw [hfree, hfixed]

/-- In `ZMod 2`, every constant is either zero (parity) or one (negated parity). -/
@[book_ref "p16-bl-thm-hastad"]
theorem zmodTwo_eq_zero_or_one (value : ZMod 2) : value = 0 ∨ value = 1 := by
  fin_cases value
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Explicit Boolean form of restriction invariance: each restriction leaves parity or
its negation on exactly the surviving coordinates. -/
@[book_ref "p16-bl-thm-hastad"]
theorem parity_restriction_is_parity_or_negation {n : Nat}
    (restriction : BooleanRestriction n) (assignment : BooleanInput n) :
    restrictedParity restriction assignment = survivorParity restriction assignment ∨
      restrictedParity restriction assignment = survivorParity restriction assignment + 1 := by
  rw [parity_restriction_decomposition]
  rcases zmodTwo_eq_zero_or_one (fixedParity restriction) with hzero | hone
  · left
    simp [hzero]
  · right
    simp [hone]

/-- A finite binary decision tree whose internal nodes query Boolean coordinates. -/
@[book_ref "p16-bl-thm-hastad"]
inductive DecisionTree (Question Answer : Type*) where
  | leaf : Answer → DecisionTree Question Answer
  | query : Question → DecisionTree Question Answer → DecisionTree Question Answer →
      DecisionTree Question Answer
deriving Repr

/-- Evaluate a decision tree on a Boolean assignment. -/
@[book_ref "p16-bl-thm-hastad"]
def DecisionTree.evaluate {Question Answer : Type*} : DecisionTree Question Answer →
    (Question → Bool) → Answer
  | .leaf answer, _ => answer
  | .query question ifFalse ifTrue, assignment =>
      if assignment question then ifTrue.evaluate assignment else ifFalse.evaluate assignment

/-- Worst-case number of queries along a root-to-leaf path. -/
@[book_ref "p16-bl-thm-hastad"]
def DecisionTree.depth {Question Answer : Type*} : DecisionTree Question Answer → Nat
  | .leaf _ => 0
  | .query _ ifFalse ifTrue => max ifFalse.depth ifTrue.depth + 1

/-- Variables queried on the path followed by the all-false assignment. -/
@[book_ref "p16-bl-thm-hastad"]
def zeroPathQueries {Question Answer : Type*} [DecidableEq Question] :
    DecisionTree Question Answer → Finset Question
  | .leaf _ => ∅
  | .query question ifFalse _ => insert question (zeroPathQueries ifFalse)

/-- The number of distinct queries on the all-false path is at most the tree depth. -/
@[book_ref "p16-bl-thm-hastad"]
theorem zeroPathQueries_card_le_depth {Question Answer : Type*} [DecidableEq Question]
    (tree : DecisionTree Question Answer) : (zeroPathQueries tree).card ≤ tree.depth := by
  induction tree with
  | leaf answer => simp [zeroPathQueries, DecisionTree.depth]
  | query question ifFalse ifTrue ih =>
      simp only [zeroPathQueries, DecisionTree.depth]
      have hcard : (insert question (zeroPathQueries ifFalse)).card ≤
          (zeroPathQueries ifFalse).card + 1 := by
        by_cases h : question ∈ zeroPathQueries ifFalse <;> simp [h]
      omega

/-- Two assignments that both answer false on the all-false path have the same tree output. -/
@[book_ref "p16-bl-thm-hastad"]
theorem evaluate_eq_of_false_on_zero_path {Question Answer : Type*} [DecidableEq Question]
    (tree : DecisionTree Question Answer) (left right : Question → Bool)
    (h : ∀ q ∈ zeroPathQueries tree, left q = false ∧ right q = false) :
    tree.evaluate left = tree.evaluate right := by
  induction tree with
  | leaf answer => rfl
  | query question ifFalse ifTrue ih =>
      have hq := h question (by simp [zeroPathQueries])
      have hleft : ∀ q ∈ zeroPathQueries ifFalse, left q = false ∧ right q = false := by
        intro q hqmem
        exact h q (by simp [zeroPathQueries, hqmem])
      simp [DecisionTree.evaluate, hq.1, hq.2, ih hleft]

/-- A parity tree over a finite survivor set has one query per survivor and adds the
given constant. The equality is an exact depth witness, not just an asymptotic bound. -/
@[book_ref "p16-bl-thm-hastad"]
theorem exists_parity_tree_on {n : Nat} (coordinates : Finset (Fin n)) :
    ∀ base : ZMod 2, ∃ tree : DecisionTree (Fin n) (ZMod 2),
      (∀ assignment, tree.evaluate assignment = base + parityOn coordinates assignment) ∧
        tree.depth = coordinates.card := by
  classical
  induction coordinates using Finset.induction_on with
  | empty =>
      intro base
      refine ⟨.leaf base, ?_, ?_⟩
      · intro assignment
        simp [DecisionTree.evaluate, parityOn]
      · simp [DecisionTree.depth]
  | @insert question coordinates hnot ih =>
      intro base
      obtain ⟨leftTree, hleft, hleftDepth⟩ := ih base
      obtain ⟨rightTree, hright, hrightDepth⟩ := ih (base + 1)
      refine ⟨.query question leftTree rightTree, ?_, ?_⟩
      · intro assignment
        by_cases hbit : assignment question = true
        · simp [DecisionTree.evaluate, hbit, hright assignment, parityOn,
            Finset.sum_insert hnot, parityWeight]; ring
        · simp [DecisionTree.evaluate, hbit, hleft assignment, parityOn,
            Finset.sum_insert hnot, parityWeight]
      · simp [DecisionTree.depth, hleftDepth, hrightDepth, hnot]

/-- Every decision tree computing restricted parity asks each surviving variable in the
worst case; irrelevant fixed coordinates cannot reduce this lower bound. -/
@[book_ref "p16-bl-thm-hastad"]
theorem restricted_parity_tree_lower_bound {n : Nat}
    (restriction : BooleanRestriction n) (tree : DecisionTree (Fin n) (ZMod 2))
    (computes : ∀ assignment, tree.evaluate assignment = restrictedParity restriction assignment) :
    restriction.survivors.card ≤ tree.depth := by
  classical
  by_contra hnotle
  have hstrict : tree.depth < restriction.survivors.card := Nat.lt_of_not_ge hnotle
  have hpath : (zeroPathQueries tree).card < restriction.survivors.card := by
    have hbound := zeroPathQueries_card_le_depth tree
    omega
  have hexists : ∃ i, i ∈ restriction.survivors ∧ i ∉ zeroPathQueries tree := by
    by_contra hnone
    push Not at hnone
    have hsub : restriction.survivors ⊆ zeroPathQueries tree := by
      intro i hi
      exact hnone i hi
    have hcard := Finset.card_le_card hsub
    omega
  obtain ⟨selected, hselectedFree, hselectedPath⟩ := hexists
  let zero : BooleanInput n := fun _ => false
  let spike : BooleanInput n := fun i => decide (i = selected)
  have hagree : ∀ q ∈ zeroPathQueries tree, zero q = false ∧ spike q = false := by
    intro q hq
    constructor
    · rfl
    · have hne : q ≠ selected := by
        intro heq
        exact hselectedPath (heq ▸ hq)
      simp [spike, hne]
  have heval := evaluate_eq_of_false_on_zero_path tree zero spike hagree
  have hsame : restrictedParity restriction zero = restrictedParity restriction spike := by
    calc
      restrictedParity restriction zero = tree.evaluate zero := (computes zero).symm
      _ = tree.evaluate spike := heval
      _ = restrictedParity restriction spike := computes spike
  have hzeroSurvivors : survivorParity restriction zero = 0 := by
    simp [survivorParity, parityOn, parityWeight, zero]
  have hspikeSurvivors : survivorParity restriction spike = 1 := by
    simp [survivorParity, parityOn, parityWeight, spike, hselectedFree]
  rw [parity_restriction_decomposition restriction zero, hzeroSurvivors] at hsame
  rw [parity_restriction_decomposition restriction spike, hspikeSurvivors] at hsame
  have hcancel : fixedParity restriction = fixedParity restriction + 1 := by
    simpa [add_comm] using hsame.symm
  have hzeroOne : (0 : ZMod 2) = 1 := by
    apply add_left_cancel (a := fixedParity restriction)
    simpa using hcancel
  norm_num at hzeroOne

/-- Each restriction admits a tree of depth exactly its survivor count, computing the
resulting parity or its negation. -/
@[book_ref "p16-bl-thm-hastad"]
theorem exists_restricted_parity_tree {n : Nat} (restriction : BooleanRestriction n) :
    ∃ tree : DecisionTree (Fin n) (ZMod 2),
      (∀ assignment, tree.evaluate assignment = restrictedParity restriction assignment) ∧
        tree.depth = restriction.survivors.card := by
  obtain ⟨tree, htree, hdepth⟩ :=
    exists_parity_tree_on restriction.survivors (fixedParity restriction)
  refine ⟨tree, ?_, hdepth⟩
  intro assignment
  calc
    tree.evaluate assignment = fixedParity restriction + parityOn restriction.survivors assignment :=
      htree assignment
    _ = parityOn restriction.survivors assignment + fixedParity restriction := by rw [add_comm]
    _ = restrictedParity restriction assignment :=
      (parity_restriction_decomposition restriction assignment).symm

/-- Exact decision-tree complexity of restricted parity: every computing tree has depth at
least the number of survivors, and a tree attaining that depth exists. -/
@[book_ref "p16-bl-thm-hastad"]
theorem restricted_parity_depth_exact {n : Nat} (restriction : BooleanRestriction n) :
    (∀ tree : DecisionTree (Fin n) (ZMod 2),
      (∀ assignment, tree.evaluate assignment = restrictedParity restriction assignment) →
        restriction.survivors.card ≤ tree.depth) ∧
    ∃ tree : DecisionTree (Fin n) (ZMod 2),
      (∀ assignment, tree.evaluate assignment = restrictedParity restriction assignment) ∧
        tree.depth = restriction.survivors.card := by
  exact ⟨fun tree computes => restricted_parity_tree_lower_bound restriction tree computes,
    exists_restricted_parity_tree restriction⟩

/-! # Resolution soundness and the pigeonhole CNF -/

/-- A positive or negative propositional variable. -/
@[book_ref "p16-bl-exer-php"]
inductive Literal (Variable : Type*) where
  | positive : Variable → Literal Variable
  | negative : Variable → Literal Variable
deriving DecidableEq, Repr

/-- A clause is a finite set of literals. -/
@[book_ref "p16-bl-exer-php"]
abbrev Clause (Variable : Type*) := Finset (Literal Variable)

/-- Evaluate a literal under a Boolean assignment. -/
@[book_ref "p16-bl-exer-php"]
def literalValue {Variable : Type*} (assignment : Variable → Bool) : Literal Variable → Bool
  | .positive v => assignment v
  | .negative v => !assignment v

/-- A clause is satisfied when at least one of its literals evaluates to true. -/
@[book_ref "p16-bl-exer-php"]
def satisfiesClause {Variable : Type*} [DecidableEq Variable]
    (assignment : Variable → Bool) (clause : Clause Variable) : Prop :=
  ∃ literal ∈ clause, literalValue assignment literal = true

/-- Soundness of the Resolution inference from `C ∨ x` and `D ∨ ¬x` to `C ∨ D`. -/
@[book_ref "p16-bl-exer-php"]
theorem resolutionInference_sound {Variable : Type*} [DecidableEq Variable]
    (assignment : Variable → Bool) (left right : Clause Variable) (pivot : Variable)
    (hleft : satisfiesClause assignment (insert (.positive pivot) left))
    (hright : satisfiesClause assignment (insert (.negative pivot) right)) :
    satisfiesClause assignment (left ∪ right) := by
  classical
  by_cases hleftRest : satisfiesClause assignment left
  · rcases hleftRest with ⟨literal, hmem, hvalue⟩
    exact ⟨literal, Finset.mem_union.mpr (Or.inl hmem), hvalue⟩
  · by_cases hrightRest : satisfiesClause assignment right
    · rcases hrightRest with ⟨literal, hmem, hvalue⟩
      exact ⟨literal, Finset.mem_union.mpr (Or.inr hmem), hvalue⟩
    · have hpivot : assignment pivot = true := by
        rcases hleft with ⟨literal, hmem, hvalue⟩
        rcases Finset.mem_insert.mp hmem with heq | hmemRest
        · subst literal
          simpa [literalValue] using hvalue
        · exact False.elim (hleftRest ⟨literal, hmemRest, hvalue⟩)
      have hnotPivot : !assignment pivot = true := by
        rcases hright with ⟨literal, hmem, hvalue⟩
        rcases Finset.mem_insert.mp hmem with heq | hmemRest
        · subst literal
          simpa [literalValue] using hvalue
        · exact False.elim (hrightRest ⟨literal, hmemRest, hvalue⟩)
      simp [hpivot] at hnotPivot

/-- The positive long clause asserting that each pigeon occupies some hole. -/
@[book_ref "p16-bl-exer-php"]
def pigeonAxiom (n : Nat) (pigeon : Fin (n + 1)) : Clause (Fin (n + 1) × Fin n) :=
  (Finset.univ : Finset (Fin n)).image
    (fun hole => Literal.positive (pigeon, hole))

/-- A binary negative clause preventing one pigeon from occupying two distinct holes. -/
@[book_ref "p16-bl-exer-php"]
def atMostOneHoleClause {n : Nat} (pigeon : Fin (n + 1)) (left right : Fin n) :
    Clause (Fin (n + 1) × Fin n) :=
  insert (Literal.negative (pigeon, left)) {Literal.negative (pigeon, right)}

/-- A binary negative clause preventing two distinct pigeons from occupying one hole. -/
@[book_ref "p16-bl-exer-php"]
def atMostOnePigeonClause {n : Nat} (left right : Fin (n + 1)) (hole : Fin n) :
    Clause (Fin (n + 1) × Fin n) :=
  insert (Literal.negative (left, hole)) {Literal.negative (right, hole)}

/-- Satisfaction of the standard CNF for `n + 1` pigeons and `n` holes: one positive
pigeon axiom per pigeon, pairwise at-most-one-hole clauses per pigeon, and pairwise
at-most-one-pigeon clauses per hole. -/
@[book_ref "p16-bl-exer-php"]
def pigeonholeCNF {n : Nat} (assignment : (Fin (n + 1) × Fin n) → Bool) : Prop :=
  (∀ pigeon, satisfiesClause assignment (pigeonAxiom n pigeon)) ∧
  (∀ pigeon left right, left ≠ right →
    satisfiesClause assignment (atMostOneHoleClause pigeon left right)) ∧
  (∀ left right hole, left ≠ right →
    satisfiesClause assignment (atMostOnePigeonClause left right hole))

/-- The positive pigeon occupancy clause is satisfied exactly when it has an occupied hole. -/
@[book_ref "p16-bl-exer-php"]
theorem pigeonAxiom_satisfied_iff {n : Nat} (pigeon : Fin (n + 1))
    (assignment : (Fin (n + 1) × Fin n) → Bool) :
    satisfiesClause assignment (pigeonAxiom n pigeon) ↔
      ∃ hole, assignment (pigeon, hole) = true := by
  classical
  constructor
  · rintro ⟨literal, hmem, hvalue⟩
    rcases Finset.mem_image.mp hmem with ⟨hole, _, heq⟩
    subst literal
    exact ⟨hole, by simpa [literalValue] using hvalue⟩
  · rintro ⟨hole, hvalue⟩
    refine ⟨Literal.positive (pigeon, hole), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨hole, Finset.mem_univ _, rfl⟩
    · simpa [literalValue] using hvalue

/-- A negative pair clause is satisfied exactly when at least one of its variables is false. -/
@[book_ref "p16-bl-exer-php"]
theorem negativePairClause_satisfied_iff {Variable : Type*} [DecidableEq Variable]
    (assignment : Variable → Bool) (left right : Variable) :
    satisfiesClause assignment
      (insert (Literal.negative left) {Literal.negative right}) ↔
      assignment left = false ∨ assignment right = false := by
  simp [satisfiesClause, literalValue]

/-- The pigeonhole CNF has no satisfying Boolean assignment, by extracting an injection
from pigeons into holes and contradicting finite cardinality. This is the unsatisfiability
claim only; no Resolution width or size lower bound is asserted here. -/
@[book_ref "p16-bl-exer-php"]
theorem pigeonholeCNF_unsatisfiable (n : Nat) :
    ¬ ∃ assignment : (Fin (n + 1) × Fin n) → Bool, pigeonholeCNF assignment := by
  classical
  rintro ⟨assignment, hsat⟩
  have hoccupied : ∀ pigeon : Fin (n + 1), ∃ hole : Fin n,
      assignment (pigeon, hole) = true := by
    intro pigeon
    exact (pigeonAxiom_satisfied_iff pigeon assignment).mp (hsat.1 pigeon)
  let placement : Fin (n + 1) → Fin n := fun pigeon => Classical.choose (hoccupied pigeon)
  have hplaced : ∀ pigeon, assignment (pigeon, placement pigeon) = true := by
    intro pigeon
    exact Classical.choose_spec (hoccupied pigeon)
  have hinjective : Function.Injective placement := by
    intro left right hsame
    by_contra hne
    have hcollision :
        assignment (left, placement left) = false ∨ assignment (right, placement left) = false :=
      (negativePairClause_satisfied_iff assignment (left, placement left) (right, placement left)).mp
        (hsat.2.2 left right (placement left) hne)
    rcases hcollision with hleftFalse | hrightFalse
    · rw [hplaced left] at hleftFalse
      cases hleftFalse
    · have hrightTrue : assignment (right, placement left) = true := by
        rw [hsame]
        exact hplaced right
      rw [hrightTrue] at hrightFalse
      cases hrightFalse
  have hcard : Fintype.card (Fin (n + 1)) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective placement hinjective
  have hnat : n + 1 ≤ n := by simpa using hcard
  omega

/-! # Algebraic determinant and permanent -/

/-- The determinant of a square matrix over a field, using Mathlib's Leibniz determinant. -/
@[book_ref "p16-bl-sec-alg-proof"]
def algebraicDeterminant {K : Type*} [Field K] {n : Nat}
    (matrix : Matrix (Fin n) (Fin n) K) : K :=
  Matrix.det matrix

/-- The permanent of a square matrix over a field, defined as the permutation sum
`Σ_σ ∏_i A(i, σ(i))`; this is a definition only and asserts no complexity separation. -/
@[book_ref "p16-bl-sec-alg-proof"]
def algebraicPermanent {K : Type*} [Field K] {n : Nat}
    (matrix : Matrix (Fin n) (Fin n) K) : K :=
  ∑ permutation : Equiv.Perm (Fin n), ∏ i : Fin n, matrix i (permutation i)

end

end TheoreticalComputerScience.BarriersAndLowerBounds
