module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.AutomataAndFormalLanguages

universe u v w

variable {α : Type u} [Fintype α]

/-- A finite-alphabet deterministic automaton. Finiteness of the state space is
kept as a separate predicate so that transition identities can be stated without
unnecessary typeclass parameters. -/
@[book_ref "tcs-u1-def-dfa"]
structure DFA (α : Type u) [Fintype α] where
  State : Type u
  start : State
  transition : State → α → State
  accepting : State → Prop

namespace DFA

def runFrom (M : DFA α) (q : M.State) : List α → M.State
  | [] => q
  | a :: w => M.runFrom (M.transition q a) w

def run (M : DFA α) (w : List α) : M.State := M.runFrom M.start w

def accepts (M : DFA α) (w : List α) : Prop := M.accepting (M.run w)

theorem runFrom_nil (M : DFA α) (q : M.State) : M.runFrom q [] = q := by
  rfl

theorem runFrom_append (M : DFA α) (q : M.State) (u v : List α) :
    M.runFrom q (u ++ v) = M.runFrom (M.runFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simpa [runFrom] using ih (M.transition q a)

theorem run_append (M : DFA α) (u v : List α) :
    M.run (u ++ v) = M.runFrom (M.run u) v := by
  exact runFrom_append M M.start u v

theorem accepts_append (M : DFA α) (u v : List α) :
    M.accepts (u ++ v) = M.accepting (M.runFrom (M.run u) v) := by
  simp [accepts, run_append]

def Recognizes (M : DFA α) (L : List α → Prop) : Prop :=
  ∀ w, M.accepts w ↔ L w

def IsRegular (L : List α → Prop) : Prop :=
  ∃ M : DFA α, M.Recognizes L ∧ Finite M.State

def complement (M : DFA α) : DFA α where
  State := M.State
  start := M.start
  transition := M.transition
  accepting q := ¬ M.accepting q

def product (M N : DFA α) : DFA α where
  State := M.State × N.State
  start := (M.start, N.start)
  transition q a := (M.transition q.1 a, N.transition q.2 a)
  accepting q := M.accepting q.1 ∧ N.accepting q.2

def unionProduct (M N : DFA α) : DFA α where
  State := M.State × N.State
  start := (M.start, N.start)
  transition q a := (M.transition q.1 a, N.transition q.2 a)
  accepting q := M.accepting q.1 ∨ N.accepting q.2

theorem runFrom_product (M N : DFA α) (q : M.State) (r : N.State) (w : List α) :
    (M.product N).runFrom (q, r) w = (M.runFrom q w, N.runFrom r w) := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih => simpa [runFrom, product] using ih (M.transition q a) (N.transition r a)

theorem runFrom_unionProduct (M N : DFA α) (q : M.State) (r : N.State) (w : List α) :
    (M.unionProduct N).runFrom (q, r) w = (M.runFrom q w, N.runFrom r w) := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih => simpa [runFrom, unionProduct] using ih (M.transition q a) (N.transition r a)

end DFA

/-- Complement, union, and intersection preserve regularity. -/
@[book_ref "tcs-u1-prop-boolean-closure"]
theorem regular_boolean_closure {L₁ L₂ : List α → Prop}
    (h₁ : DFA.IsRegular L₁) (h₂ : DFA.IsRegular L₂) :
    DFA.IsRegular (fun w => ¬ L₁ w) ∧
      DFA.IsRegular (fun w => L₁ w ∨ L₂ w) ∧
      DFA.IsRegular (fun w => L₁ w ∧ L₂ w) := by
  rcases h₁ with ⟨M, hM, hMfinite⟩
  rcases h₂ with ⟨N, hN, hNfinite⟩
  have hComplement : DFA.IsRegular (fun w => ¬ L₁ w) := by
    refine ⟨M.complement, ?_, hMfinite⟩
    intro w
    change ¬ M.accepting ((M.complement).run w) ↔ ¬ L₁ w
    have hrunFrom (q : M.State) (v : List α) :
        (M.complement).runFrom q v = M.runFrom q v := by
      induction v generalizing q with
      | nil => rfl
      | cons a v ih => simpa [DFA.runFrom, DFA.complement] using ih (M.transition q a)
    rw [DFA.run]
    change ¬ M.accepting ((M.complement).runFrom M.start w) ↔ ¬ L₁ w
    rw [hrunFrom]
    exact not_congr (hM w)
  have hUnion : DFA.IsRegular (fun w => L₁ w ∨ L₂ w) := by
    classical
    letI : Finite M.State := hMfinite
    letI : Finite N.State := hNfinite
    letI : Fintype M.State := Fintype.ofFinite M.State
    letI : Fintype N.State := Fintype.ofFinite N.State
    refine ⟨M.unionProduct N, ?_, ?_⟩
    · intro w
      change (M.unionProduct N).accepting
        ((M.unionProduct N).runFrom (M.start, N.start) w) ↔ L₁ w ∨ L₂ w
      rw [DFA.runFrom_unionProduct]
      change (M.accepting (M.run w) ∨ N.accepting (N.run w)) ↔ _
      exact or_congr (hM w) (hN w)
    · exact Finite.of_fintype (M.State × N.State)
  have hInter : DFA.IsRegular (fun w => L₁ w ∧ L₂ w) := by
    classical
    letI : Finite M.State := hMfinite
    letI : Finite N.State := hNfinite
    letI : Fintype M.State := Fintype.ofFinite M.State
    letI : Fintype N.State := Fintype.ofFinite N.State
    refine ⟨M.product N, ?_, ?_⟩
    · intro w
      change (M.product N).accepting
        ((M.product N).runFrom (M.start, N.start) w) ↔ L₁ w ∧ L₂ w
      rw [DFA.runFrom_product]
      change (M.accepting (M.run w) ∧ N.accepting (N.run w)) ↔ _
      exact and_congr (hM w) (hN w)
    · exact Finite.of_fintype (M.State × N.State)
  exact ⟨hComplement, hUnion, hInter⟩

/-- Nondeterminism with optional epsilon transitions; `transition q none` is the
set of states reachable in one epsilon step. -/
@[book_ref "tcs-u1-def-nfa"]
structure NFA (α : Type u) [Fintype α] where
  State : Type u
  [stateFintype : Fintype State]
  [stateDecidableEq : DecidableEq State]
  start : State
  transition : State → Option α → Set State
  accepting : State → Prop

namespace NFA

def epsilonEdge (N : NFA α) (q r : N.State) : Prop := r ∈ N.transition q none

def epsilonReach (N : NFA α) (q r : N.State) : Prop :=
  Relation.ReflTransGen (N.epsilonEdge) q r

/-- A subset is represented by its Boolean characteristic function. -/
noncomputable def epsilonClosure (N : NFA α) (S : N.State → Bool) : N.State → Bool := by
  classical
  exact fun r => decide (∃ q, S q = true ∧ N.epsilonReach q r)

noncomputable def move (N : NFA α) (S : N.State → Bool) (a : α) : N.State → Bool := by
  classical
  exact fun r => decide (∃ q, S q = true ∧ r ∈ N.transition q (some a))

noncomputable def nextSubset (N : NFA α) (S : N.State → Bool) (a : α) : N.State → Bool :=
  N.epsilonClosure (N.move (N.epsilonClosure S) a)

noncomputable def runFrom (N : NFA α) (S : N.State → Bool) : List α → N.State → Bool
  | [] => S
  | a :: w => N.runFrom (N.nextSubset S a) w

noncomputable def run (N : NFA α) (w : List α) : N.State → Bool := by
  classical
  letI : DecidableEq N.State := N.stateDecidableEq
  exact N.runFrom (N.epsilonClosure (fun q => decide (q = N.start))) w

def accepts (N : NFA α) (w : List α) : Prop :=
  ∃ q, N.run w q = true ∧ N.accepting q

noncomputable def toDFA (N : NFA α) : DFA α := by
  classical
  letI : DecidableEq N.State := N.stateDecidableEq
  exact {
    State := N.State → Bool,
    start := N.epsilonClosure (fun q => decide (q = N.start)),
    transition := N.nextSubset,
    accepting := fun S => ∃ q, S q = true ∧ N.accepting q
  }

theorem toDFA_runFrom (N : NFA α) (S : N.State → Bool) (w : List α) :
    N.toDFA.runFrom S w = N.runFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
      simpa [DFA.runFrom, NFA.runFrom, NFA.toDFA] using ih (N.nextSubset S a)

theorem toDFA_run (N : NFA α) (w : List α) : N.toDFA.run w = N.run w := by
  classical
  letI : DecidableEq N.State := N.stateDecidableEq
  change N.toDFA.runFrom (N.epsilonClosure (fun q => decide (q = N.start))) w = _
  exact N.toDFA_runFrom (N.epsilonClosure (fun q => decide (q = N.start))) w

@[book_ref "tcs-u1-thm-subset-construction"]
theorem subset_state_count (N : NFA α) [Fintype N.State] [DecidableEq N.State] :
    Fintype.card (N.State → Bool) = 2 ^ Fintype.card N.State := by
  classical
  simp [Fintype.card_fun]

@[book_ref "tcs-u1-thm-subset-construction"]
theorem subset_construction (N : NFA α) (w : List α) :
    N.toDFA.accepts w ↔ N.accepts w := by
  change N.toDFA.accepting (N.toDFA.run w) ↔ N.accepts w
  rw [N.toDFA_run]
  rfl

theorem nfa_regular (N : NFA α) : DFA.IsRegular N.accepts := by
  classical
  letI : Fintype N.State := N.stateFintype
  letI : DecidableEq N.State := N.stateDecidableEq
  refine ⟨N.toDFA, ?_, Finite.of_fintype (N.State → Bool)⟩
  intro w
  exact N.subset_construction w

end NFA

def residual (L : List α → Prop) (w : List α) : Set (List α) :=
  {z | L (w ++ z)}

/-- Two prefixes are Nerode-equivalent when every continuation agrees on membership. -/
@[book_ref "tcs-u1-def-nerode"]
def NerodeEquivalent (L : List α → Prop) (x y : List α) : Prop :=
  ∀ z, L (x ++ z) ↔ L (y ++ z)

theorem nerode_iff_residual_eq (L : List α → Prop) (x y : List α) :
    NerodeEquivalent L x y ↔ residual L x = residual L y := by
  constructor
  · intro h
    ext z
    exact h z
  · intro h z
    have hz := congrArg (fun R : Set (List α) => z ∈ R) h
    simpa [residual] using hz

theorem nerode_right_invariant (L : List α → Prop) {x y : List α}
    (hxy : NerodeEquivalent L x y) (a : α) :
    NerodeEquivalent L (x ++ [a]) (y ++ [a]) := by
  intro z
  simpa [List.append_assoc] using hxy (a :: z)

namespace DFA

def rightLanguage (M : DFA α) (q : M.State) : Set (List α) :=
  {z | M.accepting (M.runFrom q z)}

theorem same_run_nerode (M : DFA α) {L : List α → Prop}
    (hM : M.Recognizes L) {x y : List α} (hxy : M.run x = M.run y) :
    NerodeEquivalent L x y := by
  intro z
  rw [← hM (x ++ z), ← hM (y ++ z)]
  rw [accepts_append, accepts_append, hxy]

theorem residual_eq_rightLanguage (M : DFA α) {L : List α → Prop}
    (hM : M.Recognizes L) (w : List α) :
    residual L w = M.rightLanguage (M.run w) := by
  ext z
  change L (w ++ z) ↔ M.accepting (M.runFrom (M.run w) z)
  rw [← hM (w ++ z), accepts_append]

end DFA

theorem regular_finite_nerodeIndex {L : List α → Prop} (hL : DFA.IsRegular L) :
    Set.Finite (Set.range (residual L)) := by
  rcases hL with ⟨M, hM, hMfinite⟩
  classical
  letI : Finite M.State := hMfinite
  letI : Fintype M.State := Fintype.ofFinite M.State
  have hright : Set.Finite (Set.range (DFA.rightLanguage M)) :=
    Set.finite_range (DFA.rightLanguage M)
  apply hright.subset
  rintro R ⟨w, rfl⟩
  exact ⟨M.run w, (DFA.residual_eq_rightLanguage M hM w).symm⟩

def NerodeState (L : List α → Prop) :=
  {R : Set (List α) // R ∈ Set.range (residual L)}

def residualStep (R : Set (List α)) (a : α) : Set (List α) :=
  {z | a :: z ∈ R}

theorem residualStep_residual (L : List α → Prop) (w : List α) (a : α) :
    residualStep (residual L w) a = residual L (w ++ [a]) := by
  ext z
  simp [residualStep, residual]

theorem residualStep_mem_range (L : List α → Prop) {R : Set (List α)}
    (hR : R ∈ Set.range (residual L)) (a : α) :
    residualStep R a ∈ Set.range (residual L) := by
  rcases hR with ⟨w, hw⟩
  refine ⟨w ++ [a], ?_⟩
  calc
    residual L (w ++ [a]) = residualStep (residual L w) a :=
      (residualStep_residual L w a).symm
    _ = residualStep R a := by rw [hw]

def residualState (L : List α → Prop) (w : List α) : NerodeState L :=
  ⟨residual L w, ⟨w, rfl⟩⟩

def nerodeDFA (L : List α → Prop) : DFA α where
  State := NerodeState L
  start := residualState L []
  transition R a := ⟨residualStep R.1 a, residualStep_mem_range L R.2 a⟩
  accepting R := [] ∈ R.1

theorem nerodeDFA_transition (L : List α → Prop) (w : List α) (a : α) :
    (nerodeDFA L).transition (residualState L w) a = residualState L (w ++ [a]) := by
  apply Subtype.ext
  exact residualStep_residual L w a

theorem nerodeDFA_runFrom (L : List α → Prop) (x y : List α) :
    (nerodeDFA L).runFrom (residualState L x) y = residualState L (x ++ y) := by
  induction y generalizing x with
  | nil =>
      change residualState L x = residualState L (x ++ [])
      rw [List.append_nil]
  | cons a y ih =>
      change (nerodeDFA L).runFrom
        ((nerodeDFA L).transition (residualState L x) a) y = residualState L (x ++ a :: y)
      rw [nerodeDFA_transition]
      simpa [List.append_assoc] using ih (x ++ [a])

theorem nerodeDFA_recognizes (L : List α → Prop) : (nerodeDFA L).Recognizes L := by
  intro w
  change (nerodeDFA L).accepting ((nerodeDFA L).run w) ↔ L w
  rw [DFA.run]
  change (nerodeDFA L).accepting ((nerodeDFA L).runFrom (residualState L []) w) ↔ L w
  rw [nerodeDFA_runFrom]
  change [] ∈ residual L w ↔ L w
  simp [residual]

theorem nerodeState_finite {L : List α → Prop}
    (hIndex : Set.Finite (Set.range (residual L))) : Finite (NerodeState L) := by
  classical
  letI : Fintype (NerodeState L) := hIndex.fintype
  exact Finite.of_fintype (NerodeState L)

noncomputable def nerodeRepresentative (L : List α → Prop) (R : NerodeState L) : List α :=
  Classical.choose R.2

theorem nerodeRepresentative_spec (L : List α → Prop) (R : NerodeState L) :
    residual L (nerodeRepresentative L R) = R.1 :=
  Classical.choose_spec R.2

@[book_ref "tcs-u1-thm-myhill-nerode"]
theorem nerode_index_le_states {L : List α → Prop} (M : DFA α) [Fintype M.State]
    (hM : M.Recognizes L) [Fintype (NerodeState L)] :
    Fintype.card (NerodeState L) ≤ Fintype.card M.State := by
  classical
  let f : NerodeState L → M.State := fun R => M.run (nerodeRepresentative L R)
  have hf : Function.Injective f := by
    intro R S hRS
    apply Subtype.ext
    calc
      R.1 = residual L (nerodeRepresentative L R) := (nerodeRepresentative_spec L R).symm
      _ = residual L (nerodeRepresentative L S) :=
        (nerode_iff_residual_eq L _ _).mp (M.same_run_nerode hM hRS)
      _ = S.1 := nerodeRepresentative_spec L S
  exact Fintype.card_le_of_injective f hf

@[book_ref "tcs-u1-thm-myhill-nerode"]
theorem myhill_nerode (L : List α → Prop) :
    DFA.IsRegular L ↔ Set.Finite (Set.range (residual L)) := by
  constructor
  · exact regular_finite_nerodeIndex
  · intro hIndex
    exact ⟨nerodeDFA L, nerodeDFA_recognizes L, nerodeState_finite hIndex⟩


/-- Concatenation of `n` copies of a word. -/
def repeatWord (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => repeatWord w n ++ w

theorem runFrom_repeatWord (M : DFA α) (q : M.State) (y : List α)
    (hloop : M.runFrom q y = q) (n : Nat) :
    M.runFrom q (repeatWord y n) = q := by
  induction n with
  | zero => simp [repeatWord, DFA.runFrom]
  | succ n ih => rw [repeatWord, DFA.runFrom_append, ih, hloop]

theorem repeated_prefix_run_state (M : DFA α) [Fintype M.State] (w : List α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card M.State ∧
      M.run (w.take i) = M.run (w.take j) := by
  let p := Fintype.card M.State
  let f : Fin (p + 1) → M.State := fun i => M.run (w.take i.val)
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    have hbad : p + 1 ≤ p := by simpa [p] using hcard
    omega
  have hpair : ∃ i j : Fin (p + 1), i ≠ j ∧ f i = f j := by
    by_contra h
    apply hnot
    intro i j hEq
    by_contra hne
    exact h ⟨i, j, hne, hEq⟩
  rcases hpair with ⟨i, j, hij, hEq⟩
  have hval : i.val ≠ j.val := by
    intro hval
    apply hij
    exact Fin.ext hval
  rcases lt_or_gt_of_ne hval with hij' | hji'
  · refine ⟨i.val, j.val, hij', ?_, ?_⟩
    · have := j.isLt
      omega
    · simpa [f] using hEq
  · refine ⟨j.val, i.val, hji', ?_, ?_⟩
    · have := i.isLt
      omega
    · simpa [f] using hEq.symm

theorem dfa_pumping_decomposition (M : DFA α) [Fintype M.State] (w : List α)
    (hw : Fintype.card M.State ≤ w.length) (hacc : M.accepts w) :
    ∃ x y z, w = x ++ y ++ z ∧ (x ++ y).length ≤ Fintype.card M.State ∧
      1 ≤ y.length ∧ ∀ n, M.accepts (x ++ repeatWord y n ++ z) := by
  obtain ⟨i, j, hij, hjp, hrun⟩ := repeated_prefix_run_state M w
  let x := w.take i
  let y := (w.take j).drop i
  let z := w.drop j
  have hij' : i ≤ j := Nat.le_of_lt hij
  have hjw : j ≤ w.length := le_trans hjp hw
  have hxy : x ++ y = w.take j := by
    dsimp [x, y]
    simpa [List.take_take, min_eq_left hij'] using List.take_append_drop i (w.take j)
  have hdecomp : w = x ++ y ++ z := by
    calc
      w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
      _ = (x ++ y) ++ z := by rw [hxy]
  have hxylen : (x ++ y).length = j := by
    rw [hxy]
    simp [List.length_take, min_eq_left hjw]
  have hylen : y.length = j - i := by
    simp [y, List.length_take, List.length_drop, min_eq_left hjw]
  have hloop : M.runFrom (M.run x) y = M.run x := by
    calc
      M.runFrom (M.run x) y = M.run (x ++ y) := (M.run_append x y).symm
      _ = M.run (w.take j) := by rw [hxy]
      _ = M.run (w.take i) := hrun.symm
      _ = M.run x := rfl
  have hprefix (n : Nat) : M.run (x ++ repeatWord y n) = M.run (x ++ y) := by
    calc
      M.run (x ++ repeatWord y n) = M.runFrom (M.run x) (repeatWord y n) := M.run_append x _
      _ = M.run x := runFrom_repeatWord M (M.run x) y hloop n
      _ = M.runFrom (M.run x) y := hloop.symm
      _ = M.run (x ++ y) := (M.run_append x y).symm
  refine ⟨x, y, z, hdecomp, ?_, ?_, ?_⟩
  · rw [hxylen]
    exact hjp
  · rw [hylen]
    omega
  · intro n
    have hrunPump : M.run (x ++ repeatWord y n ++ z) = M.run w := by
      calc
        M.run ((x ++ repeatWord y n) ++ z) = M.runFrom (M.run (x ++ repeatWord y n)) z :=
          M.run_append (x ++ repeatWord y n) z
        _ = M.runFrom (M.run (x ++ y)) z := by rw [hprefix n]
        _ = M.run ((x ++ y) ++ z) := (M.run_append (x ++ y) z).symm
        _ = M.run w := by rw [hdecomp]
    change M.accepting (M.run (x ++ repeatWord y n ++ z))
    rw [hrunPump]
    exact hacc

@[book_ref "tcs-u1-cor-pumping"]
theorem regular_pumping_lemma {L : List α → Prop} (hL : DFA.IsRegular L) :
    ∃ p : Nat, 1 ≤ p ∧ ∀ w, L w → p ≤ w.length →
      ∃ x y z, w = x ++ y ++ z ∧ (x ++ y).length ≤ p ∧ 1 ≤ y.length ∧
        ∀ n, L (x ++ repeatWord y n ++ z) := by
  rcases hL with ⟨M, hM, hMfinite⟩
  letI : Finite M.State := hMfinite
  letI : Fintype M.State := Fintype.ofFinite M.State
  have hp : 1 ≤ Fintype.card M.State := by
    have hpos : 0 < Fintype.card M.State := Fintype.card_pos_iff.mpr ⟨M.start⟩
    omega
  refine ⟨Fintype.card M.State, hp, ?_⟩
  intro w hw hwlen
  have hacc : M.accepts w := (hM w).2 hw
  obtain ⟨x, y, z, hdecomp, hxylen, hylen, hpump⟩ :=
    dfa_pumping_decomposition M w hwlen hacc
  refine ⟨x, y, z, hdecomp, hxylen, hylen, ?_⟩
  intro n
  exact (hM _).1 (hpump n)

inductive GrammarSymbol (V : Type v) (α : Type u) where
  | variable : V → GrammarSymbol V α
  | terminal : α → GrammarSymbol V α

/-- A CFG has finite variables and a finite set of productions; variables and terminals
are disjoint by their `GrammarSymbol` constructors. -/
@[book_ref "tcs-u1-def-cfg"]
structure CFG (α : Type u) [Fintype α] where
  Variable : Type v
  [variableFintype : Fintype Variable]
  start : Variable
  productions : Set (Variable × List (GrammarSymbol Variable α))
  finiteProductions : Set.Finite productions

namespace CFG

def rewriteOne (G : CFG α) (u w : List (GrammarSymbol G.Variable α)) : Prop :=
  ∃ (left right : List (GrammarSymbol G.Variable α)) (A : G.Variable)
    (rhs : List (GrammarSymbol G.Variable α)),
    u = left ++ [GrammarSymbol.variable A] ++ right ∧
    (A, rhs) ∈ G.productions ∧ w = left ++ rhs ++ right

def derives (G : CFG α) (u w : List (GrammarSymbol G.Variable α)) : Prop :=
  Relation.ReflTransGen G.rewriteOne u w

def generates (G : CFG α) (w : List α) : Prop :=
  G.derives [GrammarSymbol.variable G.start] (w.map GrammarSymbol.terminal)

end CFG

def IsContextFree (L : List α → Prop) : Prop :=
  ∃ G : CFG.{u, v} α, ∀ w, G.generates w ↔ L w

def zeroOneLanguage (zero one : α) : List α → Prop :=
  fun w => ∃ n, w = List.replicate n zero ++ List.replicate n one

def occurrenceCount (needle : α) [DecidableEq α] : List α → Nat
  | [] => 0
  | symbol :: w => (if symbol = needle then 1 else 0) + occurrenceCount needle w

theorem occurrenceCount_append (needle : α) [DecidableEq α] (u v : List α) :
    occurrenceCount needle (u ++ v) = occurrenceCount needle u + occurrenceCount needle v := by
  induction u with
  | nil => simp [occurrenceCount]
  | cons symbol u ih => simp [occurrenceCount, ih, Nat.add_assoc]

theorem occurrenceCount_replicate_self (a : α) [DecidableEq α] (n : Nat) :
    occurrenceCount a (List.replicate n a) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate, occurrenceCount, ih]
      omega

theorem occurrenceCount_replicate_ne (needle symbol : α) [DecidableEq α]
    (h : needle ≠ symbol) (n : Nat) :
    occurrenceCount needle (List.replicate n symbol) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, occurrenceCount, ih, h.symm]

theorem zeroOne_blocks_unequal_not_mem (zero one : α) [DecidableEq α]
    (h01 : zero ≠ one) {m n : Nat} (hmn : m ≠ n) :
    ¬ zeroOneLanguage zero one (List.replicate m zero ++ List.replicate n one) := by
  rintro ⟨k, hk⟩
  have hzero := congrArg (occurrenceCount zero) hk
  have hone := congrArg (occurrenceCount one) hk
  have hm : m = k := by
    simpa [occurrenceCount_append, occurrenceCount_replicate_self,
      occurrenceCount_replicate_ne, h01] using hzero
  have hn : n = k := by
    simpa [occurrenceCount_append, occurrenceCount_replicate_self,
      occurrenceCount_replicate_ne, h01.symm] using hone
  omega

theorem zeroOne_prefixes_not_nerode (zero one : α) [DecidableEq α]
    (h01 : zero ≠ one) {m n : Nat} (hmn : m ≠ n) :
    ¬ NerodeEquivalent (zeroOneLanguage zero one) (List.replicate m zero)
      (List.replicate n zero) := by
  intro hrel
  have hmember : zeroOneLanguage zero one
      (List.replicate m zero ++ List.replicate m one) := ⟨m, rfl⟩
  have hnonmember := zeroOne_blocks_unequal_not_mem zero one h01 (Ne.symm hmn)
  exact hnonmember ((hrel (List.replicate m one)).mp hmember)

@[book_ref "tcs-u1-ex-nonregular"]
theorem zeroOne_not_regular (zero one : α) (h01 : zero ≠ one) :
    ¬ DFA.IsRegular (zeroOneLanguage zero one) := by
  classical
  letI : DecidableEq α := Classical.decEq α
  rintro ⟨M, hM, hFinite⟩
  letI : Finite M.State := hFinite
  letI : Fintype M.State := Fintype.ofFinite M.State
  let p := Fintype.card M.State
  let f : Fin (p + 1) → M.State := fun i => M.run (List.replicate i.val zero)
  have hf : Function.Injective f := by
    intro i j hstates
    by_contra heq
    have hval : i.val ≠ j.val := by
      intro hv
      apply heq
      exact Fin.ext hv
    exact zeroOne_prefixes_not_nerode zero one h01 hval
      (DFA.same_run_nerode M hM hstates)
  have hcard := Fintype.card_le_of_injective f hf
  have hbad : p + 1 ≤ p := by simpa [p] using hcard
  omega
end TheoreticalComputerScience.AutomataAndFormalLanguages
