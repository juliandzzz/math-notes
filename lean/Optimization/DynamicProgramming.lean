module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace Optimization.DynamicProgramming

/-! # Dynamic programming

The deterministic finite-horizon Bellman recursion and greedy-policy optimality are proved for the policy-based model under finite-value hypotheses; finite-state stochastic Bellman recursion and the sup-norm contraction fixed-point lemma are also formalized. Convexity is proved both for graph partial minimization and for every stage value of an existing finite-horizon policy problem equipped with subtype real-state coordinates, ambient action coordinates, a feasible-graph correspondence, affine transitions, jointly convex stage costs, a convex terminal cost, and finite values.
-/

/-- A finite-horizon deterministic control problem with state and action spaces that may vary by stage. The feasible-action predicate describes `U_k(x)`; every such set is required to be nonempty. -/
@[book_ref "oc-u7-def-control-problem"]
structure FiniteHorizonControlProblem where
  N : ℕ
  horizon_positive : 1 ≤ N
  State : Fin (N + 1) → Type
  state_nonempty : ∀ k, Nonempty (State k)
  Action : (k : Fin N) → State k.castSucc → Type
  feasible : ∀ (k : Fin N) (x : State k.castSucc), Action k x → Prop
  feasible_nonempty : ∀ (k : Fin N) (x : State k.castSucc), Nonempty {u : Action k x // feasible k x u}
  transition : ∀ (k : Fin N) (x : State k.castSucc), Action k x → State k.succ
  stageCost : ∀ (k : Fin N) (x : State k.castSucc), Action k x → ℝ
  terminalCost : State (Fin.last N) → ℝ

namespace FiniteHorizonControlProblem

/-- A policy is an admissible control sequence ending at the terminal stage. -/
@[book_ref "oc-u7-def-control-problem"]
inductive AdmissiblePolicy (P : FiniteHorizonControlProblem) : (k : Fin (P.N + 1)) → P.State k → Type where
  | terminal (x : P.State (Fin.last P.N)) : AdmissiblePolicy P (Fin.last P.N) x
  | step (k : Fin P.N) (x : P.State k.castSucc) (u : P.Action k x) (hu : P.feasible k x u)
      (tail : AdmissiblePolicy P k.succ (P.transition k x u)) : AdmissiblePolicy P k.castSucc x

/-- The total cost of an admissible policy, including the terminal cost. -/
@[book_ref "oc-u7-def-control-problem"]
def totalCost (P : FiniteHorizonControlProblem) {k : Fin (P.N + 1)} {x : P.State k}
    (π : AdmissiblePolicy P k x) : ℝ :=
  match π with
  | .terminal x => P.terminalCost x
  | .step k x u _ tail => P.stageCost k x u + totalCost P tail

/-- The set of total costs of policies starting at stage `k` and state `x`. -/
def policyCosts (P : FiniteHorizonControlProblem) (k : Fin (P.N + 1)) (x : P.State k) : Set ℝ :=
  {c | ∃ π : AdmissiblePolicy P k x, totalCost P π = c}

/-- A value `v` is the cost-to-go exactly when it is the greatest lower bound of policy costs; this relational formulation does not assume a finite real infimum exists. -/
@[book_ref "oc-u7-def-value-function"]
def IsCostToGoValue (P : FiniteHorizonControlProblem) (k : Fin (P.N + 1)) (x : P.State k) (v : ℝ) : Prop :=
  IsGLB (P.policyCosts k x) v

/-- The hypothesis that every cost-to-go is a finite real infimum. -/
def HasFiniteValues (P : FiniteHorizonControlProblem) : Prop :=
  ∀ (k : Fin (P.N + 1)) (x : P.State k), (policyCosts P k x).Nonempty ∧ BddBelow (policyCosts P k x)

/-- Under finite-value hypotheses, this function evaluates the infimum of policy costs. -/
noncomputable def value (P : FiniteHorizonControlProblem) (_hP : P.HasFiniteValues)
    (k : Fin (P.N + 1)) (x : P.State k) : ℝ :=
  sInf (P.policyCosts k x)

end FiniteHorizonControlProblem
namespace FiniteHorizonControlProblem

/-- Continuation-aware action values for the finite-horizon deterministic model. -/
noncomputable def bellmanActionValues (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    (k : Fin P.N) (x : P.State k.castSucc) : Set ℝ :=
  {r | ∃ (u : P.Action k x) (hu : P.feasible k x u),
    r = P.stageCost k x u + P.value hP k.succ (P.transition k x u)}

theorem value_le_policyCost (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    {i : Fin (P.N + 1)} {x : P.State i} (π : AdmissiblePolicy P i x) :
    P.value hP i x ≤ P.totalCost π := by
  change sInf (P.policyCosts i x) ≤ P.totalCost π
  exact csInf_le (hP i x).2 ⟨π, rfl⟩

theorem value_le_bellmanActionValue (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    (k : Fin P.N) (x : P.State k.castSucc) (u : P.Action k x) (hu : P.feasible k x u) :
    P.value hP k.castSucc x ≤ P.stageCost k x u + P.value hP k.succ (P.transition k x u) := by
  have htailLower :
      P.value hP k.castSucc x - P.stageCost k x u ≤ P.value hP k.succ (P.transition k x u) := by
    change P.value hP k.castSucc x - P.stageCost k x u ≤
      sInf (P.policyCosts k.succ (P.transition k x u))
    apply le_csInf (hP k.succ (P.transition k x u)).1
    intro c hc
    rcases hc with ⟨π, hπ⟩
    have hstart : P.value hP k.castSucc x ≤
        P.stageCost k x u + P.totalCost π := by
      change sInf (P.policyCosts k.castSucc x) ≤ _
      apply csInf_le (hP k.castSucc x).2
      exact ⟨.step k x u hu π, by simp [totalCost]⟩
    have hstart' : P.value hP k.castSucc x ≤ P.stageCost k x u + c := by
      simpa [hπ] using hstart
    linarith
  linarith

theorem bellmanActionValues_nonempty (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    (k : Fin P.N) (x : P.State k.castSucc) : (P.bellmanActionValues hP k x).Nonempty := by
  rcases P.feasible_nonempty k x with ⟨u⟩
  exact ⟨_, ⟨u.1, u.2, rfl⟩⟩

theorem bellmanActionValues_bddBelow (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    (k : Fin P.N) (x : P.State k.castSucc) : BddBelow (P.bellmanActionValues hP k x) := by
  refine ⟨P.value hP k.castSucc x, ?_⟩
  intro r hr
  rcases hr with ⟨u, hu, rfl⟩
  exact P.value_le_bellmanActionValue hP k x u hu

noncomputable def bellmanRHS (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    (i : Fin (P.N + 1)) (x : P.State i) : ℝ :=
  Fin.lastCases (fun x => P.value hP (Fin.last P.N) x)
    (fun k x => sInf (P.bellmanActionValues hP k x)) i x

theorem bellmanRHS_le_policyCost (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues) :
    ∀ (i : Fin (P.N + 1)) (x : P.State i) (π : AdmissiblePolicy P i x),
      P.bellmanRHS hP i x ≤ P.totalCost π := by
  intro i x π
  induction π with
  | terminal x =>
      simpa [bellmanRHS] using P.value_le_policyCost hP (.terminal x)
  | step k x u hu tail ih =>
      have hcalc : sInf (P.bellmanActionValues hP k x) ≤
          P.stageCost k x u + P.totalCost tail := by
        calc
          sInf (P.bellmanActionValues hP k x) ≤
              P.stageCost k x u + P.value hP k.succ (P.transition k x u) :=
            csInf_le (P.bellmanActionValues_bddBelow hP k x) ⟨u, hu, rfl⟩
          _ ≤ P.stageCost k x u + P.totalCost tail :=
            by linarith [P.value_le_policyCost hP tail]
      simpa [bellmanRHS, totalCost] using hcalc
theorem terminalCost_le_policyCost (P : FiniteHorizonControlProblem) :
    ∀ {i : Fin (P.N + 1)} {x : P.State i} (π : AdmissiblePolicy P i x),
      (hi : i = Fin.last P.N) → P.terminalCost (hi ▸ x) ≤ P.totalCost π := by
  intro i x π hi
  induction π with
  | terminal x =>
      cases hi
      simp [totalCost]
  | step k x u hu tail ih =>
      exact (Fin.castSucc_ne_last k hi).elim

theorem value_terminal (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    (x : P.State (Fin.last P.N)) : P.value hP (Fin.last P.N) x = P.terminalCost x := by
  apply le_antisymm
  · exact P.value_le_policyCost hP (.terminal x)
  · change P.terminalCost x ≤ sInf (P.policyCosts (Fin.last P.N) x)
    apply le_csInf (hP (Fin.last P.N) x).1
    intro c hc
    rcases hc with ⟨π, hπ⟩
    have hcost := P.terminalCost_le_policyCost π rfl
    simpa [hπ] using hcost

def IsBellmanGreedy (P : FiniteHorizonControlProblem) (hP : P.HasFiniteValues)
    {i : Fin (P.N + 1)} {x : P.State i} (π : AdmissiblePolicy P i x) : Prop :=
  match π with
  | .terminal _ => True
  | .step k x u _ tail =>
      P.value hP k.castSucc x = P.stageCost k x u + P.value hP k.succ (P.transition k x u) ∧
        P.IsBellmanGreedy hP tail

theorem bellman_greedy_policy_optimal (P : FiniteHorizonControlProblem)
    (hP : P.HasFiniteValues) :
    ∀ {i : Fin (P.N + 1)} {x : P.State i} (π : AdmissiblePolicy P i x),
      P.IsBellmanGreedy hP π → P.totalCost π = P.value hP i x := by
  intro i x π
  induction π with
  | terminal x =>
      intro _
      simpa [totalCost] using (P.value_terminal hP x).symm
  | step k x u hu tail ih =>
      rintro ⟨hfirst, htail⟩
      simp only [totalCost]
      rw [ih htail]
      exact hfirst.symm


end FiniteHorizonControlProblem
/-- Bellman recursion holds for exact finite cost-to-go values, and every admissible policy
whose actions minimize along its realized states is optimal. -/
@[book_ref "oc-u7-thm-bellman"]
theorem bellman_recursion_and_greedy_optimality (P : FiniteHorizonControlProblem)
    (hP : P.HasFiniteValues) :
    (∀ (k : Fin P.N) (x : P.State k.castSucc),
      P.value hP k.castSucc x = sInf (P.bellmanActionValues hP k x)) ∧
    (∀ {i : Fin (P.N + 1)} {x : P.State i} (π : P.AdmissiblePolicy i x),
      P.IsBellmanGreedy hP π → P.totalCost π = P.value hP i x) := by
  constructor
  · intro k x
    apply le_antisymm
    · apply le_csInf (P.bellmanActionValues_nonempty hP k x)
      intro r hr
      rcases hr with ⟨u, hu, rfl⟩
      exact P.value_le_bellmanActionValue hP k x u hu
    · apply le_csInf (hP k.castSucc x).1
      intro c hc
      rcases hc with ⟨π, hπ⟩
      have hcost := P.bellmanRHS_le_policyCost hP k.castSucc x π
      have hcost' : sInf (P.bellmanActionValues hP k x) ≤ P.totalCost π := by
        simpa [FiniteHorizonControlProblem.bellmanRHS] using hcost
      simpa [hπ] using hcost'
  · exact P.bellman_greedy_policy_optimal hP

/-- The two-stage route example: continuation-aware choice costs `4`, while the myopic choice costs `7`. -/
@[book_ref "oc-u7-ex-two-stage"]
theorem two_stage_route_values :
    min (1 + 6 : ℝ) (3 + 1) = 4 ∧ 1 + 6 = 7 ∧ 3 + 1 = 4 := by
  norm_num

/-- Stage-one actions allowed by the remaining budget in the Markov-failure example. -/
def markovFailureTailActions (budget : Fin 2) : Finset (Fin 2) :=
  if budget = 0 then {0} else {0, 1}

/-- The stage-one cost in the Markov-failure example. -/
def markovFailureTailCost (u : Fin 2) : ℝ := if u = 0 then 0 else -2

/-- At physical state `1`, the optimal continuation cost depends on remaining budget. -/
noncomputable def markovFailureContinuation (budget : Fin 2) : ℝ :=
  (markovFailureTailActions budget).inf' (by
    by_cases h : budget = 0 <;> simp [markovFailureTailActions, h]) markovFailureTailCost

/-- The first-stage costs and budget updates from the example. -/
noncomputable def markovFailureFirstCost (u : Fin 2) : ℝ := if u = 0 then 0 else -1 / 2
def markovFailureRemainingBudget (u : Fin 2) : Fin 2 := if u = 0 then 1 else 0

/-- The budget-augmented state restores a well-defined continuation value and yields total value `-2`. -/
@[book_ref "oc-u7-ex-markov-failure"]
theorem markov_failure_values :
    markovFailureContinuation 0 = 0 ∧ markovFailureContinuation 1 = -2 ∧
      min (markovFailureFirstCost 0 + markovFailureContinuation (markovFailureRemainingBudget 0))
        (markovFailureFirstCost 1 + markovFailureContinuation (markovFailureRemainingBudget 1)) = -2 := by
  norm_num [markovFailureContinuation, markovFailureTailActions, markovFailureTailCost,
    markovFailureFirstCost, markovFailureRemainingBudget]

/-- A finite-horizon MDP with finite state and action sets represented by finite `Fin` types. -/
@[book_ref "oc-u7-def-mdp"]
structure FiniteHorizonMDP where
  N : ℕ
  stateCard : Fin (N + 1) → ℕ
  state_nonempty : ∀ k, 0 < stateCard k
  actionCard : (k : Fin N) → Fin (stateCard k.castSucc) → ℕ
  action_nonempty : ∀ (k : Fin N) (x : Fin (stateCard k.castSucc)), 0 < actionCard k x
  transitionProbability : ∀ (k : Fin N) (x : Fin (stateCard k.castSucc)) (_u : Fin (actionCard k x)), Fin (stateCard k.succ) → ℝ
  probability_nonnegative : ∀ k x u y, 0 ≤ transitionProbability k x u y
  probability_sum_one : ∀ (k : Fin N) (x : Fin (stateCard k.castSucc)) (u : Fin (actionCard k x)),
    ∑ y : Fin (stateCard k.succ), transitionProbability k x u y = 1
  expectedStageCost : ∀ (k : Fin N) (x : Fin (stateCard k.castSucc)), Fin (actionCard k x) → ℝ
  terminalCost : Fin (stateCard (Fin.last N)) → ℝ

namespace FiniteHorizonMDP

/-- A Markov policy selects an admissible action at each stage and state. -/
@[book_ref "oc-u7-def-mdp"]
def MarkovPolicy (P : FiniteHorizonMDP) :=
  ∀ (k : Fin P.N) (x : Fin (P.stateCard k.castSucc)), Fin (P.actionCard k x)

theorem actionFinset_nonempty (P : FiniteHorizonMDP) (k : Fin P.N)
    (x : Fin (P.stateCard k.castSucc)) :
    (Finset.univ : Finset (Fin (P.actionCard k x))).Nonempty := by
  exact ⟨⟨0, P.action_nonempty k x⟩, Finset.mem_univ _⟩

def qValue (P : FiniteHorizonMDP) (k : Fin P.N)
    (x : Fin (P.stateCard k.castSucc)) (V : Fin (P.stateCard k.succ) → ℝ)
    (u : Fin (P.actionCard k x)) : ℝ :=
  P.expectedStageCost k x u +
    ∑ y : Fin (P.stateCard k.succ), P.transitionProbability k x u y * V y

noncomputable def qMin (P : FiniteHorizonMDP) (k : Fin P.N)
    (x : Fin (P.stateCard k.castSucc)) (V : Fin (P.stateCard k.succ) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (P.actionCard k x))).inf' (P.actionFinset_nonempty k x)
    (P.qValue k x V)

noncomputable def optimalValue (P : FiniteHorizonMDP) :
    (i : Fin (P.N + 1)) → Fin (P.stateCard i) → ℝ
  | i, x => by
      classical
      by_cases hi : i = Fin.last P.N
      · exact P.terminalCost (hi ▸ x)
      · let k : Fin P.N := i.castPred hi
        let x' : Fin (P.stateCard k.castSucc) := (Fin.castSucc_castPred i hi).symm ▸ x
        exact P.qMin k x' (fun y => P.optimalValue k.succ y)
termination_by i => P.N - i.val
decreasing_by
  all_goals
    have hiVal : i.val < P.N := by
      by_contra h
      have hv : i.val = P.N := by omega
      apply hi
      ext
      exact hv
    simp_wf
    omega

noncomputable def policyValue (P : FiniteHorizonMDP) (π : P.MarkovPolicy) :
    (i : Fin (P.N + 1)) → Fin (P.stateCard i) → ℝ
  | i, x => by
      classical
      by_cases hi : i = Fin.last P.N
      · exact P.terminalCost (hi ▸ x)
      · let k : Fin P.N := i.castPred hi
        let x' : Fin (P.stateCard k.castSucc) := (Fin.castSucc_castPred i hi).symm ▸ x
        exact P.expectedStageCost k x' (π k x') +
          ∑ y : Fin (P.stateCard k.succ),
            P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y
termination_by i => P.N - i.val
decreasing_by
  all_goals
    have hiVal : i.val < P.N := by
      by_contra h
      have hv : i.val = P.N := by omega
      apply hi
      ext
      exact hv
    simp_wf
    omega
noncomputable def optimalPolicy (P : FiniteHorizonMDP) : P.MarkovPolicy :=
  fun k x =>
    Classical.choose (Finset.exists_mem_eq_inf' (P.actionFinset_nonempty k x)
      (fun u => P.qValue k x (fun y => P.optimalValue k.succ y) u))

theorem optimalPolicy_qValue (P : FiniteHorizonMDP) (k : Fin P.N)
    (x : Fin (P.stateCard k.castSucc)) :
    P.qValue k x (fun y => P.optimalValue k.succ y) (P.optimalPolicy k x) =
      P.qMin k x (fun y => P.optimalValue k.succ y) := by
  classical
  dsimp [optimalPolicy, qMin]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' (P.actionFinset_nonempty k x)
    (fun u => P.qValue k x (fun y => P.optimalValue k.succ y) u))).2.symm
theorem qMin_le_qValue (P : FiniteHorizonMDP) (k : Fin P.N)
    (x : Fin (P.stateCard k.castSucc)) (V : Fin (P.stateCard k.succ) → ℝ)
    (u : Fin (P.actionCard k x)) : P.qMin k x V ≤ P.qValue k x V u := by
  dsimp [qMin]
  exact Finset.inf'_le _ (Finset.mem_univ _)

theorem optimalValue_terminal (P : FiniteHorizonMDP)
    (x : Fin (P.stateCard (Fin.last P.N))) :
    P.optimalValue (Fin.last P.N) x = P.terminalCost x := by
  simp [optimalValue]

theorem optimalValue_castSucc (P : FiniteHorizonMDP) (k : Fin P.N)
    (x : Fin (P.stateCard k.castSucc)) :
    P.optimalValue k.castSucc x = P.qMin k x (fun y => P.optimalValue k.succ y) := by
  conv_lhs => rw [optimalValue.eq_1]
  simp only [dif_neg (Fin.castSucc_ne_last k), Fin.castPred_castSucc, Fin.castSucc_castPred]

theorem policyValue_terminal (P : FiniteHorizonMDP) (π : P.MarkovPolicy)
    (x : Fin (P.stateCard (Fin.last P.N))) :
    P.policyValue π (Fin.last P.N) x = P.terminalCost x := by
  simp [policyValue]

theorem policyValue_castSucc (P : FiniteHorizonMDP) (π : P.MarkovPolicy)
    (k : Fin P.N) (x : Fin (P.stateCard k.castSucc)) :
    P.policyValue π k.castSucc x =
      P.expectedStageCost k x (π k x) +
        ∑ y : Fin (P.stateCard k.succ),
          P.transitionProbability k x (π k x) y * P.policyValue π k.succ y := by
  conv_lhs => rw [policyValue.eq_1]
  simp only [dif_neg (Fin.castSucc_ne_last k), Fin.castPred_castSucc, Fin.castSucc_castPred]
  rfl
def IsBellmanMinimizingPolicy (P : FiniteHorizonMDP) (π : P.MarkovPolicy) : Prop :=
  ∀ (k : Fin P.N) (x : Fin (P.stateCard k.castSucc)),
    P.qValue k x (fun y => P.optimalValue k.succ y) (π k x) =
      P.qMin k x (fun y => P.optimalValue k.succ y)

theorem minimizingPolicy_value_eq_optimalValue (P : FiniteHorizonMDP)
    (π : P.MarkovPolicy) (hπ : P.IsBellmanMinimizingPolicy π) :
    ∀ (i : Fin (P.N + 1)) (x : Fin (P.stateCard i)),
      P.policyValue π i x = P.optimalValue i x := by
  have hmain : ∀ n, ∀ (i : Fin (P.N + 1)) (x : Fin (P.stateCard i)),
      P.N - i.val = n → P.policyValue π i x = P.optimalValue i x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i x hn
        by_cases hi : i = Fin.last P.N
        · cases hi
          rw [P.policyValue_terminal, P.optimalValue_terminal]
        · let k : Fin P.N := i.castPred hi
          let x' : Fin (P.stateCard k.castSucc) := (Fin.castSucc_castPred i hi).symm ▸ x
          have hlt : P.N - k.succ.val < n := by
            have hkval : k.val = i.val := by simp [k]
            have hsuccval : k.succ.val = i.val + 1 := by simp [k, hkval]
            rw [← hn]
            omega
          have htail : ∀ y : Fin (P.stateCard k.succ),
              P.policyValue π k.succ y = P.optimalValue k.succ y := by
            intro y
            exact ih (P.N - k.succ.val) hlt k.succ y rfl
          have hpolicyRec : P.policyValue π i x =
              P.expectedStageCost k x' (π k x') +
                ∑ y : Fin (P.stateCard k.succ),
                  P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y := by
            conv_lhs => rw [policyValue.eq_1]
            simp only [dif_neg hi, Fin.castSucc_castPred]
            dsimp [k, x']
          have hoptimalRec : P.optimalValue i x =
              P.qMin k x' (fun y => P.optimalValue k.succ y) := by
            conv_lhs => rw [optimalValue.eq_1]
            simp only [dif_neg hi, Fin.castSucc_castPred]
            dsimp [k, x']
          have hsum :
              (∑ y : Fin (P.stateCard k.succ),
                P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y) =
              ∑ y : Fin (P.stateCard k.succ),
                P.transitionProbability k x' (π k x') y * P.optimalValue k.succ y := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [htail y]
          calc
            P.policyValue π i x =
                P.expectedStageCost k x' (π k x') +
                  ∑ y : Fin (P.stateCard k.succ),
                    P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y := hpolicyRec
            _ = P.expectedStageCost k x' (π k x') +
                  ∑ y : Fin (P.stateCard k.succ),
                    P.transitionProbability k x' (π k x') y * P.optimalValue k.succ y := by rw [hsum]
            _ = P.qMin k x' (fun y => P.optimalValue k.succ y) := by
              rw [← hπ k x']
              rfl
            _ = P.optimalValue i x := hoptimalRec.symm
  intro i x
  exact hmain (P.N - i.val) i x rfl


theorem optimalValue_le_policyValue (P : FiniteHorizonMDP) (π : P.MarkovPolicy) :
    ∀ (i : Fin (P.N + 1)) (x : Fin (P.stateCard i)),
      P.optimalValue i x ≤ P.policyValue π i x := by
  have hmain : ∀ n, ∀ (i : Fin (P.N + 1)) (x : Fin (P.stateCard i)),
      P.N - i.val = n → P.optimalValue i x ≤ P.policyValue π i x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i x hn
        by_cases hi : i = Fin.last P.N
        · cases hi
          rw [P.optimalValue_terminal, P.policyValue_terminal]
        · let k : Fin P.N := i.castPred hi
          let x' : Fin (P.stateCard k.castSucc) := (Fin.castSucc_castPred i hi).symm ▸ x
          have hlt : P.N - k.succ.val < n := by
            have hkval : k.val = i.val := by simp [k]
            have hsuccval : k.succ.val = i.val + 1 := by simp [k, hkval]
            rw [← hn]
            omega
          have htail : ∀ y : Fin (P.stateCard k.succ),
              P.optimalValue k.succ y ≤ P.policyValue π k.succ y := by
            intro y
            exact ih (P.N - k.succ.val) hlt k.succ y rfl
          have hpolicyRec : P.policyValue π i x =
              P.expectedStageCost k x' (π k x') +
                ∑ y : Fin (P.stateCard k.succ),
                  P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y := by
            conv_lhs => rw [policyValue.eq_1]
            simp only [dif_neg hi, Fin.castSucc_castPred]
            dsimp [k, x']
          have hoptimalRec : P.optimalValue i x =
              P.qMin k x' (fun y => P.optimalValue k.succ y) := by
            conv_lhs => rw [optimalValue.eq_1]
            simp only [dif_neg hi, Fin.castSucc_castPred]
            dsimp [k, x']
          have hsum :
              (∑ y : Fin (P.stateCard k.succ),
                P.transitionProbability k x' (π k x') y * P.optimalValue k.succ y) ≤
              ∑ y : Fin (P.stateCard k.succ),
                P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y := by
            apply Finset.sum_le_sum
            intro y hy
            exact mul_le_mul_of_nonneg_left (htail y) (P.probability_nonnegative k x' (π k x') y)
          calc
            P.optimalValue i x = P.qMin k x' (fun y => P.optimalValue k.succ y) := hoptimalRec
            _ ≤ P.qValue k x' (fun y => P.optimalValue k.succ y) (π k x') :=
              P.qMin_le_qValue k x' (fun y => P.optimalValue k.succ y) (π k x')
            _ ≤ P.expectedStageCost k x' (π k x') +
                  ∑ y : Fin (P.stateCard k.succ),
                    P.transitionProbability k x' (π k x') y * P.policyValue π k.succ y := by
              rw [qValue]
              linarith
            _ = P.policyValue π i x := hpolicyRec.symm
  intro i x
  exact hmain (P.N - i.val) i x rfl
theorem optimalPolicy_isBellmanMinimizingPolicy (P : FiniteHorizonMDP) :
    P.IsBellmanMinimizingPolicy P.optimalPolicy := by
  intro k x
  exact P.optimalPolicy_qValue k x

end FiniteHorizonMDP
/-- Finite-state stochastic Bellman recursion and greedy-policy optimality. -/
@[book_ref "oc-u7-prop-stochastic-bellman"]
theorem stochastic_bellman_recursion (P : FiniteHorizonMDP) :
    (∀ x : Fin (P.stateCard (Fin.last P.N)),
      P.optimalValue (Fin.last P.N) x = P.terminalCost x) ∧
    (∀ (k : Fin P.N) (x : Fin (P.stateCard k.castSucc)),
      P.optimalValue k.castSucc x = P.qMin k x (fun y => P.optimalValue k.succ y)) ∧
    (∀ (π : P.MarkovPolicy), P.IsBellmanMinimizingPolicy π →
      ∀ (i : Fin (P.N + 1)) (x : Fin (P.stateCard i)),
        P.policyValue π i x = P.optimalValue i x) ∧
    (∃ π : P.MarkovPolicy, P.IsBellmanMinimizingPolicy π) ∧
    (∀ (π : P.MarkovPolicy) (i : Fin (P.N + 1)) (x : Fin (P.stateCard i)),
      P.optimalValue i x ≤ P.policyValue π i x) := by
  refine ⟨?_, ?_⟩
  · intro x
    exact P.optimalValue_terminal x
  · refine ⟨?_, ?_⟩
    · intro k x
      exact P.optimalValue_castSucc k x
    · refine ⟨?_, ?_⟩
      · intro π hπ i x
        exact P.minimizingPolicy_value_eq_optimalValue π hπ i x
      · refine ⟨?_, ?_⟩
        · exact ⟨P.optimalPolicy, P.optimalPolicy_isBellmanMinimizingPolicy⟩
        · intro π i x
          exact P.optimalValue_le_policyValue π i x

/-- The worked stochastic routing values: `L` has value `0`, `H` has value `2`, and action `A` costs `1`. -/
@[book_ref "oc-u7-ex-stochastic-mdp"]
theorem stochastic_routing_values :
    min (0 : ℝ) 10 = 0 ∧ min 10 2 = 2 ∧ 0 + (0 + 2) / 2 = 1 ∧
      min (0 + (0 + 2) / 2) (2 + 1) = 1 := by
  norm_num

/-- The finite discounted deterministic model underlying the Bellman operator. -/
structure DiscountedControlProblem (State Action : Type*) [Fintype State] [DecidableEq Action] where
  feasible : State → Finset Action
  feasible_nonempty : ∀ x, (feasible x).Nonempty
  transition : State → Action → State
  stageCost : State → Action → ℝ
  costBound : ℝ
  costBound_nonneg : 0 ≤ costBound
  cost_bounded : ∀ x u, u ∈ feasible x → |stageCost x u| ≤ costBound
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1

namespace DiscountedControlProblem

variable {State Action : Type*} [Fintype State] [DecidableEq Action]

/-- The deterministic discounted Bellman operator. -/
@[book_ref "oc-u7-def-bellman-operator"]
noncomputable def bellman (P : DiscountedControlProblem State Action) (V : State → ℝ) : State → ℝ :=
  fun x => (P.feasible x).inf' (P.feasible_nonempty x)
    (fun u => P.stageCost x u + P.discount * V (P.transition x u))

end DiscountedControlProblem

/-- The contraction part of the discounted Bellman theorem; value-function and greedy-policy conclusions are separate gaps. -/
@[book_ref "oc-u7-thm-contraction"]
theorem discounted_bellman_contraction {State Action : Type*} [Fintype State] [DecidableEq Action]
    (P : DiscountedControlProblem State Action) (V W : State → ℝ) :
    ‖P.bellman V - P.bellman W‖ ≤ P.discount * ‖V - W‖ := by
  classical
  have hnonneg : 0 ≤ P.discount * ‖V - W‖ := mul_nonneg P.discount_nonneg (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (x := P.bellman V - P.bellman W)
    (r := P.discount * ‖V - W‖) hnonneg).2
  intro x
  let S := P.feasible x
  have hS : S.Nonempty := P.feasible_nonempty x
  let d : ℝ := P.discount * ‖V - W‖
  have hpoint (u : Action) (_hu : u ∈ S) :
      |(P.stageCost x u + P.discount * V (P.transition x u)) -
        (P.stageCost x u + P.discount * W (P.transition x u))| ≤ d := by
    have hstate : |V (P.transition x u) - W (P.transition x u)| ≤ ‖V - W‖ := by
      calc
        |V (P.transition x u) - W (P.transition x u)| = ‖(V - W) (P.transition x u)‖ := by
          rw [Real.norm_eq_abs, Pi.sub_apply]
        _ ≤ ‖V - W‖ := norm_le_pi_norm (V - W) (P.transition x u)
    have hmul := mul_le_mul_of_nonneg_left hstate P.discount_nonneg
    dsimp [d]
    rw [show (P.stageCost x u + P.discount * V (P.transition x u)) -
        (P.stageCost x u + P.discount * W (P.transition x u)) =
          P.discount * (V (P.transition x u) - W (P.transition x u)) by ring, abs_mul, abs_of_nonneg P.discount_nonneg]
    exact hmul
  have hupper : (P.bellman V) x ≤ (P.bellman W) x + d := by
    rcases Finset.exists_mem_eq_inf' hS
        (fun u => P.stageCost x u + P.discount * W (P.transition x u)) with ⟨u, hu, hmin⟩
    calc
      (P.feasible x).inf' hS (fun u => P.stageCost x u + P.discount * V (P.transition x u)) ≤
          P.stageCost x u + P.discount * V (P.transition x u) :=
        Finset.inf'_le (fun u => P.stageCost x u + P.discount * V (P.transition x u)) hu
      _ ≤ P.stageCost x u + P.discount * W (P.transition x u) + d := by
        have h := hpoint u hu
        dsimp [d] at h ⊢
        rw [abs_le] at h
        linarith
      _ = (P.bellman W) x + d := by rw [← hmin]; rfl
  have hlower : (P.bellman W) x ≤ (P.bellman V) x + d := by
    rcases Finset.exists_mem_eq_inf' hS
        (fun u => P.stageCost x u + P.discount * V (P.transition x u)) with ⟨u, hu, hmin⟩
    calc
      (P.feasible x).inf' hS (fun u => P.stageCost x u + P.discount * W (P.transition x u)) ≤
          P.stageCost x u + P.discount * W (P.transition x u) :=
        Finset.inf'_le (fun u => P.stageCost x u + P.discount * W (P.transition x u)) hu
      _ ≤ P.stageCost x u + P.discount * V (P.transition x u) + d := by
        have h := hpoint u hu
        dsimp [d] at h ⊢
        rw [abs_le] at h
        linarith
      _ = (P.bellman V) x + d := by rw [← hmin]; rfl
  have habs : |(P.bellman V) x - (P.bellman W) x| ≤ d := by
    rw [abs_le]
    constructor <;> linarith
  simpa [Real.norm_eq_abs, Pi.sub_apply, d] using habs
/-- Sup-norm completeness and Banach's contraction theorem give a unique fixed point,
with the usual geometric value-iteration error bound. -/
@[book_ref "oc-u7-lem-contraction-fp"]
theorem sup_norm_contraction_fixed_point {State : Type*} [Fintype State]
    (T : (State → ℝ) → (State → ℝ)) (β : ℝ) (hβ_nonneg : 0 ≤ β) (hβ_lt_one : β < 1)
    (hcontract : ∀ V W : State → ℝ, ‖T V - T W‖ ≤ β * ‖V - W‖) :
    ∃! Vstar : State → ℝ, T Vstar = Vstar ∧
      ∀ V₀ : State → ℝ, ∀ k : ℕ,
        ‖T^[k] V₀ - Vstar‖ ≤ (β ^ k / (1 - β)) * ‖T V₀ - V₀‖ := by
  let K : NNReal := ⟨β, hβ_nonneg⟩
  have hK_lt : K < 1 := by
    exact_mod_cast hβ_lt_one
  have hL : LipschitzWith K T := by
    apply LipschitzWith.of_dist_le_mul
    intro V W
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T V - T W‖ ≤ β * ‖V - W‖
    exact hcontract V W
  have hT : ContractingWith K T := ⟨hK_lt, hL⟩
  let Vstar : State → ℝ := hT.fixedPoint T
  have hVstar : T Vstar = Vstar := by
    dsimp [Vstar]
    exact hT.fixedPoint_isFixedPt
  have hbound (V₀ : State → ℝ) (k : ℕ) :
      ‖T^[k] V₀ - Vstar‖ ≤ (β ^ k / (1 - β)) * ‖T V₀ - V₀‖ := by
    have h := hT.apriori_dist_iterate_fixedPoint_le V₀ k
    calc
      ‖T^[k] V₀ - Vstar‖ ≤ dist V₀ (T V₀) * (K : ℝ) ^ k / (1 - (K : ℝ)) := by
        simpa [Vstar, dist_eq_norm] using h
      _ = (β ^ k / (1 - β)) * ‖T V₀ - V₀‖ := by
        change dist V₀ (T V₀) * β ^ k / (1 - β) =
          (β ^ k / (1 - β)) * ‖T V₀ - V₀‖
        rw [dist_eq_norm, norm_sub_rev]
        ring
  refine ⟨Vstar, ⟨?_, fun V₀ k => hbound V₀ k⟩, ?_⟩
  · exact hVstar
  · intro W hW
    exact hT.fixedPoint_unique hW.1

/-- A two-action Bellman minimum is Lipschitz with factor `β` in the sup norm on its two continuation values. -/
@[book_ref "oc-u7-exer-contraction"]
theorem two_action_contraction_bound (β c₁ c₂ v₁ v₂ w₁ w₂ : ℝ) (hβ : 0 ≤ β) :
    |min (c₁ + β * v₁) (c₂ + β * v₂) - min (c₁ + β * w₁) (c₂ + β * w₂)| ≤
      β * max |v₁ - w₁| |v₂ - w₂| := by
  calc
    _ ≤ max |(c₁ + β * v₁) - (c₁ + β * w₁)| |(c₂ + β * v₂) - (c₂ + β * w₂)| := abs_min_sub_min_le_max _ _ _ _
    _ ≤ β * max |v₁ - w₁| |v₂ - w₂| := by
      apply max_le
      · have hEq : (c₁ + β * v₁) - (c₁ + β * w₁) = β * (v₁ - w₁) := by ring
        rw [hEq, abs_mul, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hβ
      · have hEq : (c₂ + β * v₂) - (c₂ + β * w₂) = β * (v₂ - w₂) := by ring
        rw [hEq, abs_mul, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hβ

/-- The two-state zero-cost operator at unit discount. -/
def unitDiscountOperator (V : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => if i = 0 then min (V 0) (V 1) else V 0

/-- At unit discount, every constant vector is fixed, so the operator has nonunique fixed points. -/
@[book_ref "oc-u7-exer-contraction"]
theorem unit_discount_has_many_fixed_points :
    (∀ c : ℝ, unitDiscountOperator (fun _ : Fin 2 => c) = fun _ => c) ∧
      (∃ V W : Fin 2 → ℝ, unitDiscountOperator V = V ∧ unitDiscountOperator W = W ∧ V ≠ W) := by
  constructor
  · intro c
    funext i
    fin_cases i <;> simp [unitDiscountOperator]
  · refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> norm_num [unitDiscountOperator]
    · funext i
      fin_cases i <;> norm_num [unitDiscountOperator]
    · intro h
      have h0 := congrFun h 0
      norm_num at h0

/-- The value-iteration example's Bellman operator for the two-state problem. -/
noncomputable def valueIterationOperator (V : Fin 2 → ℝ) : Fin 2 → ℝ := fun i =>
  if i = 0 then min (2 + (1 / 2 : ℝ) * V 0) ((1 / 2 : ℝ) * V 1) else 4 + (1 / 2 : ℝ) * V 0
noncomputable def valueIterationV0 : Fin 2 → ℝ := fun _ => 0
noncomputable def valueIterationV1 : Fin 2 → ℝ := valueIterationOperator valueIterationV0
noncomputable def valueIterationV2 : Fin 2 → ℝ := valueIterationOperator valueIterationV1
noncomputable def valueIterationFixed : Fin 2 → ℝ := ![8 / 3, 16 / 3]

/-- Value iteration gives `(0, 4)` and then `(2, 4)`; the fixed point is `(8/3, 16/3)`. -/
@[book_ref "oc-u7-ex-value-iteration"]
theorem value_iteration_example :
    valueIterationV1 0 = 0 ∧ valueIterationV1 1 = 4 ∧ valueIterationV2 0 = 2 ∧
      valueIterationV2 1 = 4 ∧ valueIterationOperator valueIterationFixed = valueIterationFixed := by
  refine ⟨by norm_num [valueIterationV0, valueIterationV1, valueIterationOperator],
    by norm_num [valueIterationV0, valueIterationV1, valueIterationOperator],
    by norm_num [valueIterationV0, valueIterationV1, valueIterationV2, valueIterationOperator],
    by norm_num [valueIterationV0, valueIterationV1, valueIterationV2, valueIterationOperator], ?_⟩
  funext i
  fin_cases i <;> norm_num [valueIterationOperator, valueIterationFixed]

/-- With the altered cost `8`, the route through `A` costs `7`, and the policy switches at threshold `c = 4`. -/
@[book_ref "oc-u7-exer-backward"]
theorem backward_induction_exercise :
    min (1 + 6 : ℝ) (3 + 8) = 7 ∧
      (∀ c : ℝ, (7 < 3 + c ↔ 4 < c) ∧ (3 + c < 7 ↔ c < 4)) ∧
      7 = 3 + 4 := by
  constructor
  · norm_num
  constructor
  · intro c
    constructor <;> constructor <;> intro h <;> linarith
  · norm_num

/-- In the stochastic finite-state exercise both actions have expected total cost `3`. -/
@[book_ref "oc-u7-exer-stochastic"]
theorem stochastic_recursion_exercise :
    1 + (0 + 4) / 2 = 3 ∧ 2 + 1 = 3 ∧ min (1 + (0 + 4) / 2) (2 + 1) = 3 := by
  norm_num

/-- Position alone cannot determine the next position when velocity affects the dynamics. -/
@[book_ref "oc-u7-exer-state"]
def positionVelocityStep (state : ℝ × ℝ) : ℝ × ℝ := (state.1 + state.2, state.2)

/-- No deterministic transition depending only on position reproduces the position-velocity dynamics. -/
@[book_ref "oc-u7-exer-state"]
theorem position_is_not_a_sufficient_state :
    ¬ ∃ g : ℝ → ℝ, ∀ p v, g p = (positionVelocityStep (p, v)).1 := by
  rintro ⟨g, hg⟩
  have h0 := hg 0 0
  have h1 := hg 0 1
  norm_num [positionVelocityStep] at h0 h1
  linarith


namespace ConvexDP

variable {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- The state-space projection of a feasible state-action graph. -/
def graphProjection (G : Set (X × U)) : Set X := {x | ∃ u, (x, u) ∈ G}

/-- Costs available at a fixed state in a feasible state-action graph. -/
def graphFiberCosts (G : Set (X × U)) (g : X × U → ℝ) (x : X) : Set ℝ :=
  {r | ∃ u, (x, u) ∈ G ∧ r = g (x, u)}

/-- The value obtained by minimizing over the feasible actions at a state. -/
noncomputable def partialInf (G : Set (X × U)) (g : X × U → ℝ) (x : X) : ℝ :=
  sInf (graphFiberCosts G g x)

theorem graphProjection_convex {G : Set (X × U)} (hG : Convex ℝ G) :
    Convex ℝ (graphProjection G) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  refine ⟨a • u + b • v, ?_⟩
  have hpair : a • (x, u) + b • (y, v) ∈ G := hG hu hv ha hb hab
  simpa using hpair

theorem graphFiberCosts_nonempty {G : Set (X × U)} (g : X × U → ℝ) {x : X}
    (hx : x ∈ graphProjection G) : (graphFiberCosts G g x).Nonempty := by
  rcases hx with ⟨u, hu⟩
  exact ⟨g (x, u), u, hu, rfl⟩

/-- Partial minimization of a jointly convex function over a convex graph preserves convexity
of both the projected domain and the finite-valued infimum. -/
theorem partialMinimization_preserves_convexity (G : Set (X × U)) (g : X × U → ℝ)
    (hG : Convex ℝ G) (hg : ConvexOn ℝ G g)
    (hbelow : ∀ x ∈ graphProjection G, BddBelow (graphFiberCosts G g x)) :
    Convex ℝ (graphProjection G) ∧
      ConvexOn ℝ (graphProjection G) (partialInf G g) := by
  have hproj := graphProjection_convex hG
  refine ⟨hproj, ⟨hproj, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  let rhs : ℝ := a * partialInf G g x + b * partialInf G g y
  have hmid : a • x + b • y ∈ graphProjection G := hproj hx hy ha hb hab
  by_contra hnot
  have hgap : rhs < partialInf G g (a • x + b • y) := lt_of_not_ge hnot
  let ε : ℝ := (partialInf G g (a • x + b • y) - rhs) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨p₁, hp₁, hp₁lt⟩ := Real.lt_sInf_add_pos
    (graphFiberCosts_nonempty g hx) hε
  obtain ⟨u₁, hu₁, rfl⟩ := hp₁
  obtain ⟨p₂, hp₂, hp₂lt⟩ := Real.lt_sInf_add_pos
    (graphFiberCosts_nonempty g hy) hε
  obtain ⟨u₂, hu₂, rfl⟩ := hp₂
  have hpair : (a • x + b • y, a • u₁ + b • u₂) ∈ G := by
    have h := hG hu₁ hu₂ ha hb hab
    simpa using h
  have hvalue : partialInf G g (a • x + b • y) ≤
      g (a • x + b • y, a • u₁ + b • u₂) :=
    csInf_le (hbelow (a • x + b • y) hmid) ⟨a • u₁ + b • u₂, hpair, rfl⟩
  have hconvexCost : g (a • x + b • y, a • u₁ + b • u₂) ≤
      a * g (x, u₁) + b * g (y, u₂) := by
    simpa [smul_eq_mul] using hg.2 hu₁ hu₂ ha hb hab
  have hbound₁ : a * g (x, u₁) ≤ a * (partialInf G g x + ε) :=
    mul_le_mul_of_nonneg_left (le_of_lt hp₁lt) ha
  have hbound₂ : b * g (y, u₂) ≤ b * (partialInf G g y + ε) :=
    mul_le_mul_of_nonneg_left (le_of_lt hp₂lt) hb
  have hsumBound : a * g (x, u₁) + b * g (y, u₂) ≤ rhs + ε := by
    calc
      a * g (x, u₁) + b * g (y, u₂) ≤
          a * (partialInf G g x + ε) + b * (partialInf G g y + ε) := add_le_add hbound₁ hbound₂
      _ = rhs + ε := by
        dsimp [rhs]
        calc
          a * (partialInf G g x + ε) + b * (partialInf G g y + ε) =
              a * partialInf G g x + b * partialInf G g y + (a + b) * ε := by ring
          _ = a * partialInf G g x + b * partialInf G g y + ε := by rw [hab, one_mul]
  have hle : partialInf G g (a • x + b • y) ≤ rhs + ε := by
    calc
      partialInf G g (a • x + b • y) ≤ g (a • x + b • y, a • u₁ + b • u₂) := hvalue
      _ ≤ a * g (x, u₁) + b * g (y, u₂) := hconvexCost
      _ ≤ rhs + ε := hsumBound
  dsimp [ε] at hle
  linarith


/-- Ambient convex data identifying an existing finite-horizon policy problem with
real state/action coordinates. The state equivalences use subtype state domains, and
the graph records exactly the feasible state-action pairs. -/
structure FiniteHorizonConvexRealization (P : FiniteHorizonControlProblem)
    (StateSpace ActionSpace : Type*) [AddCommGroup StateSpace] [Module ℝ StateSpace]
    [AddCommGroup ActionSpace] [Module ℝ ActionSpace] where
  domain : Fin (P.N + 1) → Set StateSpace
  stateEquiv : ∀ i, P.State i ≃ {x : StateSpace // x ∈ domain i}
  actionCoord : ∀ (k : Fin P.N) (x : P.State k.castSucc), P.Action k x → ActionSpace
  graph : (k : Fin P.N) → Set (StateSpace × ActionSpace)
  feasible_iff_graph : ∀ (k : Fin P.N) (x : P.State k.castSucc) (u : P.Action k x),
    P.feasible k x u ↔ ((stateEquiv k.castSucc x).val, actionCoord k x u) ∈ graph k
  graph_realized : ∀ (k : Fin P.N) (z : StateSpace × ActionSpace), z ∈ graph k →
    ∃ (x : P.State k.castSucc) (u : P.Action k x),
      (stateEquiv k.castSucc x).val = z.1 ∧ actionCoord k x u = z.2 ∧ P.feasible k x u
  transition : (k : Fin P.N) → StateSpace × ActionSpace → StateSpace
  transition_matches : ∀ (k : Fin P.N) (x : P.State k.castSucc) (u : P.Action k x),
    P.feasible k x u →
      transition k ((stateEquiv k.castSucc x).val, actionCoord k x u) =
        (stateEquiv k.succ (P.transition k x u)).val
  stageCost : (k : Fin P.N) → StateSpace × ActionSpace → ℝ
  stageCost_matches : ∀ (k : Fin P.N) (x : P.State k.castSucc) (u : P.Action k x),
    P.feasible k x u →
      P.stageCost k x u = stageCost k ((stateEquiv k.castSucc x).val, actionCoord k x u)
  terminalCost : StateSpace → ℝ
  terminalCost_matches : ∀ x : P.State (Fin.last P.N),
    P.terminalCost x = terminalCost ((stateEquiv (Fin.last P.N) x).val)
  graph_convex : ∀ k, Convex ℝ (graph k)
  transition_affine : ∀ k z w, z ∈ graph k → w ∈ graph k →
    ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      transition k (a • z + b • w) = a • transition k z + b • transition k w
  stageCost_convex : ∀ k, ConvexOn ℝ (graph k) (stageCost k)
  terminalCost_convex : ConvexOn ℝ (domain (Fin.last P.N)) terminalCost

namespace FiniteHorizonConvexRealization

variable {P : FiniteHorizonControlProblem} {StateSpace ActionSpace : Type*}
  [AddCommGroup StateSpace] [Module ℝ StateSpace] [AddCommGroup ActionSpace] [Module ℝ ActionSpace]

def stateCoordinate (C : FiniteHorizonConvexRealization P StateSpace ActionSpace)
    (i : Fin (P.N + 1)) (x : P.State i) : StateSpace := (C.stateEquiv i x).val

def actionCoordinate (C : FiniteHorizonConvexRealization P StateSpace ActionSpace)
    (k : Fin P.N) (x : P.State k.castSucc) (u : P.Action k x) : ActionSpace :=
  C.actionCoord k x u

noncomputable def valueOn (C : FiniteHorizonConvexRealization P StateSpace ActionSpace)
    (hP : P.HasFiniteValues) (i : Fin (P.N + 1)) (x : StateSpace) : ℝ := by
  classical
  exact if hx : x ∈ C.domain i then P.value hP i ((C.stateEquiv i).symm ⟨x, hx⟩) else 0

noncomputable def stageObjective (C : FiniteHorizonConvexRealization P StateSpace ActionSpace)
    (hP : P.HasFiniteValues) (k : Fin P.N) (z : StateSpace × ActionSpace) : ℝ :=
  C.stageCost k z + C.valueOn hP k.succ (C.transition k z)

theorem graphProjection_eq_domain (C : FiniteHorizonConvexRealization P StateSpace ActionSpace)
    (k : Fin P.N) : graphProjection (C.graph k) = C.domain k.castSucc := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    rcases C.graph_realized k (x, u) hu with ⟨s, a, hs, ha, _⟩
    change (x, u).1 ∈ C.domain k.castSucc
    rw [← hs]
    exact (C.stateEquiv k.castSucc s).property
  · intro hx
    let s := (C.stateEquiv k.castSucc).symm ⟨x, hx⟩
    rcases P.feasible_nonempty k s with ⟨a, ha⟩
    have hcoord : (C.stateEquiv k.castSucc s).val = x := by simp [s]
    refine ⟨C.actionCoordinate k s a, ?_⟩
    simpa [actionCoordinate, hcoord] using (C.feasible_iff_graph k s a).mp ha

theorem transition_mem_domain (C : FiniteHorizonConvexRealization P StateSpace ActionSpace)
    (k : Fin P.N) {z : StateSpace × ActionSpace} (hz : z ∈ C.graph k) :
    C.transition k z ∈ C.domain k.succ := by
  rcases C.graph_realized k z hz with ⟨x, u, hx, hu, hfeasible⟩
  have hpair : z = (C.stateCoordinate k.castSucc x, C.actionCoordinate k x u) :=
    Prod.ext hx.symm hu.symm
  rw [hpair]
  change C.transition k ((C.stateEquiv k.castSucc x).val, C.actionCoord k x u) ∈ C.domain k.succ
  rw [C.transition_matches k x u hfeasible]
  exact (C.stateEquiv k.succ (P.transition k x u)).property

theorem bellmanActionValues_eq_graphFiberCosts
    (C : FiniteHorizonConvexRealization P StateSpace ActionSpace) (hP : P.HasFiniteValues)
    (k : Fin P.N) (x : StateSpace) (hx : x ∈ C.domain k.castSucc) :
    P.bellmanActionValues hP k ((C.stateEquiv k.castSucc).symm ⟨x, hx⟩) =
      graphFiberCosts (C.graph k) (C.stageObjective hP k) x := by
  classical
  let s := (C.stateEquiv k.castSucc).symm ⟨x, hx⟩
  have hcoord : (C.stateEquiv k.castSucc s).val = x := by simp [s]
  ext r
  constructor
  · rintro ⟨a, ha, rfl⟩
    let u := C.actionCoordinate k s a
    have hgraph : (x, u) ∈ C.graph k := by
      have h := (C.feasible_iff_graph k s a).mp ha
      change (x, C.actionCoord k s a) ∈ C.graph k
      rw [← hcoord]
      exact h
    have htransition' : C.transition k (x, u) = C.stateCoordinate k.succ (P.transition k s a) := by
      calc
        C.transition k (x, u) = C.transition k (C.stateCoordinate k.castSucc s, C.actionCoordinate k s a) := by
          rw [← hcoord]
          rfl
        _ = C.stateCoordinate k.succ (P.transition k s a) := C.transition_matches k s a ha
    have hnext : C.transition k (x, u) ∈ C.domain k.succ := C.transition_mem_domain k hgraph
    have hstate : (C.stateEquiv k.succ).symm ⟨C.transition k (x, u), hnext⟩ = P.transition k s a := by
      apply (C.stateEquiv k.succ).injective
      simp only [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact htransition'
    have hvalue : C.valueOn hP k.succ (C.transition k (x, u)) =
        P.value hP k.succ (P.transition k s a) := by
      simp [valueOn, hnext, hstate]
    have hstage := C.stageCost_matches k s a ha
    have hstage' : P.stageCost k s a = C.stageCost k (x, u) := by
      change P.stageCost k s a = C.stageCost k (x, C.actionCoordinate k s a)
      rw [← hcoord]
      exact hstage
    have hcost : C.stageObjective hP k (x, u) =
        P.stageCost k s a + P.value hP k.succ (P.transition k s a) := by
      dsimp [stageObjective]
      rw [hstage'.symm, hvalue]
    refine ⟨u, hgraph, ?_⟩
    simpa [s] using hcost.symm
  · rintro ⟨u, hu, rfl⟩
    rcases C.graph_realized k (x, u) hu with ⟨s', a, hs, ha, hfeasible⟩
    have hstateInput : s' = s := by
      apply (C.stateEquiv k.castSucc).injective
      apply Subtype.ext
      exact hs.trans hcoord.symm
    subst s'
    have hact : C.actionCoord k s a = u := ha
    have hactMethod : C.actionCoordinate k s a = u := hact
    have htransition' : C.transition k (x, u) = C.stateCoordinate k.succ (P.transition k s a) := by
      calc
        C.transition k (x, u) = C.transition k (C.stateCoordinate k.castSucc s, C.actionCoordinate k s a) := by
          rw [← hcoord, ← hactMethod]
          rfl
        _ = C.stateCoordinate k.succ (P.transition k s a) := C.transition_matches k s a hfeasible
    have hnext : C.transition k (x, u) ∈ C.domain k.succ := C.transition_mem_domain k hu
    have hstate : (C.stateEquiv k.succ).symm ⟨C.transition k (x, u), hnext⟩ = P.transition k s a := by
      apply (C.stateEquiv k.succ).injective
      simp only [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact htransition'
    have hvalue : C.valueOn hP k.succ (C.transition k (x, u)) =
        P.value hP k.succ (P.transition k s a) := by
      simp [valueOn, hnext, hstate]
    have hstage := C.stageCost_matches k s a hfeasible
    have hstage' : P.stageCost k s a = C.stageCost k (x, u) := by
      calc
        P.stageCost k s a = C.stageCost k ((C.stateEquiv k.castSucc s).val, C.actionCoord k s a) := hstage
        _ = C.stageCost k (x, u) := by rw [hcoord, hact]
    have hcost : C.stageObjective hP k (x, u) =
        P.stageCost k s a + P.value hP k.succ (P.transition k s a) := by
      dsimp [stageObjective]
      rw [hstage'.symm, hvalue]
    exact ⟨a, hfeasible, hcost⟩


theorem value_eq_partialInf
    (C : FiniteHorizonConvexRealization P StateSpace ActionSpace) (hP : P.HasFiniteValues)
    (k : Fin P.N) (x : StateSpace) (hx : x ∈ C.domain k.castSucc) :
    C.valueOn hP k.castSucc x = partialInf (C.graph k) (C.stageObjective hP k) x := by
  classical
  let s := (C.stateEquiv k.castSucc).symm ⟨x, hx⟩
  simp only [valueOn, dif_pos hx]
  have hrec : P.value hP k.castSucc s = sInf (P.bellmanActionValues hP k s) :=
    (bellman_recursion_and_greedy_optimality P hP).1 k s
  rw [hrec]
  rw [C.bellmanActionValues_eq_graphFiberCosts hP k x hx]
  rfl

theorem valueFunctions_convex
    (C : FiniteHorizonConvexRealization P StateSpace ActionSpace) (hP : P.HasFiniteValues) :
    ∀ i, ConvexOn ℝ (C.domain i) (C.valueOn hP i) := by
  intro i
  refine Fin.reverseInduction ?_ ?_ i
  · have hterminal := C.terminalCost_convex
    refine ⟨hterminal.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hmix : a • x + b • y ∈ C.domain (Fin.last P.N) := hterminal.1 hx hy ha hb hab
    have hvalue (z : StateSpace) (hz : z ∈ C.domain (Fin.last P.N)) :
        C.valueOn hP (Fin.last P.N) z = C.terminalCost z := by
      let s := (C.stateEquiv (Fin.last P.N)).symm ⟨z, hz⟩
      have hcoord : C.stateCoordinate (Fin.last P.N) s = z := by simp [stateCoordinate, s]
      have hcoord' : (C.stateEquiv (Fin.last P.N) s).val = z := by simpa [stateCoordinate] using hcoord
      simp only [valueOn, dif_pos hz]
      rw [P.value_terminal hP s, C.terminalCost_matches s, hcoord']
    rw [hvalue x hx, hvalue y hy, hvalue (a • x + b • y) hmix]
    exact hterminal.2 hx hy ha hb hab
  · intro k hnext
    let G := C.graph k
    let cost := C.stageObjective hP k
    have hcost : ConvexOn ℝ G cost := by
      refine ⟨C.graph_convex k, ?_⟩
      intro z hz w hw a b ha hb hab
      have hnextZ := C.transition_mem_domain k hz
      have hnextW := C.transition_mem_domain k hw
      have hstage := (C.stageCost_convex k).2 hz hw ha hb hab
      have hvalue := hnext.2 hnextZ hnextW ha hb hab
      rw [← C.transition_affine k z w hz hw a b ha hb hab] at hvalue
      dsimp [cost, stageObjective]
      calc
        _ ≤ (a * C.stageCost k z + b * C.stageCost k w) +
            (a * C.valueOn hP k.succ (C.transition k z) + b * C.valueOn hP k.succ (C.transition k w)) := by
              simpa [smul_eq_mul] using add_le_add hstage hvalue
        _ = a * (C.stageObjective hP k z) + b * (C.stageObjective hP k w) := by
          dsimp [stageObjective, smul_eq_mul]
          ring
    have hbelow : ∀ x ∈ graphProjection G, BddBelow (graphFiberCosts G cost x) := by
      intro x hx
      have hxDomain : x ∈ C.domain k.castSucc := by
        rw [C.graphProjection_eq_domain k] at hx
        exact hx
      let s := (C.stateEquiv k.castSucc).symm ⟨x, hxDomain⟩
      rw [← C.bellmanActionValues_eq_graphFiberCosts hP k x hxDomain]
      exact P.bellmanActionValues_bddBelow hP k s
    have hpartial := partialMinimization_preserves_convexity G cost (C.graph_convex k) hcost hbelow
    have hdomainConvex : Convex ℝ (C.domain k.castSucc) := by
      rw [← C.graphProjection_eq_domain k]
      exact hpartial.1
    refine ⟨hdomainConvex, ?_⟩
    intro x hx y hy a b ha hb hab
    have hmixDomain : a • x + b • y ∈ C.domain k.castSucc := hdomainConvex hx hy ha hb hab
    have hxGraph : x ∈ graphProjection G := by rw [C.graphProjection_eq_domain k]; exact hx
    have hyGraph : y ∈ graphProjection G := by rw [C.graphProjection_eq_domain k]; exact hy
    have hmixGraph : a • x + b • y ∈ graphProjection G := by rw [C.graphProjection_eq_domain k]; exact hmixDomain
    calc
      C.valueOn hP k.castSucc (a • x + b • y) = partialInf G cost (a • x + b • y) :=
        C.value_eq_partialInf hP k (a • x + b • y) hmixDomain
      _ ≤ a * partialInf G cost x + b * partialInf G cost y := hpartial.2.2 hxGraph hyGraph ha hb hab
      _ = a * C.valueOn hP k.castSucc x + b * C.valueOn hP k.castSucc y := by
        rw [← C.value_eq_partialInf hP k x hx, ← C.value_eq_partialInf hP k y hy]

end FiniteHorizonConvexRealization

/-- The complete convexity-preservation result: nonattained partial minimization keeps the
projected domain and value convex, and the same argument iterated through the existing
finite-horizon policy Bellman equations makes every stage value convex. -/
@[book_ref "oc-u7-prop-dp-convexity"]
theorem partialMinimization_and_backwardInduction_preserve_convexity :
    (∀ {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
      (G : Set (X × U)) (g : X × U → ℝ), G.Nonempty → Convex ℝ G → ConvexOn ℝ G g →
      (∀ x ∈ graphProjection G, BddBelow (graphFiberCosts G g x)) →
      Convex ℝ (graphProjection G) ∧ ConvexOn ℝ (graphProjection G) (partialInf G g)) ∧
    (∀ (P : FiniteHorizonControlProblem) {StateSpace ActionSpace : Type*}
      [AddCommGroup StateSpace] [Module ℝ StateSpace] [AddCommGroup ActionSpace] [Module ℝ ActionSpace]
      (C : FiniteHorizonConvexRealization P StateSpace ActionSpace) (hP : P.HasFiniteValues)
      (i : Fin (P.N + 1)), ConvexOn ℝ (C.domain i) (C.valueOn hP i)) := by
  constructor
  · intro X U _ _ _ _ G g _ hG hg hbelow
    exact partialMinimization_preserves_convexity G g hG hg hbelow
  · intro P StateSpace ActionSpace _ _ _ _ C hP i
    exact C.valueFunctions_convex hP i

end ConvexDP

end Optimization.DynamicProgramming
