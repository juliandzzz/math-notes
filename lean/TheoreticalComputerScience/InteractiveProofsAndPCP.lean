module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.InteractiveProofsAndPCP

open scoped BigOperators

/-- Uniform probability on a nonempty finite sample set. -/
noncomputable def protocolProbability {Ω : Type} (samples : Finset Ω) (event : Ω → Prop) : ℚ := by
  classical
  exact (samples.filter event).card / (samples.card : ℚ)

/-- Finite interactive-proof completeness and soundness for a verifier strategy and finite random tape. -/
@[book_ref "tcs-u6-def-ip"]
def FiniteIP {Input Prover Coin : Type} (inputs : Finset Input) (language : Input → Bool)
    (coins : Finset Coin) (verifier : Input → Prover → Coin → Bool) (honest : Input → Prover) : Prop :=
  coins.Nonempty ∧
    (∀ x ∈ inputs, language x = true →
      2 / 3 ≤ protocolProbability coins (fun r => verifier x (honest x) r = true)) ∧
    (∀ x ∈ inputs, language x = false → ∀ prover,
      protocolProbability coins (fun r => verifier x prover r = true) ≤ 1 / 3)

/-- A view-based GNI challenge model: a response guesses whether a sampled challenge view came from input 0 or 1. -/
@[book_ref "tcs-u6-ex-gni"]
noncomputable def gniDistinguishingAdvantage {View : Type} (views₀ views₁ : Finset View)
    (respond : View → Bool) : ℚ :=
  abs (protocolProbability views₀ (fun h => respond h = true) -
    protocolProbability views₁ (fun h => respond h = true))

/-- Total-variation-style upper bound on the success of a binary distinguisher. -/
@[book_ref "tcs-u6-ex-gni"]
noncomputable def gniGuessingUpperBound {View : Type} (views₀ views₁ : Finset View)
    (respond : View → Bool) : ℚ := 1 / 2 + gniDistinguishingAdvantage views₀ views₁ respond / 2

/-- If the two challenge-view distributions coincide, no response strategy distinguishes them beyond one half. -/
@[book_ref "tcs-u6-ex-gni"]
theorem gni_soundness_of_identical_views {View : Type} (views₀ views₁ : Finset View)
    (respond : View → Bool) (same : views₀ = views₁) :
    gniGuessingUpperBound views₀ views₁ respond = 1 / 2 := by
  simp [gniGuessingUpperBound, gniDistinguishingAdvantage, same]

/-- Disjoint challenge-view classes have a perfect response distinguishing the two cases. -/
@[book_ref "tcs-u6-ex-gni"]
theorem gni_completeness_of_disjoint_views {View : Type} [DecidableEq View]
    (views₀ views₁ : Finset View) (disjoint : ∀ h, h ∈ views₀ → h ∉ views₁) :
    ∃ respond : View → Bool, (∀ h ∈ views₀, respond h = false) ∧ (∀ h ∈ views₁, respond h = true) := by
  classical
  refine ⟨fun h => decide (h ∈ views₁), ?_, ?_⟩
  · intro h hh
    simp [disjoint h hh]
  · intro h hh
    simp [hh]

/-- A complete Sum-Check transcript satisfies every local sum relation and the final oracle check. -/
@[book_ref "tcs-u6-thm-sumcheck"]
def SumCheckAccepts {F : Type} [Field F] {m : Nat} (claims : Fin (m + 1) → F)
    (messages : Fin m → Polynomial F) (challenges : Fin m → F) (oracleValue : F) : Prop :=
  (∀ i, (messages i).eval 0 + (messages i).eval 1 = claims i.castSucc) ∧
  (∀ i, claims i.succ = (messages i).eval (challenges i)) ∧
  claims (Fin.last m) = oracleValue

/-- Completeness of the finite Sum-Check verifier: honest round equations imply acceptance. -/
@[book_ref "tcs-u6-thm-sumcheck"]
theorem sumcheck_honest_transcript_complete {F : Type} [Field F] {m : Nat}
    (claims : Fin (m + 1) → F) (messages : Fin m → Polynomial F) (challenges : Fin m → F)
    (oracleValue : F)
    (honestRounds : ∀ i, (messages i).eval 0 + (messages i).eval 1 = claims i.castSucc)
    (honestChallenges : ∀ i, claims i.succ = (messages i).eval (challenges i))
    (finalCheck : claims (Fin.last m) = oracleValue) :
    SumCheckAccepts claims messages challenges oracleValue := ⟨honestRounds, honestChallenges, finalCheck⟩

/-- Inductive sum-check soundness core: a per-round error increment of `d / |F|` accumulates to `m*d/|F|`. -/
@[book_ref "tcs-u6-thm-sumcheck"]
theorem sumcheck_error_bound_by_induction (degree rounds : Nat) (fieldSize : ℚ)
    (error : Nat → ℚ) (base : error 0 = 0)
    (roundRecurrence : ∀ m, error (m + 1) ≤ (degree : ℚ) / fieldSize + error m) :
    error rounds ≤ (rounds : ℚ) * (degree : ℚ) / fieldSize := by
  induction rounds with
  | zero => simp [base]
  | succ rounds ih =>
      calc
        error (rounds + 1) ≤ (degree : ℚ) / fieldSize + error rounds := roundRecurrence rounds
        _ ≤ (degree : ℚ) / fieldSize + (rounds : ℚ) * (degree : ℚ) / fieldSize := by linarith
        _ = ((rounds + 1 : Nat) : ℚ) * (degree : ℚ) / fieldSize := by push_cast; ring

/-- Boolean linearization of a univariate polynomial, agreeing with it at both Boolean inputs. -/
@[book_ref "tcs-u6-thm-ip-pspace"]
noncomputable def booleanLinearize {F : Type} [Field F] (p : Polynomial F) : Polynomial F :=
  Polynomial.C (p.eval 0) * (1 - Polynomial.X) + Polynomial.C (p.eval 1) * Polynomial.X

@[book_ref "tcs-u6-thm-ip-pspace"]
theorem booleanLinearize_eval_zero {F : Type} [Field F] (p : Polynomial F) :
    (booleanLinearize p).eval 0 = p.eval 0 := by simp [booleanLinearize]

@[book_ref "tcs-u6-thm-ip-pspace"]
theorem booleanLinearize_eval_one {F : Type} [Field F] (p : Polynomial F) :
    (booleanLinearize p).eval 1 = p.eval 1 := by simp [booleanLinearize]

/-- Shamir's interpolation operator always returns a polynomial of degree at most one. -/
@[book_ref "tcs-u6-thm-ip-pspace"]
theorem booleanLinearize_natDegree_le_one {F : Type} [Field F] (p : Polynomial F) :
    (booleanLinearize p).natDegree ≤ 1 := by
  unfold booleanLinearize
  have hsub : (1 - Polynomial.X : Polynomial F).natDegree ≤ 1 := by
    calc
      (1 - Polynomial.X : Polynomial F).natDegree ≤
          max (1 : Polynomial F).natDegree Polynomial.X.natDegree := Polynomial.natDegree_sub_le _ _
      _ = 1 := by simp [Polynomial.natDegree_X]
  have hleft : (Polynomial.C (p.eval 0) * (1 - Polynomial.X : Polynomial F)).natDegree ≤ 1 := by
    calc
      _ ≤ (Polynomial.C (p.eval 0)).natDegree + (1 - Polynomial.X : Polynomial F).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := Nat.add_le_add (by simp [Polynomial.natDegree_C]) hsub
      _ = 1 := by omega
  have hright : (Polynomial.C (p.eval 1) * Polynomial.X : Polynomial F).natDegree ≤ 1 := by
    calc
      _ ≤ (Polynomial.C (p.eval 1)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
      _ = 1 := by simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  calc
    (Polynomial.C (p.eval 0) * (1 - Polynomial.X) + Polynomial.C (p.eval 1) * Polynomial.X).natDegree ≤
        max (Polynomial.C (p.eval 0) * (1 - Polynomial.X)).natDegree
          (Polynomial.C (p.eval 1) * Polynomial.X).natDegree := Polynomial.natDegree_add_le _ _
    _ ≤ max 1 1 := max_le_max hleft hright
    _ = 1 := by norm_num

/-- Finite indistinguishability of two transcript distributions against a declared family of Boolean tests. -/
@[book_ref "tcs-u6-def-zk"]
noncomputable def finiteIndistinguishable {Transcript : Type} (realView simulatedView : Finset Transcript)
    (tests : Set (Transcript → Bool)) (epsilon : ℚ) : Prop := by
  classical
  exact realView.Nonempty ∧ simulatedView.Nonempty ∧ 0 ≤ epsilon ∧ ∀ test ∈ tests,
    abs (protocolProbability realView (fun t => test t = true) -
      protocolProbability simulatedView (fun t => test t = true)) ≤ epsilon

/-- Finite zero-knowledge: for each yes-instance and verifier, the simulator's view fools all declared tests. -/
@[book_ref "tcs-u6-def-zk"]
def FiniteZeroKnowledge {Input Verifier Transcript : Type} (yesInputs : Finset Input)
    (tests : Set (Transcript → Bool)) (realView simulator : Verifier → Input → Finset Transcript)
    (epsilon : ℚ) : Prop :=
  ∀ verifier x, x ∈ yesInputs → finiteIndistinguishable (realView verifier x) (simulator verifier x) tests epsilon

/-- Finite-sample PCP completeness and soundness, with each random string selecting a local constraint. -/
@[book_ref "tcs-u6-def-pcp"]
def FinitePCP {Input Random Proof : Type} (inputs : Finset Input) (randomStrings : Finset Random)
    (language : Input → Bool) (verifier : Input → Proof → Random → Bool) : Prop :=
  randomStrings.Nonempty ∧ ∀ x ∈ inputs,
    if language x then ∃ proof, protocolProbability randomStrings (fun r => verifier x proof r = true) = 1
    else ∀ proof, protocolProbability randomStrings (fun r => verifier x proof r = true) ≤ 1 / 2

/-- The corresponding finite gap-CSP view: one local constraint is indexed by each random string. -/
@[book_ref "tcs-u6-prop-pcp-gap"]
def FiniteGapCSP {Input Random Proof : Type} (inputs : Finset Input) (constraints : Finset Random)
    (language : Input → Bool) (satisfies : Input → Proof → Random → Bool) : Prop :=
  constraints.Nonempty ∧ ∀ x ∈ inputs,
    if language x then ∃ proof, protocolProbability constraints (fun r => satisfies x proof r = true) = 1
    else ∀ proof, protocolProbability constraints (fun r => satisfies x proof r = true) ≤ 1 / 2

/-- Under the per-random-string constraint encoding, PCP verification and its finite gap-CSP are equivalent. -/
@[book_ref "tcs-u6-prop-pcp-gap"]
theorem finite_pcp_iff_gap_csp {Input Random Proof : Type} (inputs : Finset Input) (randomStrings : Finset Random)
    (language : Input → Bool) (verifier : Input → Proof → Random → Bool) :
    FinitePCP inputs randomStrings language verifier ↔ FiniteGapCSP inputs randomStrings language verifier := Iff.rfl

/-- Complement of a vertex set in a finite graph. -/
noncomputable def complementVertices {V : Type} [Fintype V] (cover : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∉ cover

/-- A vertex cover meets every directed edge; the complement correspondence applies to undirected graphs as well. -/
def IsVertexCover {V : Type} (edge : V → V → Prop) (cover : Finset V) : Prop :=
  ∀ u v, edge u v → u ∈ cover ∨ v ∈ cover

/-- An independent vertex set contains no edge with both endpoints inside it. -/
def IsIndependent {V : Type} (edge : V → V → Prop) (vertices : Finset V) : Prop :=
  ∀ u, u ∈ vertices → ∀ v, v ∈ vertices → ¬ edge u v

/-- The vertex-cover/independent-set complement identity underlying the exercise's gap-preserving reduction. -/
@[book_ref "tcs-u6-exer-vc-inapprox"]
theorem vertexCover_iff_complement_independent {V : Type} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) (cover : Finset V) :
    IsVertexCover edge cover ↔ IsIndependent edge (complementVertices cover) := by
  classical
  constructor
  · intro h u hu v hv hedge
    have huNot : u ∉ cover := by simpa [complementVertices] using hu
    have hvNot : v ∉ cover := by simpa [complementVertices] using hv
    rcases h u v hedge with huCover | hvCover
    · exact huNot huCover
    · exact hvNot hvCover
  · intro h u v hedge
    by_cases hu : u ∈ cover
    · exact Or.inl hu
    · by_cases hv : v ∈ cover
      · exact Or.inr hv
      · have huComp : u ∈ complementVertices cover := by simp [complementVertices, hu]
        have hvComp : v ∈ complementVertices cover := by simp [complementVertices, hv]
        exact False.elim (h u huComp v hvComp hedge)

end TheoreticalComputerScience.InteractiveProofsAndPCP
