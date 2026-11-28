module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.AlgorithmsBeyondP

/-- The `n`th harmonic number, in the finite-sum convention used by greedy pricing. -/
@[book_ref "tcs-u7-thm-set-cover"]
noncomputable def harmonicNumber (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (k + 1 : ℝ)⁻¹

/-- Pricing lemma behind the Set Cover harmonic guarantee: the `k`th charge is at most
`c/(k+1)`, so the total charge is at most `c H_n`. The greedy algorithm's usual
charging argument supplies this per-rank premise for every comparison cover. -/
@[book_ref "tcs-u7-thm-set-cover"]
theorem greedyPricingHarmonicBound (n : ℕ) (c : ℝ) (price : ℕ → ℝ)
    (hprice : ∀ k ∈ Finset.range n, price k ≤ c / (k + 1 : ℝ)) :
    (∑ k ∈ Finset.range n, price k) ≤ c * harmonicNumber n := by
  calc
    (∑ k ∈ Finset.range n, price k) ≤ ∑ k ∈ Finset.range n, c / (k + 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hprice k hk
    _ = c * harmonicNumber n := by
      simp [harmonicNumber, div_eq_mul_inv, Finset.mul_sum, mul_comm]

/-- A finite set of two-element edges is covered when every edge meets the chosen vertices. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
def IsVertexCover {V : Type*} [DecidableEq V] (edges : Finset (Finset V))
    (cover : Finset V) : Prop :=
  ∀ e ∈ edges, (e ∩ cover).Nonempty

/-- Pairwise vertex-disjoint edges form a matching. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
def IsMatching {V : Type*} [DecidableEq V] (matching : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ matching, ∀ e₂ ∈ matching, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- A matching is maximal when no edge of the graph is disjoint from all its endpoints.
For simple graphs this is equivalent to inclusion-maximality of the matching. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
def IsMaximalMatching {V : Type*} [DecidableEq V] (edges matching : Finset (Finset V)) : Prop :=
  matching ⊆ edges ∧ IsMatching matching ∧
    ∀ e ∈ edges, (e ∩ matching.biUnion id).Nonempty

/-- Endpoints of a maximal matching meet every graph edge, hence form a vertex cover. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
theorem maximalMatching_endpoints_cover {V : Type*} [DecidableEq V]
    (edges matching : Finset (Finset V)) (hmax : IsMaximalMatching edges matching) :
    IsVertexCover edges (matching.biUnion id) := by
  intro e he
  exact hmax.2.2 e he

/-- Every matching has cardinality at most any vertex cover: choose one covered endpoint
from each matched edge; pairwise disjointness makes these choices injective. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
theorem matching_card_le_vertexCover_card {V : Type*} [DecidableEq V]
    (edges matching : Finset (Finset V)) (cover : Finset V)
    (hsub : matching ⊆ edges) (hmatching : IsMatching matching)
    (hcover : IsVertexCover edges cover) : matching.card ≤ cover.card := by
  classical
  have hchoose : ∀ e : {e // e ∈ matching}, ∃ v, v ∈ cover ∧ v ∈ e.1 := by
    intro e
    rcases hcover e.1 (hsub e.2) with ⟨v, hv⟩
    exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
  let pick : {e // e ∈ matching} → {v // v ∈ cover} := fun e =>
    ⟨Classical.choose (hchoose e), (Classical.choose_spec (hchoose e)).1⟩
  have hpick_edge (e : {e // e ∈ matching}) : (pick e).1 ∈ e.1 :=
    (Classical.choose_spec (hchoose e)).2
  have hinj : Function.Injective pick := by
    intro e₁ e₂ heq
    have hval : (pick e₁).1 = (pick e₂).1 := congrArg Subtype.val heq
    by_contra hne
    have hdisj : Disjoint e₁.1 e₂.1 := hmatching e₁.1 e₁.2 e₂.1 e₂.2 (by intro heq; apply hne; exact Subtype.ext heq)
    have hnot := (Finset.disjoint_left.mp hdisj) (hpick_edge e₁)
    exact hnot (by rw [hval]; exact hpick_edge e₂)
  simpa using Fintype.card_le_of_injective pick hinj

/-- There are at most two distinct endpoints per matched two-vertex edge. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
theorem matchingEndpoints_card_le_two_mul {V : Type*} [DecidableEq V]
    (matching : Finset (Finset V)) (htwo : ∀ e ∈ matching, e.card = 2) :
    (matching.biUnion id).card ≤ 2 * matching.card := by
  calc
    (matching.biUnion id).card ≤ ∑ e ∈ matching, e.card := Finset.card_biUnion_le
    _ = ∑ e ∈ matching, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact htwo e he
    _ = 2 * matching.card := by simp; ring

/-- Maximal matching returns a vertex cover whose cardinality is at most twice any vertex cover. -/
@[book_ref "tcs-u7-exer-vc-2approx"]
theorem maximalMatching_twoApprox {V : Type*} [DecidableEq V]
    (edges matching : Finset (Finset V)) (cover : Finset V)
    (hmax : IsMaximalMatching edges matching)
    (htwo : ∀ e ∈ matching, e.card = 2)
    (hcover : IsVertexCover edges cover) : (matching.biUnion id).card ≤ 2 * cover.card := by
  calc
    (matching.biUnion id).card ≤ 2 * matching.card := matchingEndpoints_card_le_two_mul matching htwo
    _ ≤ 2 * cover.card := by
      have hle := matching_card_le_vertexCover_card edges matching cover hmax.1 hmax.2.1 hcover
      omega

/-- The Goemans--Williamson edge ratio, for an explicitly supplied valid lower bound `alpha`.
The minimization defining the optimal numerical constant is deliberately separate. -/
@[book_ref "tcs-u7-thm-gw"]
noncomputable def gwEdgeRatio (θ : ℝ) : ℝ := 2 * θ / (Real.pi * (1 - Real.cos θ))

/-- A valid GW factor is a lower bound on every nondegenerate edge ratio. -/
@[book_ref "tcs-u7-thm-gw"]
def IsGWFactor (alpha : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → alpha ≤ gwEdgeRatio θ

/-- The defining Goemans--Williamson factor inequality on the nondegenerate angle range. -/
@[book_ref "tcs-u7-thm-gw"]
theorem gw_edge_ratio (alpha θ : ℝ) (hα : IsGWFactor alpha)
    (hθ : 0 < θ) (hθπ : θ ≤ Real.pi) :
    θ / Real.pi ≥ alpha * (1 - Real.cos θ) / 2 := by
  let d : ℝ := Real.pi * (1 - Real.cos θ)
  have hd0 : 0 ≤ d := by
    dsimp [d]
    exact mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr (Real.cos_le_one θ))
  by_cases hd : d = 0
  · have hcos : Real.cos θ = 1 := by
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hprod := mul_eq_zero.mp (show Real.pi * (1 - Real.cos θ) = 0 by simpa [d] using hd)
      rcases hprod with hp | hc
      · exact False.elim (hpi hp)
      · linarith
    simp [hcos]
    positivity
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hratio := hα θ hθ hθπ
    have hratio' : alpha ≤ 2 * θ / d := by simpa [gwEdgeRatio, d] using hratio
    have hmult : alpha * d ≤ 2 * θ := (le_div_iff₀ hdpos).mp hratio'
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) Real.pi_pos).2
    calc
      alpha * (1 - Real.cos θ) * Real.pi = alpha * d := by dsimp [d]; ring
      _ ≤ θ * 2 := by nlinarith [hmult]

/-- Finite expected cut weight, represented by the sum of each edge weight times its
separation probability. This is the finite linearity-of-expectation core of SDP rounding. -/
@[book_ref "tcs-u7-thm-gw"]
def expectedCutWeight {E : Type*} [DecidableEq E] (edges : Finset E)
    (weight probability : E → ℝ) : ℝ :=
  ∑ e ∈ edges, weight e * probability e

/-- Applying the GW edge inequality termwise gives the expected-value guarantee whenever
edge separation has probability `theta / pi` and the SDP edge contribution is the usual
`weight * (1 - cos theta) / 2`. -/
@[book_ref "tcs-u7-thm-gw"]
theorem gw_expected_cut_bound {E : Type*} [DecidableEq E] (edges : Finset E)
    (weight theta : E → ℝ) (alpha : ℝ) (hα : IsGWFactor alpha)
    (hθ : ∀ e ∈ edges, 0 < theta e ∧ theta e ≤ Real.pi)
    (hw : ∀ e ∈ edges, 0 ≤ weight e) :
    (∑ e ∈ edges, weight e * (theta e / Real.pi)) ≥
      alpha * (∑ e ∈ edges, weight e * (1 - Real.cos (theta e)) / 2) := by
  have hedge (e : E) (he : e ∈ edges) :
      weight e * (theta e / Real.pi) ≥
        alpha * (weight e * (1 - Real.cos (theta e)) / 2) := by
    have hratio := gw_edge_ratio alpha (theta e) hα (hθ e he).1 (hθ e he).2
    calc
      alpha * (weight e * (1 - Real.cos (theta e)) / 2)
          = weight e * (alpha * (1 - Real.cos (theta e)) / 2) := by ring
      _ ≤ weight e * (theta e / Real.pi) := mul_le_mul_of_nonneg_left hratio (hw e he)
  have hsum := Finset.sum_le_sum (s := edges) hedge
  calc
    alpha * (∑ e ∈ edges, weight e * (1 - Real.cos (theta e)) / 2)
        = ∑ e ∈ edges, alpha * (weight e * (1 - Real.cos (theta e)) / 2) := by
            rw [Finset.mul_sum]
    _ ≤ ∑ e ∈ edges, weight e * (theta e / Real.pi) := hsum

/-- Profit-scaling core for 0-1 Knapsack. The exact scaled-profit optimizer and the usual
floor-rounding inequalities imply a `(1 - epsilon)` value guarantee; feasibility is a
separate property of the dynamic-programming output. -/
@[book_ref "tcs-u7-prop-knapsack-fptas"]
theorem knapsack_profitScaling_bound {n : ℕ} (profit scaled : Fin n → ℝ)
    (chosen optimum : Finset (Fin n)) (K epsilon P OPT : ℝ)
    (hK : 0 < K) (hε : 0 < epsilon)
    (hPopt : P ≤ OPT) (hKn : K * (n : ℝ) ≤ epsilon * P)
    (hcard : (optimum.card : ℝ) ≤ n)
    (hlower : ∀ i, K * scaled i ≤ profit i)
    (hupper : ∀ i, profit i ≤ K * (scaled i + 1))
    (hscaled : (∑ i ∈ optimum, scaled i) ≤ ∑ i ∈ chosen, scaled i)
    (hopt : (∑ i ∈ optimum, profit i) = OPT) :
    (1 - epsilon) * OPT ≤ ∑ i ∈ chosen, profit i := by
  have hchosen : K * (∑ i ∈ chosen, scaled i) ≤ ∑ i ∈ chosen, profit i := by
    calc
      K * (∑ i ∈ chosen, scaled i) = ∑ i ∈ chosen, K * scaled i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ chosen, profit i := Finset.sum_le_sum (by intro i hi; exact hlower i)
  have hoptUpper : OPT ≤ K * (∑ i ∈ optimum, scaled i) + K * (optimum.card : ℝ) := by
    rw [← hopt]
    calc
      (∑ i ∈ optimum, profit i) ≤ ∑ i ∈ optimum, K * (scaled i + 1) :=
        Finset.sum_le_sum (by intro i hi; exact hupper i)
      _ = K * (∑ i ∈ optimum, scaled i) + K * (optimum.card : ℝ) := by
        calc
          (∑ i ∈ optimum, K * (scaled i + 1))
              = ∑ i ∈ optimum, (K * scaled i + K) := by
                  congr 1
                  funext i
                  ring
          _ = (∑ i ∈ optimum, K * scaled i) + ∑ i ∈ optimum, K := Finset.sum_add_distrib
          _ = K * (∑ i ∈ optimum, scaled i) + K * (optimum.card : ℝ) := by
                simp [Finset.mul_sum, mul_comm]
  have hscaledProfit : K * (∑ i ∈ optimum, scaled i) ≤
      K * (∑ i ∈ chosen, scaled i) := mul_le_mul_of_nonneg_left hscaled (le_of_lt hK)
  have hchoice : OPT - K * (optimum.card : ℝ) ≤ ∑ i ∈ chosen, profit i := by
    linarith [hchosen, hoptUpper, hscaledProfit]
  have herror : K * (optimum.card : ℝ) ≤ epsilon * OPT := by
    calc
      K * (optimum.card : ℝ) ≤ K * (n : ℝ) := mul_le_mul_of_nonneg_left hcard (le_of_lt hK)
      _ ≤ epsilon * P := hKn
      _ ≤ epsilon * OPT := mul_le_mul_of_nonneg_left hPopt (le_of_lt hε)
  linarith

/-- Buss' forcing rule: a vertex with more than `k` distinct neighbors must belong to any
vertex cover of size at most `k`; otherwise all of those neighbors would have to be chosen. -/
@[book_ref "tcs-u7-prop-vc-fpt"]
theorem buss_forced_vertex {V : Type*} [DecidableEq V] (neighbors : V → Finset V)
    (cover : Finset V) (v : V) (k : ℕ)
    (hcover : v ∈ cover ∨ neighbors v ⊆ cover)
    (hsize : cover.card ≤ k) (hdegree : k < (neighbors v).card) : v ∈ cover := by
  by_contra hv
  have hsub : neighbors v ⊆ cover := hcover.resolve_left hv
  have hcard := Finset.card_le_card hsub
  omega

/-- MWU regret from the standard potential sandwich. `lowerPotential` encodes the
single-expert lower bound from updates `w' = w(1 - eta * loss)`; `upperPotential` is the
exponential bound for the mixed player's cumulative loss. -/
@[book_ref "tcs-u7-thm-mwu"]
theorem mwu_regret_of_potential_bounds {n : ℕ} (hn : 0 < n) (eta algLoss bestLoss potential : ℝ)
    (heta : 0 < eta)
    (hlower : Real.exp (-eta * (1 + eta) * bestLoss) ≤ potential)
    (hupper : potential ≤ (n : ℝ) * Real.exp (-eta * algLoss)) :
    algLoss ≤ (1 + eta) * bestLoss + Real.log (n : ℝ) / eta := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (-eta * (1 + eta) * bestLoss) ≤
      Real.exp (Real.log (n : ℝ) - eta * algLoss) := by
    calc
      Real.exp (-eta * (1 + eta) * bestLoss) ≤ potential := hlower
      _ ≤ (n : ℝ) * Real.exp (-eta * algLoss) := hupper
      _ = Real.exp (Real.log (n : ℝ) - eta * algLoss) := by
        calc
          (n : ℝ) * Real.exp (-eta * algLoss)
              = Real.exp (Real.log (n : ℝ)) * Real.exp (-eta * algLoss) :=
                  congrArg (fun x : ℝ => x * Real.exp (-eta * algLoss)) (Real.exp_log hnR).symm
          _ = Real.exp (Real.log (n : ℝ) - eta * algLoss) := by
                rw [← Real.exp_add]
                congr 1
                ring
  have hlog := (Real.exp_le_exp).mp hexp
  have hmul : eta * algLoss ≤ Real.log (n : ℝ) + eta * ((1 + eta) * bestLoss) := by
    nlinarith [hlog]
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt heta)
  calc
    algLoss = eta * algLoss / eta := by field_simp
    _ ≤ (Real.log (n : ℝ) + eta * ((1 + eta) * bestLoss)) / eta := hdiv
    _ = (1 + eta) * bestLoss + Real.log (n : ℝ) / eta := by
      field_simp [ne_of_gt heta]
      ring

/-- The AMS second frequency moment. -/
@[book_ref "tcs-u7-thm-ams"]
def frequencyMoment2 {n : ℕ} (f : Fin n → ℝ) : ℝ := ∑ i, (f i) ^ 2

/-- Expansion of the AMS estimator's second moment using pairwise sign moments. -/
@[book_ref "tcs-u7-thm-ams"]
def amsSecondMomentExpansion {n : ℕ} (f : Fin n → ℝ)
    (pairMoment : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, pairMoment i j * f i * f j

/-- Pairwise independent Rademacher signs have `E[h_i h_j] = 1` on the diagonal and `0`
off it, so the AMS linear sketch is unbiased for `F₂`. -/
@[book_ref "tcs-u7-thm-ams"]
theorem ams_unbiased_from_pairwiseMoments {n : ℕ} (f : Fin n → ℝ)
    (pairMoment : Fin n → Fin n → ℝ)
    (hpair : ∀ i j, pairMoment i j = if i = j then 1 else 0) :
    amsSecondMomentExpansion f pairMoment = frequencyMoment2 f := by
  classical
  unfold amsSecondMomentExpansion frequencyMoment2
  simp [hpair, pow_two]

/-- Four-wise independent signs give the displayed fourth-moment expansion. This lemma
proves the resulting bound: `sum f_i^4` is nonnegative, so `E[Z^4] ≤ 3 F₂²`. -/
@[book_ref "tcs-u7-thm-ams"]
theorem ams_fourthMoment_bound {n : ℕ} (f : Fin n → ℝ) (expectedFourth : ℝ)
    (hfourth : expectedFourth = 3 * (frequencyMoment2 f) ^ 2 - 2 * (∑ i, (f i) ^ 4)) :
    expectedFourth ≤ 3 * (frequencyMoment2 f) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i, (f i) ^ 4 := by
    apply Finset.sum_nonneg
    intro i hi
    nlinarith [sq_nonneg ((f i) ^ 2)]
  rw [hfourth]
  nlinarith

end TheoreticalComputerScience.AlgorithmsBeyondP

end
