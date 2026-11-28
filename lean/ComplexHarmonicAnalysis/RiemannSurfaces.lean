module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ComplexHarmonicAnalysis.RiemannSurfaces

open scoped BigOperators
noncomputable section

/-- A chart is a homeomorphism from an open subset of a topological space to an open subset of ℂ. -/
@[book_ref "p7-rs-def-surface"]
structure HolomorphicChart (X : Type*) [TopologicalSpace X] where
  domain : Set X
  image : Set ℂ
  domain_open : IsOpen domain
  image_open : IsOpen image
  coordinate : Homeomorph {x : X // x ∈ domain} {z : ℂ // z ∈ image}

/-- The overlap on which two charts are compared, in the first chart's coordinate. -/
@[book_ref "p7-rs-def-surface"]
def transitionDomain {X : Type*} [TopologicalSpace X]
    (c d : HolomorphicChart X) : Set ℂ :=
  {z | ∃ hz : z ∈ c.image, (c.coordinate.symm ⟨z, hz⟩).val ∈ d.domain}

/-- The coordinate expression for a chart transition, extended off its domain. -/
@[book_ref "p7-rs-def-surface"]
noncomputable def chartTransition {X : Type*} [TopologicalSpace X]
    (c d : HolomorphicChart X) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ c.image then
    let x := (c.coordinate.symm ⟨z, hz⟩).val
    if hx : x ∈ d.domain then (d.coordinate ⟨x, hx⟩).val else 0
  else 0

/-- Two charts are compatible when both transition maps are holomorphic on their overlaps. -/
@[book_ref "p7-rs-def-surface"]
def HolomorphicallyCompatible {X : Type*} [TopologicalSpace X]
    (c d : HolomorphicChart X) : Prop :=
  DifferentiableOn ℂ (chartTransition c d) (transitionDomain c d) ∧
    DifferentiableOn ℂ (chartTransition d c) (transitionDomain d c)

/-- A maximal holomorphic atlas is a covering compatible family containing every compatible chart. -/
@[book_ref "p7-rs-def-surface"]
structure HolomorphicAtlas (X : Type*) [TopologicalSpace X] where
  charts : Set (HolomorphicChart X)
  cover : ∀ x : X, ∃ c, c ∈ charts ∧ x ∈ c.domain
  compatible : ∀ ⦃c d⦄, c ∈ charts → d ∈ charts → HolomorphicallyCompatible c d
  maximal : ∀ c, (∀ d, d ∈ charts → HolomorphicallyCompatible d c) → c ∈ charts

/-- A connected, Hausdorff, second-countable space equipped with a maximal holomorphic atlas. -/
@[book_ref "p7-rs-def-surface"]
structure RiemannSurface (X : Type*) [TopologicalSpace X] where
  connected : ConnectedSpace X
  hausdorff : T2Space X
  secondCountable : SecondCountableTopology X
  atlas : HolomorphicAtlas X

/-- The local coordinate expression of a map between two charts. -/
@[book_ref "p7-rs-def-surface"]
noncomputable def mapChartExpression {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : HolomorphicChart X) (d : HolomorphicChart Y) (f : X → Y) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ c.image then
    let x := (c.coordinate.symm ⟨z, hz⟩).val
    if hy : f x ∈ d.domain then (d.coordinate ⟨f x, hy⟩).val else 0
  else 0

/-- The source coordinates where the target chart expression of a map is defined. -/
@[book_ref "p7-rs-def-surface"]
def mapChartDomain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : HolomorphicChart X) (d : HolomorphicChart Y) (f : X → Y) : Set ℂ :=
  {z | ∃ hz : z ∈ c.image, f ((c.coordinate.symm ⟨z, hz⟩).val) ∈ d.domain}

/-- A holomorphic map is continuous and has holomorphic expressions in every pair of charts. -/
@[book_ref "p7-rs-def-surface"]
def HolomorphicMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : HolomorphicAtlas X) (B : HolomorphicAtlas Y) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ c ∈ A.charts, ∀ d ∈ B.charts,
    DifferentiableOn ℂ (mapChartExpression c d f) (mapChartDomain c d f)

/-- A divisor on `X` is a finitely supported integer-valued formal sum of points. -/
@[book_ref "p7-rs-def-divisors"]
abbrev Divisor (X : Type*) := X →₀ ℤ

/-- The degree of a divisor is the sum of its coefficients. -/
@[book_ref "p7-rs-def-divisors"]
def divisorDegree {X : Type*} (D : Divisor X) : ℤ := D.sum fun _ coefficient => coefficient

/-- A divisor is effective when all of its coefficients are nonnegative. -/
@[book_ref "p7-rs-def-divisors"]
def EffectiveDivisor {X : Type*} (D : Divisor X) : Prop := ∀ x, 0 ≤ D x

/-- The degree of a point divisor is its coefficient. -/
@[book_ref "p7-rs-def-divisors"]
theorem divisorDegree_single {X : Type*} (x : X) (n : ℤ) :
    divisorDegree (Finsupp.single x n : Divisor X) = n := by
  simp [divisorDegree]

/-- The local contribution of branch order `m` to the quotient Euler characteristic. -/
@[book_ref "p7-rs-thm-hurwitz-bound"]
def branchContribution (m : ℕ) : ℚ := 1 - 1 / (m : ℚ)

/-- The orbifold Euler characteristic encoded by quotient genus and branch orders. -/
@[book_ref "p7-rs-thm-hurwitz-bound"]
def orbifoldEulerQuantity (g₀ r : ℕ) (orders : Fin r → ℕ) : ℚ :=
  2 * (g₀ : ℚ) - 2 + ∑ i : Fin r, branchContribution (orders i)

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem one_div_le_one_div_nat {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) / (b : ℚ) ≤ 1 / (a : ℚ) := by
  have haQ : 0 < (a : ℚ) := by exact_mod_cast ha
  have hbQ : 0 < (b : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le ha hab)
  have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ hbQ haQ]
  simpa using habQ

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem branchContribution_lower_half (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) / 2 ≤ branchContribution m := by
  have hreciprocal := one_div_le_one_div_nat (a := 2) (b := m) (by omega) hm
  unfold branchContribution
  linarith

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem branchContribution_upper_one (m : ℕ) (hm : 2 ≤ m) :
    branchContribution m ≤ 1 := by
  have hmpos : 0 < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hreciprocal : 0 < (1 : ℚ) / (m : ℚ) := one_div_pos.mpr hmpos
  unfold branchContribution
  linarith

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem branchContribution_lower_two_thirds (m : ℕ) (hm : 3 ≤ m) :
    (2 : ℚ) / 3 ≤ branchContribution m := by
  have hreciprocal := one_div_le_one_div_nat (a := 3) (b := m) (by omega) hm
  unfold branchContribution
  linarith

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem branchSum_lower {r : ℕ} (orders : Fin r → ℕ)
    (hm : ∀ i, 2 ≤ orders i) :
    (r : ℚ) / 2 ≤ ∑ i : Fin r, branchContribution (orders i) := by
  classical
  calc
    (r : ℚ) / 2 = ∑ i : Fin r, (1 / 2 : ℚ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ ∑ i : Fin r, branchContribution (orders i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact branchContribution_lower_half (orders i) (hm i)

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem branchSum_upper {r : ℕ} (orders : Fin r → ℕ)
    (hm : ∀ i, 2 ≤ orders i) :
    (∑ i : Fin r, branchContribution (orders i)) ≤ (r : ℚ) := by
  classical
  calc
    (∑ i : Fin r, branchContribution (orders i)) ≤ ∑ i : Fin r, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact branchContribution_upper_one (orders i) (hm i)
    _ = (r : ℚ) := by simp

/-- The positive genus-zero contribution of three branch points is at least `1/42`. -/
@[book_ref "p7-rs-thm-hurwitz-bound"]
def tripleOrbifoldQuantity (a b c : ℕ) : ℚ :=
  1 - 1 / (a : ℚ) - 1 / (b : ℚ) - 1 / (c : ℚ)

@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem tripleOrbifoldQuantity_lower_two (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hpos : 0 < tripleOrbifoldQuantity 2 b c) :
    (1 : ℚ) / 42 ≤ tripleOrbifoldQuantity 2 b c := by
  have hbpos : 0 < b := by omega
  have hcpos : 0 < c := by omega
  have hbposQ : 0 < (b : ℚ) := by exact_mod_cast hbpos
  have hcposQ : 0 < (c : ℚ) := by exact_mod_cast hcpos
  by_cases hb2 : b = 2
  · subst b
    have hq : tripleOrbifoldQuantity 2 2 c = -(1 / (c : ℚ)) := by
      simp [tripleOrbifoldQuantity]
      ring
    rw [hq] at hpos
    have hrec : 0 < (1 : ℚ) / (c : ℚ) := one_div_pos.mpr hcposQ
    linarith
  · by_cases hc2 : c = 2
    · subst c
      have hq : tripleOrbifoldQuantity 2 b 2 = -(1 / (b : ℚ)) := by
        simp [tripleOrbifoldQuantity]
        ring
      rw [hq] at hpos
      have hrec : 0 < (1 : ℚ) / (b : ℚ) := one_div_pos.mpr hbposQ
      linarith
    · have hb3 : 3 ≤ b := by omega
      have hc3 : 3 ≤ c := by omega
      by_cases hbEq3 : b = 3
      · subst b
        by_cases hcEq3 : c = 3
        · subst c
          norm_num [tripleOrbifoldQuantity] at hpos
        · have hc7 : 7 ≤ c := by
            by_contra hnot
            have hc6 : c ≤ 6 := by omega
            have hrec : (1 : ℚ) / 6 ≤ 1 / (c : ℚ) :=
              one_div_le_one_div_nat (a := c) (b := 6) hcpos hc6
            have hq : tripleOrbifoldQuantity 2 3 c ≤ 0 := by
              unfold tripleOrbifoldQuantity
              norm_num
              norm_num [one_div] at hrec
              linarith
            exact (not_lt_of_ge hq) hpos
          have hrec : (1 : ℚ) / (c : ℚ) ≤ 1 / 7 :=
            one_div_le_one_div_nat (a := 7) (b := c) (by omega) hc7
          have hq : (1 : ℚ) / 42 ≤ tripleOrbifoldQuantity 2 3 c := by
            unfold tripleOrbifoldQuantity
            norm_num
            norm_num [one_div] at hrec
            linarith
          exact hq
      · have hb4 : 4 ≤ b := by omega
        by_cases hcEq3 : c = 3
        · subst c
          have hb7 : 7 ≤ b := by
            by_contra hnot
            have hb6 : b ≤ 6 := by omega
            have hrec : (1 : ℚ) / 6 ≤ 1 / (b : ℚ) :=
              one_div_le_one_div_nat (a := b) (b := 6) hbpos hb6
            have hq : tripleOrbifoldQuantity 2 b 3 ≤ 0 := by
              unfold tripleOrbifoldQuantity
              norm_num
              norm_num [one_div] at hrec
              linarith
            exact (not_lt_of_ge hq) hpos
          have hrec : (1 : ℚ) / (b : ℚ) ≤ 1 / 7 :=
            one_div_le_one_div_nat (a := 7) (b := b) (by omega) hb7
          have hq : (1 : ℚ) / 42 ≤ tripleOrbifoldQuantity 2 b 3 := by
            unfold tripleOrbifoldQuantity
            norm_num
            norm_num [one_div] at hrec
            linarith
          simpa only [tripleOrbifoldQuantity, add_comm, add_left_comm, add_assoc] using hq
        · have hc4 : 4 ≤ c := by omega
          by_cases hbEq4 : b = 4
          · subst b
            have hc5 : 5 ≤ c := by
              by_contra hnot
              have hc4le : c ≤ 4 := by omega
              have hcEq4 : c = 4 := by omega
              have hq : tripleOrbifoldQuantity 2 4 c = 0 := by
                norm_num [tripleOrbifoldQuantity, hcEq4]
              rw [hq] at hpos
              norm_num at hpos
            have hrec : (1 : ℚ) / (c : ℚ) ≤ 1 / 5 :=
              one_div_le_one_div_nat (a := 5) (b := c) (by omega) hc5
            have hq : (1 : ℚ) / 42 ≤ tripleOrbifoldQuantity 2 4 c := by
              unfold tripleOrbifoldQuantity
              norm_num
              have hsmall : (1 : ℚ) / 42 ≤ 1 / 20 := by norm_num
              norm_num [one_div] at hrec
              linarith
            exact hq
          · have hb5 : 5 ≤ b := by omega
            have hrecB : (1 : ℚ) / (b : ℚ) ≤ 1 / 5 :=
              one_div_le_one_div_nat (a := 5) (b := b) (by omega) hb5
            have hrecC : (1 : ℚ) / (c : ℚ) ≤ 1 / 4 :=
              one_div_le_one_div_nat (a := 4) (b := c) (by omega) hc4
            have hq : (1 : ℚ) / 42 ≤ tripleOrbifoldQuantity 2 b c := by
              unfold tripleOrbifoldQuantity
              norm_num
              have hsmall : (1 : ℚ) / 42 ≤ 1 / 20 := by norm_num
              norm_num [one_div] at hrecB hrecC
              linarith
            exact hq

@[book_ref "p7-rs-thm-hurwitz-bound"]
theorem tripleOrbifoldQuantity_ge_one_42 (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hpos : 0 < tripleOrbifoldQuantity a b c) :
    (1 : ℚ) / 42 ≤ tripleOrbifoldQuantity a b c := by
  by_cases ha2 : a = 2
  · subst a
    exact tripleOrbifoldQuantity_lower_two b c hb hc hpos
  · by_cases hb2 : b = 2
    · have hswap : tripleOrbifoldQuantity a 2 c = tripleOrbifoldQuantity 2 a c := by
        unfold tripleOrbifoldQuantity
        ring
      subst b
      rw [hswap] at hpos
      have hresult := tripleOrbifoldQuantity_lower_two a c ha hc hpos
      rw [hswap]
      exact hresult
    · by_cases hc2 : c = 2
      · have hswap : tripleOrbifoldQuantity a b 2 = tripleOrbifoldQuantity 2 a b := by
          unfold tripleOrbifoldQuantity
          ring
        subst c
        rw [hswap] at hpos
        have hresult := tripleOrbifoldQuantity_lower_two a b ha hb hpos
        rw [hswap]
        exact hresult
      · have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        have hc3 : 3 ≤ c := by omega
        have hnotall : ¬ (a = 3 ∧ b = 3 ∧ c = 3) := by
          intro hall
          have hzero : tripleOrbifoldQuantity a b c = 0 := by
            norm_num [tripleOrbifoldQuantity, hall.1, hall.2.1, hall.2.2]
          rw [hzero] at hpos
          norm_num at hpos
        have hsmall : (1 : ℚ) / 42 ≤ 1 / 12 := by norm_num
        by_cases haEq3 : a = 3
        · by_cases hbEq3 : b = 3
          · have hc4 : 4 ≤ c := by
              by_contra hnot
              have hcEq3 : c = 3 := by omega
              exact hnotall ⟨haEq3, hbEq3, hcEq3⟩
            have hrecA : (1 : ℚ) / (a : ℚ) ≤ 1 / 3 :=
              one_div_le_one_div_nat (a := 3) (b := a) (by omega) ha3
            have hrecB : (1 : ℚ) / (b : ℚ) ≤ 1 / 3 :=
              one_div_le_one_div_nat (a := 3) (b := b) (by omega) hb3
            have hrecC : (1 : ℚ) / (c : ℚ) ≤ 1 / 4 :=
              one_div_le_one_div_nat (a := 4) (b := c) (by omega) hc4
            have hbound : (1 : ℚ) / 12 ≤ tripleOrbifoldQuantity a b c := by
              unfold tripleOrbifoldQuantity
              norm_num
              norm_num [one_div] at hrecA hrecB hrecC
              linarith
            exact le_trans hsmall hbound
          · have hb4 : 4 ≤ b := by omega
            have hrecA : (1 : ℚ) / (a : ℚ) ≤ 1 / 3 :=
              one_div_le_one_div_nat (a := 3) (b := a) (by omega) ha3
            have hrecB : (1 : ℚ) / (b : ℚ) ≤ 1 / 4 :=
              one_div_le_one_div_nat (a := 4) (b := b) (by omega) hb4
            have hrecC : (1 : ℚ) / (c : ℚ) ≤ 1 / 3 :=
              one_div_le_one_div_nat (a := 3) (b := c) (by omega) hc3
            have hbound : (1 : ℚ) / 12 ≤ tripleOrbifoldQuantity a b c := by
              unfold tripleOrbifoldQuantity
              norm_num
              norm_num [one_div] at hrecA hrecB hrecC
              linarith
            exact le_trans hsmall hbound
        · have ha4 : 4 ≤ a := by omega
          have hrecA : (1 : ℚ) / (a : ℚ) ≤ 1 / 4 :=
            one_div_le_one_div_nat (a := 4) (b := a) (by omega) ha4
          have hrecB : (1 : ℚ) / (b : ℚ) ≤ 1 / 3 :=
            one_div_le_one_div_nat (a := 3) (b := b) (by omega) hb3
          have hrecC : (1 : ℚ) / (c : ℚ) ≤ 1 / 3 :=
            one_div_le_one_div_nat (a := 3) (b := c) (by omega) hc3
          have hbound : (1 : ℚ) / 12 ≤ tripleOrbifoldQuantity a b c := by
            unfold tripleOrbifoldQuantity
            norm_num
            norm_num [one_div] at hrecA hrecB hrecC
            linarith
          exact le_trans hsmall hbound
@[book_ref "p7-rs-thm-hurwitz-bound"]
private theorem branchSum_four_lower_of_large (orders : Fin 4 → ℕ)
    (hm : ∀ i, 2 ≤ orders i) (hlarge : ∃ i, 3 ≤ orders i) :
    (13 : ℚ) / 6 ≤ ∑ i : Fin 4, branchContribution (orders i) := by
  classical
  rcases hlarge with ⟨i, hi⟩
  fin_cases i
  · have h0 : (2 : ℚ) / 3 ≤ branchContribution (orders 0) :=
      branchContribution_lower_two_thirds _ (by simpa using hi)
    have h1 : (1 : ℚ) / 2 ≤ branchContribution (orders 1) := branchContribution_lower_half _ (hm 1)
    have h2 : (1 : ℚ) / 2 ≤ branchContribution (orders 2) := branchContribution_lower_half _ (hm 2)
    have h3 : (1 : ℚ) / 2 ≤ branchContribution (orders 3) := branchContribution_lower_half _ (hm 3)
    norm_num [Fin.sum_univ_succ]
    linarith
  · have h0 : (1 : ℚ) / 2 ≤ branchContribution (orders 0) := branchContribution_lower_half _ (hm 0)
    have h1 : (2 : ℚ) / 3 ≤ branchContribution (orders 1) :=
      branchContribution_lower_two_thirds _ (by simpa using hi)
    have h2 : (1 : ℚ) / 2 ≤ branchContribution (orders 2) := branchContribution_lower_half _ (hm 2)
    have h3 : (1 : ℚ) / 2 ≤ branchContribution (orders 3) := branchContribution_lower_half _ (hm 3)
    norm_num [Fin.sum_univ_succ]
    linarith
  · have h0 : (1 : ℚ) / 2 ≤ branchContribution (orders 0) := branchContribution_lower_half _ (hm 0)
    have h1 : (1 : ℚ) / 2 ≤ branchContribution (orders 1) := branchContribution_lower_half _ (hm 1)
    have h2 : (2 : ℚ) / 3 ≤ branchContribution (orders 2) :=
      branchContribution_lower_two_thirds _ (by simpa using hi)
    have h3 : (1 : ℚ) / 2 ≤ branchContribution (orders 3) := branchContribution_lower_half _ (hm 3)
    norm_num [Fin.sum_univ_succ]
    linarith
  · have h0 : (1 : ℚ) / 2 ≤ branchContribution (orders 0) := branchContribution_lower_half _ (hm 0)
    have h1 : (1 : ℚ) / 2 ≤ branchContribution (orders 1) := branchContribution_lower_half _ (hm 1)
    have h2 : (1 : ℚ) / 2 ≤ branchContribution (orders 2) := branchContribution_lower_half _ (hm 2)
    have h3 : (2 : ℚ) / 3 ≤ branchContribution (orders 3) :=
      branchContribution_lower_two_thirds _ (by simpa using hi)
    norm_num [Fin.sum_univ_succ]
    linarith

/-- Every positive quotient orbifold Euler characteristic is at least `1/42`. -/
@[book_ref "p7-rs-thm-hurwitz-bound"]
theorem orbifoldEulerQuantity_ge_one_42 (g₀ r : ℕ) (orders : Fin r → ℕ)
    (hm : ∀ i, 2 ≤ orders i) (hpos : 0 < orbifoldEulerQuantity g₀ r orders) :
    (1 : ℚ) / 42 ≤ orbifoldEulerQuantity g₀ r orders := by
  have hsumLower := branchSum_lower orders hm
  have hsumUpper := branchSum_upper orders hm
  by_cases hg₂ : 2 ≤ g₀
  · have hgQ : (2 : ℚ) ≤ (g₀ : ℚ) := by exact_mod_cast hg₂
    unfold orbifoldEulerQuantity
    linarith
  · have hg₀ : g₀ = 0 ∨ g₀ = 1 := by omega
    rcases hg₀ with rfl | rfl
    · by_cases hrle : r ≤ 2
      · have hrQ : (r : ℚ) ≤ 2 := by exact_mod_cast hrle
        have hnonpos : orbifoldEulerQuantity 0 r orders ≤ 0 := by
          unfold orbifoldEulerQuantity
          norm_num
          linarith
        exact False.elim ((not_lt_of_ge hnonpos) hpos)
      · by_cases hr5 : 5 ≤ r
        · have hrQ : 5 ≤ (r : ℚ) := by exact_mod_cast hr5
          have hbound : (1 : ℚ) / 42 ≤ orbifoldEulerQuantity 0 r orders := by
            unfold orbifoldEulerQuantity
            norm_num
            linarith
          exact hbound
        · by_cases hr4 : r = 4
          · subst r
            have hlarge : ∃ i : Fin 4, 3 ≤ orders i := by
              by_contra hnot
              have hall : ∀ i : Fin 4, orders i = 2 := by
                intro i
                have htwo := hm i
                have hnoti : ¬ 3 ≤ orders i := by
                  intro hi
                  exact hnot ⟨i, hi⟩
                omega
              have hzero : orbifoldEulerQuantity 0 4 orders = 0 := by
                norm_num [orbifoldEulerQuantity, branchContribution, hall, Fin.sum_univ_succ]
              rw [hzero] at hpos
              norm_num at hpos
            have hsum := branchSum_four_lower_of_large orders hm hlarge
            have hbound : (1 : ℚ) / 42 ≤ orbifoldEulerQuantity 0 4 orders := by
              unfold orbifoldEulerQuantity
              norm_num
              have hsmall : (1 : ℚ) / 42 ≤ 1 / 6 := by norm_num
              linarith
            exact hbound
          · have hrle4 : r ≤ 4 := by omega
            have hr3 : r = 3 := by omega
            subst r
            let a := orders 0
            let b := orders 1
            let c := orders 2
            have ha : 2 ≤ a := hm 0
            have hb : 2 ≤ b := hm 1
            have hc : 2 ≤ c := hm 2
            have hsumEq : (∑ i : Fin 3, branchContribution (orders i)) =
                branchContribution a + branchContribution b + branchContribution c := by
              simp [Fin.sum_univ_succ, a, b, c, add_assoc]
            have hqEq : orbifoldEulerQuantity 0 3 orders = tripleOrbifoldQuantity a b c := by
              unfold orbifoldEulerQuantity tripleOrbifoldQuantity
              rw [hsumEq]
              simp [branchContribution, a, b, c]
              ring
            have htriplePos : 0 < tripleOrbifoldQuantity a b c := by
              rw [← hqEq]
              exact hpos
            have htriple := tripleOrbifoldQuantity_ge_one_42 a b c ha hb hc htriplePos
            rw [hqEq]
            exact htriple
    · by_cases hr0 : r = 0
      · subst r
        have hzero : orbifoldEulerQuantity 1 0 orders = 0 := by
          simp [orbifoldEulerQuantity]
        rw [hzero] at hpos
        norm_num at hpos
      · have hr1 : 1 ≤ r := by omega
        have hrQ : 1 ≤ (r : ℚ) := by exact_mod_cast hr1
        have hbound : (1 : ℚ) / 42 ≤ orbifoldEulerQuantity 1 r orders := by
          unfold orbifoldEulerQuantity
          norm_num
          linarith
        exact hbound

/-- The branch signature `(2,3,7)` attains the sharp arithmetic minimum `1/42`. -/
@[book_ref "p7-rs-thm-hurwitz-bound"]
theorem orbifoldEulerQuantity_signature_237 :
    orbifoldEulerQuantity 0 3 (fun i => if i.val = 0 then 2 else if i.val = 1 then 3 else 7) =
      (1 : ℚ) / 42 := by
  norm_num [orbifoldEulerQuantity, branchContribution, Fin.sum_univ_succ]

/-- The sharp Hurwitz inequality follows from the quotient Riemann–Hurwitz relation. -/
@[book_ref "p7-rs-thm-hurwitz-bound"]
theorem hurwitz_bound_from_orbifold_data (g g₀ N r : ℕ) (orders : Fin r → ℕ)
    (hg : 2 ≤ g) (hN : 0 < N) (hm : ∀ i, 2 ≤ orders i)
    (hrh : ((2 * (g : ℚ) - 2) / (N : ℚ)) = orbifoldEulerQuantity g₀ r orders) :
    N ≤ 84 * (g - 1) := by
  have hNQ : 0 < (N : ℚ) := by exact_mod_cast hN
  have hgQ : 2 ≤ (g : ℚ) := by exact_mod_cast hg
  have hnum : 0 < 2 * (g : ℚ) - 2 := by nlinarith
  have hQpos : 0 < orbifoldEulerQuantity g₀ r orders := by
    rw [← hrh]
    exact div_pos hnum hNQ
  have hmin := orbifoldEulerQuantity_ge_one_42 g₀ r orders hm hQpos
  have hratio : (1 : ℚ) / 42 ≤ (2 * (g : ℚ) - 2) / (N : ℚ) := by
    calc
      (1 : ℚ) / 42 ≤ orbifoldEulerQuantity g₀ r orders := hmin
      _ = (2 * (g : ℚ) - 2) / (N : ℚ) := hrh.symm
  have hmul : ((1 : ℚ) / 42) * (N : ℚ) ≤ 2 * (g : ℚ) - 2 :=
    (le_div_iff₀ hNQ).mp hratio
  have hboundQ : (N : ℚ) ≤ 84 * ((g : ℚ) - 1) := by nlinarith
  have hcast : ((84 * (g - 1) : ℕ) : ℚ) = 84 * ((g : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ g)]
    norm_num
  have hbound : (N : ℚ) ≤ ((84 * (g - 1) : ℕ) : ℚ) := by
    rw [hcast]
    exact hboundQ
  exact_mod_cast hbound
/-- The hyperelliptic genus identity is the degree-two, `2g+2`-branch-point instance of Riemann–Hurwitz. -/
@[book_ref "p7-rs-thm-riemann-hurwitz"]
theorem hyperelliptic_genus_from_riemann_hurwitz (gX g : ℕ)
    (h : 2 * (gX : ℤ) - 2 = 2 * (-2 : ℤ) + (2 * (g : ℤ) + 2)) : gX = g := by
  omega
end

end ComplexHarmonicAnalysis.RiemannSurfaces
