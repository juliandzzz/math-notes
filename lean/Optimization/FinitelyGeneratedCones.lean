module

public import Mathlib
public meta import WebMeta

@[expose] public section

/-! # Finitely generated convex cones

Closedness follows by reducing a nonnegative combination to independent generators,
then taking a finite union of closed simplicial cones. The resulting separation API
is shared by the optimality and linear programming chapters. -/

namespace Optimization.FinitelyGeneratedCones

open scoped BigOperators

private theorem exists_conic_combination_linearIndepOn
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ s : Finset ι, ∃ b : ι → ℝ, (∀ i ∈ s, 0 ≤ b i) ∧
      (∑ i ∈ s, b i • v i = ∑ i, a i • v i) ∧ LinearIndepOn ℝ v s := by
  classical
  let P : ℕ → Prop := fun k => ∃ s : Finset ι, s.card = k ∧ ∃ b : ι → ℝ,
    (∀ i ∈ s, 0 ≤ b i) ∧ ∑ i ∈ s, b i • v i = ∑ i, a i • v i
  have hP : ∃ k, P k := by
    refine ⟨Fintype.card ι, Finset.univ, ?_, a, ?_, ?_⟩
    · simp
    · intro i hi
      exact ha i
    · simp
  obtain ⟨s, hs, b, hb, hbsum⟩ := Nat.find_spec hP
  have hbpos : ∀ i ∈ s, 0 < b i := by
    intro i hi
    have hnonneg := hb i hi
    by_contra hnot
    have hz : b i = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
    have hsmall : P (s.erase i).card := by
      refine ⟨s.erase i, rfl, b, ?_, ?_⟩
      · intro j hj
        exact hb j (Finset.mem_of_mem_erase hj)
      · calc
          (∑ j ∈ s.erase i, b j • v j) = (∑ j ∈ s.erase i, b j • v j) + b i • v i := by simp [hz]
          _ = ∑ j ∈ s, b j • v j := Finset.sum_erase_add s (fun j => b j • v j) hi
          _ = ∑ j, a j • v j := hbsum
    have hmin := Nat.find_min' hP hsmall
    rw [← hs] at hmin
    have hlt : (s.erase i).card < s.card := by
      rw [Finset.card_erase_of_mem hi]
      have hcardpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    omega
  have hli : LinearIndepOn ℝ v s := by
    by_contra hnot
    obtain ⟨d, hd, i0, hi0, hdi0⟩ := (not_linearIndepOn_finset_iff).mp hnot
    let d' : ι → ℝ := if 0 < d i0 then d else fun i => -d i
    have hdpos : 0 < d' i0 := by
      dsimp [d']
      split_ifs with h
      · exact h
      · have hlt : d i0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hdi0
        linarith
    have hdrel : ∑ i ∈ s, d' i • v i = 0 := by
      dsimp [d']
      split_ifs with h
      · exact hd
      · calc
          (∑ i ∈ s, (-d i) • v i) = -(∑ i ∈ s, d i • v i) := by simp
          _ = 0 := by rw [hd]; simp
    let pos : Finset ι := s.filter (fun i => 0 < d' i)
    have hi0pos : i0 ∈ pos := by simp [pos, hi0, hdpos]
    obtain ⟨j, hj, hratio⟩ := pos.exists_min_image (fun i => b i / d' i) ⟨i0, hi0pos⟩
    have hjmem := Finset.mem_filter.mp hj
    have hb_j : 0 < b j := hbpos j hjmem.1
    have hd_j : 0 < d' j := hjmem.2
    let t : ℝ := b j / d' j
    have ht : 0 < t := div_pos hb_j hd_j
    let b' : ι → ℝ := fun i => b i - t * d' i
    have hb'_nonneg : ∀ i ∈ s, 0 ≤ b' i := by
      intro i hi
      by_cases hdi : 0 < d' i
      · have hr := hratio i (Finset.mem_filter.mpr ⟨hi, hdi⟩)
        have hprod : b j * d' i ≤ b i * d' j := (div_le_div_iff₀ hd_j hdi).mp hr
        have hbound : t * d' i ≤ b i := by
          dsimp [t]
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ hd_j).2 (by nlinarith)
        dsimp [b']
        linarith
      · have hdi' : d' i ≤ 0 := le_of_not_gt hdi
        have hmul : t * d' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hdi'
        dsimp [b']
        linarith [hb i hi]
    have hb'_zero : b' j = 0 := by
      dsimp [b', t]
      field_simp [ne_of_gt hd_j]; ring
    have hbsum' : ∑ i ∈ s, b' i • v i = ∑ i ∈ s, b i • v i := by
      calc
        (∑ i ∈ s, b' i • v i) = ∑ i ∈ s, (b i • v i - t • (d' i • v i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [b', sub_smul, mul_smul]
        _ = (∑ i ∈ s, b i • v i) - t • (∑ i ∈ s, d' i • v i) := by rw [Finset.sum_sub_distrib, Finset.smul_sum]
        _ = ∑ i ∈ s, b i • v i := by rw [hdrel]; simp
    have hbsum_erase : ∑ i ∈ s.erase j, b' i • v i = ∑ i, a i • v i := by
      calc
        (∑ i ∈ s.erase j, b' i • v i) = (∑ i ∈ s.erase j, b' i • v i) + b' j • v j := by simp [hb'_zero]
        _ = ∑ i ∈ s, b' i • v i := Finset.sum_erase_add s (fun i => b' i • v i) hjmem.1
        _ = ∑ i ∈ s, b i • v i := hbsum'
        _ = ∑ i, a i • v i := hbsum
    have hsmall : P (s.erase j).card := by
      refine ⟨s.erase j, rfl, b', ?_, hbsum_erase⟩
      intro i hi
      exact hb'_nonneg i (Finset.mem_of_mem_erase hi)
    have hmin := Nat.find_min' hP hsmall
    rw [← hs] at hmin
    have hlt : (s.erase j).card < s.card := by
      rw [Finset.card_erase_of_mem hjmem.1]
      have hcardpos : 0 < s.card := Finset.card_pos.mpr ⟨j, hjmem.1⟩
      omega
    omega
  exact ⟨s, b, hb, hbsum, hli⟩
def conicHull {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) : Set E :=
  {y | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • v i = y}

private def conicLinearMap {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) (s : Finset ι) :
    (s → ℝ) →ₗ[ℝ] E where
  toFun a := ∑ i ∈ s.attach, a i • v i.val
  map_add' a b := by simp [Finset.sum_add_distrib, add_smul]
  map_smul' r a := by simp [Finset.smul_sum, mul_smul]

private def conicPiece {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) (s : Finset ι) : Set E :=
    conicLinearMap v s '' {a : s → ℝ | ∀ i, 0 ≤ a i}

private theorem conicPiece_isClosed {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (v : ι → E) (s : Finset ι) (hs : LinearIndepOn ℝ v s) : IsClosed (conicPiece v s) := by
  classical
  let L := conicLinearMap v s
  have hli : LinearIndependent ℝ (fun i : s => v i.val) := by
    exact hs
  have hinj : Function.Injective L := by
    intro a b hab
    apply funext
    intro i
    apply sub_eq_zero.mp
    have hsum : ∑ j : s, (a j - b j) • v j.val = 0 := by
      have h : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
      change ∑ j, (a j - b j) • v j.val = 0
      exact h
    exact (Fintype.linearIndependent_iff.mp hli) (a - b) hsum i
  have hclosedEmb : Topology.IsClosedEmbedding L :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hpositive : IsClosed {a : s → ℝ | ∀ i, 0 ≤ a i} := by
    have heq : {a : s → ℝ | ∀ i, 0 ≤ a i} =
        ⋂ i, (fun a : s → ℝ => a i) ⁻¹' Set.Ici (0 : ℝ) := by
      ext a
      simp [Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
  change IsClosed (L '' {a : s → ℝ | ∀ i, 0 ≤ a i})
  exact hclosedEmb.isClosed_iff_image_isClosed.mp hpositive

private theorem conicHull_eq_union_independent {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (v : ι → E) :
    conicHull v = ⋃ s ∈ {s : Finset ι | LinearIndepOn ℝ v s}, conicPiece v s := by
  classical
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨s, b, hb, hbsum, hli⟩ := exists_conic_combination_linearIndepOn v a ha
    refine Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hli, ?_⟩⟩
    let z : s → ℝ := fun i => b i.val
    have hz : ∀ i, 0 ≤ z i := fun i => hb i.val i.property
    have hmap : conicLinearMap v s z = ∑ i ∈ s, b i • v i := by
      dsimp [conicLinearMap, z]
      exact Finset.sum_attach s (fun i => b i • v i)
    change (∑ i, a i • v i) ∈ conicLinearMap v s '' {z : s → ℝ | ∀ i, 0 ≤ z i}
    exact ⟨z, hz, hmap.trans hbsum⟩
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨s, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hli, hy⟩
    change ∃ z : s → ℝ, (∀ i, 0 ≤ z i) ∧ conicLinearMap v s z = y at hy
    rcases hy with ⟨z, hz, hzy⟩
    let a : ι → ℝ := fun i => if hi : i ∈ s then z ⟨i, hi⟩ else 0
    refine ⟨a, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ s
      · simpa [a, hi] using hz ⟨i, hi⟩
      · simp [a, hi]
    · calc
        (∑ i, a i • v i) = ∑ i ∈ s, a i • v i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ s)
          intro i hi hni
          simp [a, hni]
        _ = conicLinearMap v s z := by
          dsimp [conicLinearMap]
          rw [← Finset.sum_attach s (fun i => a i • v i)]
          apply Finset.sum_congr rfl
          intro i hi
          simp [a]
        _ = y := hzy
theorem conicHull_isClosed {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (v : ι → E) : IsClosed (conicHull v) := by
  classical
  let S : Set (Finset ι) := {s | LinearIndepOn ℝ v s}
  have hS : S.Finite := Set.Finite.subset Set.finite_univ (by intro s hs; exact Set.mem_univ s)
  rw [conicHull_eq_union_independent v]
  apply hS.isClosed_biUnion
  intro s hs
  exact conicPiece_isClosed v s hs

/-- The convex cone of nonnegative combinations of a finite family. -/
def conicHullCone {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) : ConvexCone ℝ E where
  carrier := conicHull v
  smul_mem' := by
    rintro r hr x ⟨a, ha, rfl⟩
    exact ⟨fun i => r * a i, fun i => mul_nonneg hr.le (ha i), by
      simp [Finset.smul_sum, mul_smul]⟩
  add_mem' := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    exact ⟨fun i => a i + b i, fun i => add_nonneg (ha i) (hb i), by
      simp [Finset.sum_add_distrib, add_smul]⟩

/-- Strict separation from a finite conic hull by a functional nonnegative on the generators. -/
theorem exists_conicHull_separator {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) {x : E} (hx : x ∉ conicHull v) :
    ∃ f : E →L[ℝ] ℝ, (∀ i, 0 ≤ f (v i)) ∧ f x < 0 := by
  classical
  let C := conicHullCone v
  have hC : (C : Set E).Nonempty := ⟨0, fun _ => 0, by simp, by simp⟩
  obtain ⟨K, hK⟩ := ConvexCone.canLift.prf C ⟨hC, conicHull_isClosed v⟩
  have memK (y : E) : y ∈ K ↔ y ∈ conicHull v := by
    change y ∈ (K : ConvexCone ℝ E) ↔ _
    rw [hK]
    rfl
  obtain ⟨f, hf, hfx⟩ := K.hyperplane_separation_point (mt (memK x).mp hx)
  refine ⟨f, ?_, hfx⟩
  intro i
  apply hf (v i) ((memK (v i)).mpr ?_)
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp [Finset.sum_ite_eq']

open scoped Matrix in
private def mixedCone {p r n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ y : Fin p → ℝ, (∀ i, 0 ≤ y i) ∧ ∃ z : Fin r → ℝ, w = Aᵀ *ᵥ y + Bᵀ *ᵥ z}

private def mixedGenerator {p r n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) : Sum (Fin p) (Sum (Fin r) (Fin r)) → (Fin n → ℝ)
  | .inl i => A i
  | .inr (.inl j) => B j
  | .inr (.inr j) => -B j

open scoped Matrix in
private theorem mixedGenerator_sum {p r n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) (a : Sum (Fin p) (Sum (Fin r) (Fin r)) → ℝ) :
    (∑ i, a i • mixedGenerator A B i) =
      Aᵀ *ᵥ (fun i => a (.inl i)) + Bᵀ *ᵥ (fun j => a (.inr (.inl j)) - a (.inr (.inr j))) := by
  ext i
  simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, mixedGenerator, Pi.neg_apply,
    Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul, mul_neg, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp only [mul_comm (A _ _) _, mul_comm (B _ _) _]
  ring

open scoped Matrix in
private theorem mixedCone_eq_conicHull {p r n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) : mixedCone A B = conicHull (mixedGenerator A B) := by
  ext w
  constructor
  · rintro ⟨y, hy, z, rfl⟩
    let a : Sum (Fin p) (Sum (Fin r) (Fin r)) → ℝ :=
      Sum.elim y (Sum.elim (fun j => max (z j) 0) (fun j => max (-z j) 0))
    refine ⟨a, ?_, ?_⟩
    · rintro (i | (j | j))
      · exact hy i
      · exact le_max_right _ _
      · exact le_max_right _ _
    · rw [mixedGenerator_sum]
      suffices (fun j => a (.inr (.inl j)) - a (.inr (.inr j))) = z by rw [this]; rfl
      funext j
      change max (z j) 0 - max (-z j) 0 = z j
      by_cases hj : 0 ≤ z j
      · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
      · rw [max_eq_right (le_of_not_ge hj), max_eq_left (neg_nonneg.mpr (le_of_not_ge hj)), zero_sub, neg_neg]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => a (.inl i), fun i => ha (.inl i),
      fun j => a (.inr (.inl j)) - a (.inr (.inr j)), mixedGenerator_sum A B a⟩

open scoped Matrix in
/-- Closedness and duality of a finitely generated cone with free equality multipliers. -/
@[book_ref "oc-u3-lem-farkas-cone"]
theorem finitely_generated_cone_closed_duality {p r n : ℕ}
    (A : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin r) (Fin n) ℝ) :
    let K := {w : Fin n → ℝ | ∃ y : Fin p → ℝ, (∀ i, 0 ≤ y i) ∧
      ∃ z : Fin r → ℝ, w = Aᵀ *ᵥ y + Bᵀ *ᵥ z}
    IsClosed K ∧ Convex ℝ K ∧ ∀ w,
      w ∈ K ↔ ∀ d : Fin n → ℝ, (∀ i, 0 ≤ (A *ᵥ d) i) → B *ᵥ d = 0 → 0 ≤ w ⬝ᵥ d := by
  classical
  change IsClosed (mixedCone A B) ∧ Convex ℝ (mixedCone A B) ∧ ∀ w,
    w ∈ mixedCone A B ↔ ∀ d : Fin n → ℝ,
      (∀ i, 0 ≤ (A *ᵥ d) i) → B *ᵥ d = 0 → 0 ≤ w ⬝ᵥ d
  rw [mixedCone_eq_conicHull]
  refine ⟨conicHull_isClosed _, (conicHullCone (mixedGenerator A B)).convex, ?_⟩
  intro w
  constructor
  · rintro ⟨a, ha, rfl⟩ d hA hB
    rw [sum_dotProduct]
    apply Finset.sum_nonneg
    intro i _
    rw [smul_dotProduct, smul_eq_mul]
    refine mul_nonneg (ha i) ?_
    rcases i with (i | (j | j))
    · exact hA i
    · exact (congrFun hB j).ge
    · rw [mixedGenerator, neg_dotProduct]
      exact neg_nonneg.mpr (congrFun hB j).le
  · intro h
    by_contra hw
    obtain ⟨f, hf, hwf⟩ := exists_conicHull_separator (mixedGenerator A B) hw
    let d : Fin n → ℝ := fun i => f (Pi.single i 1)
    have hfd (w : Fin n → ℝ) : f w = w ⬝ᵥ d := by
      have hwb : (∑ i, w i • Pi.single i (1 : ℝ)) = w := by
        ext j
        simp [Pi.single_apply]
      calc
        f w = f (∑ i, w i • Pi.single i (1 : ℝ)) := congrArg f hwb.symm
        _ = w ⬝ᵥ d := by simp [d, dotProduct, smul_eq_mul]
    have hA (i : Fin p) : 0 ≤ (A *ᵥ d) i := by
      simpa only [hfd, mixedGenerator, Matrix.mulVec] using hf (.inl i)
    have hB : B *ᵥ d = 0 := by
      ext j
      change (B j ⬝ᵥ d) = 0
      apply le_antisymm
      · have hj := hf (.inr (.inr j))
        simp only [hfd, mixedGenerator, neg_dotProduct, neg_nonneg] at hj
        exact hj
      · simpa only [hfd, mixedGenerator] using hf (.inr (.inl j))
    exact hwf.not_ge ((hfd w).symm ▸ h d hA hB)

end Optimization.FinitelyGeneratedCones
