module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.CommunicationAndQueryComplexity

open scoped BigOperators

/-- A combinatorial rectangle is a product of a row set and a column set. -/
@[book_ref "p16-cq-def-comm"]
structure CommunicationRectangle (X Y : Type*) where
  left : Finset X
  right : Finset Y

/-- Membership in a combinatorial rectangle. -/
@[book_ref "p16-cq-def-comm"]
def InRectangle {X Y : Type*} (r : CommunicationRectangle X Y) (p : X × Y) : Prop :=
  p.1 ∈ r.left ∧ p.2 ∈ r.right

/-- A monochromatic rectangle for a Boolean communication problem. -/
@[book_ref "p16-cq-def-comm"]
def IsMonochromatic {X Y : Type*} (f : X → Y → Bool)
    (r : CommunicationRectangle X Y) : Prop :=
  ∃ b, ∀ x ∈ r.left, ∀ y ∈ r.right, f x y = b

/-- A deterministic protocol represented by its disjoint monochromatic leaf rectangles.
The finite leaf family is the standard transcript/rectangle representation of a deterministic protocol. -/
@[book_ref "p16-cq-def-comm"]
structure DeterministicProtocol (X Y : Type*) [Fintype X] [Fintype Y]
    (f : X → Y → Bool) where
  cost : ℕ
  leafCount : ℕ
  leaves : Fin leafCount → CommunicationRectangle X Y
  output : Fin leafCount → Bool
  leafBound : leafCount ≤ 2 ^ cost
  covers : ∀ x y, ∃ i, x ∈ (leaves i).left ∧ y ∈ (leaves i).right
  disjoint : ∀ i j, i ≠ j → ∀ x y,
    x ∈ (leaves i).left → y ∈ (leaves i).right →
    ¬ (x ∈ (leaves j).left ∧ y ∈ (leaves j).right)
  computes : ∀ i x y, x ∈ (leaves i).left → y ∈ (leaves i).right → f x y = output i

/-- The communication matrix of a Boolean function, embedded into the reals. -/
@[book_ref "p16-cq-def-comm"]
def communicationMatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

/-- The characteristic matrix of a combinatorial rectangle. -/
def rectIndicator {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) : Matrix X Y ℝ :=
  Matrix.vecMulVec (fun x => if x ∈ A then 1 else 0)
    (fun y => if y ∈ B then 1 else 0)

/-- Matrix rank is subadditive for rectangular matrices over a field. -/
theorem rank_add_le {X Y : Type*} [Fintype X] [Fintype Y]
    {K : Type*} [Field K] (A B : Matrix X Y K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  calc
    Module.finrank K ↥(LinearMap.range (A + B).mulVecLin) ≤
        Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) := by
      apply Submodule.finrank_mono
      rw [Matrix.mulVecLin_add]
      exact LinearMap.range_add_le A.mulVecLin B.mulVecLin
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- Rank is subadditive over finite sums of matrices. -/
theorem rank_finset_sum_le {X Y I : Type*} [Fintype X] [Fintype Y]
    {K : Type*} [Field K] (s : Finset I) (M : I → Matrix X Y K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (rank_add_le (M i) (∑ j ∈ s, M j)).trans
        (Nat.add_le_add_left ih _)

/-- Each rectangle indicator has rank at most one. -/
theorem rank_rectIndicator_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y) :
    (rectIndicator A B).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

/-- A sum of `L` monochromatic rectangle matrices has rank at most `L`.
This is the matrix-rank core of the deterministic communication lower bound. -/
@[book_ref "p16-cq-thm-comm-lb"]
theorem rank_rectangle_sum_le {X Y I : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (s : Finset I)
    (A : I → Finset X) (B : I → Finset Y) :
    (∑ i ∈ s, rectIndicator (A i) (B i)).rank ≤ s.card := by
  calc
    _ ≤ ∑ i ∈ s, (rectIndicator (A i) (B i)).rank := rank_finset_sum_le s _
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => rank_rectIndicator_le_one (A i) (B i)
    _ = s.card := by simp

/-- Rank lower-bound core: any decomposition of a communication matrix into `L` one-rectangles
forces its rank to be at most `L`. -/
@[book_ref "p16-cq-thm-comm-lb"]
theorem communication_rank_bound_of_rectangles {X Y I : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℝ) (s : Finset I)
    (A : I → Finset X) (B : I → Finset Y)
    (hM : M = ∑ i ∈ s, rectIndicator (A i) (B i)) :
    M.rank ≤ s.card := by
  rw [hM]
  exact rank_rectangle_sum_le s A B

/-- A finite family of rectangles cannot cover more fooling-set points than it has members. -/
@[book_ref "p16-cq-thm-comm-lb"]
theorem foolingSet_card_le_rectangles {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (F : Finset (X × Y)) (rect : I → Finset X × Finset Y)
    (good : X → Y → Prop)
    (hfool : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      ¬ good p.1 q.2 ∨ ¬ good q.1 p.2)
    (hmono : ∀ i x y, x ∈ (rect i).1 → y ∈ (rect i).2 → good x y)
    (hcover : ∀ p ∈ F, ∃ i, p.1 ∈ (rect i).1 ∧ p.2 ∈ (rect i).2) :
    F.card ≤ Fintype.card I := by
  classical
  let pick : {p // p ∈ F} → I :=
    fun p => Classical.choose (hcover p.val p.property)
  have hpick (p : {p // p ∈ F}) :
      pick p |> fun i => p.val.1 ∈ (rect i).1 ∧ p.val.2 ∈ (rect i).2 :=
    Classical.choose_spec (hcover p.val p.property)
  have hinj : Function.Injective pick := by
    intro p q hpq
    by_contra hne
    have hv : p.val ≠ q.val := fun he => hne (Subtype.ext he)
    rcases hpick p with ⟨hpX, hpY⟩
    rcases hpick q with ⟨hqX, hqY⟩
    have hqY' : q.val.2 ∈ (rect (pick p)).2 := by simpa [hpq] using hqY
    have hqX' : q.val.1 ∈ (rect (pick p)).1 := by simpa [hpq] using hqX
    have h₁ : good p.val.1 q.val.2 := hmono (pick p) p.val.1 q.val.2 hpX hqY'
    have h₂ : good q.val.1 p.val.2 := hmono (pick p) q.val.1 p.val.2 hqX' hpY
    rcases hfool p.val p.property q.val q.property hv with hbad | hbad <;> contradiction
  calc
    F.card = Fintype.card {p // p ∈ F} := (Fintype.card_coe F).symm
    _ ≤ Fintype.card I := Fintype.card_le_of_injective pick hinj

/-- Fooling-set lower bound for a deterministic protocol, in exponentiated form.
A fooling set of size `k` forces at least `k` leaves, hence `k ≤ 2^cost`. -/
@[book_ref "p16-cq-thm-comm-lb"]
theorem protocol_fooling_set_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (P : DeterministicProtocol X Y f)
    (F : Finset (X × Y)) (b : Bool)
    (hval : ∀ p ∈ F, f p.1 p.2 = b)
    (hfool : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      f p.1 q.2 ≠ b ∨ f q.1 p.2 ≠ b) :
    F.card ≤ 2 ^ P.cost := by
  classical
  let I := {i : Fin P.leafCount // P.output i = b}
  let rect : I → Finset X × Finset Y := fun i =>
    ((P.leaves i.1).left, (P.leaves i.1).right)
  have hmono : ∀ i x y, x ∈ (rect i).1 → y ∈ (rect i).2 → f x y = b := by
    intro i x y hx hy
    exact (P.computes i.1 x y hx hy).trans i.2
  have hcover : ∀ p ∈ F, ∃ i : I, p.1 ∈ (rect i).1 ∧ p.2 ∈ (rect i).2 := by
    intro p hp
    obtain ⟨i, hiX, hiY⟩ := P.covers p.1 p.2
    have hiout : P.output i = b := by
      calc P.output i = f p.1 p.2 := (P.computes i p.1 p.2 hiX hiY).symm
        _ = b := hval p hp
    exact ⟨⟨i, hiout⟩, hiX, hiY⟩
  have hrect := foolingSet_card_le_rectangles F rect (fun x y => f x y = b) hfool
    hmono hcover
  calc
    F.card ≤ Fintype.card I := hrect
    _ ≤ P.leafCount := by
      simpa [I] using
        (Fintype.card_le_of_injective (fun i : I => i.1) Subtype.val_injective)
    _ ≤ 2 ^ P.cost := P.leafBound

/-- Unnormalized signed sum of a matrix over a combinatorial rectangle. -/
@[book_ref "p16-cq-thm-discrepancy"]
def rectangleSum {X Y : Type*} (H : X → Y → ℝ) (r : CommunicationRectangle X Y) : ℝ :=
  ∑ x ∈ r.left, ∑ y ∈ r.right, H x y

/-- The normalized correlation between a leaf-rectangle protocol and a real sign matrix. -/
@[book_ref "p16-cq-thm-discrepancy"]
noncomputable def protocolCorrelation {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (P : DeterministicProtocol X Y f) (H : X → Y → ℝ) : ℝ :=
  (∑ i : Fin P.leafCount, (if P.output i then 1 else -1) * rectangleSum H (P.leaves i)) /
    ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))

/-- A normalized discrepancy upper bound, stated directly on all rectangles. -/
@[book_ref "p16-cq-thm-discrepancy"]
def HasRectangleDiscrepancyBound {X Y : Type*} [Fintype X] [Fintype Y]
    (H : X → Y → ℝ) (δ : ℝ) : Prop :=
  ∀ A : Finset X, ∀ B : Finset Y,
    |rectangleSum H ⟨A, B⟩| ≤ δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))

/-- The correlation of an `L`-leaf protocol is bounded by `L` times rectangle discrepancy.
This is the finite counting step in the discrepancy lower bound. -/
@[book_ref "p16-cq-thm-discrepancy"]
theorem protocol_correlation_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    (P : DeterministicProtocol X Y f) (H : X → Y → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hdisc : HasRectangleDiscrepancyBound H δ) :
    |protocolCorrelation P H| ≤ (P.leafCount : ℝ) * δ := by
  classical
  let N : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty X›))
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty Y›))
  have hterm (i : Fin P.leafCount) :
      |(if P.output i then 1 else -1) * rectangleSum H (P.leaves i)| ≤ δ * N := by
    rw [abs_mul]
    have hsign : |(if P.output i then (1 : ℝ) else -1)| = 1 := by
      cases P.output i <;> norm_num
    rw [hsign]
    simpa [N] using hdisc (P.leaves i).left (P.leaves i).right
  have hsum :
      |∑ i : Fin P.leafCount, (if P.output i then 1 else -1) * rectangleSum H (P.leaves i)| ≤
        (P.leafCount : ℝ) * δ * N := by
    calc
      |∑ i : Fin P.leafCount, (if P.output i then 1 else -1) * rectangleSum H (P.leaves i)| ≤
          ∑ i : Fin P.leafCount, |(if P.output i then 1 else -1) * rectangleSum H (P.leaves i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin P.leafCount, δ * N := Finset.sum_le_sum fun i hi => hterm i
      _ = (P.leafCount : ℝ) * δ * N := by simp [mul_assoc]
  unfold protocolCorrelation
  change |(∑ i : Fin P.leafCount, (if P.output i then 1 else -1) * rectangleSum H (P.leaves i)) / N| ≤ _
  rw [abs_div, abs_of_pos hN]
  rw [div_le_iff₀ hN]
  simpa [mul_assoc] using hsum

/-- Lindsey's Cauchy--Schwarz bound for a matrix with orthogonal columns.
For a `q × q` matrix with column inner products `q I`, every rectangular sum
has magnitude at most `q^(3/2)`, recorded without square roots. -/
@[book_ref "p16-cq-thm-discrepancy"]
theorem lindsey_rectangle_bound {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (H : X → Y → ℝ)
    (hcard : Fintype.card X = Fintype.card Y)
    (horth : ∀ y z, (∑ x : X, H x y * H x z) =
      if y = z then (Fintype.card X : ℝ) else 0)
    (A : Finset X) (B : Finset Y) :
    |(∑ x ∈ A, ∑ y ∈ B, H x y)| ^ 2 ≤ (Fintype.card X : ℝ) ^ 3 := by
  classical
  let N : ℝ := (Fintype.card X : ℝ)
  let g : X → ℝ := fun x => ∑ y ∈ B, H x y
  have htotal : (∑ x : X, g x ^ 2) = (B.card : ℝ) * N := by
    have hg (x : X) : g x ^ 2 = ∑ y ∈ B, ∑ z ∈ B, H x y * H x z := by
      dsimp [g]
      rw [pow_two]
      exact Finset.sum_mul_sum B B (fun y => H x y) (fun z => H x z)
    calc
      (∑ x : X, g x ^ 2) = ∑ x : X, ∑ y ∈ B, ∑ z ∈ B, H x y * H x z := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hg x
      _ = ∑ y ∈ B, ∑ x : X, ∑ z ∈ B, H x y * H x z := by
        exact Finset.sum_comm (s := Finset.univ) (t := B)
          (f := fun x y => ∑ z ∈ B, H x y * H x z)
      _ = ∑ y ∈ B, ∑ z ∈ B, ∑ x : X, H x y * H x z := by
        apply Finset.sum_congr rfl
        intro y hy
        exact Finset.sum_comm (s := Finset.univ) (t := B)
          (f := fun x z => H x y * H x z)
      _ = ∑ y ∈ B, ∑ z ∈ B, if y = z then N else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro z hz
        simpa [N] using horth y z
      _ = (B.card : ℝ) * N := by simp [N]
  have hA : (A.card : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast Finset.card_le_univ A
  have hB : (B.card : ℝ) ≤ N := by
    calc
      (B.card : ℝ) ≤ Fintype.card Y := by exact_mod_cast Finset.card_le_univ B
      _ = Fintype.card X := by rw [hcard]
      _ = N := by rfl
  have hEnergy : (∑ x ∈ A, g x ^ 2) ≤ ∑ x : X, g x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (by
      intro x hx hxA
      exact sq_nonneg (g x))
  have hCS := sq_sum_le_card_mul_sum_sq (s := A) (f := g)
  have hsumSq : (∑ x ∈ A, g x) ^ 2 ≤ N ^ 3 := by
    calc
      (∑ x ∈ A, g x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, g x ^ 2 := hCS
      _ ≤ N * ∑ x ∈ A, g x ^ 2 := mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun x hx => sq_nonneg (g x))
      _ ≤ N * ∑ x : X, g x ^ 2 := mul_le_mul_of_nonneg_left hEnergy (by positivity)
      _ = N * ((B.card : ℝ) * N) := by rw [htotal]
      _ ≤ N ^ 3 := by
        have hBmul := mul_le_mul_of_nonneg_right hB (sq_nonneg N)
        nlinarith [hBmul]
  have hrect : rectangleSum H ⟨A, B⟩ = ∑ x ∈ A, g x := by
    simp [rectangleSum, g]
  calc
    |(∑ x ∈ A, ∑ y ∈ B, H x y)| ^ 2 = (∑ x ∈ A, g x) ^ 2 := by
      rw [← hrect, sq_abs]
    _ ≤ N ^ 3 := hsumSq
    _ = (Fintype.card X : ℝ) ^ 3 := by rfl

/-- Huang's finite-dimensional dimension-intersection lemma. -/
@[book_ref "p16-cq-thm-huang"]
theorem large_subspaces_intersect_nontrivially
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Submodule K V)
    (hsize : Module.finrank K ↥U + Module.finrank K ↥W > Module.finrank K V) :
    ∃ v : V, v ∈ U ∧ v ∈ W ∧ v ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup := Submodule.finrank_le (U ⊔ W)
  have hpositive : 0 < Module.finrank K ↥(U ⊓ W) := by omega
  have hnontrivial : Nontrivial ↥(U ⊓ W) := Module.finrank_pos_iff.mp hpositive
  obtain ⟨v, hv⟩ := exists_ne (0 : ↥(U ⊓ W))
  exact ⟨v.1, v.2.1, v.2.2, by simpa using hv⟩

/-- If a real symmetric matrix squares to `n I`, each eigenvalue has square `n`. -/
@[book_ref "p16-cq-thm-huang"]
theorem hermitian_eigenvalues_sq_of_square
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : A.IsHermitian) (n : ℝ)
    (hsq : A * A = n • (1 : Matrix X X ℝ)) (i : X) :
    (hA.eigenvalues i) ^ 2 = n := by
  let b := hA.eigenvectorBasis
  let v : X → ℝ := (b i).ofLp
  have hvbasis : (b i) ≠ 0 := LinearIndependent.ne_zero i b.toBasis.linearIndependent
  have hv : v ≠ 0 := by
    intro hz
    apply hvbasis
    apply (EuclideanSpace.equiv X ℝ).injective
    simpa [v] using hz
  have heig : A.mulVec v = hA.eigenvalues i • v := by
    simpa [v, b] using hA.mulVec_eigenvectorBasis i
  have hquad : A.mulVec (A.mulVec v) = n • v := by
    calc
      A.mulVec (A.mulVec v) = (A * A).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = (n • (1 : Matrix X X ℝ)).mulVec v := by rw [hsq]
      _ = n • v := by simp [Matrix.smul_mulVec]
  have heigquad : A.mulVec (A.mulVec v) = (hA.eigenvalues i) ^ 2 • v := by
    calc
      A.mulVec (A.mulVec v) = A.mulVec (hA.eigenvalues i • v) := by rw [heig]
      _ = hA.eigenvalues i • A.mulVec v := by rw [Matrix.mulVec_smul]
      _ = hA.eigenvalues i • (hA.eigenvalues i • v) := by rw [heig]
      _ = (hA.eigenvalues i * hA.eigenvalues i) • v := by rw [smul_smul]
      _ = (hA.eigenvalues i) ^ 2 • v := by rw [pow_two]
  have hscalar : n • v = (hA.eigenvalues i) ^ 2 • v := hquad.symm.trans heigquad
  have hEq := (smul_left_injective ℝ hv) hscalar
  exact hEq.symm

/-- Huang's signed-hypercube eigenvalues are `±√n` once the square identity holds. -/
@[book_ref "p16-cq-thm-huang"]
theorem real_sq_eq_pm_sqrt {x n : ℝ} (hn : 0 ≤ n) (hx : x ^ 2 = n) :
    x = √n ∨ x = -√n := by
  rcases le_total 0 x with hx_nonneg | hx_nonpos
  · left
    apply (sq_eq_sq₀ hx_nonneg (Real.sqrt_nonneg n)).mp
    rw [Real.sq_sqrt hn]
    exact hx
  · right
    have hneg : 0 ≤ -x := by linarith
    have hsquares : (-x) ^ 2 = (√n) ^ 2 := by
      rw [Real.sq_sqrt hn]
      nlinarith
    have heq : -x = √n := (sq_eq_sq₀ hneg (Real.sqrt_nonneg n)).mp hsquares
    linarith

/-- Eigenvalue classification for a Hermitian matrix whose square is `n I`. -/
@[book_ref "p16-cq-thm-huang"]
theorem hermitian_eigenvalues_eq_pm_sqrt
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : A.IsHermitian) (n : ℝ) (hn : 0 ≤ n)
    (hsq : A * A = n • (1 : Matrix X X ℝ)) (i : X) :
    hA.eigenvalues i = √n ∨ hA.eigenvalues i = -√n :=
  real_sq_eq_pm_sqrt hn (hermitian_eigenvalues_sq_of_square A hA n hsq i)

end TheoreticalComputerScience.CommunicationAndQueryComplexity
