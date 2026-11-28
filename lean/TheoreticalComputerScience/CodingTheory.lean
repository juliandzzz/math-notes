module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.CodingTheory

open Polynomial

/-- Hamming distance: the number of coordinates at which two words differ. -/
@[book_ref "p16-ct-def-code"]
def hammingDistance {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (x y : ι → α) : ℕ :=
  hammingDist x y

/-- A finite block code together with its minimum-distance separation property. -/
@[book_ref "p16-ct-def-code"]
structure BlockCode (ι α : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq α] where
  carrier : Finset (ι → α)
  minDistance : ℕ
  separated : ∀ ⦃x y : ι → α⦄, x ∈ carrier → y ∈ carrier → x ≠ y →
    minDistance ≤ hammingDistance x y

/-- A linear code is a subspace of the vector space of length-`n` words. -/
@[book_ref "p16-ct-def-code"]
def LinearCode (F : Type*) [Field F] (n : ℕ) := Submodule F (Fin n → F)

/-- The q-ary volume expression for a Hamming ball. -/
@[book_ref "p16-ct-thm-bounds"]
def hammingVolume (q n r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r + 1), Nat.choose n j * (q - 1) ^ j

/-- The finite root-counting lemma used in the Reed--Solomon distance proof. -/
@[book_ref "p16-ct-ex-rs"]
theorem coding_root_count {K : Type*} [Field K] (p : Polynomial K) (S : Finset K)
    (hS : ∀ x ∈ S, p.eval x = 0) (hp : p ≠ 0) : S.card ≤ p.natDegree := by
  classical
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((p.mem_roots hp).mpr (hS x hx))
  calc
    S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- The closed Hamming ball in a finite alphabet's word space. -/
@[book_ref "p16-ct-thm-bounds"]
def codingHammingBall {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x : ι → α) (r : ℕ) : Finset (ι → α) :=
  Finset.univ.filter fun y => hammingDist x y ≤ r

/-- Balls around codewords are disjoint when twice the radius is below their distance. -/
@[book_ref "p16-ct-thm-bounds"]
theorem codingHammingBall_disjoint {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {x y : ι → α} {r d : ℕ} (hsep : 2 * r < d) (hxy : d ≤ hammingDist x y) :
    Disjoint (codingHammingBall x r) (codingHammingBall y r) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz1 hz2
  simp [codingHammingBall] at hz1 hz2
  have htri := hammingDist_triangle x z y
  have hzy : hammingDist z y ≤ r := by simpa [hammingDist_comm] using hz2
  omega

/-- Puncturing bound: retaining coordinates outside `S` is injective when `|S| < d`.
The alphabet-cardinality exponent is the number of retained coordinates. -/
@[book_ref "p16-ct-thm-bounds"]
theorem coding_singleton_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (S : Finset ι) (d : ℕ)
    (hsep : ∀ ⦃x y : ι → α⦄, x ∈ C → y ∈ C → x ≠ y → d ≤ hammingDist x y)
    (hS : S.card < d) : C.card ≤ Fintype.card α ^ (Fintype.card ι - S.card) := by
  classical
  let kept : Finset ι := Finset.univ \ S
  let proj : (ι → α) → (↥(kept : Set ι) → α) := fun w i => w i
  have hcardKept : Fintype.card (↥(kept : Set ι)) = kept.card :=
    Fintype.card_ofFinset kept (fun _ => Iff.rfl)
  have hinj : Function.Injective (fun x : {w // w ∈ C} => proj x.1) := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hsub : (Finset.univ.filter fun i : ι => x.1 i ≠ y.1 i) ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiS
      have hiKept : i ∈ kept := by simp [kept, hiS]
      exact hi (congrFun hxy ⟨i, hiKept⟩)
    have hdist : hammingDist x.1 y.1 ≤ S.card := by
      unfold hammingDist
      exact Finset.card_le_card hsub
    have hlow := hsep x.2 y.2 hne
    omega
  calc
    C.card = Fintype.card {w // w ∈ C} := by simp
    _ ≤ Fintype.card (↥(kept : Set ι) → α) := Fintype.card_le_of_injective _ hinj
    _ = Fintype.card α ^ kept.card := by simp
    _ = Fintype.card α ^ (Fintype.card ι - S.card) := by simp [kept, Finset.card_univ_sdiff]

/-- The standard Singleton exponent, with the deleted coordinates chosen explicitly. -/
@[book_ref "p16-ct-thm-bounds"]
theorem coding_singleton_bound_standard {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (S : Finset ι) (d : ℕ)
    (hsep : ∀ ⦃x y : ι → α⦄, x ∈ C → y ∈ C → x ≠ y → d ≤ hammingDist x y)
    (hS : S.card + 1 = d) :
    C.card ≤ Fintype.card α ^ (Fintype.card ι + 1 - d) := by
  have h := coding_singleton_bound C S d hsep (by omega)
  have hexp : Fintype.card ι - S.card = Fintype.card ι + 1 - d := by omega
  simpa only [hexp] using h

/-- Singleton's bound with the usual exponent, for every feasible minimum distance. -/
@[book_ref "p16-ct-thm-bounds"]
theorem singleton_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (d : ℕ)
    (hsep : ∀ ⦃x y : ι → α⦄, x ∈ C → y ∈ C → x ≠ y → d ≤ hammingDist x y)
    (hdpos : 1 ≤ d) (hd : d ≤ Fintype.card ι + 1) :
    C.card ≤ Fintype.card α ^ (Fintype.card ι + 1 - d) := by
  have hn : d - 1 ≤ Fintype.card ι := by omega
  have hn' : d - 1 ≤ (Finset.univ : Finset ι).card := by simpa using hn
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := d - 1) hn'
  apply coding_singleton_bound_standard C S d hsep
  rw [hScard]
  omega

/-- A code is `d`-separated if distinct words have Hamming distance at least `d`. -/
@[book_ref "p16-ct-def-code"]
def IsHammingCode {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (C : Finset (ι → α)) (d : ℕ) : Prop :=
  ∀ ⦃x y : ι → α⦄, x ∈ C → y ∈ C → x ≠ y → d ≤ hammingDist x y

/-- Sphere-packing counting core: `v` is a common lower bound on all radius-`r` ball sizes. -/
@[book_ref "p16-ct-thm-bounds"]
theorem coding_hamming_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (r d v : ℕ)
    (hsep : ∀ ⦃x y : ι → α⦄, x ∈ C → y ∈ C → x ≠ y → d ≤ hammingDist x y)
    (hvol : ∀ x ∈ C, v ≤ (codingHammingBall x r).card)
    (h2r : 2 * r < d) : C.card * v ≤ Fintype.card (ι → α) := by
  let balls : (ι → α) → Finset (ι → α) := fun x => codingHammingBall x r
  have hdisj : (C : Set (ι → α)).PairwiseDisjoint balls := by
    intro x hx y hy hxy
    exact codingHammingBall_disjoint h2r (hsep hx hy hxy)
  have hsum : C.card * v ≤ ∑ x ∈ C, (balls x).card := by
    calc
      C.card * v = ∑ x ∈ C, v := by
        symm
        exact Finset.sum_const_nat (fun x hx => rfl)
      _ ≤ ∑ x ∈ C, (balls x).card := Finset.sum_le_sum fun x hx => hvol x hx
  calc
    C.card * v ≤ ∑ x ∈ C, (balls x).card := hsum
    _ = (C.biUnion balls).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card (ι → α) := Finset.card_le_univ _

/-- Gilbert--Varshamov counting core from a maximal separated code.
If every radius-`d-1` ball has size at most `V`, the code has size at least `|Σ|^n/V` in division-free form. -/
@[book_ref "p16-ct-thm-bounds"]
theorem coding_gv_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (d V : ℕ)
    (hmax : ∀ w, (∀ c ∈ C, d ≤ hammingDist w c) → w ∈ C)
    (hvol : ∀ c ∈ C, (codingHammingBall c (d - 1)).card ≤ V) :
    Fintype.card (ι → α) ≤ C.card * V := by
  let balls : (ι → α) → Finset (ι → α) := fun c => codingHammingBall c (d - 1)
  have hcover : Finset.univ ⊆ C.biUnion balls := by
    intro w hw
    rw [Finset.mem_biUnion]
    by_cases hwC : w ∈ C
    · exact ⟨w, hwC, by simp [balls, codingHammingBall]⟩
    · have hex : ∃ c ∈ C, hammingDist w c < d := by
        by_contra hno
        have hall : ∀ c ∈ C, d ≤ hammingDist w c := by
          intro c hc
          by_contra hbad
          exact hno ⟨c, hc, by omega⟩
        exact hwC (hmax w hall)
      obtain ⟨c, hc, hlt⟩ := hex
      have hdist : hammingDist c w ≤ d - 1 := by
        rw [hammingDist_comm]
        omega
      exact ⟨c, hc, by simp [balls, codingHammingBall, hdist]⟩
  calc
    Fintype.card (ι → α) = Finset.univ.card := by simp
    _ ≤ (C.biUnion balls).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ C, (balls c).card := Finset.card_biUnion_le
    _ ≤ C.card * V := by
      calc
        ∑ c ∈ C, (balls c).card ≤ ∑ c ∈ C, V := Finset.sum_le_sum fun c hc => hvol c hc
        _ = C.card * V := Finset.sum_const_nat (fun c hc => rfl)

/-- The explicit q-ary sphere-packing inequality, conditional only on the standard ball-volume
count `|B(x,r)| ≥ Vol_q(n,r)`. -/
@[book_ref "p16-ct-thm-bounds"]
theorem qary_hamming_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (q n r d : ℕ)
    (hα : Fintype.card α = q) (hι : Fintype.card ι = n)
    (hsep : ∀ ⦃x y : ι → α⦄, x ∈ C → y ∈ C → x ≠ y → d ≤ hammingDist x y)
    (hball : ∀ x ∈ C, hammingVolume q n r ≤ (codingHammingBall x r).card)
    (h2r : 2 * r < d) :
    C.card * hammingVolume q n r ≤ q ^ n := by
  have h := coding_hamming_bound C r d (hammingVolume q n r) hsep hball h2r
  simpa [hα, hι] using h

/-- The explicit q-ary Gilbert--Varshamov counting inequality, conditional on the
standard upper bound `|B(x,d-1)| ≤ Vol_q(n,d-1)`. -/
@[book_ref "p16-ct-thm-bounds"]
theorem qary_gv_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (q n d : ℕ)
    (hα : Fintype.card α = q) (hι : Fintype.card ι = n)
    (hmax : ∀ w, (∀ c ∈ C, d ≤ hammingDist w c) → w ∈ C)
    (hball : ∀ c ∈ C, (codingHammingBall c (d - 1)).card ≤ hammingVolume q n (d - 1)) :
    q ^ n ≤ C.card * hammingVolume q n (d - 1) := by
  have h := coding_gv_bound C d (hammingVolume q n (d - 1)) hmax hball
  simpa [hα, hι] using h

/-- Existence of a maximal-distance code whose radius-`d-1` balls cover the word space. -/
@[book_ref "p16-ct-thm-bounds"]
theorem exists_maximal_hamming_code {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (d : ℕ) : ∃ C : Finset (ι → α), IsHammingCode C d ∧
      ∀ w, (∀ c ∈ C, d ≤ hammingDist w c) → w ∈ C := by
  classical
  let candidates : Finset (Finset (ι → α)) := Finset.univ.filter fun C => IsHammingCode C d
  have hnon : candidates.Nonempty := by
    have hempty : IsHammingCode (∅ : Finset (ι → α)) d := by
      intro x y hx hy hxy
      simp at hx
    exact ⟨∅, by simp [candidates, hempty]⟩
  obtain ⟨C, hC, hCmax⟩ := Finset.exists_max_image candidates Finset.card hnon
  have hsep : IsHammingCode C d := (Finset.mem_filter.mp hC).2
  refine ⟨C, hsep, ?_⟩
  intro w hall
  by_contra hwC
  have hnew : IsHammingCode (insert w C) d := by
    intro a b ha hb hab
    rcases Finset.mem_insert.mp ha with rfl | haC
    · rcases Finset.mem_insert.mp hb with rfl | hbC
      · exact (hab rfl).elim
      · exact hall b hbC
    · rcases Finset.mem_insert.mp hb with rfl | hbC
      · have hh := hall a haC
        simpa [hammingDist_comm] using hh
      · exact hsep haC hbC hab
  have hnewmem : insert w C ∈ candidates := by simp [candidates, hnew]
  have hle := hCmax (insert w C) hnewmem
  have hins : (insert w C).card = C.card + 1 := Finset.card_insert_of_notMem hwC
  omega

/-- The Gilbert--Varshamov existential code bound for an arbitrary finite alphabet. -/
@[book_ref "p16-ct-thm-bounds"]
theorem exists_gv_code {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (d V : ℕ)
    (hvol : ∀ c : ι → α, (codingHammingBall c (d - 1)).card ≤ V) :
    ∃ C : Finset (ι → α), IsHammingCode C d ∧ Fintype.card (ι → α) ≤ C.card * V := by
  obtain ⟨C, hsep, hmax⟩ := exists_maximal_hamming_code (ι := ι) (α := α) d
  refine ⟨C, hsep, ?_⟩
  exact coding_gv_bound C d V hmax (by intro c hc; exact hvol c)

/-- Messages and positions for the binary Hadamard code. -/
abbrev HVec (m : ℕ) := Fin m → ZMod 2

/-- The binary inner product of a message and a position. -/
@[book_ref "p16-ct-exer-hadamard-ldc"]
def hDot {m : ℕ} (a x : HVec m) : ZMod 2 := ∑ i : Fin m, a i * x i

/-- Hadamard encoding: evaluate the message's parity at every position. -/
@[book_ref "p16-ct-exer-hadamard-ldc"]
def hadamardWord {m : ℕ} (a : HVec m) : HVec m → ZMod 2 := fun x => hDot a x

theorem hDot_sub {m : ℕ} (a b x : HVec m) : hDot (a - b) x = hDot a x - hDot b x := by
  simp [hDot, Finset.sum_sub_distrib, sub_mul]

theorem hDot_add {m : ℕ} (a x y : HVec m) : hDot a (x + y) = hDot a x + hDot a y := by
  simp [hDot, Finset.sum_add_distrib, mul_add]

theorem hDot_basis {m : ℕ} (a : HVec m) (j : Fin m) :
    hDot a (fun i => if i = j then 1 else 0) = a j := by
  classical
  simp [hDot]

theorem zmod2_nonzero_eq_one {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  have hzval : z.val ≠ 0 := (ZMod.val_ne_zero z).mpr hz
  have hlt : z.val < 2 := ZMod.val_lt z
  have hval : z.val = 1 := by omega
  apply ZMod.val_injective 2
  change z.val = 1
  exact hval

/-- Distinct Hadamard codewords differ in exactly half of their `2^m` coordinates. -/
@[book_ref "p16-ct-exer-hadamard-ldc"]
theorem hadamard_distance_half {m : ℕ} {a b : HVec m} (hab : a ≠ b) :
    2 * hammingDist (hadamardWord a) (hadamardWord b) = 2 ^ m := by
  classical
  let v : HVec m := a - b
  let bad : Finset (HVec m) := Finset.univ.filter fun x => hDot v x ≠ 0
  let good : Finset (HVec m) := Finset.univ.filter fun x => hDot v x = 0
  have hdistance : hammingDist (hadamardWord a) (hadamardWord b) = bad.card := by
    simp [hammingDist, hadamardWord, bad, v, hDot_sub, sub_ne_zero]
    rfl
  have hcoord : ∃ j : Fin m, v j ≠ 0 := by
    by_contra hn
    have hz : ∀ i : Fin m, v i = 0 := by
      intro i
      by_contra hne
      exact hn ⟨i, hne⟩
    apply hab
    funext i
    exact sub_eq_zero.mp (hz i)
  obtain ⟨j, hj⟩ := hcoord
  have hvj : v j = 1 := zmod2_nonzero_eq_one hj
  have h11 : (1 : ZMod 2) + 1 = 0 := by
    rw [← two_mul, mul_one]
    exact ZMod.natCast_self 2
  let e : HVec m := fun i => if i = j then 1 else 0
  have hee : e + e = 0 := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [e, h11]
    · simp [e, hij]
  let tau : HVec m ≃ HVec m :={
    toFun := fun x => x + e
    invFun := fun x => x + e
    left_inv := by
      intro x
      calc
        (x + e) + e = x + (e + e) := add_assoc x e e
        _ = x := by rw [hee, add_zero]
    right_inv := by
      intro x
      calc
        (x + e) + e = x + (e + e) := add_assoc x e e
        _ = x := by rw [hee, add_zero] }
  have hshift (x : HVec m) : hDot v (tau x) = hDot v x + 1 := by
    change hDot v (x + e) = _
    rw [hDot_add, hDot_basis, hvj]
  have hto (x : HVec m) (hx : hDot v x ≠ 0) : hDot v (tau x) = 0 := by
    rw [hshift, zmod2_nonzero_eq_one hx, h11]
  have hfrom (x : HVec m) (hx : hDot v x = 0) : hDot v (tau x) ≠ 0 := by
    rw [hshift, hx]
    exact one_ne_zero
  let eBG : {x : HVec m // hDot v x ≠ 0} ≃ {x : HVec m // hDot v x = 0} :={
    toFun := fun x => ⟨tau x.1, hto x.1 x.2⟩
    invFun := fun x => ⟨tau x.1, hfrom x.1 x.2⟩
    left_inv := by intro x; apply Subtype.ext; exact tau.left_inv x.1
    right_inv := by intro x; apply Subtype.ext; exact tau.right_inv x.1 }
  have hbadCard : Fintype.card {x : HVec m // hDot v x ≠ 0} = bad.card := by
    exact Fintype.card_ofFinset bad (fun x => by
      change x ∈ bad ↔ hDot v x ≠ 0
      simp [bad])
  have hgoodCard : Fintype.card {x : HVec m // hDot v x = 0} = good.card := by
    exact Fintype.card_ofFinset good (fun x => by
      change x ∈ good ↔ hDot v x = 0
      simp [good])
  have hbadGood : bad.card = good.card := by
    calc
      bad.card = Fintype.card {x : HVec m // hDot v x ≠ 0} := hbadCard.symm
      _ = Fintype.card {x : HVec m // hDot v x = 0} := Fintype.card_congr eBG
      _ = good.card := hgoodCard
  have htotal : bad.card + good.card = Fintype.card (HVec m) := by
    simpa [bad, good] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun x : HVec m => hDot v x ≠ 0))
  have hcard : Fintype.card (HVec m) = 2 ^ m := by simp [HVec, ZMod.card]
  calc
    2 * hammingDist (hadamardWord a) (hadamardWord b) = bad.card + good.card := by
      rw [hdistance, hbadGood]
      omega
    _ = Fintype.card (HVec m) := htotal
    _ = 2 ^ m := hcard

noncomputable def hadamardCode (m : ℕ) : Finset (HVec m → ZMod 2) := by
  classical
  exact Finset.univ.image hadamardWord

/-- The Hadamard encoding is injective on messages. -/
@[book_ref "p16-ct-exer-hadamard-ldc"]
theorem hadamardWord_injective {m : ℕ} : Function.Injective (hadamardWord (m := m)) := by
  intro a b hab
  by_contra hne
  have hdist := hadamard_distance_half (m := m) hne
  simp [hab] at hdist
  have hpos : 0 < 2 ^ m := pow_pos (by decide : (0 : ℕ) < 2) m
  omega

/-- The Hadamard code contains one word for each binary message. -/
@[book_ref "p16-ct-exer-hadamard-ldc"]
theorem hadamardCode_card (m : ℕ) : (hadamardCode m).card = 2 ^ m := by
  classical
  rw [hadamardCode, Finset.card_image_of_injective _ hadamardWord_injective]
  simp [HVec, ZMod.card]

/-- Any two distinct words of the Hadamard code have relative distance exactly `1/2`. -/
@[book_ref "p16-ct-exer-hadamard-ldc"]
theorem hadamardCode_distance_half {m : ℕ} {u v : HVec m → ZMod 2}
    (hu : u ∈ hadamardCode m) (hv : v ∈ hadamardCode m) (huv : u ≠ v) :
    2 * hammingDist u v = 2 ^ m := by
  classical
  rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
  have hab : a ≠ b := by
    intro hab
    apply huv
    simp [hab]
  exact hadamard_distance_half hab

/-- Reed--Solomon distance core: distinct degree-`< k` polynomials differ at
at least `n+1-k` of `n` distinct evaluation points. -/
@[book_ref "p16-ct-ex-rs"]
theorem rs_eval_distance_lower_bound {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (x : ι → K) (hx : Function.Injective x) (p q : Polynomial K) (k : ℕ)
    (hp : p.natDegree < k) (hq : q.natDegree < k) (hpq : p ≠ q) :
    Fintype.card ι + 1 - k ≤ hammingDist (fun i => p.eval (x i)) (fun i => q.eval (x i)) := by
  classical
  let r : Polynomial K := p - q
  let matchedIndices : Finset ι := Finset.univ.filter fun i => p.eval (x i) = q.eval (x i)
  let roots : Finset K := matchedIndices.image x
  have hr : r ≠ 0 := by
    dsimp [r]
    exact sub_ne_zero.mpr hpq
  have hdeg : r.natDegree < k := by
    dsimp [r]
    exact (natDegree_sub_le p q).trans_lt (max_lt_iff.mpr ⟨hp, hq⟩)
  have hroots : ∀ z ∈ roots, r.eval z = 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    have heq : p.eval (x i) = q.eval (x i) := (Finset.mem_filter.mp hi).2
    simp [r, heq]
  have hrootBound : roots.card ≤ r.natDegree := coding_root_count r roots hroots hr
  have hmatchBound : matchedIndices.card < k := by
    have himage : roots.card = matchedIndices.card := Finset.card_image_of_injective matchedIndices hx
    omega
  have hcount : matchedIndices.card + hammingDist (fun i => p.eval (x i)) (fun i => q.eval (x i)) = Fintype.card ι := by
    simpa [matchedIndices, hammingDist] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : ι => p.eval (x i) = q.eval (x i)))
  omega

end TheoreticalComputerScience.CodingTheory
