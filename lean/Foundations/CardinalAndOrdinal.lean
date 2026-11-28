module

public import Mathlib
public meta import WebMeta


/-
Copyright: Part V notes.
-/


@[expose]
public section

/-!
# Cardinals and ordinals: arithmetic and the first infinite ordinal

Checked companions to Chapter V.4.  The cardinal calculations use mathlib's
`Cardinal` with `#` for cardinality and `continuum` for `2 ^ aleph0`; the
ordinal calculations use `Ordinal` with `ω` for the first infinite ordinal and
record both the absorption law and its failure on the other side.

Regions displayed in the chapter:

* `p5-card-arithmetic` — Cantor's theorem, the continuum, and infinite sums
  and products;
* `p5-ordinal-omega` — `1 + ω = ω`, `n + ω = ω`, and `ω + 1 ≠ ω`.
-/

namespace Foundations.CardinalAndOrdinal

open Cardinal Ordinal

/-! ## Cardinal arithmetic -/

-- BEGIN: p5-card-arithmetic

/-- Cantor's theorem: no set surjects onto its power set, so every cardinal is
strictly below its power set cardinal. -/
theorem cantor (a : Cardinal) : a < 2 ^ a :=
  Cardinal.cantor a

/-- The continuum is `2 ^ aleph0`. -/
theorem continuum_eq_two_power_aleph0 :
    continuum = 2 ^ aleph0 :=
  Cardinal.two_power_aleph0.symm

/-- The cardinality of the real line is the continuum. -/
theorem mk_real_eq_continuum : Cardinal.mk ℝ = continuum :=
  Cardinal.mk_real

/-- Adding the continuum to itself changes nothing: an infinite cardinal
absorbs a smaller summand, and here both summands are the continuum. -/
theorem continuum_add_continuum :
    continuum + continuum = continuum := by
  rw [Cardinal.add_eq_max Cardinal.aleph0_le_continuum]
  simp

/-- Multiplying the continuum by itself changes nothing: `ℝ × ℝ` has the
cardinality of `ℝ`. -/
theorem continuum_mul_continuum :
    continuum * continuum = continuum := by
  rw [Cardinal.mul_eq_max Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum]
  simp

-- END: p5-card-arithmetic

/-! ## The first infinite ordinal -/

-- BEGIN: p5-ordinal-omega

/-- One plus `ω` is `ω`: a single element placed before a countable sequence
can be absorbed into the sequence. -/
@[book_ref "ch10-thm-one-add-omega"]
theorem one_add_omega : (1 : Ordinal) + ω = ω :=
  Ordinal.one_add_omega0

/-- More generally `n + ω = ω` for every natural number `n`. -/
theorem nat_add_omega (n : ℕ) : (n : Ordinal) + ω = ω :=
  Ordinal.natCast_add_omega0 n

/-- But `ω + 1 ≠ ω`: an element placed *after* the sequence is a new last
element, and ordinal addition is not commutative. -/
@[book_ref "ch10-thm-omega-add-one"]
theorem omega_add_one_ne_omega : ω + 1 ≠ ω := by
  intro h
  have hlt : ω < ω + 1 := lt_add_one ω
  rw [h] at hlt
  exact (lt_irrefl _) hlt

-- END: p5-ordinal-omega

end Foundations.CardinalAndOrdinal



@[expose]
public section

namespace Foundations.CardinalAndOrdinal

open Cardinal Ordinal

universe u v w

noncomputable section

/-! # Cardinal and ordinal numbers -/

/-- Two types are equinumerous exactly when a bijection between them exists. -/
@[book_ref "ch10-def-equinumerous"]
def Equinumerous (A B : Type*) : Prop := Nonempty (A ≃ B)

/-- `A` is dominated by `B` when an injection from `A` to `B` exists. -/
def Dominated (A B : Type*) : Prop := Nonempty (A ↪ B)

/-- Strict domination means domination without equinumerosity. -/
def StrictlyDominated (A B : Type*) : Prop := Dominated A B ∧ ¬ Equinumerous A B

/-- Equinumerosity is an equivalence relation; domination is reflexive and transitive. -/
@[book_ref "ch10-prop-equinumerosity"]
theorem equinumerosity_and_domination_laws :
    (∀ A : Type u, Equinumerous A A) ∧
    (∀ A B : Type u, Equinumerous A B → Equinumerous B A) ∧
    (∀ A B C : Type u, Equinumerous A B → Equinumerous B C → Equinumerous A C) ∧
    (∀ A : Type u, Dominated A A) ∧
    (∀ A B C : Type u, Dominated A B → Dominated B C → Dominated A C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A; exact ⟨Equiv.refl A⟩
  · intro A B h; rcases h with ⟨e⟩; exact ⟨e.symm⟩
  · intro A B C hAB hBC; rcases hAB with ⟨eAB⟩; rcases hBC with ⟨eBC⟩; exact ⟨eAB.trans eBC⟩
  · intro A; exact ⟨⟨id, fun _ _ h => h⟩⟩
  · intro A B C hAB hBC; rcases hAB with ⟨eAB⟩; rcases hBC with ⟨eBC⟩; exact ⟨eAB.trans eBC⟩

/-- A type is finite when it is bijective with some finite initial segment of the naturals. -/
@[book_ref "ch10-def-finite"]
def IsFiniteSet (A : Type*) : Prop := ∃ n : ℕ, Nonempty (A ≃ Fin n)

/-- A type is infinite when it is not bijective with any finite initial segment. -/
def IsInfiniteSet (A : Type*) : Prop := ¬ IsFiniteSet A

/-- The finite pigeonhole principle: a longer finite initial segment cannot inject into a shorter one. -/
@[book_ref "ch10-lem-pigeonhole"]
theorem no_injection_fin_of_lt {m n : ℕ} (h : n < m) : ¬ Nonempty (Fin m ↪ Fin n) := by
  rintro ⟨f⟩
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective f f.injective
  exact (not_le_of_gt h) (by simpa using hcard)

/-- Dedekind infinitude means that an injective self-map has proper image. -/
@[book_ref "ch10-def-dedekind"]
def IsDedekindInfinite (A : Type*) : Prop := ∃ f : A → A, Function.Injective f ∧ ¬ Function.Surjective f

/-- On a finite type every injective self-map is surjective, so Dedekind-infinite types are infinite. -/
@[book_ref "ch10-prop-dedekind-finite"]
theorem dedekind_infinite_is_infinite {A : Type*} (h : IsDedekindInfinite A) : IsInfiniteSet A := by
  rintro ⟨n, ⟨e⟩⟩
  rcases h with ⟨f, hf, hns⟩
  apply hns
  intro y
  let g : Fin n → Fin n := fun x => e (f (e.symm x))
  have hg : Function.Injective g := e.injective.comp (hf.comp e.symm.injective)
  have hgs : Function.Surjective g := Finite.surjective_of_injective hg
  obtain ⟨x, hx⟩ := hgs (e y)
  refine ⟨e.symm x, ?_⟩
  apply e.injective
  simpa [g] using hx

/-- A countable type admits an injection into `ℕ`; countably infinite means bijective with `ℕ`. -/
@[book_ref "ch10-def-countable"]
def IsCountable (A : Type*) : Prop := ∃ f : A → ℕ, Function.Injective f

/-- Countably infinite types are exactly those equinumerous with the naturals. -/
def IsCountablyInfinite (A : Type*) : Prop := Nonempty (A ≃ ℕ)

/-- The integers are countable by the explicit even/odd bijection in the text. -/
def natToInt (n : ℕ) : ℤ := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- The inverse code sends nonnegative integers to even naturals and negative integers to odd naturals. -/
def intToNat : ℤ → ℕ
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

theorem intToNat_natToInt (n : ℕ) : intToNat (natToInt n) = n := by
  unfold natToInt
  split_ifs <;> simp [intToNat] <;> omega

theorem natToInt_intToNat (z : ℤ) : natToInt (intToNat z) = z := by
  cases z with
  | ofNat n => simp [intToNat, natToInt]
  | negSucc n => simp [intToNat, natToInt]; omega

/-- The displayed map from `ℕ` to `ℤ` is a bijection, so the integers are countable. -/
@[book_ref "ch10-prop-nn-zz"]
theorem naturals_equinumerous_integers : Equinumerous ℕ ℤ := by
  refine ⟨Equiv.ofBijective natToInt ?_⟩
  constructor
  · intro m n hmn
    have hcode : intToNat (natToInt m) = intToNat (natToInt n) := congrArg intToNat hmn
    simpa only [intToNat_natToInt] using hcode
  · intro z
    exact ⟨intToNat z, natToInt_intToNat z⟩

/-- The rationals inject into `ℕ`; their inclusion of `ℕ` and Cantor--Bernstein give equinumerosity. -/
@[book_ref "ch10-prop-qq-countable"]
theorem rationals_countable : IsCountable ℚ ∧ Equinumerous ℚ ℕ := by
  constructor
  · exact Countable.exists_injective_nat ℚ
  · rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
    have hqn : ℚ ↪ ℕ := ⟨f, hf⟩
    have hnq : ℕ ↪ ℚ := ⟨fun n => (n : ℚ), Nat.cast_injective⟩
    exact Function.Embedding.antisymm hqn hnq

/-- The rationals have the cardinality of the naturals. -/
@[book_ref "ch10-cor-rationals"]
theorem rationals_equinumerous_naturals : Equinumerous ℚ ℕ := rationals_countable.2

/-- The textbook's pairing code for a guest and a coach. -/
def pairingFormula (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * (2 * p.2 + 1) - 1

private theorem twoPowMulOdd_unique {m n a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : 2 ^ m * a = 2 ^ n * b) : m = n ∧ a = b := by
  induction m generalizing n a b with
  | zero =>
      cases n with
      | zero => simpa using h
      | succ n =>
          have h' : a = 2 ^ (n + 1) * b := by simpa using h
          have hdiv : 2 ∣ a := by
            rw [h']
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero n)) b
          exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hdiv) |>.elim
  | succ m ih =>
      cases n with
      | zero =>
          have h' : b = 2 ^ (m + 1) * a := by simpa using h.symm
          have hdiv : 2 ∣ b := by
            rw [h']
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero m)) a
          exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr hdiv) |>.elim
      | succ n =>
          have hleft : 2 ^ (m + 1) * a = 2 * (2 ^ m * a) := by
            rw [pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
          have hright : 2 ^ (n + 1) * b = 2 * (2 ^ n * b) := by
            rw [pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
          have hcancel : 2 ^ m * a = 2 ^ n * b := by
            exact Nat.mul_left_cancel (by norm_num : 0 < 2) (hleft.symm.trans (h.trans hright))
          obtain ⟨hmn, hab⟩ := ih ha hb hcancel
          exact ⟨congrArg Nat.succ hmn, hab⟩

/-- Adding one to the pairing code recovers the positive product being encoded. -/
@[simp]
theorem pairingFormula_add_one (m n : ℕ) : pairingFormula (m, n) + 1 = 2 ^ m * (2 * n + 1) := by
  unfold pairingFormula
  have hpos : 0 < 2 ^ m * (2 * n + 1) := Nat.mul_pos (by positivity) (by omega)
  exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hpos)

/-- The map `(m,n) ↦ 2^m (2n+1)-1` is a bijection. -/
@[book_ref "ch10-lem-pairing"]
theorem pairingFormula_bijective : Function.Bijective pairingFormula := by
  constructor
  · intro ⟨m, n⟩ ⟨m', n'⟩ h
    have hprod : 2 ^ m * (2 * n + 1) = 2 ^ m' * (2 * n' + 1) := by
      simpa only [Nat.succ_eq_add_one, pairingFormula_add_one] using congrArg Nat.succ h
    have hodd : Odd (2 * n + 1) := ⟨n, by omega⟩
    have hodd' : Odd (2 * n' + 1) := ⟨n', by omega⟩
    obtain ⟨hm, hn⟩ := twoPowMulOdd_unique hodd hodd' hprod
    have hn' : n = n' := by omega
    exact Prod.ext hm hn'
  · intro k
    obtain ⟨m, q, hq, hdecomp⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero k)
    rcases hq with ⟨n, rfl⟩
    refine ⟨(m, n), ?_⟩
    have hcode : pairingFormula (m, n) + 1 = k + 1 := by
      rw [pairingFormula_add_one]
      exact (by simpa only [Nat.succ_eq_add_one] using hdecomp.symm)
    omega

/-- The hotel shift and finite guest moves, together with the countable-coach pairing, all preserve capacity. -/
@[book_ref "ch10-ex-hilbert"]
theorem hilbert_hotel :
    (Function.Injective (fun n : ℕ => n + 1) ∧
      Set.range (fun n : ℕ => n + 1) = {n | n ≠ 0}) ∧
    (∀ k : ℕ, Equinumerous (ℕ ⊕ Fin k) ℕ) ∧
    Equinumerous (ℕ × ℕ) ℕ := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro m n h
      change m + 1 = n + 1 at h
      omega
    · ext n
      constructor
      · rintro ⟨m, rfl⟩
        simp
      · intro hn
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        refine ⟨n - 1, ?_⟩
        change n - 1 + 1 = n
        omega
  · intro k
    let assign : ℕ ⊕ Fin k → ℕ
      | Sum.inl n => n + k
      | Sum.inr i => i.val
    refine ⟨Equiv.ofBijective assign ?_⟩
    constructor
    · intro x y hxy
      rcases x with n | i <;> rcases y with m | j <;> simp [assign] at hxy ⊢
      · exact hxy
      · omega
      · omega
      · exact Fin.ext hxy
    · intro n
      by_cases hn : n < k
      · exact ⟨Sum.inr ⟨n, hn⟩, rfl⟩
      · refine ⟨Sum.inl (n - k), ?_⟩
        simp [assign]
        omega
  · exact ⟨Equiv.ofBijective pairingFormula pairingFormula_bijective⟩

/-- The open unit interval. -/
abbrev OpenUnit := {x : ℝ // 0 < x ∧ x < 1}

/-- The closed unit interval. -/
abbrev ClosedUnit := {x : ℝ // 0 ≤ x ∧ x ≤ 1}

/-- Inclusion from the open unit interval into the closed unit interval. -/
def unitInclusion (x : OpenUnit) : ClosedUnit :=
  ⟨x.1, ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩⟩

/-- The affine injection from the closed unit interval into the open one. -/
def unitAffine (x : ClosedUnit) : OpenUnit :=
  ⟨x.1 / 4 + 1 / 8, by constructor <;> nlinarith [x.2.1, x.2.2]⟩

def unitCompositeOpen (x : OpenUnit) : OpenUnit := unitAffine (unitInclusion x)

def unitCompositeClosed (x : ClosedUnit) : ClosedUnit := unitInclusion (unitAffine x)

/-- The two explicit interval injections are not surjective, and their composites are not identities. -/
@[book_ref "ch10-ex-two-injections"]
theorem two_injections_no_visible_bijection :
    (Function.Injective unitInclusion ∧ ¬ Function.Surjective unitInclusion) ∧
    (Function.Injective unitAffine ∧ ¬ Function.Surjective unitAffine) ∧
    Equinumerous OpenUnit ClosedUnit ∧
    unitCompositeOpen ≠ id ∧ unitCompositeClosed ≠ id := by
  have hi : Function.Injective unitInclusion := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : ClosedUnit => z.1) h
  have hj : Function.Injective unitAffine := by
    intro x y h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    change x.1 / 4 + 1 / 8 = y.1 / 4 + 1 / 8 at hval
    nlinarith
  have hni : ¬ Function.Surjective unitInclusion := by
    intro h
    obtain ⟨x, hx⟩ := h ⟨0, by norm_num⟩
    have hxval := congrArg Subtype.val hx
    change x.1 = 0 at hxval
    linarith [x.2.1]
  have hnj : ¬ Function.Surjective unitAffine := by
    intro h
    obtain ⟨x, hx⟩ := h ⟨(1 / 2 : ℝ), by norm_num⟩
    have hxval := congrArg Subtype.val hx
    change x.1 / 4 + 1 / 8 = 1 / 2 at hxval
    nlinarith [x.2.2]
  have hEquiv : Equinumerous OpenUnit ClosedUnit := by
    exact Function.Embedding.antisymm ⟨unitInclusion, hi⟩ ⟨unitAffine, hj⟩
  have hOpen : unitCompositeOpen ≠ id := by
    intro h
    have hval := congrArg Subtype.val (congrFun h ⟨(1 / 2 : ℝ), by norm_num⟩)
    norm_num [unitCompositeOpen, unitAffine, unitInclusion] at hval
  have hClosed : unitCompositeClosed ≠ id := by
    intro h
    have hval := congrArg Subtype.val (congrFun h ⟨0, by norm_num⟩)
    norm_num [unitCompositeClosed, unitAffine, unitInclusion] at hval
  exact ⟨⟨hi, hni⟩, ⟨hj, hnj⟩, hEquiv, hOpen, hClosed⟩

/-- Cantor--Bernstein: injections in both directions yield a bijection. -/
@[book_ref "ch10-thm-cbs"]
theorem cantor_bernstein {A B : Type*} (hAB : Dominated A B) (hBA : Dominated B A) :
    Equinumerous A B := by
  rcases hAB with ⟨f⟩
  rcases hBA with ⟨g⟩
  exact Function.Embedding.antisymm f g

/-- Countable choice for a sequence of nonempty types. -/
def CountableChoice.{y} : Prop := ∀ {S : ℕ → Type y}, (∀ n, Nonempty (S n)) → Nonempty (∀ n, S n)

private theorem eq_of_dependent_embedding_values {α : Type u} {A : ℕ → Set α}
    (E : ∀ n, A n ↪ ℕ) {n m : ℕ} (hnm : n = m) {a b : α}
    (ha : a ∈ A n) (hb : b ∈ A m)
    (h : E n ⟨a, ha⟩ = E m ⟨b, hb⟩) : a = b := by
  cases hnm
  exact congrArg Subtype.val ((E n).injective h)

/-- A countable union of countable sets is countable under countable choice. -/
@[book_ref "ch10-thm-countable-union"]
theorem countable_union {α : Type u} (A : ℕ → Set α)
    (hA : ∀ n, IsCountable (A n)) (hCC : CountableChoice.{max u 0}) :
    IsCountable (⋃ n, A n) := by
  classical
  have hEmb : ∀ n, Nonempty (A n ↪ ℕ) := fun n => by
    rcases hA n with ⟨f, hf⟩
    exact ⟨⟨f, hf⟩⟩
  let E : ∀ n, A n ↪ ℕ := Classical.choice (hCC (S := fun n => A n ↪ ℕ) hEmb)
  let index (x : (⋃ n, A n)) : ℕ := Nat.find (Set.mem_iUnion.mp x.property)
  let code (x : (⋃ n, A n)) : ℕ :=
    Nat.pairEquiv (index x, E (index x) ⟨x.1, Nat.find_spec (Set.mem_iUnion.mp x.property)⟩)
  refine ⟨code, ?_⟩
  intro x y hxy
  have hpair := Nat.pairEquiv.injective hxy
  have hindex : index x = index y := congrArg Prod.fst hpair
  have hsecond := congrArg Prod.snd hpair
  exact Subtype.ext (eq_of_dependent_embedding_values E hindex
    (Nat.find_spec (Set.mem_iUnion.mp x.property))
    (Nat.find_spec (Set.mem_iUnion.mp y.property)) hsecond)

/-- Cantor's theorem: no set maps onto its powerset, and its cardinal is strictly smaller. -/
@[book_ref "ch10-thm-cantor"]
theorem cantor_powerset (A : Type u) :
    (¬ ∃ f : A → Set A, Function.Surjective f) ∧ Cardinal.mk A < Cardinal.mk (Set A) := by
  constructor
  · rintro ⟨f, hf⟩
    let D : Set A := {x | x ∉ f x}
    obtain ⟨x, hx⟩ := hf D
    have hmem : x ∈ D ↔ x ∉ D := by
      change x ∉ f x ↔ x ∉ D
      rw [hx]
    by_cases h : x ∈ D
    · exact hmem.mp h h
    · exact h (hmem.mpr h)
  · rw [Cardinal.mk_set]
    exact Cardinal.cantor (Cardinal.mk A)

/-- The power cardinal `2^κ` is the cardinality of the set of maps into a two-point type. -/
def CardinalPower (A : Type*) : Cardinal := Cardinal.mk (A → Bool)

/-- The cardinality of the continuum, `2^ℵ₀`. -/
@[book_ref "ch10-def-continuum"]
def Continuum : Cardinal := Cardinal.continuum

/-- The real line has cardinality `2^ℵ₀`. -/
@[book_ref "ch10-prop-continuum"]
theorem real_cardinality_is_continuum : Cardinal.mk ℝ = Continuum := by
  exact Cardinal.mk_real

/-- Cantor's theorem makes the continuum strictly larger than the countable cardinal. -/
@[book_ref "ch10-cor-continuum-uncountable"]
theorem continuum_is_uncountable : Cardinal.aleph0 < Continuum := by
  exact Cardinal.aleph0_lt_continuum

/-- Cardinal comparison is the order on cardinalities induced by injections. -/
@[book_ref "ch10-def-cardinal-order"]
def CardinalComparison (κ lam : Cardinal) : Prop := κ ≤ lam

/-- The cardinal sum, product, and power are `κ + λ`, `κ * λ`, and `κ ^ λ`. -/
@[book_ref "ch10-def-cardinal-ops"]
def CardinalOperations (κ lam : Cardinal) : Cardinal × Cardinal × Cardinal := (κ + lam, κ * lam, κ ^ lam)

/-- The type-level disjoint sum, product, and function set depend only on the cardinalities of their factors. -/
@[book_ref "ch10-lem-cardinal-ops"]
theorem cardinal_operations_well_defined {A A' B B' : Type*}
    (hA : Equinumerous A A') (hB : Equinumerous B B') :
    Equinumerous (A ⊕ B) (A' ⊕ B') ∧ Equinumerous (A × B) (A' × B') ∧
      Equinumerous (B → A) (B' → A') := by
  rcases hA with ⟨eA⟩
  rcases hB with ⟨eB⟩
  exact ⟨⟨Equiv.sumCongr eA eB⟩, ⟨eA.prodCongr eB⟩, ⟨eB.arrowCongr eA⟩⟩

/-- The standard commutative and exponential laws of cardinal arithmetic. -/
@[book_ref "ch10-prop-cardinal-laws"]
theorem cardinal_arithmetic_laws (κ lam μ : Cardinal) :
    (κ + lam = lam + κ ∧ κ * lam = lam * κ) ∧
    (κ + 0 = κ ∧ κ * 0 = 0 ∧ κ * 1 = κ ∧ κ ^ (1 : Cardinal) = κ ∧
      (1 : Cardinal) ^ κ = 1 ∧ κ ^ (0 : Cardinal) = 1) ∧
    (κ ^ (lam + μ) = κ ^ lam * κ ^ μ) ∧ ((κ * lam) ^ μ = κ ^ μ * lam ^ μ) ∧
    ((κ ^ lam) ^ μ = κ ^ (lam * μ)) ∧ (κ * (lam + μ) = κ * lam + κ * μ) := by
  refine ⟨⟨add_comm _ _, mul_comm _ _⟩,
    ⟨add_zero _, mul_zero _, mul_one _, Cardinal.power_one _, Cardinal.one_power, Cardinal.power_zero _⟩,
    Cardinal.power_add _ _ _, Cardinal.mul_power, (Cardinal.power_mul).symm, mul_add _ _ _⟩

/-- Countably infinite cardinal addition is idempotent. -/
@[book_ref "ch10-thm-aleph0-add"]
theorem aleph0_add_aleph0 : Cardinal.aleph0 + Cardinal.aleph0 = Cardinal.aleph0 :=
  Cardinal.aleph0_add_aleph0

/-- The product of two countably infinite cardinals is countable. -/
@[book_ref "ch10-thm-aleph0-mul"]
theorem aleph0_mul_aleph0 : Cardinal.aleph0 * Cardinal.aleph0 = Cardinal.aleph0 :=
  Cardinal.aleph0_mul_aleph0

/-- Infinite cardinal addition and multiplication both give the maximum, assuming choice. -/
@[book_ref "ch10-thm-absorption"]
theorem infinite_cardinal_absorption {κ lam : Cardinal} (hκ : Cardinal.aleph0 ≤ κ) (hLam : Cardinal.aleph0 ≤ lam) :
    κ + lam = max κ lam ∧ κ * lam = max κ lam := by
  exact ⟨Cardinal.add_eq_max hκ, Cardinal.mul_eq_max hκ hLam⟩

/-- The continuum absorbs itself under cardinal addition, multiplication, and countable powers. -/
@[book_ref "ch10-cor-continuum-arithmetic"]
theorem continuum_arithmetic :
    Continuum + Continuum = Continuum ∧ Continuum * Continuum = Continuum ∧
      Continuum ^ Cardinal.aleph0 = Continuum := by
  exact ⟨Cardinal.continuum_add_self, Cardinal.continuum_mul_self, Cardinal.continuum_power_aleph0⟩

/-- The computations at `ℵ₀` and the continuum, including the strict Cantor bound. -/
@[book_ref "ch10-ex-cardinal-computation"]
theorem cardinal_computation :
    (Cardinal.aleph0 + Continuum = Continuum) ∧
    (Cardinal.aleph0 * Continuum = Continuum) ∧
    (Continuum + Continuum = Continuum) ∧
    (Cardinal.aleph0 ^ Cardinal.aleph0 = Continuum) ∧
    (Continuum ^ Cardinal.aleph0 = Continuum) ∧
    ((2 : Cardinal) ^ Cardinal.aleph0 = Continuum) ∧
    (Cardinal.aleph0 ^ Continuum = (2 : Cardinal) ^ Continuum) ∧
    (Continuum ^ Continuum = (2 : Cardinal) ^ Continuum) ∧
    (Continuum < (2 : Cardinal) ^ Continuum) := by
  simp only [Continuum]
  refine ⟨Cardinal.aleph0_add_continuum, Cardinal.aleph0_mul_continuum,
    Cardinal.continuum_add_self, Cardinal.aleph0_power_aleph0,
    Cardinal.continuum_power_aleph0, Cardinal.two_power_aleph0,
    Cardinal.power_eq_two_power Cardinal.aleph0_le_continuum (by norm_num) Cardinal.aleph0_le_continuum,
    Cardinal.power_self_eq Cardinal.aleph0_le_continuum, Cardinal.cantor _⟩

/-- A well-order is a strict order satisfying Mathlib's well-order predicate. -/
@[book_ref "ch10-def-wellorder"]
abbrev BookWellOrder (α : Type u) (r : α → α → Prop) := IsWellOrder α r

/-- A well-founded relation is one for which every element is accessible by predecessor induction. -/
@[book_ref "ch10-def-wellfounded"]
abbrev BookWellFoundedRelation {α : Type u} (r : α → α → Prop) := WellFounded r

/-- Order isomorphism is `RelIso`; the order type is Mathlib's quotient ordinal. -/
@[book_ref "ch10-def-order-iso"]
abbrev BookOrderIso {α : Type u} {β : Type v} {r : α → α → Prop} {s : β → β → Prop}
    [IsWellOrder α r] [IsWellOrder β s] := r ≃r s

abbrev BookOrderType {α : Type u} {r : α → α → Prop} [IsWellOrder α r] : Ordinal := Ordinal.type r

/-- A set of sets is transitive when every element of each member is itself a member. -/
def IsTransitiveSet {α : Type u} (mem : α → α → Prop) (s : Set α) : Prop :=
  ∀ x ∈ s, ∀ y, mem y x → y ∈ s

/-- Von Neumann ordinals are the transitive sets well-ordered by membership. -/
@[book_ref "ch10-def-von-neumann"]
def VonNeumannOrdinal {α : Type u} (mem : α → α → Prop) (s : Set α) : Prop :=
  IsTransitiveSet mem s ∧ IsWellOrder {x : α // x ∈ s} (fun x y => mem x.1 y.1)

/-- Mathlib's ordinal quotient represents each well-order by exactly its order-isomorphism class. -/
@[book_ref "ch10-thm-ordinal-representation"]
theorem order_type_unique_representation {α β : Type u}
    {r : α → α → Prop} {s : β → β → Prop} [IsWellOrder α r] [IsWellOrder β s] :
    Ordinal.type r = Ordinal.type s ↔ Nonempty (r ≃r s) := Ordinal.type_eq

/-- Basic ordinal facts, expressed in Mathlib's quotient representation by well-order types. -/
@[book_ref "ch10-prop-ordinal-basic"]
theorem ordinal_basic_properties :
    (∀ α : Ordinal, ∀ x : α.ToType, (x.toOrd : Ordinal) < α) ∧
    (∀ α β : Ordinal, α < β ∨ α = β ∨ β < α) ∧
    (∀ α : Ordinal, typeLT α.ToType = α) ∧
    (∀ S : Set Ordinal, S.Nonempty → ∃ α ∈ S, ∀ β ∈ S, α ≤ β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α x; exact x.toOrd.property
  · intro α β; exact lt_trichotomy α β
  · intro α; exact Ordinal.type_toType α
  · intro S hS
    obtain ⟨α, hα, hmin⟩ := Ordinal.lt_wf.has_min S hS
    exact ⟨α, hα, fun β hβ => le_of_not_gt (hmin β hβ)⟩

/-- Ordinal addition is the order type of concatenation, as in the textbook's recursive operation. -/
@[book_ref "ch10-def-ordinal-add"]
abbrev ordinalAdd : Ordinal → Ordinal → Ordinal := (· + ·)

/-- Ordinal multiplication is the order type of repeated concatenation. -/
@[book_ref "ch10-def-ordinal-mul"]
abbrev ordinalMul : Ordinal → Ordinal → Ordinal := (· * ·)

/-- Ordinal exponentiation is the order type of the corresponding lexicographic power. -/
@[book_ref "ch10-def-ordinal-exp"]
abbrev ordinalExp : Ordinal → Ordinal → Ordinal := (· ^ ·)

/-- The laws of ordinal addition and multiplication stated in the chapter. -/
@[book_ref "ch10-prop-ordinal-laws"]
theorem ordinal_arithmetic_laws (α β γ : Ordinal) :
    ((α + β) + γ = α + (β + γ)) ∧
    ((α * β) * γ = α * (β * γ)) ∧
    (α * (β + γ) = α * β + α * γ) ∧
    (β < γ → α + β < α + γ ∧ (α ≠ 0 → α * β < α * γ)) ∧
    (α ≤ β → α + γ ≤ β + γ ∧ α * γ ≤ β * γ) := by
  refine ⟨add_assoc _ _ _, mul_assoc _ _ _, mul_add _ _ _, ?_, ?_⟩
  · intro hβγ
    constructor
    · exact add_lt_add_right hβγ α
    · intro hα
      exact mul_lt_mul_of_pos_left hβγ (pos_iff_ne_zero.mpr hα)
  · intro hαβ
    exact ⟨add_le_add_left hαβ γ, mul_le_mul_left hαβ γ⟩



abbrev omegaFixed : Ordinal.{u} := Ordinal.omega0

/-- The worked calculation of `(ω + 1) * 2` and `(ω + 1) + ω`. -/
@[book_ref "ch10-ex-ordinal-computation"]
theorem ordinal_computation :
    ((omegaFixed + 1) * (2 : Ordinal.{u}) = omegaFixed * (2 : Ordinal.{u}) + 1) ∧
    ((omegaFixed + 1) + omegaFixed = omegaFixed * (2 : Ordinal.{u})) ∧
      ((omegaFixed + 1) * (2 : Ordinal.{u}) ≠ (omegaFixed + 1) + omegaFixed) := by
  have mulTwo (a : Ordinal.{u}) : a * (2 : Ordinal.{u}) = a + a := by
    rw [show (2 : Ordinal.{u}) = (1 : Ordinal.{u}) + 1 by norm_num, mul_add_one, mul_one]
  have hω2 : omegaFixed * (2 : Ordinal.{u}) = omegaFixed + omegaFixed := mulTwo omegaFixed
  have hmul : (omegaFixed + 1) * (2 : Ordinal.{u}) = omegaFixed * (2 : Ordinal.{u}) + 1 := by
    calc
      (omegaFixed + 1) * (2 : Ordinal.{u}) = (omegaFixed + 1) + (omegaFixed + 1) := mulTwo (omegaFixed + 1)
      _ = omegaFixed + (1 + omegaFixed) + 1 := by simp only [add_assoc]
      _ = omegaFixed * (2 : Ordinal.{u}) + 1 := by
        rw [show (1 : Ordinal.{u}) + omegaFixed = omegaFixed by exact Foundations.CardinalAndOrdinal.one_add_omega, hω2]
  have hadd : (omegaFixed + 1) + omegaFixed = omegaFixed * (2 : Ordinal.{u}) := by
    calc
      (omegaFixed + 1) + omegaFixed = omegaFixed + (1 + omegaFixed) := by rw [add_assoc]
      _ = omegaFixed * (2 : Ordinal.{u}) := by
        rw [show (1 : Ordinal.{u}) + omegaFixed = omegaFixed by exact Foundations.CardinalAndOrdinal.one_add_omega, hω2]
  have hne : omegaFixed * (2 : Ordinal.{u}) + 1 ≠ omegaFixed * (2 : Ordinal.{u}) := by
    intro h
    have hlt : omegaFixed * (2 : Ordinal.{u}) < omegaFixed * (2 : Ordinal.{u}) + 1 := lt_add_one _
    rw [h] at hlt
    exact (lt_irrefl _) hlt
  exact ⟨hmul, hadd, fun h => hne (hmul.symm.trans (h.trans hadd))⟩

/-- Concrete failures of naive ordinal laws, contrasted with cardinal arithmetic. -/
@[book_ref "ch10-ex-ordinal-laws-fail"]
theorem ordinal_laws_fail :
    ((2 : Ordinal.{u}) * omegaFixed = omegaFixed) ∧
    (omegaFixed * (2 : Ordinal.{u}) = omegaFixed + omegaFixed) ∧
    (omegaFixed * (2 : Ordinal.{u}) ≠ omegaFixed) ∧ (1 < (2 : Ordinal.{u})) ∧
    ((1 : Ordinal.{u}) * omegaFixed = (2 : Ordinal.{u}) * omegaFixed) ∧
    ((1 : Ordinal.{u}) * omegaFixed = omegaFixed) ∧
    ((1 + 1 : Ordinal.{u}) * omegaFixed = omegaFixed) ∧
    ((1 + 1 : Ordinal.{u}) * omegaFixed ≠ (1 : Ordinal.{u}) * omegaFixed + 1 * omegaFixed) ∧
    (∀ a b : Cardinal, a * b = b * a) ∧
    (∀ a b c : Cardinal, a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c) ∧
    (Cardinal.aleph0 * 2 = 2 * Cardinal.aleph0) := by
  have mulTwo (a : Ordinal.{u}) : a * (2 : Ordinal.{u}) = a + a := by
    rw [show (2 : Ordinal.{u}) = (1 : Ordinal.{u}) + 1 by norm_num, mul_add_one, mul_one]
  have hTwoOmega : (2 : Ordinal.{u}) * omegaFixed = omegaFixed := natCast_mul_omega0 (by norm_num)
  have hOmegaTwo : omegaFixed * (2 : Ordinal.{u}) = omegaFixed + omegaFixed := mulTwo omegaFixed
  have hne : omegaFixed * (2 : Ordinal.{u}) ≠ omegaFixed := by
    intro h
    have hlt : omegaFixed < omegaFixed * (2 : Ordinal.{u}) := by
      rw [hOmegaTwo]
      exact lt_add_of_pos_right _ omega0_pos
    rw [h] at hlt
    exact (lt_irrefl _) hlt
  have hOneOmega : (1 : Ordinal.{u}) * omegaFixed = omegaFixed := by simp
  have hLeft : (1 + 1 : Ordinal.{u}) * omegaFixed = omegaFixed := by
    calc
      (1 + 1 : Ordinal.{u}) * omegaFixed = (2 : Ordinal.{u}) * omegaFixed := by
        rw [show (1 + 1 : Ordinal.{u}) = 2 by norm_num]
      _ = ω := hTwoOmega
  have hRight : (1 : Ordinal.{u}) * omegaFixed + 1 * omegaFixed = omegaFixed + omegaFixed := by rw [hOneOmega]
  have hDist : (1 + 1 : Ordinal.{u}) * omegaFixed ≠ (1 : Ordinal.{u}) * omegaFixed + 1 * omegaFixed := by
    intro h
    have hEq : omegaFixed = omegaFixed + omegaFixed := hLeft.symm.trans (h.trans hRight)
    exact (ne_of_lt (lt_add_of_pos_right _ omega0_pos)) hEq
  refine ⟨hTwoOmega, hOmegaTwo, hne, by norm_num, ?_, hOneOmega, hLeft, hDist, ?_, ?_, by simp⟩
  · calc
      (1 : Ordinal.{u}) * omegaFixed = omegaFixed := hOneOmega
      _ = (2 : Ordinal.{u}) * omegaFixed := hTwoOmega.symm
  · intro a b
    exact mul_comm a b
  · intro a b c
    exact ⟨mul_add a b c, add_mul a b c⟩

/-- The exercise's values in ordinal and cardinal arithmetic, with the three ordinal products contrasted. -/
@[book_ref "ch10-exer-calculation"]
theorem exercise_two_arithmetics :
    ((ω + 1) * (2 : Ordinal.{u}) = ω * (2 : Ordinal.{u}) + 1) ∧
    (ω * (2 : Ordinal.{u}) + 1 = ω + ω + 1) ∧
    ((ω + 1) + ω = ω * (2 : Ordinal.{u})) ∧
    (Cardinal.aleph0 + Continuum = Continuum) ∧
    (Continuum * Continuum = Continuum) ∧
    ((2 : Cardinal) ^ Cardinal.aleph0 * (2 : Cardinal) ^ Cardinal.aleph0 = Continuum) ∧
    ((Cardinal.aleph0 + 1) * 2 = Cardinal.aleph0) ∧
    (Cardinal.aleph0 * 2 + 1 = Cardinal.aleph0) ∧
    ((Cardinal.aleph0 + 1) + Cardinal.aleph0 = Cardinal.aleph0) := by
  have hω2 : ω * (2 : Ordinal.{u}) = ω + ω := by
    rw [show (2 : Ordinal.{u}) = (1 : Ordinal.{u}) + 1 by norm_num, mul_add_one, mul_one]
  refine ⟨ordinal_computation.1, ?_, ordinal_computation.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hω2]
  · simp [Continuum]
  · simp [Continuum]
  · simp [Continuum, Cardinal.two_power_aleph0]
  · simp [Cardinal.add_one_of_aleph0_le le_rfl]
  · simp [Cardinal.add_one_of_aleph0_le le_rfl]
  · simp [Cardinal.add_one_of_aleph0_le le_rfl]

/-- A successor ordinal is obtained by adjoining one point after an ordinal. -/
@[book_ref "ch10-def-successor-limit"]
def IsSuccessorOrdinal (α : Ordinal) : Prop := ∃ β, α = β + 1

/-- A limit ordinal is nonzero and is not a successor; Mathlib's `IsSuccLimit` packages this. -/
@[book_ref "ch10-def-successor-limit"]
abbrev IsLimitOrdinal (α : Ordinal) : Prop := Order.IsSuccLimit α

/-- The first uncountable ordinal, represented by the first uncountable initial ordinal. -/
@[book_ref "ch10-def-omega-one"]
def FirstUncountableOrdinal : Ordinal := Ordinal.omega 1

/-- An ordinal is initial when no smaller ordinal has the same cardinality. -/
@[book_ref "ch10-def-initial-ordinal"]
def IsInitialOrdinal (α : Ordinal) : Prop := ∀ β, β < α → α.card ≠ β.card

/-- The aleph function lists the infinite initial ordinals in increasing order. -/
@[book_ref "ch10-def-aleph"]
abbrev AlephOrdinal : Ordinal → Ordinal := Ordinal.omega

/-- The aleph function is strictly increasing, enumerates the infinite cardinals, and is idempotent under their arithmetic. -/
@[book_ref "ch10-prop-aleph"]
theorem aleph_basic_facts :
    (Ordinal.omega 0 = ω ∧ (Ordinal.omega 0).card = Cardinal.aleph0 ∧
      (Ordinal.omega 1).card = Cardinal.aleph 1) ∧
    (∀ α β, Cardinal.aleph α < Cardinal.aleph β ↔ α < β) ∧
    (∀ c, Cardinal.aleph0 ≤ c → ∃! α, Cardinal.aleph α = c) ∧
    (∀ α, Cardinal.aleph α + Cardinal.aleph α = Cardinal.aleph α ∧
      Cardinal.aleph α * Cardinal.aleph α = Cardinal.aleph α) := by
  refine ⟨?_, (by intro α β; exact Cardinal.aleph_lt_aleph), ?_, ?_⟩
  · exact ⟨by simp [Ordinal.omega], by simp, by simp⟩
  · intro c hc
    obtain ⟨α, hα⟩ := Cardinal.mem_range_aleph_iff.mpr hc
    refine ⟨α, hα, ?_⟩
    intro β hβ
    exact (Cardinal.aleph.injective (hα.trans hβ.symm)).symm
  · intro α
    exact ⟨by simp [Cardinal.aleph_add_aleph],
      by simp [Cardinal.aleph_mul_aleph]⟩

/-- A subset is cofinal below an ordinal if it is unbounded in that ordinal. -/
@[book_ref "ch10-def-cofinality"]
def IsCofinalBelow (α : Ordinal) (C : Set Ordinal) : Prop :=
  C ⊆ Set.Iio α ∧ ∀ β, β < α → ∃ γ ∈ C, β ≤ γ

/-- The cofinality is the least cardinality of a cofinal subset. -/
@[book_ref "ch10-def-cofinality"]
abbrev OrdinalCofinality (α : Ordinal) : Cardinal := Ordinal.cof α

/-- Transfinite induction on the ordinals below a fixed ordinal. -/
@[book_ref "ch10-thm-transfinite-induction"]
theorem transfinite_induction (α : Ordinal) (S : Set Ordinal)
    (hS : S ⊆ Set.Iio α)
    (step : ∀ β, β < α → (∀ γ, γ < β → γ ∈ S) → β ∈ S) : S = Set.Iio α := by
  ext β
  constructor
  · intro hβ; exact hS hβ
  · intro hβα
    exact WellFoundedLT.induction (motive := fun γ => γ < α → γ ∈ S) β
      (fun γ ih hγα => step γ hγα (fun δ hδγ => ih δ hδγ (lt_trans hδγ hγα))) hβα

/-- The transfinite recursion principle for a well-order. -/
@[book_ref "ch10-thm-transfinite-recursion"]
theorem transfinite_recursion {A : Type u} {X : Type v} {r : A → A → Prop}
    [IsWellOrder A r] (G : ∀ a, (∀ b, r b a → X) → X) :
    ∃! F : A → X, ∀ a, F a = G a (fun b _ => F b) := by
  let F : A → X := fun a => WellFounded.fix (inferInstance : WellFounded r) G a
  refine ⟨F, ?_, ?_⟩
  · intro a
    change WellFounded.fix (inferInstance : WellFounded r) G a = _
    exact WellFounded.fix_eq (inferInstance : WellFounded r) G a
  · intro F' hF'
    funext a
    apply (inferInstance : WellFounded r).induction a
    intro a ih
    change F' a = WellFounded.fix (inferInstance : WellFounded r) G a
    rw [hF' a, WellFounded.fix_eq (inferInstance : WellFounded r) G a]
    apply congrArg (G a)
    funext b hab
    exact ih b hab

/-- Well-founded recursion exists uniquely for any well-founded relation. -/
@[book_ref "ch10-thm-wellfounded-recursion"]
theorem well_founded_recursion {A : Type u} {X : Type v} {r : A → A → Prop}
    (hwf : WellFounded r) (G : ∀ a, (∀ b, r b a → X) → X) :
    ∃! F : A → X, ∀ a, F a = G a (fun b _ => F b) := by
  let F : A → X := fun a => WellFounded.fix hwf G a
  refine ⟨F, ?_, ?_⟩
  · intro a
    change WellFounded.fix hwf G a = _
    exact WellFounded.fix_eq hwf G a
  · intro F' hF'
    funext a
    apply hwf.induction a
    intro a ih
    change F' a = WellFounded.fix hwf G a
    rw [hF' a, WellFounded.fix_eq hwf G a]
    apply congrArg (G a)
    funext b hab
    exact ih b hab

/-- Well-founded induction proves a proposition from the hypotheses at every predecessor. -/
@[book_ref "ch10-thm-wf-induction"]
theorem well_founded_induction {A : Type u} {r : A → A → Prop} (hwf : WellFounded r)
    (P : A → Prop) (step : ∀ a, (∀ b, r b a → P b) → P a) : ∀ a, P a :=
  fun a => hwf.induction a step

/-- The three-point relation with only `0 < 1` is well-founded but not total, while `ℤ` is total but not well-founded. -/
@[book_ref "ch10-ex-wf-total"]
theorem well_founded_and_total_are_independent :
    WellFounded (fun x y : Fin 3 => x = 0 ∧ y = 1) ∧
    ¬ (∀ x y : Fin 3, (x = 0 ∧ y = 1) ∨ x = y ∨ (y = 0 ∧ x = 1)) ∧
    (∀ a b : ℤ, a < b ∨ a = b ∨ b < a) ∧
    ¬ WellFounded (fun a b : ℤ => a < b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply WellFounded.intro
    intro y
    by_cases hy : y = 1
    · subst y
      apply Acc.intro
      intro x hx
      rcases hx with ⟨hx0, hx1⟩
      subst x
      apply Acc.intro
      intro z hz
      rcases hz with ⟨_, hz1⟩
      norm_num at hz1
    · apply Acc.intro
      intro x hx
      exact (hy hx.2).elim
  · intro h
    have h02 := h (0 : Fin 3) 2
    norm_num at h02
  · intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl hab
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr hab)
  · intro hwf
    have hfalse : ∀ x : ℤ, Acc (fun a b : ℤ => a < b) x → False := by
      intro x hx
      induction hx with
      | intro x _ ih => exact ih (x - 1) (by omega)
    exact hfalse 0 (hwf.apply 0)

/-- Zorn's lemma for a nonempty partial order with upper bounds for all nonempty chains. -/
@[book_ref "ch10-thm-zorn"]
theorem zorn_maximal_of_nonempty_chains {α : Type u} [PartialOrder α] [Nonempty α]
    (h : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty → BddAbove c) : ∃ m : α, IsMax m :=
  zorn_le_nonempty h

/-- Hartogs: an ordinal type larger than the cardinality of a set cannot inject into that set. -/
@[book_ref "ch10-thm-hartogs"]
theorem hartogs (A : Type u) : ∃ α : Ordinal.{u}, ¬ Nonempty (α.ToType ↪ A) := by
  let α : Ordinal.{u} := Cardinal.ord (Order.succ (Cardinal.mk A))
  refine ⟨α, ?_⟩
  intro ⟨f⟩
  have hle : Cardinal.mk α.ToType ≤ Cardinal.mk A := Function.Embedding.cardinal_le f
  have hle' : Order.succ (Cardinal.mk A) ≤ Cardinal.mk A := by
    simp [α] at hle
  have hnotmax : ¬ IsMax (Cardinal.mk A) := by
    intro hmax
    obtain ⟨c, hc⟩ := exists_gt (Cardinal.mk A)
    exact (not_le_of_gt hc) (hmax hc.le)
  exact hnotmax (Order.max_of_succ_le hle')

/-- Well-ordering a disjoint union of nonempty fibers gives a choice function by selecting a minimal member of each fiber. -/
@[book_ref "ch10-exer-choice"]
theorem choice_from_well_ordering {I : Type v} {A : I → Type u}
    (hWOT : ∀ X : Type (max u v), ∃ r : X → X → Prop, IsWellOrder X r)
    (hA : ∀ i, Nonempty (A i)) : Nonempty (∀ i, A i) := by
  classical
  let X := Σ i, A i
  obtain ⟨r, hr⟩ := hWOT X
  have hwf : WellFounded r := hr.wf
  let fiber (i : I) : Set X := {x | x.1 = i}
  have hfiber (i : I) : (fiber i).Nonempty := by
    rcases hA i with ⟨a⟩
    exact ⟨⟨i, a⟩, rfl⟩
  let least (i : I) := Classical.choose (hwf.has_min (fiber i) (hfiber i))
  have hleast (i : I) : least i ∈ fiber i :=
    (Classical.choose_spec (hwf.has_min (fiber i) (hfiber i))).1
  have hindex (i : I) : (least i).1 = i := hleast i
  exact ⟨fun i => hindex i ▸ (least i).2⟩

/-- Under Zorn's lemma, every chain in a poset is contained in a maximal chain. -/
@[book_ref "ch10-exer-zorn"]
theorem chain_has_maximal_extension {α : Type u} {r : α → α → Prop} {C : Set α}
    (hC : IsChain r C) : ∃ M, @IsMaxChain α r M ∧ C ⊆ M :=
  IsChain.exists_maxChain hC

end

end Foundations.CardinalAndOrdinal
