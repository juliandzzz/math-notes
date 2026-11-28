module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib
public meta import WebMeta


/-
Copyright: Part III notes.
-/


@[expose]
public section

/-!
# Algebraic structures: groups, quotients, rings and ideals

The checked companion to Part III, Units 1 and 2. The declarations below are
deliberately small: each one records a statement that the unit proves in prose,
in the exact form mathlib states it, so that the textbook can compare the two
formulations.

The module is organised into four marked regions, one pair for each unit:

* `co3-groups` — the kernel as a normal subgroup, Lagrange's theorem, and the
  orbit–stabiliser theorem (Unit 1);
* `co3-quotient` — the quotient map, its universal property and the first
  isomorphism theorem (Unit 1);
* `co3-rings` — the quotient map of a ring, evaluation of polynomials, and
  `ZMod n` as a quotient ring (Unit 2);
* `co3-ideals` — maximal and prime ideals and the field / domain criteria for
  quotients (Unit 2).
-/

namespace AlgebraAndRepresentation.AlgebraicStructures

universe u v

-- BEGIN: co3-groups
/-- The kernel is normal, for an arbitrary homomorphism. -/
theorem ker_normal {G : Type u} [Group G] {H : Type v} [Group H] (f : G →* H) :
    (MonoidHom.ker f).Normal :=
  inferInstance

/-- Membership in the kernel is the equation `f x = 1`. -/
theorem mem_ker_iff {G : Type u} [Group G] {H : Type v} [Group H] (f : G →* H) (x : G) :
    x ∈ MonoidHom.ker f ↔ f x = 1 :=
  MonoidHom.mem_ker

/-- Lagrange: `Nat.card H` divides `Nat.card G`. -/
theorem card_subgroup_dvd_card {G : Type u} [Group G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G :=
  Subgroup.card_subgroup_dvd_card H

/-- Orbit–stabiliser, with finiteness of `G`, the orbit and the stabiliser assumed
explicitly: the orbit is a set, not a type with an order of its own. -/
theorem orbit_stabilizer (G : Type u) [Group G] [Fintype G] {X : Type v} [MulAction G X]
    (x : X) [Fintype (MulAction.orbit G x)] [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
-- END: co3-groups

-- BEGIN: co3-quotient
/-- The quotient map `G → G ⧸ N` is surjective. Surjectivity is what makes the
first isomorphism theorem an isomorphism rather than an embedding. -/
theorem quotient_mk_surjective {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    Function.Surjective (QuotientGroup.mk' N) :=
  QuotientGroup.mk'_surjective N

/-- The kernel of the quotient map is the subgroup quotiented by. This is the
computation that identifies `N` with the kernel of `mk' N`. -/
theorem quotient_ker {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    MonoidHom.ker (QuotientGroup.mk' N) = N :=
  QuotientGroup.ker_mk' N

/-- The universal property of the quotient group, in the form in which it is
used: if `N` is contained in the kernel of `φ`, then the homomorphism induced by
`φ` on `G ⧸ N` composes with the quotient map to give `φ` back. Uniqueness is
not part of this equation; it is a separate statement, and mathlib records it as
`QuotientGroup.lift_unique`. -/
theorem quotient_lift {G : Type u} [Group G] {M : Type v} [Monoid M] (N : Subgroup G) [N.Normal]
    (φ : G →* M) (h : N ≤ MonoidHom.ker φ) :
    (QuotientGroup.lift N φ h).comp (QuotientGroup.mk' N) = φ := by
  ext g
  exact QuotientGroup.lift_mk' N h g

/-- The first isomorphism theorem: the quotient of `G` by the kernel of `φ` is
isomorphic to the range of `φ`. -/
noncomputable def quotient_ker_equiv_range {G : Type u} [Group G] {H : Type v} [Group H] (φ : G →* H) :
    G ⧸ MonoidHom.ker φ ≃* MonoidHom.range φ :=
  QuotientGroup.quotientKerEquivRange φ
-- END: co3-quotient

-- BEGIN: co3-rings
/-- The quotient map `R → R ⧸ I` of a commutative ring by an ideal is
surjective. -/
theorem ideal_quotient_mk_surjective {R : Type u} [CommRing R] (I : Ideal R) :
    Function.Surjective (Ideal.Quotient.mk I) :=
  Ideal.Quotient.mk_surjective

/-- The kernel of the quotient map is the ideal: an element dies in the quotient
exactly when it belongs to `I`. -/
theorem ideal_quotient_mk_eq_zero {R : Type u} [CommRing R] (I : Ideal R) (x : R) :
    Ideal.Quotient.mk I x = 0 ↔ x ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Evaluation of a polynomial at an element is a ring homomorphism, and it is a
retraction of the inclusion of constants: evaluating the constant polynomial `a`
at `r` gives `a` back. This is the elementwise content of the universal property
of the polynomial ring, restricted to the case of one variable over `R`. -/
theorem evalRingHom_comp_C {R : Type u} [CommRing R] (r : R) :
    (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id R := by
  ext a
  simp

/-- `ZMod n` is the quotient of `ℤ` by the ideal generated by `n`. -/
def zmod_equiv_int_quotient (n : ℕ) : ℤ ⧸ Ideal.span {(n : ℤ)} ≃+* ZMod n :=
  Int.quotientSpanNatEquivZMod n
-- END: co3-rings

-- BEGIN: co3-ideals
/-- A quotient of a commutative ring is a field exactly when the ideal is
maximal. The statement is a biconditional: neither direction alone is the
criterion. -/
theorem quotient_isField_iff_maximal {R : Type u} [CommRing R] (I : Ideal R) :
    IsField (R ⧸ I) ↔ I.IsMaximal :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).symm

/-- A quotient of a commutative ring is an integral domain exactly when the
ideal is prime. -/
theorem quotient_isDomain_iff_prime {R : Type u} [CommRing R] (I : Ideal R) :
    IsDomain (R ⧸ I) ↔ I.IsPrime :=
  Ideal.Quotient.isDomain_iff_prime I

/-- Every maximal ideal of a commutative ring is prime. This is the direction of
the implication that does not reverse, and the proof is one line in mathlib
because the quotient field is a domain. -/
theorem maximal_isPrime {R : Type u} [CommRing R] (I : Ideal R) (h : I.IsMaximal) :
    I.IsPrime :=
  h.isPrime
-- END: co3-ideals

end AlgebraAndRepresentation.AlgebraicStructures



@[expose] public section

/-! # Chapter 1: Algebraic Structures and Homomorphisms
Formalized statements use Mathlib's group, quotient, and action APIs. Deeper finite enumerations and representative-set arguments are left untagged rather than replaced by weaker claims. -/

namespace AlgebraAndRepresentation.AlgebraicStructures

/-- Subtraction on the integers is a total binary operation, but is not associative; zero is a right identity and there is no left identity. -/
@[book_ref "co3-ex-magma"]
theorem subtraction_magma_example :
    ((1 : ℤ) - 2) - 3 ≠ (1 : ℤ) - (2 - 3) ∧
      (∀ a : ℤ, a - 0 = a) ∧ ¬ ∃ e : ℤ, ∀ a : ℤ, e - a = a := by
  constructor
  · norm_num
  constructor
  · intro a; ring
  · rintro ⟨e, h⟩
    have h0 := h 0
    have h1 := h 1
    omega

/-- The positive even naturals are closed under addition and form an associative operation without an identity in the subset. -/
def positiveEven : Set ℕ := {n | 0 < n ∧ Even n}

@[book_ref "co3-ex-semigroup"]
theorem positive_even_addition_is_associative_without_identity :
    (∀ a b : ℕ, a ∈ positiveEven → b ∈ positiveEven → a + b ∈ positiveEven) ∧
      (∀ a b c : ℕ, (a + b) + c = a + (b + c)) ∧
      ¬ ∃ e : ℕ, e ∈ positiveEven ∧ ∀ x : ℕ, x ∈ positiveEven → e + x = x := by
  constructor
  · intro a b ha hb
    change 0 < a ∧ Even a at ha
    change 0 < b ∧ Even b at hb
    refine ⟨by omega, ?_⟩
    rcases ha.2 with ⟨m, hm⟩
    rcases hb.2 with ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    omega
  constructor
  · intro a b c; omega
  · rintro ⟨e, he, hid⟩
    have htwo : 2 ∈ positiveEven := ⟨by norm_num, ⟨1, by norm_num⟩⟩
    have h := hid 2 htwo
    simp [positiveEven] at he
    omega

/-- The additive monoid of naturals is not a group: one has no additive inverse. -/
@[book_ref "co3-ex-monoid"]
theorem nat_add_monoid_is_not_group : ¬ ∃ n : ℕ, 1 + n = 0 := by omega

/-- Two transpositions in the permutation group of three elements do not commute. -/
@[book_ref "co3-ex-s3"]
theorem symmetric_group_three_is_not_abelian :
    let s := Equiv.swap (0 : Fin 3) 1
    let t := Equiv.swap (1 : Fin 3) 2
    s * t ≠ t * s := by
  dsimp
  decide

/-- In a monoid where every element has a left inverse, every element has a two-sided inverse. -/
@[book_ref "co3-lem-one-sided"]
theorem left_inverses_imply_two_sided_inverses {M : Type*} [Monoid M]
    (h : ∀ a : M, ∃ b : M, b * a = 1) (a : M) : ∃ b : M, b * a = 1 ∧ a * b = 1 := by
  obtain ⟨b, hb⟩ := h a
  obtain ⟨c, hc⟩ := h b
  have hac : a = c := by
    calc
      a = 1 * a := by simp
      _ = (c * b) * a := by rw [hc]
      _ = c * (b * a) := by rw [mul_assoc]
      _ = c * 1 := by rw [hb]
      _ = c := by simp
  exact ⟨b, hb, by rw [hac]; exact hc⟩

/-- A finite cancellative monoid has two-sided inverses for all its elements. -/
@[book_ref "co3-prop-finite-cancellative"]
theorem finite_cancellative_monoid_has_inverses {M : Type*} [CancelMonoid M] [Finite M]
    (a : M) : ∃ b : M, a * b = 1 ∧ b * a = 1 := by
  have hinj : Function.Injective (fun x : M => a * x) := by
    intro x y hxy
    exact mul_left_cancel hxy
  have hsurj : Function.Surjective (fun x : M => a * x) :=
    (Finite.injective_iff_surjective).1 hinj
  obtain ⟨b, hb⟩ := hsurj 1
  change a * b = 1 at hb
  refine ⟨b, hb, ?_⟩
  apply mul_left_cancel (a := a)
  calc
    a * (b * a) = (a * b) * a := by rw [mul_assoc]
    _ = 1 * a := by rw [hb]
    _ = a * 1 := by simp

/-- An operation on three elements has an identity and two-sided inverses but is not associative. -/
def nonAssociativeOp (x y : Fin 3) : Fin 3 := if x = 1 ∧ y = 1 then 0 else x + y

@[book_ref "co3-ex-nonassoc"]
theorem nonassociative_operation_example :
    (∀ x : Fin 3, nonAssociativeOp 0 x = x ∧ nonAssociativeOp x 0 = x) ∧
      (∀ x : Fin 3, ∃ y : Fin 3, nonAssociativeOp x y = 0 ∧ nonAssociativeOp y x = 0) ∧
      nonAssociativeOp (nonAssociativeOp 1 1) 2 ≠ nonAssociativeOp 1 (nonAssociativeOp 1 2) := by
  constructor
  · intro x; fin_cases x <;> decide
  constructor
  · intro x; fin_cases x <;> decide
  · decide

/-- The nonempty-subset subgroup criterion in a group. -/
@[book_ref "co3-prop-subgroup-criterion"]
theorem subgroup_criterion {G : Type*} [Group G] (S : Set G) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔
      S.Nonempty ∧ ∀ a b : G, a ∈ S → b ∈ S → a * b⁻¹ ∈ S := by
  constructor
  · rintro ⟨H, rfl⟩
    constructor
    · exact ⟨1, H.one_mem⟩
    · intro a b ha hb
      exact H.mul_mem ha (H.inv_mem hb)
  · rintro ⟨⟨w, hw⟩, hclosed⟩
    have hone : (1 : G) ∈ S := by simpa using hclosed w w hw hw
    have hinv : ∀ a : G, a ∈ S → a⁻¹ ∈ S := by
      intro a ha
      simpa using hclosed 1 a hone ha
    refine ⟨{ carrier := S, one_mem' := hone, mul_mem' := ?_, inv_mem' := fun {_} ha => hinv _ ha }, rfl⟩
    intro a b ha hb
    simpa using hclosed a (b⁻¹) ha (hinv b hb)

/-- The left and right cosets of a subgroup, and its index as the number of left cosets. -/
@[book_ref "co3-def-coset"]
def leftCoset {G : Type*} [Group G] (H : Subgroup G) (g : G) : Set G :=
  {x | ∃ h : G, h ∈ H ∧ x = g * h}

def rightCoset {G : Type*} [Group G] (H : Subgroup G) (g : G) : Set G :=
  {x | ∃ h : G, h ∈ H ∧ x = h * g}

noncomputable def leftCosetIndex {G : Type*} [Group G] (H : Subgroup G) : ℕ := H.index

/-- Translation by a fixed group element bijects a subgroup with its left coset. -/
def leftCosetEquiv {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    H ≃ {x : G // x ∈ leftCoset H g} where
  toFun h := ⟨g * h, ⟨h, h.property, rfl⟩⟩
  invFun x := ⟨g⁻¹ * x.1, by
    obtain ⟨h, hh, hx⟩ := x.2
    change x.1 = g * h at hx
    rw [hx]
    simpa [mul_assoc] using hh⟩
  left_inv h := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

theorem leftCoset_eq_of_intersection {G : Type*} [Group G] (H : Subgroup G)
    (g k : G) (h : (leftCoset H g ∩ leftCoset H k).Nonempty) :
    leftCoset H g = leftCoset H k := by
  rcases h with ⟨x, ⟨a, ha, hxg⟩, ⟨b, hb, hxk⟩⟩
  have hba : b * a⁻¹ ∈ H := H.mul_mem hb (H.inv_mem ha)
  have hab : a * b⁻¹ ∈ H := H.mul_mem ha (H.inv_mem hb)
  have hleft : g = k * (b * a⁻¹) := by
    calc
      g = (g * a) * a⁻¹ := by group
      _ = (k * b) * a⁻¹ := by rw [← hxg, hxk]
      _ = k * (b * a⁻¹) := by group
  have hright : k = g * (a * b⁻¹) := by
    calc
      k = (k * b) * b⁻¹ := by group
      _ = (g * a) * b⁻¹ := by rw [← hxk, hxg]
      _ = g * (a * b⁻¹) := by group
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(b * a⁻¹) * c, H.mul_mem hba hc, ?_⟩
    rw [hleft]
    group
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(a * b⁻¹) * c, H.mul_mem hab hc, ?_⟩
    rw [hright]
    group

/-- Left cosets form a partition, and translation gives a bijection from the subgroup to each coset. -/
@[book_ref "co3-lem-cosets"]
theorem left_cosets_partition_and_have_same_size {G : Type*} [Group G] (H : Subgroup G) :
    (∀ g : G, (leftCoset H g).Nonempty) ∧
      (⋃ g : G, leftCoset H g) = Set.univ ∧
      (∀ g k : G, (leftCoset H g ∩ leftCoset H k).Nonempty → leftCoset H g = leftCoset H k) ∧
      (∀ g : G, Nonempty (H ≃ {x : G // x ∈ leftCoset H g})) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact ⟨g, 1, H.one_mem, by simp⟩
  · ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      exact ⟨1, H.one_mem, by simp⟩
  · intro g k h
    exact leftCoset_eq_of_intersection H g k h
  · intro g
    exact ⟨leftCosetEquiv H g⟩

/-- Lagrange's theorem in cardinal form: the group is partitioned into `H.index` cosets of size `H`. -/
@[book_ref "co3-thm-lagrange"]
theorem lagrange_cardinal_formula {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card G = H.index * Nat.card H := by
  exact H.index_mul_card.symm

abbrev SymmetricGroupThree := Equiv.Perm (Fin 3)

def transposition12 : SymmetricGroupThree := Equiv.swap (0 : Fin 3) 1

theorem transposition12_ne_one : transposition12 ≠ 1 := by
  intro heq
  have hval := congrArg (fun p : SymmetricGroupThree => p 0) heq
  simp [transposition12] at hval

def transpositionSubgroup : Subgroup SymmetricGroupThree where
  carrier := {σ | σ = 1 ∨ σ = transposition12}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha
    · subst a
      rcases hb with hb | hb
      · subst b; exact Or.inl (one_mul _)
      · subst b; exact Or.inr (one_mul _)
    · subst a
      rcases hb with hb | hb
      · subst b; exact Or.inr (mul_one _)
      · subst b; exact Or.inl (by simp [transposition12])
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · subst a; exact Or.inl (by simp)
    · subst a; exact Or.inr (by simp [transposition12])

def transpositionSubgroupEquivFinTwo : transpositionSubgroup ≃ Fin 2 where
  toFun x := if x.1 = 1 then 0 else 1
  invFun i := if i = 0 then ⟨1, Or.inl rfl⟩ else ⟨transposition12, Or.inr rfl⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases hx with hx | hx
    · subst x; simp
    · subst x
      simp [transposition12_ne_one]
  right_inv i := by
    fin_cases i <;> simp [transposition12_ne_one]

/-- In `S₃`, the subgroup generated by `(1 2)` has three left cosets and its left and right cosets through `(1 3)` differ. -/
@[book_ref "co3-ex-cosets-s3"]
theorem s3_coset_example :
    leftCoset transpositionSubgroup (Equiv.swap (0 : Fin 3) 2) ≠
      rightCoset transpositionSubgroup (Equiv.swap (0 : Fin 3) 2) ∧
      transpositionSubgroup.index = 3 := by
  constructor
  · intro h
    let g : SymmetricGroupThree := Equiv.swap (0 : Fin 3) 2
    have hleft : g * transposition12 ∈ leftCoset transpositionSubgroup g :=
      ⟨transposition12, Or.inr rfl, rfl⟩
    have hright : g * transposition12 ∈ rightCoset transpositionSubgroup g := by
      change leftCoset transpositionSubgroup g = rightCoset transpositionSubgroup g at h
      rw [← h]
      exact hleft
    rcases hright with ⟨u, hu, hu_eq⟩
    rcases hu with hu | hu
    · subst u
      exact (by decide : g * transposition12 ≠ (1 : SymmetricGroupThree) * g) hu_eq
    · subst u
      exact (by decide : g * transposition12 ≠ transposition12 * g) hu_eq
  · have hsub : Nat.card transpositionSubgroup = 2 := by
      simpa using Nat.card_congr transpositionSubgroupEquivFinTwo
    have hgrp : Nat.card SymmetricGroupThree = 6 := by
      rw [Nat.card_eq_fintype_card]
      decide
    have hcard := transpositionSubgroup.index_mul_card
    rw [hsub, hgrp] at hcard
    omega

/-- The order-two reflection subgroup of `S₃` is not normal. -/
@[book_ref "co3-ex-normal-vs-nonnormal"]
theorem transposition_subgroup_is_not_normal : ¬ transpositionSubgroup.Normal := by
  intro hnormal
  have hmem := hnormal.conj_mem transposition12 (Or.inr rfl) (Equiv.swap (0 : Fin 3) 2)
  simp [transpositionSubgroup, transposition12] at hmem
  rcases hmem with hmem | hmem
  · exact (by decide : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 0 2 ≠ 1) hmem
  · exact (by decide : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 0 2 ≠ Equiv.swap 0 1) hmem

/-- The class equation for the six-element symmetric group on three letters. -/
@[book_ref "co3-ex-class-s3"]
theorem symmetric_group_three_class_equation :
    Nat.card (Subgroup.center SymmetricGroupThree) +
      ∑ᶠ x ∈ ConjClasses.noncenter SymmetricGroupThree, Nat.card x.carrier = 6 := by
  have hclass := Group.nat_card_center_add_sum_card_noncenter_eq_card SymmetricGroupThree
  have hcard : Nat.card SymmetricGroupThree = 6 := by
    rw [Nat.card_eq_fintype_card]
    simp [SymmetricGroupThree, Fintype.card_perm]
    norm_num
  simpa [Nat.card_eq_fintype_card] using hclass.trans hcard

/-- The order of an element in a finite group divides the group order, and its group-order power is the identity. -/
@[book_ref "co3-cor-lagrange-consequences"]
theorem element_order_divides_card_and_card_power_is_one {G : Type*} [Group G] [Fintype G] (g : G) :
    orderOf g ∣ Fintype.card G ∧ g ^ Fintype.card G = 1 := by
  exact ⟨by simpa [Nat.card_eq_fintype_card] using orderOf_dvd_natCard g, pow_card_eq_one⟩

/-- A group of prime finite order is cyclic. -/
@[book_ref "co3-cor-lagrange-consequences"]
theorem prime_card_group_is_cyclic {G : Type*} [Group G] [Fintype G] (p : ℕ)
    [Fact p.Prime] (hcard : Fintype.card G = p) : IsCyclic G :=
  isCyclic_of_prime_card (p := p) (by simpa [Nat.card_eq_fintype_card] using hcard)

/-- A subgroup of index two is normal. -/
@[book_ref "co3-exer-index-two"]
theorem subgroup_of_index_two_is_normal {G : Type*} [Group G] (H : Subgroup G) (h : H.index = 2) : H.Normal :=
  Subgroup.normal_of_index_eq_two h

/-- Every subgroup of a cyclic group is cyclic. -/
@[book_ref "co3-exer-subgroups-cyclic"]
theorem subgroup_of_cyclic_group_is_cyclic {G : Type*} [Group G] [IsCyclic G] (H : Subgroup G) : IsCyclic H := by
  infer_instance

/-- The kernel is the fiber of the identity. -/
@[book_ref "co3-def-kernel"]
def kernelSet {G H : Type*} [Group G] [Group H] (φ : G →* H) : Set G := {g | φ g = 1}

/-- A group homomorphism is injective exactly when its kernel is trivial, and every kernel is normal. -/
@[book_ref "co3-lem-kernel"]
theorem kernel_normal_and_injectivity_criterion {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    (Function.Injective φ ↔ MonoidHom.ker φ = ⊥) ∧ (MonoidHom.ker φ).Normal := by
  constructor
  · rw [MonoidHom.ker_eq_bot_iff]
  · infer_instance

/-- Normality expressed as closure under conjugation by all elements. -/
@[book_ref "co3-def-normal"]
def conjugationClosed {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  ∀ g n : G, n ∈ N → g * n * g⁻¹ ∈ N

@[book_ref "co3-def-normal"]
theorem normal_iff_conjugation_closed {G : Type*} [Group G] (N : Subgroup G) :
    N.Normal ↔ conjugationClosed N := by
  constructor
  · intro h g n hn
    exact h.conj_mem n hn g
  · intro h
    exact ⟨by intro n hn g; exact h g n hn⟩

/-- A normal subgroup determines a quotient group whose elements are its left cosets. -/
@[book_ref "co3-def-quotient-group"]
abbrev quotientGroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal] := G ⧸ N

/-- Coset multiplication in a quotient group is independent of representatives. -/
@[book_ref "co3-lem-quotient-well-defined"]
theorem quotient_multiplication_on_representatives {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (a b : G) : QuotientGroup.mk' N (a * b) = QuotientGroup.mk' N a * QuotientGroup.mk' N b := by
  simp

@[book_ref "co3-lem-quotient-well-defined"]
theorem quotient_multiplication_independent_of_representatives {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (a a' b b' : G)
    (ha : QuotientGroup.mk' N a = QuotientGroup.mk' N a')
    (hb : QuotientGroup.mk' N b = QuotientGroup.mk' N b') :
    QuotientGroup.mk' N (a * b) = QuotientGroup.mk' N (a' * b') := by
  calc
    QuotientGroup.mk' N (a * b) = QuotientGroup.mk' N a * QuotientGroup.mk' N b := by simp
    _ = QuotientGroup.mk' N a' * QuotientGroup.mk' N b' := by rw [ha, hb]
    _ = QuotientGroup.mk' N (a' * b') := by simp

/-- The universal property: every homomorphism killing `N` factors uniquely through the quotient. -/
@[book_ref "co3-thm-quotient-group-universal"]
theorem quotient_universal_property {G H : Type*} [Group G] [Group H] (N : Subgroup G) [N.Normal]
    (φ : G →* H) (h : N ≤ MonoidHom.ker φ) :
    ∃! ψ : G ⧸ N →* H, ψ.comp (QuotientGroup.mk' N) = φ := by
  refine ⟨QuotientGroup.lift N φ h, ?_, ?_⟩
  · ext g
    exact QuotientGroup.lift_mk' N h g
  · intro ψ hψ
    apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hq := congrArg (fun f : G →* H => f g) hψ
    calc
      ψ (QuotientGroup.mk' N g) = φ g := hq
      _ = QuotientGroup.lift N φ h (QuotientGroup.mk' N g) := by simp

/-- First isomorphism theorem: the quotient by the kernel is isomorphic to the homomorphism range. -/
@[book_ref "co3-thm-first-iso"]
noncomputable def quotientKernelEquivRange {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    G ⧸ MonoidHom.ker φ ≃* MonoidHom.range φ := QuotientGroup.quotientKerEquivRange φ

/-- A group action is represented by Mathlib's `MulAction` structure. -/
@[book_ref "co3-def-action"]
abbrev GroupAction (G X : Type*) [Group G] := MulAction G X

/-- The orbit of a point under a group action. -/
@[book_ref "co3-def-orbit-stabilizer"]
def actionOrbit {G X : Type*} [Group G] [MulAction G X] (x : X) := MulAction.orbit G x

def actionStabilizer {G X : Type*} [Group G] [MulAction G X] (x : X) := MulAction.stabilizer G x

@[book_ref "co3-def-orbit-stabilizer"]
noncomputable def orbitEquivQuotientStabilizer {G X : Type*} [Group G] [MulAction G X] (x : X) :
    MulAction.orbit G x ≃ G ⧸ MulAction.stabilizer G x :=
  MulAction.orbitEquivQuotientStabilizer G x

@[book_ref "co3-lem-orbit-stabilizer-bijection"]
theorem stabilizer_and_orbit_quotient_bijection {G X : Type*} [Group G] [MulAction G X] (x : X) :
    Nonempty (MulAction.orbit G x ≃ G ⧸ MulAction.stabilizer G x) :=
  ⟨orbitEquivQuotientStabilizer x⟩

/-- Orbit–stabilizer for a finite group action. -/
@[book_ref "co3-thm-orbit-stabilizer"]
theorem orbit_stabilizer_formula (G : Type*) [Group G] [Fintype G] {X : Type*} [MulAction G X]
    (x : X) [Fintype (MulAction.orbit G x)] [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) = Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

/-- The finite class equation, expressed as the center plus the cardinalities of all noncentral conjugacy classes. -/
@[book_ref "co3-thm-class-equation"]
theorem class_equation {G : Type*} [Group G] [Finite G] :
    Nat.card (Subgroup.center G) +
      ∑ᶠ x ∈ ConjClasses.noncenter G, Nat.card x.carrier = Nat.card G :=
  Group.nat_card_center_add_sum_card_noncenter_eq_card G

/-- The quotient of the integers by the subgroup of multiples of `n` is `ZMod n`. -/
@[book_ref "co3-ex-first-iso-instances"]
noncomputable def intQuotientByMultiplesEquivZMod (n : ℕ) :
    ℤ ⧸ Ideal.span {(n : ℤ)} ≃+* ZMod n :=
  Int.quotientSpanNatEquivZMod n

def wordCountPair (w : List (Fin 2)) : ℕ × ℕ := (w.count 0, w.count 1)

instance : Monoid (List (Fin 2)) where
  one := []
  mul := List.append
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

def wordCountMonoidHom : List (Fin 2) →* Multiplicative (ℕ × ℕ) where
  toFun w := Multiplicative.ofAdd (wordCountPair w)
  map_one' := by
    change Multiplicative.ofAdd (wordCountPair ([] : List (Fin 2))) = 1
    simp [wordCountPair]
  map_mul' u v := by
    change Multiplicative.ofAdd (wordCountPair (u ++ v)) =
      Multiplicative.ofAdd (wordCountPair u + wordCountPair v)
    congr 1
    ext <;> simp [wordCountPair, List.count_append]

theorem wordCountPair_eq_zero_iff (w : List (Fin 2)) :
    wordCountPair w = (0, 0) ↔ w = [] := by
  induction w with
  | nil => simp [wordCountPair]
  | cons a w ih =>
    constructor
    · intro h
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      fin_cases a
      · simp [wordCountPair] at h0
      · simp [wordCountPair] at h1
    · intro h
      cases h

/-- The identity and letter-count homomorphisms on the free monoid on two letters have the same identity fiber, but their targets are not isomorphic. -/
@[book_ref "co3-ex-same-kernel"]
theorem same_monoid_kernel_different_targets :
    (∀ w : List (Fin 2), w = 1 ↔ wordCountMonoidHom w = 1) ∧
      ¬ Nonempty (List (Fin 2) ≃* Multiplicative (ℕ × ℕ)) := by
  constructor
  · intro w
    constructor
    · intro hw
      subst w
      change Multiplicative.ofAdd (wordCountPair ([] : List (Fin 2))) = 1
      rfl
    · intro hw
      have hzero := congrArg Multiplicative.toAdd hw
      have hzero' : wordCountPair w = (0, 0) := by
        change wordCountPair w = (0, 0) at hzero
        exact hzero
      exact (wordCountPair_eq_zero_iff w).mp hzero'
  · rintro ⟨e⟩
    have hcomm : ∀ a b : List (Fin 2), a * b = b * a := by
      intro a b
      apply e.injective
      calc
        e (a * b) = e a * e b := by simp
        _ = e b * e a := mul_comm _ _
        _ = e (b * a) := by simp
    have h := hcomm ([0] : List (Fin 2)) [1]
    have hlist : ([0, 1] : List (Fin 2)) = [1, 0] := by
      change ([0] ++ [1] : List (Fin 2)) = [1] ++ [0] at h
      exact h
    exact (by decide : ([0, 1] : List (Fin 2)) ≠ [1, 0]) hlist

/-- Burnside's lemma counts the orbits by averaging fixed-point counts. -/
@[book_ref "co3-exer-burnside"]
theorem burnside_orbit_count (G X : Type*) [Group G] [MulAction G X] [Fintype G]
    [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

instance dihedralVertexAction (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  smul g x := match g with
    | DihedralGroup.r i => x - i
    | DihedralGroup.sr i => i - x
  one_smul x := by
    change x - (0 : ZMod n) = x
    simp
  mul_smul a b x := by
    cases a with
    | r i =>
      cases b with
      | r j =>
        change x - (i + j) = (x - j) - i
        ring
      | sr j =>
        change (j - i) - x = (j - x) - i
        ring
    | sr i =>
      cases b with
      | r j =>
        change (i + j) - x = i - (x - j)
        ring
      | sr j =>
        change x - (j - i) = i - (j - x)
        ring

noncomputable def squareOrbitEquivVertices :
    MulAction.orbit (DihedralGroup 4) (0 : ZMod 4) ≃ ZMod 4 where
  toFun := Subtype.val
  invFun x := ⟨x, by
    change ∃ g : DihedralGroup 4, g • (0 : ZMod 4) = x
    exact ⟨DihedralGroup.sr x, by change x - (0 : ZMod 4) = x; simp⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance squareOrbitFintype : Fintype (MulAction.orbit (DihedralGroup 4) (0 : ZMod 4)) :=
  Fintype.ofEquiv (ZMod 4) squareOrbitEquivVertices.symm

/-- The dihedral group of the square acts on its four vertices; the orbit of a vertex has size four and its stabilizer size two. -/
@[book_ref "co3-ex-d4-action"]
theorem square_dihedral_action_counts :
    Fintype.card (MulAction.orbit (DihedralGroup 4) (0 : ZMod 4)) = 4 ∧
      Fintype.card (MulAction.stabilizer (DihedralGroup 4) (0 : ZMod 4)) = 2 ∧
      Fintype.card (DihedralGroup 4) = 8 := by
  decide

def IsSemigroupOperation (op : Bool → Bool → Bool) : Prop :=
  ∀ x y z, op (op x y) z = op x (op y z)

def IsMonoidOperation (op : Bool → Bool → Bool) : Prop :=
  ∃ e : Bool, (∀ x, op e x = x ∧ op x e = x) ∧ IsSemigroupOperation op

def IsGroupOperation (op : Bool → Bool → Bool) : Prop :=
  ∃ e : Bool, (∀ x, op e x = x ∧ op x e = x) ∧ IsSemigroupOperation op ∧
    ∀ x, ∃ y, op x y = e ∧ op y x = e

def xorOperation : Bool → Bool → Bool := Bool.xor

def leftZeroOperation : Bool → Bool → Bool := fun x _ => x

@[book_ref "co3-exer-two-element"]
theorem two_element_group_and_nonmonoid_semigroup_examples :
    IsGroupOperation xorOperation ∧ IsSemigroupOperation leftZeroOperation ∧
      ¬ IsMonoidOperation leftZeroOperation ∧ xorOperation ≠ leftZeroOperation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨false, ?_, ?_, ?_⟩
    · intro x; cases x <;> decide
    · intro x y z; cases x <;> cases y <;> cases z <;> decide
    · intro x; exact ⟨x, by cases x <;> decide, by cases x <;> decide⟩
  · intro x y z; rfl
  · rintro ⟨e, he, _⟩
    have hfalse := (he false).1
    have htrue := (he true).1
    cases e <;> simp [leftZeroOperation] at hfalse htrue
  · intro h
    have hval := congrFun (congrFun h false) true
    simp [xorOperation, leftZeroOperation] at hval

/-- Every unit modulo 15 has fourth power one, so there is no element of order eight. -/
@[book_ref "co3-ex-lagrange-mod15"]
theorem units_mod_fifteen_fourth_power : ∀ x : (ZMod 15)ˣ, x ^ 4 = 1 := by decide

/-!
Honest remaining gaps: the classification of all subgroups of `ℤ` by a unique positive generator;
the absolute-value/sign/direct-product/exponential applications in Exercise 135; the explicit cycle-type
class representatives and sizes in the `S₃` class-equation example; the full left/right coset lists in
the `S₃` example; the `A₃` and determinant-kernel cases in the normal-subgroup example; exhaustive
operation counts in the two-element exercise; the concrete subgroup lattice and uniqueness-by-order
parts of the cyclic-group exercise; the group-cardinality and element-order details in the modulo-15
example; and the square-coloring calculation in the Burnside exercise. The generic theorems and the
specific formalized portions above are not used as substitutes for those omitted conclusions.
-/

end AlgebraAndRepresentation.AlgebraicStructures
