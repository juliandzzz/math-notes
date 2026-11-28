module

public import Mathlib
import AlgebraAndRepresentation.RingsAndFields
public meta import WebMeta



@[expose] public section

namespace AlgebraAndRepresentation.GroupTheory

/-- The textbook's class-size formula, expressed with the conjugacy-class carrier. -/
@[book_ref "ext3A-lem-class-size"]
theorem conjugacyClass_card {G : Type*} [Group G] [Fintype G] (x : G)
    [Fintype (ConjClasses.mk x).carrier]
    [Fintype (Subgroup.centralizer ({ConjAct.toConjAct x} : Set (ConjAct G)))]
    [Fintype (MulAction.stabilizer (ConjAct G) x)] :
    Fintype.card (ConjClasses.mk x).carrier =
      Fintype.card G /
        Fintype.card (Subgroup.centralizer ({ConjAct.toConjAct x} : Set (ConjAct G))) := by
  rw [ConjClasses.card_carrier]
  have h := ConjAct.stabilizer_eq_centralizer (G := G) x
  have hcard :
      Fintype.card (MulAction.stabilizer (ConjAct G) x) =
      Fintype.card
        (Subgroup.centralizer ({ConjAct.toConjAct x} : Set (ConjAct G))) := by
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g =>
      ⟨fun hg => h ▸ hg, fun hg => h.symm ▸ hg⟩)
  rw [hcard]

/-- A subgroup of a finite group is a p-subgroup exactly when its order is a p-power. -/
@[book_ref "ext3A-def-sylow"]
def IsPSubgroup (p : ℕ) {G : Type*} [Group G] [Finite G] (H : Subgroup G) : Prop :=
  ∃ n : ℕ, Nat.card H = p ^ n

/-- Mathlib's maximal p-subgroup is the textbook's Sylow p-subgroup. -/
@[book_ref "ext3A-def-sylow"]
abbrev SylowSubgroup (p : ℕ) (G : Type*) [Group G] := Sylow p G

/-- A nontrivial finite p-group has a nontrivial center whose order is divisible by p. -/
@[book_ref "ext3A-cor-center"]
theorem pGroup_center_nontrivial {G : Type*} [Group G] [Finite G] {p n : ℕ}
    [hp : Fact p.Prime] (hn : 0 < n) (horder : Nat.card G = p ^ n) :
    Nontrivial (Subgroup.center G) ∧ p ∣ Nat.card (Subgroup.center G) := by
  have hP : IsPGroup p G := IsPGroup.of_card horder
  have hnontriv : Nontrivial G :=
    (IsPGroup.nontrivial_iff_card hP).2 ⟨n, hn, horder⟩
  have hcenter : Nontrivial (Subgroup.center G) :=
    @IsPGroup.center_nontrivial p G ‹Group G› hP hp hnontriv ‹Finite G›
  obtain ⟨k, hk, hcard⟩ := IsPGroup.card_center_eq_prime_pow horder hn
  refine ⟨hcenter, ?_⟩
  rw [hcard]
  exact dvd_pow_self p hk.ne'

/-- The abelianity clause of the order-p-squared corollary. The classification into two
isomorphism types is not asserted here. -/
theorem pSquaredGroup_isMulCommutative {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (horder : Nat.card G = p ^ 2) : IsMulCommutative G :=
  IsPGroup.isMulCommutative_of_card_eq_prime_sq horder

/-- Classification of groups of prime-square order: they are cyclic of order `p ^ 2`, or the
product of two cyclic groups of order `p`. -/
@[book_ref "ext3A-cor-p2-abelian"]
theorem pSquaredGroup_classification {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (horder : Nat.card G = p ^ 2) :
    IsMulCommutative G ∧
      (Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
        Nonempty (G ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p)))) := by
  have hcomm : IsMulCommutative G := pSquaredGroup_isMulCommutative horder
  letI : CommGroup G := { ‹Group G› with mul_comm := hcomm.is_comm.comm }
  refine ⟨hcomm, ?_⟩
  by_cases hgen : ∃ g : G, orderOf g = p ^ 2
  · obtain ⟨g, hg⟩ := hgen
    have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card g (by simpa [horder] using hg)
    exact Or.inl ⟨horder ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  · have hnot : ∀ x : G, orderOf x ≠ p ^ 2 := fun x hx => hgen ⟨x, hx⟩
    have hp_order : ∀ x : G, x ^ p = 1 := by
      intro x
      have hdiv : orderOf x ∣ p ^ 2 := by
        rw [← horder]
        exact orderOf_dvd_natCard x
      obtain ⟨k, hk, horderx⟩ := (Nat.dvd_prime_pow hp.out).mp hdiv
      have hk' : k ≤ 1 := by
        by_contra hle
        have hk2 : k = 2 := by omega
        apply hnot x
        simpa [hk2] using horderx
      have hdivp : orderOf x ∣ p := by
        have hdivp' : orderOf x ∣ p ^ 1 :=
          (Nat.dvd_prime_pow hp.out).mpr ⟨k, hk', horderx⟩
        simpa using hdivp'
      exact (orderOf_dvd_iff_pow_eq_one.mp hdivp)
    let module : Module (ZMod p) (Additive G) :=
      AddCommGroup.zmodModule (n := p) (fun x => by
        change Additive.ofMul (x.toMul ^ p) = Additive.ofMul 1
        exact congrArg Additive.ofMul (hp_order x.toMul))
    letI : Module (ZMod p) (Additive G) := module
    have hfree : Module.Free (ZMod p) (Additive G) :=
      @Module.Free.of_divisionRing (ZMod p) (Additive G)
        (inferInstance : DivisionRing (ZMod p))
        (inferInstance : AddCommGroup (Additive G)) module
    have hdim : Module.finrank (ZMod p) (Additive G) = 2 := by
      have hcard := FiniteField.pow_finrank_eq_natCard p (Additive G)
      have hpow : p ^ Module.finrank (ZMod p) (Additive G) = p ^ 2 := hcard.trans horder
      exact Nat.pow_right_injective hp.out.one_lt hpow
    have hfinite : Module.Finite (ZMod p) (Additive G) :=
      @Module.finite_of_finrank_eq_succ (ZMod p) (Additive G)
        (inferInstance : Semiring (ZMod p))
        (inferInstance : AddCommMonoid (Additive G)) module hfree
        (inferInstance : StrongRankCondition (ZMod p)) (n := 1) hdim
    have htarget : Module.finrank (ZMod p) (Fin 2 → ZMod p) = 2 := by simp
    let targetModule : Module (ZMod p) (Fin 2 → ZMod p) := inferInstance
    have hfreeTarget : Module.Free (ZMod p) (Fin 2 → ZMod p) :=
      @Module.Free.of_divisionRing (ZMod p) (Fin 2 → ZMod p)
        (inferInstance : DivisionRing (ZMod p))
        (inferInstance : AddCommGroup (Fin 2 → ZMod p)) targetModule
    have hfiniteTarget : Module.Finite (ZMod p) (Fin 2 → ZMod p) :=
      @Module.finite_of_finrank_eq_succ (ZMod p) (Fin 2 → ZMod p)
        (inferInstance : Semiring (ZMod p))
        (inferInstance : AddCommMonoid (Fin 2 → ZMod p)) targetModule hfreeTarget
        (inferInstance : StrongRankCondition (ZMod p)) (n := 1) htarget
    let eₗ : Additive G ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
      @LinearEquiv.ofFinrankEq (ZMod p) (Additive G) (Fin 2 → ZMod p)
        (inferInstance : Semiring (ZMod p))
        (inferInstance : AddCommMonoid (Additive G)) module hfree
        (inferInstance : AddCommMonoid (Fin 2 → ZMod p)) targetModule hfreeTarget
        (inferInstance : StrongRankCondition (ZMod p)) hfinite hfiniteTarget
        (hdim.trans htarget.symm)
    let e₁ : (Fin 2 → ZMod p) ≃+ (ZMod p × ZMod p) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun x i => if i.val = 0 then x.1 else x.2
        left_inv := by intro f; funext i; fin_cases i <;> simp
        right_inv := by intro x; cases x; rfl
        map_add' := by intro f g; ext <;> rfl }
    let e : Additive G ≃+ (ZMod p × ZMod p) := eₗ.toAddEquiv.trans e₁
    exact Or.inr ⟨e.toMultiplicativeRight.trans (MulEquiv.prodMultiplicative (ZMod p) (ZMod p))⟩

/-- Cauchy's theorem for a finite group. -/
@[book_ref "ext3A-thm-cauchy"]
theorem cauchy {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : p ∣ Nat.card G) : ∃ x : G, orderOf x = p :=
  exists_prime_orderOf_dvd_card' p hp

/-- Every finite group of prime order is cyclic. -/
@[book_ref "ext3A-cor-prime-cyclic"]
theorem cyclic_of_prime_card {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = p) : IsCyclic G :=
  isCyclic_of_prime_card hcard

/-- Lucas' congruence gives the binomial-coefficient lemma used in Sylow I. -/
@[book_ref "ext3A-lem-binomial"]
theorem choose_prime_power_mul_not_dvd {p a m : ℕ} [Fact p.Prime] (_ha : 0 < a)
    (hm : ¬ p ∣ m) : ¬ p ∣ Nat.choose (p ^ a * m) (p ^ a) := by
  have hcong : Nat.choose (p ^ a * m) (p ^ a) ≡ m [MOD p] := by
    simpa using
      Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := a) (a := m) (b := 1)
  intro hdiv
  apply hm
  exact Nat.modEq_zero_iff_dvd.mp (hcong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))

/-- Existence of a Sylow subgroup of the full p-power order in a finite group. -/
@[book_ref "ext3A-thm-sylow-existence"]
theorem sylow_exists {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (_hp : p ∣ Nat.card G) :
    ∃ P : Sylow p G, Nat.card (P : Subgroup G) = p ^ (Nat.card G).factorization p := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  exact ⟨P, P.card_eq_multiplicity⟩

/-- Any two Sylow subgroups are conjugate. -/
@[book_ref "ext3A-thm-sylow-conjugacy"]
theorem sylow_conjugate {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) : ∃ g : G, g • P = Q :=
  MulAction.exists_smul_eq G P Q

/-- The Sylow number divides the Sylow index, is one modulo p, and detects normality. -/
@[book_ref "ext3A-thm-sylow-count"]
theorem sylow_count {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) :
    Nat.card (Sylow p G) = (Subgroup.normalizer ((P : Subgroup G) : Set G)).index ∧
      Nat.card (Sylow p G) ∣ P.index ∧
      Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
      ((P : Subgroup G).Normal ↔ Nat.card (Sylow p G) = 1) := by
  have hcount :
      Nat.card (Sylow p G) = (Subgroup.normalizer ((P : Subgroup G) : Set G)).index := by
    simpa using P.card_eq_index_normalizer
  refine ⟨hcount, P.card_dvd_index, card_sylow_modEq_one p G, ?_⟩
  rw [hcount]
  exact (Subgroup.index_eq_one.trans Subgroup.normalizer_eq_top_iff).symm

/-- If `p < q` are prime and `|G| = p * q`, a normal Sylow `q`-subgroup has order `q`. -/
theorem exists_normal_sylow_q_of_card_eq_mul {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p < q)
    (hcard : Nat.card G = p * q) :
    ∃ Q : Sylow q G, (Q : Subgroup G).Normal ∧ Nat.card (Q : Subgroup G) = q := by
  classical
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have hq_not_dvd_p : ¬ q ∣ p := by
    intro h
    have hle : q ≤ p := Nat.le_of_dvd hp.out.pos h
    omega
  have hcop : Nat.Coprime p q :=
    Nat.Coprime.symm (hq.out.coprime_iff_not_dvd.mpr hq_not_dvd_p)
  have hpFactor : p.factorization q = 0 :=
    (Nat.factorization_eq_zero_iff p q).mpr (Or.inr (Or.inl hq_not_dvd_p))
  have hfactor : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul_apply_of_coprime hcop, hpFactor, hq.out.factorization_self]
  have hQcard : Nat.card (Q : Subgroup G) = q := by
    rw [Q.card_eq_multiplicity, hcard, hfactor, pow_one]
  have hindex : Q.index = p := by
    rw [Subgroup.index_eq_card_div, hcard, hQcard, Nat.mul_comm p q, Nat.mul_div_right p hq.out.pos]
  have hcountDiv : Nat.card (Sylow q G) ∣ p := by
    rw [← hindex]
    exact (sylow_count Q).2.1
  have hcountMod : Nat.card (Sylow q G) ≡ 1 [MOD q] :=
    (sylow_count Q).2.2.1
  have hcount : Nat.card (Sylow q G) = 1 := by
    rcases (Nat.dvd_prime hp.out).mp hcountDiv with hOne | hP
    · exact hOne
    · have hpTwo : 2 ≤ p := hp.out.two_le
      have hpmod : p ≡ 1 [MOD q] := by simpa [hP] using hcountMod
      have hdiv : q ∣ p - 1 :=
        (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hpmod.symm
      have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
      omega
  exact ⟨Q, (sylow_count Q).2.2.2.mpr hcount, hQcard⟩

/-- The subgroup of automorphisms killed by the `p`-power map, for the cyclic group of order `q`. -/
noncomputable def orderPQAutPSubgroup (p q : ℕ) (hq : q.Prime) :
    Subgroup (MulAut (Multiplicative (ZMod q))) := by
  let Q := Multiplicative (ZMod q)
  let hcyc : IsCyclic Q := inferInstance
  letI : IsCyclic Q := hcyc
  letI : IsCyclic (MulAut Q) := (hcyc.mulAutMulEquiv Q).symm.isCyclic.mp (by
    have hQcard : Nat.card Q = q := by
      change Nat.card (Multiplicative (ZMod q)) = q
      rw [Nat.card_congr Multiplicative.toAdd]
      simpa using (Nat.card_zmod q)
    rw [hQcard]
    exact ZMod.isCyclic_units_prime hq)
  letI : CommGroup (MulAut Q) := IsCyclic.commGroup
  exact (powMonoidHom p).ker

/-- If `p` divides `q - 1` for primes `p` and `q`, the `p`-torsion in `Aut(C_q)` has order `p`. -/
theorem orderPQAutPSubgroup_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : p ∣ q - 1) : Nat.card (orderPQAutPSubgroup p q hq) = p := by
  let Q := Multiplicative (ZMod q)
  let A := MulAut Q
  have hQcard : Nat.card Q = q := by
    rw [Nat.card_congr Multiplicative.toAdd]
    exact Nat.card_zmod q
  letI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQcard]; exact hq.ne_zero)
  let hcyc : IsCyclic Q := inferInstance
  letI : IsCyclic Q := hcyc
  letI : IsCyclic A := (hcyc.mulAutMulEquiv Q).symm.isCyclic.mp (by
    rw [hQcard]
    exact ZMod.isCyclic_units_prime hq
)
  letI : CommGroup A := IsCyclic.commGroup
  letI : Finite A := Finite.of_injective (fun f : A => (f : Q → Q)) DFunLike.coe_injective
  have hA : Nat.card A = q - 1 := by
    rw [IsCyclic.card_mulAut, hQcard, Nat.totient_prime hq]
  change Nat.card ((powMonoidHom p : A →* A).ker) = p
  rw [IsCyclic.card_powMonoidHom_ker, hA, Nat.gcd_eq_right_iff_dvd.mpr hdiv]

/-- The canonical nonabelian semidirect-product model for groups of order `p * q`. -/
abbrev orderPQModel (p q : ℕ) (hq : q.Prime) : Type :=
  Multiplicative (ZMod q) ⋊[(orderPQAutPSubgroup p q hq).subtype]
    (orderPQAutPSubgroup p q hq)

/-- When `p ∣ q - 1`, the canonical semidirect-product model has order `p * q`. -/
theorem orderPQModel_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : p ∣ q - 1) : Nat.card (orderPQModel p q hq) = p * q := by
  have hQcard : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_congr Multiplicative.toAdd]
    exact Nat.card_zmod q
  rw [orderPQModel, SemidirectProduct.card, hQcard, orderPQAutPSubgroup_card hp hq hdiv]
  exact Nat.mul_comm q p

/-- The model is nonabelian whenever its `p`-torsion automorphism subgroup is nontrivial. -/
theorem orderPQModel_not_commutative {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : p ∣ q - 1) : ¬ IsMulCommutative (orderPQModel p q hq) := by
  let Q := Multiplicative (ZMod q)
  let H := orderPQAutPSubgroup p q hq
  have hHcard : Nat.card H = p := orderPQAutPSubgroup_card hp hq hdiv
  have hHbot : H ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hHcard
    have hpgt := hp.one_lt
    omega
  letI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hHbot
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  have hgAut : (g : MulAut Q) ≠ 1 := by
    intro h
    apply hg
    exact Subtype.ext h
  have hmoved : ∃ x : Q, (g : MulAut Q) x ≠ x := by
    by_contra h
    push_neg at h
    apply hgAut
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hmoved
  intro hcomm
  let S := Q ⋊[H.subtype] H
  have hconj :
      (SemidirectProduct.inl (φ := H.subtype) (H.subtype g x) : S) =
        SemidirectProduct.inr (φ := H.subtype) g *
          SemidirectProduct.inl (φ := H.subtype) x *
          SemidirectProduct.inr (φ := H.subtype) g⁻¹ :=
    SemidirectProduct.inl_aut (φ := H.subtype) g x
  have hcommConj :
      (SemidirectProduct.inr (φ := H.subtype) g : S) *
          SemidirectProduct.inl (φ := H.subtype) x *
          SemidirectProduct.inr (φ := H.subtype) g⁻¹ =
        SemidirectProduct.inl (φ := H.subtype) x := by
    calc
      _ = (SemidirectProduct.inl (φ := H.subtype) x *
          SemidirectProduct.inr (φ := H.subtype) g) *
          SemidirectProduct.inr (φ := H.subtype) g⁻¹ := by
        rw [hcomm.is_comm.comm (SemidirectProduct.inr (φ := H.subtype) g)
          (SemidirectProduct.inl (φ := H.subtype) x)]
      _ = SemidirectProduct.inl (φ := H.subtype) x := by simp [map_inv]
  rw [hcommConj] at hconj
  have hfixed : H.subtype g x = x := by
    have := congrArg (fun y : S => y.left) hconj
    simpa using this
  exact hx hfixed

/-- A group of order `p * q` has complementary Sylow subgroups of orders `q` and `p`. -/
private theorem orderPQ_exists_complement {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p < q)
    (hcard : Nat.card G = p * q) :
    ∃ Q P : Subgroup G, Q.Normal ∧ Nat.card Q = q ∧ Nat.card P = p ∧ Q.IsComplement' P := by
  classical
  obtain ⟨Qₛ, hQnormal, hQcard⟩ := exists_normal_sylow_q_of_card_eq_mul hpq hcard
  let Q : Subgroup G := Qₛ
  have hpdiv : p ∣ Nat.card G := by
    rw [hcard]
    exact dvd_mul_of_dvd_left (dvd_refl p) q
  obtain ⟨x, hx⟩ := cauchy hpdiv
  let P : Subgroup G := Subgroup.zpowers x
  have hPcard : Nat.card P = p := by
    simpa [P, hx] using (Nat.card_zpowers x)
  have hq_not_dvd_p : ¬ q ∣ p := by
    intro h
    have hle : q ≤ p := Nat.le_of_dvd hp.out.pos h
    omega
  have hcop : Nat.Coprime q p := hq.out.coprime_iff_not_dvd.mpr hq_not_dvd_p
  have hcopCard : Nat.Coprime (Nat.card Q) (Nat.card P) := by
    rw [hQcard, hPcard]
    exact hcop
  have hprod : Nat.card Q * Nat.card P = Nat.card G := by
    rw [hQcard, hPcard, hcard]
    exact Nat.mul_comm q p
  have hcomp : Q.IsComplement' P :=
    Subgroup.isComplement'_of_card_mul_and_disjoint hprod
      (Subgroup.disjoint_of_coprime_natCard hcopCard)
  exact ⟨Q, P, hQnormal, hQcard, hPcard, hcomp⟩

/-- Every group of order `p * q` is a semidirect product of its normal Sylow `q`-subgroup and a `p`-complement. -/
private theorem orderPQ_semidirect_decomposition {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p < q)
    (hcard : Nat.card G = p * q) :
    ∃ (Q P : Subgroup G) (φ : P →* MulAut Q),
      Q.Normal ∧ Nat.card Q = q ∧ Nat.card P = p ∧ Q.IsComplement' P ∧
        Nonempty (Q ⋊[φ] P ≃* G) := by
  obtain ⟨Q, P, hQnormal, hQcard, hPcard, hcomp⟩ :=
    orderPQ_exists_complement hpq hcard
  letI : Q.Normal := hQnormal
  let φ : P →* MulAut Q :=
    (Q.normalizerMonoidHom).comp (Subgroup.inclusion (Q.normalizer_eq_top ▸ le_top))
  have e : Q ⋊[φ] P ≃* G := SemidirectProduct.mulEquivSubgroup hcomp
  exact ⟨Q, P, φ, hQnormal, hQcard, hPcard, hcomp, ⟨e⟩⟩

/-- A semidirect product of groups of prime orders is cyclic or the unique nontrivial-action model. -/
private theorem orderPQ_semidirect_cyclic_or_model {Q P : Type*} [Group Q] [Finite Q] [Group P] [Finite P]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hPcard : Nat.card P = p)
    (hdiv : p ∣ q - 1) (eQ : Q ≃* Multiplicative (ZMod q))
    (φ : P →* MulAut Q) :
    IsCyclic (Q ⋊[φ] P) ∨ Nonempty (Q ⋊[φ] P ≃* orderPQModel p q hq.out) := by
  let N := Multiplicative (ZMod q)
  let ψ : P →* MulAut N :=
    MonoidHom.comp (MulAut.congr eQ) (φ.comp (MulEquiv.refl P).symm)
  have baseIso : Q ⋊[φ] P ≃* N ⋊[ψ] P :=
    SemidirectProduct.congr' eQ (MulEquiv.refl P)
  by_cases hψ : ψ = 1
  · have hNcard : Nat.card N = q := by
      rw [Nat.card_congr Multiplicative.toAdd]
      exact Nat.card_zmod q
    have hpLt : p < q := by
      have hple : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) hdiv
      exact lt_of_le_of_lt hple (Nat.sub_lt hq.out.pos (by decide))
    have hq_not_dvd_p : ¬ q ∣ p := by
      intro h
      have hle : q ≤ p := Nat.le_of_dvd hp.out.pos h
      exact (not_le_of_gt hpLt) hle
    have hcop : Nat.Coprime (Nat.card N) (Nat.card P) := by
      rw [hNcard, hPcard]
      exact hq.out.coprime_iff_not_dvd.mpr hq_not_dvd_p
    have hPcyc : IsCyclic P := isCyclic_of_prime_card hPcard
    have hprodCyc : IsCyclic (N × P) :=
      Group.isCyclic_prod_iff.mpr ⟨inferInstance, hPcyc, hcop⟩
    have htrivCyc : IsCyclic (N ⋊[ψ] P) := by
      rw [hψ]
      exact (SemidirectProduct.mulEquivProd (N := N) (G := P)).isCyclic.mpr hprodCyc
    exact Or.inl (baseIso.isCyclic.mpr htrivCyc)
  · let H := orderPQAutPSubgroup p q hq.out
    let A := MulAut N
    have hHcard : Nat.card H = p := orderPQAutPSubgroup_card hp.out hq.out hdiv
    let hcycN : IsCyclic N := inferInstance
    letI : IsCyclic N := hcycN
    letI : IsCyclic A := (hcycN.mulAutMulEquiv N).symm.isCyclic.mp (by
      have hNcard : Nat.card N = q := by
        rw [Nat.card_congr Multiplicative.toAdd]
        exact Nat.card_zmod q
      rw [hNcard]
      exact ZMod.isCyclic_units_prime hq.out)
    letI : CommGroup A := IsCyclic.commGroup
    letI : Fact (Nat.card P).Prime := ⟨by rw [hPcard]; exact hp.out⟩
    have hkerNeTop : ψ.ker ≠ ⊤ := by
      intro htop
      apply hψ
      apply MonoidHom.ext
      intro x
      exact MonoidHom.mem_ker.mp (by rw [htop]; simp)
    have hkerBot : ψ.ker = ⊥ :=
      (Subgroup.eq_bot_or_eq_top_of_prime_card ψ.ker).resolve_right hkerNeTop
    have hinj : Function.Injective ψ := ψ.ker_eq_bot_iff.mp hkerBot
    have hxpow (x : P) : x ^ p = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      simpa [hPcard] using (orderOf_dvd_natCard x)
    have hsub : ψ.range ≤ H := by
      intro a ha
      rcases ha with ⟨x, rfl⟩
      change ψ x ^ p = 1
      rw [← map_pow ψ x p, hxpow x]
      simp
    have hRangeCard : Nat.card ψ.range = p := by
      have hmul := Subgroup.card_ker_mul_card_range ψ
      rw [hkerBot, Subgroup.card_bot, one_mul] at hmul
      exact hmul.trans hPcard
    have hRangeEq : ψ.range = H := by
      apply Subgroup.eq_of_le_of_card_ge hsub
      rw [hHcard, hRangeCard]
    have hval : ∀ x : P, ψ x ∈ H := by
      intro x
      rw [← hRangeEq]
      exact ⟨x, rfl⟩
    let f : P →* H := ψ.codRestrict H hval
    have hf_inj : Function.Injective f := (MonoidHom.injective_codRestrict ψ H hval).mpr hinj
    have hf_surj : Function.Surjective f := by
      intro y
      have hy : (y : A) ∈ ψ.range := hRangeEq.symm ▸ y.property
      rcases hy with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      simpa [f, MonoidHom.codRestrict_apply] using hx
    let fIso : P ≃* H := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hfg (x : P) : H.subtype (fIso x) = ψ x := by
      change (f x : A) = ψ x
      rfl
    have hcompat : ∀ x : P, (ψ x).trans (MulEquiv.refl N) =
        (MulEquiv.refl N).trans (H.subtype (fIso x)) := by
      intro x
      ext y
      simp [hfg x]
    have modelIso : N ⋊[ψ] P ≃* orderPQModel p q hq.out :=
      SemidirectProduct.congr (MulEquiv.refl N) fIso hcompat
    exact Or.inr ⟨baseIso.trans modelIso⟩

/-- Full classification of groups of order `p * q` for distinct primes `p < q`. -/
@[book_ref "ext3A-thm-order-pq"]
theorem groupsOfOrderPQ {G : Type*} [Group G] [Finite G] {p q : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p < q)
    (hcard : Nat.card G = p * q) :
    (∃ Q : Sylow q G, (Q : Subgroup G).Normal ∧ Nat.card (Q : Subgroup G) = q) ∧
      (¬ p ∣ q - 1 → IsCyclic G ∧
        Nonempty (G ≃* Multiplicative (ZMod (p * q)))) ∧
      (p ∣ q - 1 →
        Nat.card (orderPQModel p q hq.out) = p * q ∧
          ¬ IsMulCommutative (orderPQModel p q hq.out) ∧
          (IsCyclic G ∨ Nonempty (G ≃* orderPQModel p q hq.out))) := by
  classical
  obtain ⟨Qₛ, hQₛnormal, hQₛcard⟩ :=
    exists_normal_sylow_q_of_card_eq_mul hpq hcard
  obtain ⟨Q, P, φ, hQnormal, hQcard, hPcard, _hcomp, he⟩ :=
    orderPQ_semidirect_decomposition hpq hcard
  letI : Q.Normal := hQnormal
  rcases he with ⟨e⟩
  refine ⟨⟨Qₛ, hQₛnormal, hQₛcard⟩, ?_, ?_⟩
  · intro hnotdiv
    let hcycQ : IsCyclic Q := cyclic_of_prime_card hQcard
    letI : IsCyclic Q := hcycQ
    letI : Finite (MulAut Q) :=
      Finite.of_injective (fun f : MulAut Q => (f : Q → Q)) DFunLike.coe_injective
    have hAutCard : Nat.card (MulAut Q) = q - 1 := by
      rw [IsCyclic.card_mulAut, hQcard, Nat.totient_prime hq.out]
    have hφtriv : φ = 1 := by
      by_contra hφnot
      letI : Fact (Nat.card P).Prime := ⟨by rw [hPcard]; exact hp.out⟩
      have hkerNeTop : φ.ker ≠ ⊤ := by
        intro htop
        apply hφnot
        apply MonoidHom.ext
        intro x
        exact MonoidHom.mem_ker.mp (by rw [htop]; simp)
      have hkerBot : φ.ker = ⊥ :=
        (Subgroup.eq_bot_or_eq_top_of_prime_card φ.ker).resolve_right hkerNeTop
      have hmul := Subgroup.card_ker_mul_card_range φ
      rw [hkerBot, Subgroup.card_bot, one_mul] at hmul
      have hRangeCard : Nat.card φ.range = p := hmul.trans hPcard
      have hpdiv : p ∣ Nat.card (MulAut Q) := by
        rw [← hRangeCard]
        exact Subgroup.card_subgroup_dvd_card φ.range
      exact False.elim (hnotdiv (by simpa [hAutCard] using hpdiv))
    have hqNotDvdP : ¬ q ∣ p := by
      intro hdiv
      have hle : q ≤ p := Nat.le_of_dvd hp.out.pos hdiv
      omega
    have hcop : Nat.Coprime (Nat.card Q) (Nat.card P) := by
      rw [hQcard, hPcard]
      exact hq.out.coprime_iff_not_dvd.mpr hqNotDvdP
    have hcycP : IsCyclic P := cyclic_of_prime_card hPcard
    have hprodCyc : IsCyclic (Q × P) :=
      Group.isCyclic_prod_iff.mpr ⟨hcycQ, hcycP, hcop⟩
    have hsdCyc : IsCyclic (Q ⋊[φ] P) := by
      rw [hφtriv]
      exact (SemidirectProduct.mulEquivProd (N := Q) (G := P)).isCyclic.mpr hprodCyc
    have hGcyc : IsCyclic G := e.isCyclic.mp hsdCyc
    exact ⟨hGcyc, ⟨hcard ▸ (zmodCyclicMulEquiv hGcyc).symm⟩⟩
  · intro hdiv
    have hmodelCard := orderPQModel_card hp.out hq.out hdiv
    have hmodelNotComm := orderPQModel_not_commutative hp.out hq.out hdiv
    have hcycQ : IsCyclic Q := cyclic_of_prime_card hQcard
    let eQ : Q ≃* Multiplicative (ZMod q) :=
      hQcard ▸ (zmodCyclicMulEquiv hcycQ).symm
    rcases orderPQ_semidirect_cyclic_or_model hPcard hdiv eQ φ with hcyc | hmodel
    · exact ⟨hmodelCard, hmodelNotComm, Or.inl (e.isCyclic.mp hcyc)⟩
    · rcases hmodel with ⟨eModel⟩
      exact ⟨hmodelCard, hmodelNotComm, Or.inr ⟨e.symm.trans eModel⟩⟩

private def powOneSet (G : Type*) [Group G] (n : ℕ) := {x : G // x ^ n = 1}

private def powOneSetMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) : powOneSet G n ≃ powOneSet H n where
  toFun x := ⟨e x.1, by simpa using congrArg e x.2⟩
  invFun x := ⟨e.symm x.1, by simpa using congrArg e.symm x.2⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

private theorem powOneSet_card_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    Nat.card (powOneSet G n) = Nat.card (powOneSet H n) :=
  Nat.card_congr (powOneSetMulEquiv e n)

private def powOneSetPiEquiv {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] (n : ℕ) :
    powOneSet (∀ i, G i) n ≃ ∀ i, powOneSet (G i) n where
  toFun x i := ⟨x.1 i, by simpa using congrFun x.2 i⟩
  invFun x := ⟨fun i => (x i).1, by
    ext i
    exact (x i).2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rfl
  right_inv x := by
    funext i
    apply Subtype.ext
    rfl

private theorem powOneSet_card_pi {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (n : ℕ) :
    Nat.card (powOneSet (∀ i, G i) n) = ∏ i, Nat.card (powOneSet (G i) n) := by
  calc
    Nat.card (powOneSet (∀ i, G i) n) = Nat.card (∀ i, powOneSet (G i) n) :=
      Nat.card_congr (powOneSetPiEquiv G n)
    _ = ∏ i, Nat.card (powOneSet (G i) n) := Nat.card_pi

private theorem powOneSet_card_zmod (d n : ℕ) (hd : d ≠ 0) :
    Nat.card (powOneSet (Multiplicative (ZMod d)) n) = Nat.gcd d n := by
  let G := Multiplicative (ZMod d)
  have hGcard : Nat.card G = d := by
    rw [Nat.card_congr Multiplicative.toAdd]
    exact Nat.card_zmod d
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hd)
  change Nat.card ((powMonoidHom n : G →* G).ker) = Nat.gcd d n
  rw [IsCyclic.card_powMonoidHom_ker, hGcard]

private theorem powOneSet_card_pi_zmod {ι : Type*} [Fintype ι] (d : ι → ℕ) (n : ℕ)
    (hd : ∀ i, d i ≠ 0) :
    Nat.card (powOneSet (∀ i, Multiplicative (ZMod (d i))) n) =
      ∏ i, Nat.gcd (d i) n := by
  letI : ∀ i, Finite (Multiplicative (ZMod (d i))) := fun i =>
    Nat.finite_of_card_ne_zero (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      exact hd i)
  rw [powOneSet_card_pi]
  apply Finset.prod_congr rfl
  intro i hi
  exact powOneSet_card_zmod (d i) n (hd i)

private theorem nat_gcd_prime_pow_factorization {p d k : ℕ} (hp : p.Prime)
    (hd : d ≠ 0) : Nat.gcd d (p ^ k) = p ^ min (d.factorization p) k := by
  have hpPow : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hgcdPos : 0 < Nat.gcd d (p ^ k) :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd)
  apply Nat.factorization_inj (ne_of_gt hgcdPos) (pow_ne_zero _ hp.ne_zero)
  rw [Nat.factorization_gcd hd hpPow, Nat.Prime.factorization_pow hp,
    Nat.Prime.factorization_pow hp]
  ext r
  by_cases hr : r = p
  · subst r
    simp
  · simp [hr]

private theorem pValuation_min_sum_eq_of_mulEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ι → ℕ) (e : κ → ℕ) (p : ℕ) (hp : p.Prime) (hd : ∀ i, d i ≠ 0)
    (he : ∀ j, e j ≠ 0)
    (hiso : (∀ i, Multiplicative (ZMod (d i))) ≃*
      (∀ j, Multiplicative (ZMod (e j)))) :
    ∀ k, (∑ i, min ((d i).factorization p) k) =
      ∑ j, min ((e j).factorization p) k := by
  intro k
  have hcard := powOneSet_card_mulEquiv hiso (p ^ k)
  rw [powOneSet_card_pi_zmod d (p ^ k) hd, powOneSet_card_pi_zmod e (p ^ k) he] at hcard
  have hleft (i : ι) : Nat.gcd (d i) (p ^ k) =
      p ^ min ((d i).factorization p) k :=
    nat_gcd_prime_pow_factorization hp (hd i)
  have hright (j : κ) : Nat.gcd (e j) (p ^ k) =
      p ^ min ((e j).factorization p) k :=
    nat_gcd_prime_pow_factorization hp (he j)
  have hprod : (∏ i, p ^ min ((d i).factorization p) k) =
      ∏ j, p ^ min ((e j).factorization p) k := by
    calc
      (∏ i, p ^ min ((d i).factorization p) k) =
          ∏ i, Nat.gcd (d i) (p ^ k) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (hleft i).symm
      _ = ∏ j, Nat.gcd (e j) (p ^ k) := hcard
      _ = ∏ j, p ^ min ((e j).factorization p) k := by
        apply Finset.prod_congr rfl
        intro j hj
        exact hright j
  have hpow : p ^ (∑ i, min ((d i).factorization p) k) =
      p ^ (∑ j, min ((e j).factorization p) k) := by
    calc
      p ^ (∑ i, min ((d i).factorization p) k) =
          ∏ i, p ^ min ((d i).factorization p) k :=
        (Finset.prod_pow_eq_pow_sum Finset.univ _ p).symm
      _ = ∏ j, p ^ min ((e j).factorization p) k := hprod
      _ = p ^ (∑ j, min ((e j).factorization p) k) :=
        Finset.prod_pow_eq_pow_sum Finset.univ _ p
  exact (Nat.pow_right_injective hp.two_le) hpow

private theorem sum_min_eq_sum_min_add_tail {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (r : ℕ) (hr : 0 < r) :
    (∑ i, min (v i) r) =
      (∑ i, min (v i) (r - 1)) + Fintype.card {i // r ≤ v i} := by
  classical
  have hpoint (i : ι) : min (v i) r =
      min (v i) (r - 1) + if r ≤ v i then 1 else 0 := by
    by_cases h : r ≤ v i <;> simp [h] <;> omega
  have hcard : (∑ i, if r ≤ v i then 1 else 0) =
      Fintype.card {i // r ≤ v i} := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    (∑ i, min (v i) r) =
        ∑ i, (min (v i) (r - 1) + if r ≤ v i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ = (∑ i, min (v i) (r - 1)) + (∑ i, if r ≤ v i then 1 else 0) :=
      Finset.sum_add_distrib
    _ = (∑ i, min (v i) (r - 1)) + Fintype.card {i // r ≤ v i} := by rw [hcard]

private theorem card_tail_eq_of_min_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℕ) (w : κ → ℕ)
    (hmin : ∀ k, (∑ i, min (v i) k) = ∑ j, min (w j) k)
    (r : ℕ) (hr : 0 < r) :
    Fintype.card {i // r ≤ v i} = Fintype.card {j // r ≤ w j} := by
  have hv := sum_min_eq_sum_min_add_tail v r hr
  have hw := sum_min_eq_sum_min_add_tail w r hr
  have h₁ := hmin r
  have h₀ := hmin (r - 1)
  omega

private theorem card_tail_eq_count_add_next {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (r : ℕ) (hr : 0 < r) :
    Fintype.card {i // r ≤ v i} =
      Fintype.card {i // v i = r} + Fintype.card {i // r + 1 ≤ v i} := by
  classical
  let e : {i // r ≤ v i} ≃ {i // v i = r ∨ r + 1 ≤ v i} :=
    Equiv.subtypeEquivRight fun i => by omega
  have hdisj : Disjoint (fun i => v i = r) (fun i => r + 1 ≤ v i) := by
    refine Set.disjoint_left.mpr ?_
    intro i h₁ h₂
    change v i = r at h₁
    change r + 1 ≤ v i at h₂
    omega
  calc
    Fintype.card {i // r ≤ v i} = Fintype.card {i // v i = r ∨ r + 1 ≤ v i} :=
      Fintype.card_congr e
    _ = Fintype.card {i // v i = r} + Fintype.card {i // r + 1 ≤ v i} :=
      Fintype.card_subtype_or_disjoint _ _ hdisj

private theorem card_exact_eq_of_tail_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℕ) (w : κ → ℕ)
    (htail : ∀ r, 0 < r → Fintype.card {i // r ≤ v i} =
      Fintype.card {j // r ≤ w j})
    (r : ℕ) (hr : 0 < r) :
    Fintype.card {i // v i = r} = Fintype.card {j // w j = r} := by
  have h := htail r hr
  have hnext := htail (r + 1) (by omega)
  rw [card_tail_eq_count_add_next v r hr, card_tail_eq_count_add_next w r hr, hnext] at h
  omega

private theorem pValuation_exact_count_eq_of_mulEquiv {ι κ : Type*}
    [Fintype ι] [Fintype κ] (d : ι → ℕ) (e : κ → ℕ) (p : ℕ)
    (hp : p.Prime) (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0)
    (hiso : (∀ i, Multiplicative (ZMod (d i))) ≃*
      (∀ j, Multiplicative (ZMod (e j)))) :
    ∀ r, 0 < r →
      Fintype.card {i // (d i).factorization p = r} =
        Fintype.card {j // (e j).factorization p = r} := by
  have hmin := pValuation_min_sum_eq_of_mulEquiv d e p hp hd he hiso
  exact card_exact_eq_of_tail_eq
    (fun i => (d i).factorization p) (fun j => (e j).factorization p)
    (fun k hk => card_tail_eq_of_min_sum_eq
      (fun i => (d i).factorization p) (fun j => (e j).factorization p) hmin k hk)

private theorem primePowerProduct_elementaryDivisors_unique
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℕ) (e : ι → ℕ) (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (q : κ → ℕ) (f : κ → ℕ) (hq : ∀ j, (q j).Prime) (hf : ∀ j, 0 < f j)
    (hiso : (∀ i, Multiplicative (ZMod (p i ^ e i))) ≃*
      (∀ j, Multiplicative (ZMod (q j ^ f j)))) :
    ∀ r, r.Prime → ∀ k, 0 < k →
      Fintype.card {i // p i = r ∧ e i = k} =
        Fintype.card {j // q j = r ∧ f j = k} := by
  intro r hr k hk
  have hcount := pValuation_exact_count_eq_of_mulEquiv
    (fun i => p i ^ e i) (fun j => q j ^ f j) r hr
    (fun i => pow_ne_zero _ (hp i).ne_zero)
    (fun j => pow_ne_zero _ (hq j).ne_zero) hiso
  have hleft (i : ι) :
      ((p i ^ e i).factorization r = k) ↔ p i = r ∧ e i = k := by
    rw [Nat.Prime.factorization_pow (hp i)]
    by_cases h : r = p i
    · subst r
      simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, h, eq_comm, hk.ne']
  have hright (j : κ) :
      ((q j ^ f j).factorization r = k) ↔ q j = r ∧ f j = k := by
    rw [Nat.Prime.factorization_pow (hq j)]
    by_cases h : r = q j
    · subst r
      simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, h, eq_comm, hk.ne']
  calc
    Fintype.card {i // p i = r ∧ e i = k} =
        Fintype.card {i // (p i ^ e i).factorization r = k} :=
      (Fintype.card_congr (Equiv.subtypeEquivRight hleft)).symm
    _ = Fintype.card {j // (q j ^ f j).factorization r = k} := hcount k hk
    _ = Fintype.card {j // q j = r ∧ f j = k} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hright)

private def directSumNonzeroExponentHom {ι : Type*} [DecidableEq ι]
    (p e : ι → ℕ) :
    DirectSum {i : ι // e i ≠ 0} (fun i => ZMod (p i ^ e i)) →+
      DirectSum ι (fun i => ZMod (p i ^ e i)) :=
  DirectSum.toAddMonoid fun i => DirectSum.of (fun i => ZMod (p i ^ e i)) i

private def directSumNonzeroExponentEquiv {ι : Type*} [DecidableEq ι]
    (p e : ι → ℕ) :
    DirectSum {i : ι // e i ≠ 0} (fun i => ZMod (p i ^ e i)) ≃+
      DirectSum ι (fun i => ZMod (p i ^ e i)) where
  toFun := directSumNonzeroExponentHom p e
  invFun := DirectSum.toAddMonoid fun i =>
    if h : e i = 0 then 0 else
      DirectSum.of (fun j : {i // e i ≠ 0} => ZMod (p j ^ e j)) ⟨i, h⟩
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
        rw [directSumNonzeroExponentHom, DirectSum.toAddMonoid_of,
          DirectSum.toAddMonoid_of, dite_eq_right i.property]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i x =>
        rw [DirectSum.toAddMonoid_of]
        split_ifs with h
        · simp [(ZMod.subsingleton_iff.2 (by rw [h, pow_zero])).elim x 0]
        · simp_rw [directSumNonzeroExponentHom, DirectSum.toAddMonoid_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' := map_add (directSumNonzeroExponentHom p e)

private theorem finiteAbelian_elementaryDivisors_exists
    (G : Type*) [CommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (e : ι → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
      Nonempty (G ≃* (∀ i, Multiplicative (ZMod (p i ^ e i)))) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  letI : Fintype ι := hι
  let J := {i : ι // e i ≠ 0}
  letI : Fintype J := inferInstance
  have eReduced : (Additive G) ≃+ DirectSum J (fun i => ZMod (p i ^ e i)) :=
    f.trans (directSumNonzeroExponentEquiv p e).symm
  have eProd : (Additive G) ≃+ Additive (∀ i : J, Multiplicative (ZMod (p i ^ e i))) :=
    eReduced.trans (DirectSum.addEquivProd _) |>.trans
      (MulEquiv.piMultiplicative _).toAdditiveRight
  refine ⟨J, inferInstance, fun i => p i, fun i => e i, ?_, ?_, ?_⟩
  · intro i
    exact hp i
  · intro i
    exact Nat.pos_of_ne_zero i.property
  · exact ⟨MulEquiv.toAdditive.symm eProd⟩

abbrev finiteAbelianElementaryDivisorsStatement (G : Type*) [CommGroup G] [Finite G] : Prop :=
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (e : ι → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
      Nonempty (G ≃* (∀ i, Multiplicative (ZMod (p i ^ e i)))) ∧
      ∀ {κ : Type} [Fintype κ] (q : κ → ℕ) (f : κ → ℕ),
        (∀ j, (q j).Prime) → (∀ j, 0 < f j) →
        Nonempty ((∀ i, Multiplicative (ZMod (p i ^ e i))) ≃*
          (∀ j, Multiplicative (ZMod (q j ^ f j)))) →
        ∀ r, r.Prime → ∀ k, 0 < k →
          Fintype.card {i // p i = r ∧ e i = k} =
            Fintype.card {j // q j = r ∧ f j = k}

/-- Elementary-divisor form of the finite abelian structure theorem, with prime-power multiplicities uniquely determined. -/
theorem finiteAbelianElementaryDivisors (G : Type*) [CommGroup G] [Finite G] :
    finiteAbelianElementaryDivisorsStatement G := by
  obtain ⟨ι, hι, p, e, hp, he, hG⟩ := finiteAbelian_elementaryDivisors_exists G
  refine ⟨ι, hι, p, e, hp, he, hG, ?_⟩
  intro κ _ q f hq hf hIso r hr k hk
  rcases hIso with ⟨eIso⟩
  exact primePowerProduct_elementaryDivisors_unique p e hp he q f hq hf
    eIso r hr k hk

private theorem finSequence_eq_of_monotone_tail_card_eq {n : ℕ}
    (v w : Fin n → ℕ)
    (hv : ∀ i j, i ≤ j → v i ≤ v j) (hw : ∀ i j, i ≤ j → w i ≤ w j)
    (htail : ∀ r, 0 < r → Fintype.card {i // r ≤ v i} =
      Fintype.card {i // r ≤ w i}) : ∀ i, v i = w i := by
  intro i
  have hnot₁ : ¬ v i < w i := by
    intro hlt
    let r := w i
    have hr : 0 < r := by dsimp [r]; omega
    have hlow : Fintype.card {j : Fin n // i ≤ j} ≤
        Fintype.card {j : Fin n // r ≤ w j} :=
      Fintype.card_le_of_injective (fun j => ⟨j.1, by
        have h := hw i j.1 j.2
        dsimp [r]
        omega⟩) (by
          intro a b hab
          apply Subtype.ext
          exact congrArg (fun x : {j : Fin n // r ≤ w j} => x.1) hab)
    have hup : Fintype.card {j : Fin n // r ≤ v j} ≤
        Fintype.card {j : Fin n // i < j} :=
      Fintype.card_le_of_injective (fun j => ⟨j.1, by
        by_contra hji
        have hji' : j.1 ≤ i := le_of_not_gt hji
        have h := hv j.1 i hji'
        have hj : r ≤ v j.1 := j.property
        dsimp [r] at hj
        omega⟩) (by
          intro a b hab
          apply Subtype.ext
          exact congrArg (fun x : {j : Fin n // i < j} => x.1) hab)
    have hIci : Fintype.card {j : Fin n // i ≤ j} = n - i.1 := by
      calc
        Fintype.card {j : Fin n // i ≤ j} = Fintype.card (Set.Ici i) :=
          Fintype.card_congr (Equiv.refl _)
        _ = n - i.1 := by rw [Fintype.card_Ici, Fin.card_Ici]
    have hIoi : Fintype.card {j : Fin n // i < j} = n - 1 - i.1 := by
      calc
        Fintype.card {j : Fin n // i < j} = Fintype.card (Set.Ioi i) :=
          Fintype.card_congr (Equiv.refl _)
        _ = n - 1 - i.1 := by rw [Fintype.card_Ioi, Fin.card_Ioi]
    have ht := htail r hr
    omega
  have hnot₂ : ¬ w i < v i := by
    intro hlt
    let r := v i
    have hr : 0 < r := by dsimp [r]; omega
    have hlow : Fintype.card {j : Fin n // i ≤ j} ≤
        Fintype.card {j : Fin n // r ≤ v j} :=
      Fintype.card_le_of_injective (fun j => ⟨j.1, by
        have h := hv i j.1 j.2
        dsimp [r]
        omega⟩) (by
          intro a b hab
          apply Subtype.ext
          exact congrArg (fun x : {j : Fin n // r ≤ v j} => x.1) hab)
    have hup : Fintype.card {j : Fin n // r ≤ w j} ≤
        Fintype.card {j : Fin n // i < j} :=
      Fintype.card_le_of_injective (fun j => ⟨j.1, by
        by_contra hji
        have hji' : j.1 ≤ i := le_of_not_gt hji
        have h := hw j.1 i hji'
        have hj : r ≤ w j.1 := j.property
        dsimp [r] at hj
        omega⟩) (by
          intro a b hab
          apply Subtype.ext
          exact congrArg (fun x : {j : Fin n // i < j} => x.1) hab)
    have hIci : Fintype.card {j : Fin n // i ≤ j} = n - i.1 := by
      calc
        Fintype.card {j : Fin n // i ≤ j} = Fintype.card (Set.Ici i) :=
          Fintype.card_congr (Equiv.refl _)
        _ = n - i.1 := by rw [Fintype.card_Ici, Fin.card_Ici]
    have hIoi : Fintype.card {j : Fin n // i < j} = n - 1 - i.1 := by
      calc
        Fintype.card {j : Fin n // i < j} = Fintype.card (Set.Ioi i) :=
          Fintype.card_congr (Equiv.refl _)
        _ = n - 1 - i.1 := by rw [Fintype.card_Ioi, Fin.card_Ioi]
    have ht := (htail r hr).symm
    omega
  omega

private theorem invariantFactorSequence_unique {n m : ℕ}
    (d : Fin n → ℕ) (e : Fin m → ℕ)
    (hd : ∀ i, 1 < d i) (he : ∀ j, 1 < e j)
    (hdivd : ∀ i j, i ≤ j → d i ∣ d j)
    (hdive : ∀ i j, i ≤ j → e i ∣ e j)
    (hiso : (∀ i, Multiplicative (ZMod (d i))) ≃*
      (∀ j, Multiplicative (ZMod (e j)))) :
    ∃ h : n = m, ∀ i, d i = e (Fin.cast h i) := by
  classical
  have hd0 : ∀ i, d i ≠ 0 := fun i => by have h := hd i; omega
  have he0 : ∀ j, e j ≠ 0 := fun j => by have h := he j; omega
  have htail (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : 0 < r) :
      Fintype.card {i : Fin n // r ≤ (d i).factorization p} =
        Fintype.card {j : Fin m // r ≤ (e j).factorization p} := by
    exact card_tail_eq_of_min_sum_eq
      (fun i : Fin n => (d i).factorization p)
      (fun j : Fin m => (e j).factorization p)
      (pValuation_min_sum_eq_of_mulEquiv d e p hp hd0 he0 hiso) r hr
  have hnm : n ≤ m := by
    by_cases hn : 0 < n
    · let i0 : Fin n := ⟨0, hn⟩
      obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (n := d i0) (by
        have hi := hd i0
        omega)
      have hpos : ∀ i : Fin n, 1 ≤ (d i).factorization p := by
        intro i
        apply (hp.dvd_iff_one_le_factorization (hd0 i)).mp
        exact dvd_trans hpdiv (hdivd i0 i
          (Fin.le_iff_val_le_val.mpr (by simp [i0])))
      have hcardD : Fintype.card {i : Fin n // 1 ≤ (d i).factorization p} = n := by
        simp [Fintype.card_subtype, hpos]
      have hcardE : Fintype.card {j : Fin m // 1 ≤ (e j).factorization p} ≤ m := by
        calc
          Fintype.card {j : Fin m // 1 ≤ (e j).factorization p} ≤ Fintype.card (Fin m) :=
            Fintype.card_le_of_injective (fun j => j.1) (by
              intro a b hab
              exact Subtype.ext hab)
          _ = m := by simp
      have ht := htail p hp 1 (by omega)
      rw [hcardD] at ht
      omega
    · omega
  have hmn : m ≤ n := by
    by_cases hm : 0 < m
    · let j0 : Fin m := ⟨0, hm⟩
      obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (n := e j0) (by
        have hj := he j0
        omega)
      have hpos : ∀ j : Fin m, 1 ≤ (e j).factorization p := by
        intro j
        apply (hp.dvd_iff_one_le_factorization (he0 j)).mp
        exact dvd_trans hpdiv (hdive j0 j
          (Fin.le_iff_val_le_val.mpr (by simp [j0])))
      have hcardE : Fintype.card {j : Fin m // 1 ≤ (e j).factorization p} = m := by
        simp [Fintype.card_subtype, hpos]
      have hcardD : Fintype.card {i : Fin n // 1 ≤ (d i).factorization p} ≤ n := by
        calc
          Fintype.card {i : Fin n // 1 ≤ (d i).factorization p} ≤ Fintype.card (Fin n) :=
            Fintype.card_le_of_injective (fun i => i.1) (by
              intro a b hab
              exact Subtype.ext hab)
          _ = n := by simp
      have ht := htail p hp 1 (by omega)
      rw [hcardE] at ht
      omega
    · omega
  have hlen : n = m := Nat.le_antisymm hnm hmn
  refine ⟨hlen, ?_⟩
  cases hlen
  have hval : ∀ p, p.Prime → ∀ i : Fin n,
      (d i).factorization p = (e i).factorization p := by
    intro p hp
    have hmonoD : ∀ i j, i ≤ j → (d i).factorization p ≤ (d j).factorization p := by
      intro i j hij
      have hfac : (d i).factorization ≤ (d j).factorization :=
        (Nat.factorization_le_iff_dvd (hd0 i) (hd0 j)).2 (hdivd i j hij)
      exact (Finsupp.le_def.mp hfac) p
    have hmonoE : ∀ i j, i ≤ j →
        (e i).factorization p ≤ (e j).factorization p := by
      intro i j hij
      have hfac : (e i).factorization ≤ (e j).factorization :=
        (Nat.factorization_le_iff_dvd (he0 i) (he0 j)).2 (hdive i j hij)
      exact (Finsupp.le_def.mp hfac) p
    apply finSequence_eq_of_monotone_tail_card_eq
      (fun i => (d i).factorization p)
      (fun i => (e i).factorization p) hmonoD hmonoE
    intro r hr
    exact htail p hp r hr
  intro i
  have hfac : (d i).factorization = (e i).factorization := by
    ext p
    by_cases hp : p.Prime
    · exact hval p hp i
    · simp [Nat.factorization_eq_zero_of_not_prime, hp]
  exact Nat.factorization_inj (hd0 i) (he0 i) hfac

private noncomputable def sortedEnum {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) : List F :=
  Finset.univ.toList.mergeSort (fun x y => decide (w x ≤ w y))

private theorem sortedEnum_nodup {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) : (sortedEnum w).Nodup := by
  unfold sortedEnum
  rw [List.nodup_mergeSort]
  exact Finset.nodup_toList _

private theorem sortedEnum_mem {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) (x : F) : x ∈ sortedEnum w := by
  unfold sortedEnum
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

private theorem sortedEnum_pairwise {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) : List.Pairwise (fun x y => w x ≤ w y) (sortedEnum w) := by
  unfold sortedEnum
  have h := List.pairwise_mergeSort (le := fun x y => decide (w x ≤ w y))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by
      rcases le_total (w a) (w b) with h | h <;> simp [h]) Finset.univ.toList
  simpa only [decide_eq_true_eq] using h

private noncomputable def sortedEnumEquiv {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) : Fin (sortedEnum w).length ≃ F :=
  List.Nodup.getEquivOfForallMemList (sortedEnum w) (sortedEnum_nodup w)
    (sortedEnum_mem w)

private noncomputable def sortedExponent {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) (j : Fin (sortedEnum w).length) : ℕ :=
  w ((sortedEnum w).get j)

private theorem sortedExponent_mono {F : Type*} [Fintype F] [DecidableEq F]
    (w : F → ℕ) (i j : Fin (sortedEnum w).length) (hij : i ≤ j) :
    sortedExponent w i ≤ sortedExponent w j :=
  (sortedEnum_pairwise w).rel_get_of_le hij

private def finSuffixEquiv (n k : ℕ) (h : n ≤ k) :
    Fin n ≃ {i : Fin k // k - n ≤ i.val} where
  toFun j := ⟨⟨k - n + j.val, by
    rw [← Nat.sub_add_cancel h]
    omega⟩, Nat.le_add_right _ _⟩
  invFun i := ⟨i.val.val - (k - n), by
    apply (Nat.sub_lt_iff_lt_add i.property).2
    rw [Nat.add_comm, Nat.sub_add_cancel h]
    exact i.val.isLt⟩
  left_inv j := by
    apply Fin.ext
    dsimp
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    exact Nat.add_sub_of_le i.property

private def padExp {n k : ℕ} (h : n ≤ k)
    (rowExp : Fin n → ℕ) (i : Fin k) : ℕ :=
  if hi : k - n ≤ i.val then
    rowExp ((finSuffixEquiv n k h).symm ⟨i, hi⟩)
  else 0

private theorem padExp_shift {n k : ℕ} (h : n ≤ k)
    (rowExp : Fin n → ℕ) (j : Fin n) :
    padExp h rowExp (finSuffixEquiv n k h j).val = rowExp j := by
  have hact : k - n ≤ (finSuffixEquiv n k h j).val.val := by
    simp [finSuffixEquiv]
  simp [padExp, hact]

private theorem padExp_mono {n k : ℕ} (h : n ≤ k)
    (rowExp : Fin n → ℕ)
    (hrow : ∀ i j, i ≤ j → rowExp i ≤ rowExp j) :
    ∀ i j : Fin k, i ≤ j → padExp h rowExp i ≤ padExp h rowExp j := by
  intro i j hij
  by_cases hi : k - n ≤ i.val
  · have hv : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
    have hj : k - n ≤ j.val := hi.trans hv
    let ii := (finSuffixEquiv n k h).symm ⟨i, hi⟩
    let jj := (finSuffixEquiv n k h).symm ⟨j, hj⟩
    have hlocal : ii ≤ jj := by
      apply Fin.le_iff_val_le_val.mpr
      change i.val - (k - n) ≤ j.val - (k - n)
      exact Nat.sub_le_sub_right hv _
    simpa [padExp, hi, hj, ii, jj] using hrow ii jj hlocal
  · by_cases hj : k - n ≤ j.val
    · simp [padExp, hi, hj]
    · simp [padExp, hi, hj]

private def piSplitMulEquiv {α : Type*} (P : α → Prop) [DecidablePred P]
    (M : α → Type*) [∀ a, Mul (M a)] :
    ((a : α) → M a) ≃*
      ((a : {a // P a}) → M a.1) × ((a : {a // ¬ P a}) → M a.1) :=
  { Equiv.piEquivPiSubtypeProd P M with
    map_mul' := by intro f g; apply Prod.ext <;> funext a <;> rfl }

private def piRestrictOfUnique {α : Type*} (P : α → Prop) [DecidablePred P]
    (M : α → Type*) [∀ a, MulOneClass (M a)]
    (hu : ∀ a, ¬ P a → Unique (M a)) :
    ((a : α) → M a) ≃* ((a : {a // P a}) → M a.1) := by
  letI : ∀ a : {a // ¬ P a}, Unique (M a.1) := fun a => hu a.1 a.2
  exact (piSplitMulEquiv P M).trans MulEquiv.prodUnique

private def castMulEquiv {α : Type*} (M : α → Type*) [∀ a, Mul (M a)]
    {a b : α} (h : a = b) : M a ≃* M b :=
  { Equiv.cast (congrArg M h) with
    map_mul' := by intro x y; cases h; simp [Equiv.cast] }

private def piReindexMulEquiv {α β : Type*} (e : α ≃ β)
    (M : β → Type*) [∀ b, Mul (M b)] :
    ((a : α) → M (e a)) ≃* ((b : β) → M b) := by
  let e₁ : ((a : α) → M (e a)) ≃* ((b : β) → M (e (e.symm b))) :=
    { Equiv.piCongrLeft' (fun a => M (e a)) e with
      map_mul' := by intro f g; funext b; rfl }
  let e₂ : ((b : β) → M (e (e.symm b))) ≃* ((b : β) → M b) :=
    MulEquiv.piCongrRight fun b => castMulEquiv M (e.apply_symm_apply b)
  exact e₁.trans e₂

private def piSigmaMulEquiv {α : Type*} {β : α → Type*}
    (M : (a : α) → β a → Type*) [∀ a b, Mul (M a b)] :
    ((x : Σ a, β a) → M x.1 x.2) ≃* ((a : α) → (b : β a) → M a b) :=
  { Equiv.piCurry M with
    map_mul' := by intro f g; funext a; funext b; rfl }

private def piCommMulEquiv {α β : Type*} (M : α → β → Type*)
    [∀ a b, Mul (M a b)] :
    ((a : α) → (b : β) → M a b) ≃* ((b : β) → (a : α) → M a b) :=
  { Equiv.piComm M with
    map_mul' := by intro f g; funext b; funext a; rfl }

private noncomputable def primePowerCrtMul {P : Type*} [Fintype P]
    (q e : P → ℕ) (hp : ∀ x, Nat.Prime (q x))
    (hinj : Function.Injective q) :
    Multiplicative (ZMod (∏ x : P, q x ^ e x)) ≃*
      ((x : P) → Multiplicative (ZMod (q x ^ e x))) := by
  have hcop : Pairwise (Function.onFun Nat.Coprime (fun x => q x ^ e x)) := by
    intro x y hxy
    apply Nat.Coprime.pow
    apply (hp x).coprime_iff_not_dvd.mpr
    intro hdiv
    have heq : q x = q y :=
      (Nat.prime_dvd_prime_iff_eq (hp x) (hp y)).mp hdiv
    exact hxy (hinj heq)
  exact (ZMod.prodEquivPi (fun x => q x ^ e x) hcop).toAddEquiv.toMultiplicative |>.trans
    (MulEquiv.piMultiplicative fun x => ZMod (q x ^ e x))

private def rowPadMulEquiv {n k : ℕ} (q : ℕ) (rowExp : Fin n → ℕ)
    (hnk : n ≤ k) :
    ((j : Fin n) → Multiplicative (ZMod (q ^ rowExp j))) ≃*
      ((i : Fin k) → Multiplicative (ZMod (q ^ padExp hnk rowExp i))) := by
  classical
  let tail := finSuffixEquiv n k hnk
  let M : {i : Fin k // k - n ≤ i.val} → Type := fun i =>
    Multiplicative (ZMod (q ^ padExp hnk rowExp i.1))
  let e1 := MulEquiv.piCongrRight fun j =>
    castMulEquiv (fun a : ℕ => Multiplicative (ZMod (q ^ a)))
      (padExp_shift hnk rowExp j).symm
  let e2 := piReindexMulEquiv tail M
  let e3 := piRestrictOfUnique (fun i : Fin k => k - n ≤ i.val)
    (fun i => Multiplicative (ZMod (q ^ padExp hnk rowExp i)))
    (fun i hi => by
      have hzero : padExp hnk rowExp i = 0 := by
        simp [padExp, hi]
      rw [hzero]
      simpa only [pow_zero] using
        (inferInstance : Unique (Multiplicative (ZMod 1))))
  exact e1.trans (e2.trans e3.symm)

private theorem finiteAbelian_invariantFactors_exists
    (G : Type*) [CommGroup G] [Finite G] :
    ∃ (n : ℕ) (d : Fin n → ℕ),
      (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃* (∀ i, Multiplicative (ZMod (d i)))) := by
  classical
  obtain ⟨ι, hι, p, exps, hp, hexps, hG⟩ :=
    finiteAbelian_elementaryDivisors_exists G
  letI : Fintype ι := hι
  rcases hG with ⟨baseIso⟩
  let P : Type := {q : ℕ // q ∈ (Finset.univ : Finset ι).image p}
  letI : Fintype P := inferInstance
  let pP : ι → P := fun i =>
    ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let row : P → Type := fun q => {i : ι // pP i = q}
  let rowSize : P → ℕ := fun q =>
    (sortedEnum (fun a : row q => exps a.1)).length
  let rowExp : ∀ q : P, Fin (rowSize q) → ℕ := fun q =>
    sortedExponent (fun a : row q => exps a.1)
  let rowEquiv : ∀ q : P, Fin (rowSize q) ≃ row q := fun q =>
    sortedEnumEquiv (fun a : row q => exps a.1)
  let k : ℕ := (Finset.univ : Finset P).sup rowSize
  have hrowle : ∀ q : P, rowSize q ≤ k := by
    intro q
    exact Finset.le_sup (Finset.mem_univ q)
  let alignedExp : ∀ q : P, Fin k → ℕ := fun q =>
    padExp (hrowle q) (rowExp q)
  let d : Fin k → ℕ := fun i => ∏ q : P, q.1 ^ alignedExp q i
  have hrowmono (q : P) : ∀ i j, i ≤ j → rowExp q i ≤ rowExp q j := by
    intro i j hij
    exact sortedExponent_mono (fun a : row q => exps a.1) i j hij
  have halignedmono (q : P) (i j : Fin k) (hij : i ≤ j) :
      alignedExp q i ≤ alignedExp q j :=
    padExp_mono (hrowle q) (rowExp q) (hrowmono q) i j hij
  have hdivd (i j : Fin k) (hij : i ≤ j) : d i ∣ d j := by
    dsimp [d]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
      Nat.pow_dvd_pow q.1 (halignedmono q i j hij)
  have hmax : ∀ i : Fin k, ∃ q : P, rowSize q = k := by
    intro i
    have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have hsupPos : 0 < (Finset.univ : Finset P).sup rowSize := by
      simpa [k] using hkpos
    obtain ⟨q, hq, hqpos⟩ := Finset.lt_sup_iff.mp hsupPos
    obtain ⟨q', hq', hqmax⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset P) ⟨q, hq⟩ rowSize
    refine ⟨q', ?_⟩
    simpa [k] using hqmax.symm
  have hprimeRow (q : P) : q.1.Prime := by
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp q.2
    exact hpi ▸ hp i
  have hrowpos (q : P) (j : Fin (rowSize q)) : 0 < rowExp q j := by
    dsimp [rowExp, sortedExponent]
    exact hexps ((sortedEnum (fun a : row q => exps a.1)).get j).1
  have htermexp (i : Fin k) : ∃ q : P, 0 < alignedExp q i := by
    obtain ⟨q, hq⟩ := hmax i
    let tail := finSuffixEquiv (rowSize q) k (hrowle q)
    have hact : k - rowSize q ≤ i.val := by rw [hq]; omega
    let j : Fin (rowSize q) := tail.symm ⟨i, hact⟩
    have htailval : (tail j).val = i :=
      congrArg Subtype.val (Equiv.apply_symm_apply tail ⟨i, hact⟩)
    have hexp : alignedExp q i = rowExp q j := by
      dsimp [alignedExp]
      rw [← htailval, padExp_shift]
    exact ⟨q, hexp ▸ hrowpos q j⟩
  have hgt (i : Fin k) : 1 < d i := by
    obtain ⟨q, hexp⟩ := htermexp i
    have hpow : 1 < q.1 ^ alignedExp q i :=
      one_lt_pow₀ (hprimeRow q).one_lt (Nat.ne_of_gt hexp)
    have hpart : q.1 ^ alignedExp q i ∣ d i := by
      dsimp [d]
      exact Finset.dvd_prod_of_mem (fun r : P => r.1 ^ alignedExp r i)
        (Finset.mem_univ q)
    have hpos : 0 < d i := by
      dsimp [d]
      apply Finset.prod_pos
      intro r hr
      exact pow_pos (hprimeRow r).pos _
    exact lt_of_lt_of_le hpow (Nat.le_of_dvd hpos hpart)
  let sourceFamily : ι → Type := fun i =>
    Multiplicative (ZMod (p i ^ exps i))
  let rowFamily : (x : Σ q : P, row q) → Type := fun x =>
    Multiplicative (ZMod (x.1.1 ^ exps x.2.1))
  have hrowlabel (x : Σ q : P, row q) : p x.2.1 = x.1.1 := by
    have h := congrArg Subtype.val x.2.2
    simpa [pP] using h
  let reindexSource :=
    (piReindexMulEquiv (Equiv.sigmaFiberEquiv pP) sourceFamily).symm
  let changeRowFactors := MulEquiv.piCongrRight (fun x : Σ q : P, row q =>
    castMulEquiv (fun a : ℕ => Multiplicative (ZMod (a ^ exps x.2.1)))
      (hrowlabel x))
  let rowSigmaEquiv : (Σ q : P, Fin (rowSize q)) ≃ (Σ q : P, row q) :=
    Equiv.sigmaCongrRight rowEquiv
  let reindexSortedRows := (piReindexMulEquiv rowSigmaEquiv rowFamily).symm
  let sortedRowFamily (q : P) (j : Fin (rowSize q)) :=
    Multiplicative (ZMod (q.1 ^ rowExp q j))
  let curryRows := piSigmaMulEquiv sortedRowFamily
  let padRows := MulEquiv.piCongrRight (fun q : P =>
    rowPadMulEquiv q.1 (rowExp q) (hrowle q))
  let crtGrid : (∀ i : Fin k, Multiplicative (ZMod (d i))) ≃*
      (∀ q : P, ∀ i : Fin k,
        Multiplicative (ZMod (q.1 ^ alignedExp q i))) :=
    (MulEquiv.piCongrRight (fun i : Fin k =>
      primePowerCrtMul (fun q : P => q.1) (fun q => alignedExp q i)
        hprimeRow Subtype.val_injective)).trans
      (piCommMulEquiv (fun i q =>
        Multiplicative (ZMod (q.1 ^ alignedExp q i))))
  let eInv := reindexSource.trans (changeRowFactors.trans
    (reindexSortedRows.trans (curryRows.trans (padRows.trans crtGrid.symm))))
  refine ⟨k, d, hgt, hdivd, ?_⟩
  exact ⟨baseIso.trans eInv⟩

/-- Invariant-factor and elementary-divisor forms of the finite abelian structure theorem, both with uniqueness. -/
@[book_ref "ext3A-thm-finite-abelian"]
theorem finiteAbelianStructure (G : Type*) [CommGroup G] [Finite G] :
    (∃ (n : ℕ) (d : Fin n → ℕ),
      (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃* (∀ i, Multiplicative (ZMod (d i)))) ∧
      ∀ {m : ℕ} (e : Fin m → ℕ),
        (∀ j, 1 < e j) → (∀ i j, i ≤ j → e i ∣ e j) →
        Nonempty (G ≃* (∀ j, Multiplicative (ZMod (e j)))) →
        ∃ h : n = m, ∀ i, d i = e (Fin.cast h i)) ∧
    finiteAbelianElementaryDivisorsStatement G := by
  obtain ⟨n, d, hd, hdiv, hG⟩ := finiteAbelian_invariantFactors_exists G
  rcases hG with ⟨eG⟩
  refine ⟨⟨n, d, hd, hdiv, ⟨eG⟩, ?_⟩, finiteAbelianElementaryDivisors G⟩
  intro m e he hdiv' hG'
  rcases hG' with ⟨eH⟩
  exact invariantFactorSequence_unique d e hd he hdiv hdiv' (eG.symm.trans eH)

/-- The alternating group on five letters is simple. -/
@[book_ref "ext3A-prop-a5-simple"]
theorem alternatingGroupFive_simple :
    IsSimpleGroup (_root_.alternatingGroup (Fin 5)) :=
  _root_.alternatingGroup.isSimpleGroup (by simp)

/-- The derived subgroup of a group is the subgroup generated by its commutators. -/
@[book_ref "ext3A-def-solvable"]
abbrev DerivedSubgroup (G : Type*) [Group G] : Subgroup G := commutator G

/-- The derived series starts at the group and iterates commutator subgroups. -/
@[book_ref "ext3A-def-solvable"]
abbrev DerivedSeries (G : Type*) [Group G] : ℕ → Subgroup G := derivedSeries G

/-- Solvability means that some term of the derived series is trivial. -/
@[book_ref "ext3A-def-solvable"]
abbrev Solvable (G : Type*) [Group G] : Prop := Group.IsSolvable G

/-- Clause (a): every abelian group is solvable. -/
@[book_ref "ext3A-prop-solvable"]
theorem abelianGroup_isSolvable {G : Type*} [Group G] [IsMulCommutative G] :
    Group.IsSolvable G := by
  infer_instance

/-- Clause (b): subgroups of solvable groups are solvable. -/
@[book_ref "ext3A-prop-solvable"]
theorem solvable_subgroup {G : Type*} [Group G] [Group.IsSolvable G] (H : Subgroup G) :
    Group.IsSolvable H := by
  infer_instance

/-- Clause (b): quotients by normal subgroups of solvable groups are solvable. -/
@[book_ref "ext3A-prop-solvable"]
theorem solvable_quotient {G : Type*} [Group G] [Group.IsSolvable G]
    (N : Subgroup G) [N.Normal] : Group.IsSolvable (G ⧸ N) := by
  infer_instance

/-- Clause (d): the symmetric group on three letters is solvable. -/
@[book_ref "ext3A-prop-solvable"]
theorem symmetricGroupThree_isSolvable : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  exact Equiv.Perm.isSolvable (by norm_num)

/-- Clause (d): the symmetric group on four letters is solvable. -/
@[book_ref "ext3A-prop-solvable"]
theorem symmetricGroupFour_isSolvable : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  exact Equiv.Perm.isSolvable (by norm_num)

/-- Clause (d): the alternating group on five letters is not solvable. -/
@[book_ref "ext3A-prop-solvable"]
theorem alternatingGroupFive_notSolvable :
    ¬ Group.IsSolvable (_root_.alternatingGroup (Fin 5)) := by
  intro hsolvable
  let a : _root_.alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (1 : Fin 5) 0 * Equiv.swap 1 2,
      (Equiv.Perm.isThreeCycle_swap_mul_swap_same
        (by decide : (1 : Fin 5) ≠ 0) (by decide : (1 : Fin 5) ≠ 2)
        (by decide : (0 : Fin 5) ≠ 2)).mem_alternatingGroup⟩
  let b : _root_.alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (2 : Fin 5) 1 * Equiv.swap 2 3,
      (Equiv.Perm.isThreeCycle_swap_mul_swap_same
        (by decide : (2 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 3)
        (by decide : (1 : Fin 5) ≠ 3)).mem_alternatingGroup⟩
  have hnoncomm : a * b ≠ b * a := by decide
  exact hnoncomm
    ((alternatingGroup.isSimpleGroup (by simp)).comm_iff_isSolvable.mpr hsolvable a b)

/-- A finite chain from the group to the trivial subgroup with simple successive quotients. -/
@[book_ref "ext3A-def-composition-series"]
structure CompositionSeries (G : Type*) [Group G] [Finite G] where
  length : ℕ
  term : Fin (length + 1) → Subgroup G
  top_eq : term 0 = ⊤
  bottom_eq : term (Fin.last length) = ⊥
  step_strict : ∀ i : Fin length, term i.succ < term i.castSucc
  step_normal : ∀ i : Fin length,
    ((term i.succ).subgroupOf (term i.castSucc)).Normal
  factor_simple : ∀ i : Fin length,
    letI : ((term i.succ).subgroupOf (term i.castSucc)).Normal := step_normal i
    IsSimpleGroup ((term i.castSucc) ⧸ (term i.succ).subgroupOf (term i.castSucc))

/-- One step in a composition series: a proper normal subgroup with simple quotient. -/
structure NormalSimpleStep {G : Type*} [Group G] (H K : Subgroup G) : Prop where
  lt : H < K
  normal : (H.subgroupOf K).Normal
  simple : letI : (H.subgroupOf K).Normal := normal
    IsSimpleGroup (K ⧸ H.subgroupOf K)

/-- A simple quotient has no proper normal intermediate subgroup. -/
theorem NormalSimpleStep.eq_of_le_of_normal {G : Type*} [Group G]
    {H K L : Subgroup G} (h : NormalSimpleStep H K) (hHL : H ≤ L) (hLK : L ≤ K)
    (hLN : (L.subgroupOf K).Normal) : L = H ∨ L = K := by
  letI := h.normal
  let φ : K →* K ⧸ H.subgroupOf K := QuotientGroup.mk' (H.subgroupOf K)
  let J : Subgroup (K ⧸ H.subgroupOf K) := (L.subgroupOf K).map φ
  have hJnormal : J.Normal := by
    dsimp [J]
    exact Subgroup.Normal.map hLN φ (QuotientGroup.mk'_surjective _)
  have hJcases : J = ⊥ ∨ J = ⊤ := by
    letI := hJnormal
    exact h.simple.eq_bot_or_eq_top_of_normal J
  have hpre : J.comap φ = (L.subgroupOf K) ⊔ (H.subgroupOf K) := by
    dsimp [J]
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have hHK : H ≤ K := le_of_lt h.lt
  have hHKsub : H.subgroupOf K ≤ L.subgroupOf K := Subgroup.subgroupOf_mono K hHL
  rcases hJcases with hbot | htop
  · rw [hbot, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at hpre
    have hsub : L.subgroupOf K = H.subgroupOf K := by
      simpa [sup_eq_left.mpr hHKsub] using hpre.symm
    have hmap := congrArg (fun M : Subgroup K => M.map K.subtype) hsub
    rw [Subgroup.map_subgroupOf_eq_of_le hLK, Subgroup.map_subgroupOf_eq_of_le hHK] at hmap
    exact Or.inl hmap
  · rw [htop, Subgroup.comap_top] at hpre
    have hLtop : L.subgroupOf K = ⊤ := by
      simpa [sup_eq_left.mpr hHKsub] using hpre.symm
    exact Or.inr (le_antisymm hLK (Subgroup.subgroupOf_eq_top.mp hLtop))

/-- The subgroup lattice is a Jordan-Holder lattice for maximal normal simple factors. -/
private noncomputable instance subgroupJordanHolderLattice {G : Type*} [Group G] :
    JordanHolderLattice (Subgroup G) where
  IsMaximal := fun H K => NormalSimpleStep H K
  lt_of_isMaximal := fun h => h.lt
  sup_eq_of_isMaximal := by
    intro x y z hx hy hxy
    have hxle : x ≤ z := le_of_lt hx.lt
    have hyle : y ≤ z := le_of_lt hy.lt
    letI : (x.subgroupOf z).Normal := hx.normal
    letI : (y.subgroupOf z).Normal := hy.normal
    have hsupNormal : ((x ⊔ y).subgroupOf z).Normal := by
      rw [Subgroup.subgroupOf_sup hxle hyle]
      infer_instance
    rcases hx.eq_of_le_of_normal le_sup_left (sup_le hxle hyle) hsupNormal with hsup | htop
    · have hyx : y ≤ x := le_trans le_sup_right (le_of_eq hsup)
      rcases hy.eq_of_le_of_normal hyx hxle hx.normal with hxy' | hxz
      · exact (hxy hxy').elim
      · exact (ne_of_lt hx.lt hxz).elim
    · exact htop
  isMaximal_inf_left_of_isMaximal_sup := by
    intro x y hx hy
    have hxle : x ≤ x ⊔ y := le_sup_left
    have hyle : y ≤ x ⊔ y := le_sup_right
    have hxnot : ¬ x ≤ y := by
      intro hxy
      have hylt : y < y := by
        simpa [sup_eq_right.mpr hxy] using hy.lt
      exact (lt_irrefl y) hylt
    have hlt : x ⊓ y < x := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro h
      exact hxnot (by simpa [h] using (inf_le_right : x ⊓ y ≤ y))
    have hLE : x ≤ Subgroup.normalizer y :=
      hxle.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hyle).mp hy.normal)
    have hsourceNormal : (y.subgroupOf x).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer hLE
    have hInfNormal : ((x ⊓ y).subgroupOf x).Normal := by
      simpa only [Subgroup.inf_subgroupOf_left] using hsourceNormal
    let z : Subgroup G := x ⊔ y
    letI : (y.subgroupOf x).Normal := hsourceNormal
    letI : (y.subgroupOf z).Normal := hy.normal
    letI : IsSimpleGroup (z ⧸ y.subgroupOf z) := hy.simple
    have e : x ⧸ y.subgroupOf x ≃* z ⧸ y.subgroupOf z := by
      simpa [z] using
        (QuotientGroup.quotientInfEquivProdNormalizerQuotient x y hLE)
    have e0 : x ⧸ (x ⊓ y).subgroupOf x ≃* x ⧸ y.subgroupOf x := by
      letI : ((x ⊓ y).subgroupOf x).Normal := hInfNormal
      letI : (y.subgroupOf x).Normal := hsourceNormal
      exact QuotientGroup.quotientMulEquivOfEq (Subgroup.inf_subgroupOf_left y x)
    have hsimple : IsSimpleGroup (x ⧸ (x ⊓ y).subgroupOf x) := by
      exact (e0.trans e).isSimpleGroup
    exact ⟨hlt, hInfNormal, hsimple⟩

/-- The canonical quotient attached to a pair of subgroups, using normal closure when needed. -/
abbrev jordanHolderFactorPair {G : Type*} [Group G]
    (p : Subgroup G × Subgroup G) : Type _ :=
  p.2 ⧸ Subgroup.normalClosure (p.1.subgroupOf p.2 : Set p.2)

/-- Isomorphism of the quotient factors attached to two subgroup intervals. -/
def jordanHolderFactorIsoRel {G : Type*} [Group G]
    (p q : Subgroup G × Subgroup G) : Prop :=
  Nonempty (jordanHolderFactorPair p ≃* jordanHolderFactorPair q)

theorem jordanHolderFactorIsoRel_refl {G : Type*} [Group G]
    (p : Subgroup G × Subgroup G) : jordanHolderFactorIsoRel p p :=
  ⟨MulEquiv.refl _⟩

theorem jordanHolderFactorIsoRel_symm {G : Type*} [Group G]
    {p q : Subgroup G × Subgroup G} (h : jordanHolderFactorIsoRel p q) :
    jordanHolderFactorIsoRel q p := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

theorem jordanHolderFactorIsoRel_trans {G : Type*} [Group G]
    {p q r : Subgroup G × Subgroup G} (hpq : jordanHolderFactorIsoRel p q)
    (hqr : jordanHolderFactorIsoRel q r) : jordanHolderFactorIsoRel p r := by
  rcases hpq with ⟨e₁⟩
  rcases hqr with ⟨e₂⟩
  exact ⟨e₁.trans e₂⟩

/-- The second isomorphism theorem identifies factors in one Jordan-Holder move. -/
theorem NormalSimpleStep.factorIso {G : Type*} [Group G] {x y : Subgroup G}
    (h : NormalSimpleStep x (x ⊔ y)) :
    jordanHolderFactorIsoRel (x, x ⊔ y) (x ⊓ y, y) := by
  let z : Subgroup G := x ⊔ y
  letI : (x.subgroupOf z).Normal := h.normal
  have hyLE : y ≤ Subgroup.normalizer x := by
    have hzLE : z ≤ Subgroup.normalizer x :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer (le_of_lt h.lt)).mp h.normal
    exact le_trans (by simpa [z] using (le_sup_right : y ≤ x ⊔ y)) hzLE
  letI : (x.subgroupOf y).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hyLE
  have hLowNormal : ((x ⊓ y).subgroupOf y).Normal := by
    rw [Subgroup.inf_subgroupOf_right x y]
    infer_instance
  letI : ((x ⊓ y).subgroupOf y).Normal := hLowNormal
  have hClosureTop :
      Subgroup.normalClosure (x.subgroupOf z : Set z) = x.subgroupOf z :=
    Subgroup.normalClosure_eq_self (x.subgroupOf z)
  have hClosureBottom :
      Subgroup.normalClosure ((x ⊓ y).subgroupOf y : Set y) = (x ⊓ y).subgroupOf y :=
    Subgroup.normalClosure_eq_self ((x ⊓ y).subgroupOf y)
  have e₁ : y ⧸ x.subgroupOf y ≃* ((x ⊔ y : Subgroup G) ⧸ x.subgroupOf (x ⊔ y)) := by
    letI : (x.subgroupOf (y ⊔ x)).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer (sup_le hyLE x.le_normalizer)
    have hsup : (y ⊔ x : Subgroup G) = (x ⊔ y : Subgroup G) := sup_comm y x
    have eTop : ((y ⊔ x : Subgroup G) ⧸ x.subgroupOf (y ⊔ x)) ≃*
        ((x ⊔ y : Subgroup G) ⧸ x.subgroupOf (x ⊔ y)) :=
      QuotientGroup.equivQuotientSubgroupOfOfEq (rfl : x = x) hsup
    exact (QuotientGroup.quotientInfEquivProdNormalizerQuotient y x hyLE).trans eTop
  have e₂ : y ⧸ (x ⊓ y).subgroupOf y ≃* y ⧸ x.subgroupOf y :=
    QuotientGroup.quotientMulEquivOfEq (Subgroup.inf_subgroupOf_right x y)
  have eTopClosure : z ⧸ Subgroup.normalClosure (x.subgroupOf z : Set z) ≃*
      z ⧸ x.subgroupOf z :=
    QuotientGroup.quotientMulEquivOfEq hClosureTop
  have eBottomClosure : y ⧸
      Subgroup.normalClosure ((x ⊓ y).subgroupOf y : Set y) ≃*
      y ⧸ (x ⊓ y).subgroupOf y :=
    QuotientGroup.quotientMulEquivOfEq hClosureBottom
  unfold jordanHolderFactorIsoRel jordanHolderFactorPair
  exact ⟨eTopClosure.trans (e₁.symm.trans (e₂.symm.trans eBottomClosure.symm))⟩

/-- The descending relation on subgroup chains, with each smaller term normal and simple. -/
private abbrev descendingNormalSimpleRelation {G : Type*} [Group G] :
    SetRel (Subgroup G) (Subgroup G) :=
  {(A, B) : Subgroup G × Subgroup G | NormalSimpleStep B A}

private def CompositionSeries.toDescendingRelSeries {G : Type*} [Group G] [Finite G]
    (s : CompositionSeries G) :
    RelSeries (descendingNormalSimpleRelation (G := G)) where
  length := s.length
  toFun := s.term
  step := by
    intro i
    change NormalSimpleStep (s.term i.succ) (s.term i.castSucc)
    letI : ((s.term i.succ).subgroupOf (s.term i.castSucc)).Normal := s.step_normal i
    exact ⟨s.step_strict i, s.step_normal i, s.factor_simple i⟩

private theorem existsDescendingNormalSimpleRelSeries_aux {G : Type*} [Group G] [Finite G] :
    ∀ n : ℕ, ∀ H : Subgroup G, Nat.card H = n →
      ∃ s : RelSeries (descendingNormalSimpleRelation (G := G)),
        s.head = H ∧ s.last = ⊥ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hcard
    by_cases hHbot : H = ⊥
    · subst H
      exact ⟨RelSeries.singleton _ (⊥ : Subgroup G), by simp, by simp⟩
    · have hHcard_gt : 1 < Nat.card H :=
        (Subgroup.one_lt_card_iff_ne_bot H).2 hHbot
      have hbotTop : (⊥ : Subgroup H) ≠ ⊤ := by
        intro h
        have hCardOne : Nat.card H = 1 := by
          calc
            Nat.card H = Nat.card (⊤ : Subgroup H) := Subgroup.card_top.symm
            _ = Nat.card (⊥ : Subgroup H) := congrArg (fun K : Subgroup H => Nat.card K) h.symm
            _ = 1 := Subgroup.card_bot
        exact (Nat.ne_of_gt hHcard_gt) hCardOne
      letI : Fintype H := Fintype.ofFinite H
      let candidates : Finset (Subgroup H) :=
        Finset.univ.filter fun K => K.Normal ∧ K ≠ ⊤
      have hCandidates : candidates.Nonempty := by
        refine ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨inferInstance, hbotTop⟩
      obtain ⟨N, hNmem, hNmax⟩ :=
        Finset.exists_max_image candidates (fun K : Subgroup H => Nat.card K) hCandidates
      have hNdata : N.Normal ∧ N ≠ ⊤ := (Finset.mem_filter.mp hNmem).2
      letI : N.Normal := hNdata.1
      have hNlt : N < (⊤ : Subgroup H) := lt_top_iff_ne_top.mpr hNdata.2
      have hNsimple : IsSimpleGroup (H ⧸ N) := by
        refine { exists_pair_ne := ?_, eq_bot_or_eq_top_of_normal := ?_ }
        · exact (QuotientGroup.nontrivial_iff.mpr hNdata.2).exists_pair_ne
        · intro K hK
          let π : H →* H ⧸ N := QuotientGroup.mk' N
          let M : Subgroup H := K.comap π
          have hNleM : N ≤ M := QuotientGroup.le_comap_mk' N K
          have hMnormal : M.Normal := Subgroup.Normal.comap hK π
          letI : M.Normal := hMnormal
          by_cases hMtop : M = ⊤
          · right
            apply Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
            simpa [M, π] using hMtop
          · have hMmem : M ∈ candidates :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hMnormal, hMtop⟩⟩
            have hMcard : Nat.card M ≤ Nat.card N := hNmax M hMmem
            have hMN : M = N := by
              have hEq : N = M := Subgroup.eq_of_le_of_card_ge hNleM hMcard
              exact hEq.symm
            left
            apply Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
            simpa [M, π, QuotientGroup.ker_mk'] using hMN
      let H' : Subgroup G := N.map H.subtype
      have hSub : H'.subgroupOf H = N := by
        dsimp [H']
        simpa only [Subgroup.comap_subtype] using
          (Subgroup.comap_map_eq_self_of_injective H.subtype_injective N)
      have hLt : H' < H := by
        have htopMap : (⊤ : Subgroup H).map H.subtype = H := by
          ext g
          simp
        have hmap : N.map H.subtype < (⊤ : Subgroup H).map H.subtype :=
          (Subgroup.map_subtype_lt_map_subtype).mpr hNlt
        rw [htopMap] at hmap
        change N.map H.subtype < H
        exact hmap
      have hStepNormal : (H'.subgroupOf H).Normal := by
        rw [hSub]
        exact hNdata.1
      have eH : H ⧸ H'.subgroupOf H ≃* H ⧸ N := by
        letI : (H'.subgroupOf H).Normal := hStepNormal
        letI : N.Normal := hNdata.1
        exact QuotientGroup.quotientMulEquivOfEq hSub
      have hStepSimple : IsSimpleGroup (H ⧸ H'.subgroupOf H) := by
        letI : (H'.subgroupOf H).Normal := hStepNormal
        letI : N.Normal := hNdata.1
        letI : IsSimpleGroup (H ⧸ N) := hNsimple
        exact eH.isSimpleGroup
      have hStep : NormalSimpleStep H' H := ⟨hLt, hStepNormal, hStepSimple⟩
      have hH'cardlt : Nat.card H' < n := by
        calc
          Nat.card H' = Nat.card N := by
            dsimp [H']
            exact Subgroup.card_map_of_injective H.subtype_injective
          _ < Nat.card (⊤ : Subgroup H) := Subgroup.card_lt_of_lt hNlt
          _ = Nat.card H := Subgroup.card_top
          _ = n := hcard
      obtain ⟨tail, htailHead, htailLast⟩ :=
        ih (Nat.card H') hH'cardlt H' rfl
      have hRel : (H, tail.head) ∈ descendingNormalSimpleRelation (G := G) := by
        change NormalSimpleStep tail.head H
        simpa [htailHead] using hStep
      let result := tail.cons H hRel
      exact ⟨result, by simp [result], by simpa [result] using htailLast⟩

/-- Every finite group has a composition series, and its simple factors are unique up to
isomorphism and reordering. -/
@[book_ref "ext3A-thm-jordan-holder"]
theorem jordanHolderTheorem {G : Type*} [Group G] [Finite G] :
    Nonempty (CompositionSeries G) ∧
      ∀ s t : CompositionSeries G,
        ∃ e : Fin s.length ≃ Fin t.length,
          ∀ i : Fin s.length,
            letI : ((s.term i.succ).subgroupOf (s.term i.castSucc)).Normal := s.step_normal i
            letI : ((t.term (e i).succ).subgroupOf (t.term (e i).castSucc)).Normal :=
              t.step_normal (e i)
            Nonempty
              (((s.term i.castSucc) ⧸ (s.term i.succ).subgroupOf (s.term i.castSucc)) ≃*
                ((t.term (e i).castSucc) ⧸ (t.term (e i).succ).subgroupOf (t.term (e i).castSucc))) := by
  classical
  constructor
  · obtain ⟨d, hdHead, hdLast⟩ :=
      existsDescendingNormalSimpleRelSeries_aux (Nat.card G) ⊤ Subgroup.card_top
    refine ⟨{
      length := d.length
      term := d
      top_eq := ?_
      bottom_eq := ?_
      step_strict := ?_
      step_normal := ?_
      factor_simple := ?_
    }⟩
    · simpa [RelSeries.head] using hdHead
    · simpa [RelSeries.last] using hdLast
    · intro i
      have hstep := d.step i
      change NormalSimpleStep (d i.succ) (d i.castSucc) at hstep
      exact hstep.lt
    · intro i
      have hstep := d.step i
      change NormalSimpleStep (d i.succ) (d i.castSucc) at hstep
      exact hstep.normal
    · intro i
      have hstep := d.step i
      change NormalSimpleStep (d i.succ) (d i.castSucc) at hstep
      letI : ((d i.succ).subgroupOf (d i.castSucc)).Normal := hstep.normal
      exact hstep.simple
  · intro s t
    letI : JordanHolderLattice (Subgroup G) := subgroupJordanHolderLattice
    let sAsc : _root_.CompositionSeries (Subgroup G) :=
      s.toDescendingRelSeries.reverse
    let tAsc : _root_.CompositionSeries (Subgroup G) :=
      t.toDescendingRelSeries.reverse
    have hsDescHead : s.toDescendingRelSeries.head = ⊤ := by
      change s.term 0 = ⊤
      exact s.top_eq
    have hsDescLast : s.toDescendingRelSeries.last = ⊥ := by
      change s.term (Fin.last s.length) = ⊥
      exact s.bottom_eq
    have htDescHead : t.toDescendingRelSeries.head = ⊤ := by
      change t.term 0 = ⊤
      exact t.top_eq
    have htDescLast : t.toDescendingRelSeries.last = ⊥ := by
      change t.term (Fin.last t.length) = ⊥
      exact t.bottom_eq
    have hsAscHead : sAsc.head = ⊥ := by
      change (s.toDescendingRelSeries.reverse).head = ⊥
      rw [RelSeries.head_reverse]
      exact hsDescLast
    have htAscHead : tAsc.head = ⊥ := by
      change (t.toDescendingRelSeries.reverse).head = ⊥
      rw [RelSeries.head_reverse]
      exact htDescLast
    have hsAscLast : sAsc.last = ⊤ := by
      change (s.toDescendingRelSeries.reverse).last = ⊤
      rw [RelSeries.last_reverse]
      exact hsDescHead
    have htAscLast : tAsc.last = ⊤ := by
      change (t.toDescendingRelSeries.reverse).last = ⊤
      rw [RelSeries.last_reverse]
      exact htDescHead
    have hEquivalent : _root_.CompositionSeries.Equivalent sAsc tAsc :=
      _root_.CompositionSeries.jordan_holder sAsc tAsc
        (hsAscHead.trans htAscHead.symm) (hsAscLast.trans htAscLast.symm)
    rcases hEquivalent with ⟨e, he⟩
    have hsAscLength : sAsc.length = s.length := by rfl
    have htAscLength : tAsc.length = t.length := by rfl
    cases hsAscLength
    cases htAscLength
    let eDesc : Fin s.length ≃ Fin t.length :=
      Fin.revPerm.trans (e.trans Fin.revPerm)
    refine ⟨eDesc, ?_⟩
    intro i
    have hrevIndex : (e (Fin.rev i)).rev = eDesc i := by
      change (e i.rev).rev = (e i.rev).rev
      rfl
    have hIso : JordanHolderLattice.Iso
        (s.term i.succ, s.term i.castSucc)
        (t.term (eDesc i).succ, t.term (eDesc i).castSucc) := by
      have hIsoReversed : JordanHolderLattice.Iso
          (s.term i.succ, s.term i.castSucc)
          (t.term (e i.rev).rev.succ, t.term (e i.rev).rev.castSucc) := by
        simpa [sAsc, tAsc, CompositionSeries.toDescendingRelSeries,
          RelSeries.reverse, Function.comp_apply, Fin.rev_succ, Fin.rev_castSucc,
          Fin.rev_rev] using he (Fin.rev i)
      rw [← hrevIndex]
      exact hIsoReversed
    have hFactorRel : jordanHolderFactorIsoRel
        (s.term i.succ, s.term i.castSucc)
        (t.term (eDesc i).succ, t.term (eDesc i).castSucc) := by
      exact JordanHolderLattice.Iso.rel jordanHolderFactorIsoRel
        (fun {p} => jordanHolderFactorIsoRel_refl p)
        (fun {p q} h => jordanHolderFactorIsoRel_symm h)
        (fun {p q r} hpq hqr => jordanHolderFactorIsoRel_trans hpq hqr)
        (by
          intro x y hx
          exact NormalSimpleStep.factorIso hx)
        hIso
    letI : ((s.term i.succ).subgroupOf (s.term i.castSucc)).Normal := s.step_normal i
    letI : ((t.term (eDesc i).succ).subgroupOf (t.term (eDesc i).castSucc)).Normal :=
      t.step_normal (eDesc i)
    have eS : jordanHolderFactorPair (s.term i.succ, s.term i.castSucc) ≃*
        ((s.term i.castSucc) ⧸ (s.term i.succ).subgroupOf (s.term i.castSucc)) :=
      QuotientGroup.quotientMulEquivOfEq
        (Subgroup.normalClosure_eq_self ((s.term i.succ).subgroupOf (s.term i.castSucc)))
    have eT : jordanHolderFactorPair (t.term (eDesc i).succ, t.term (eDesc i).castSucc) ≃*
        ((t.term (eDesc i).castSucc) ⧸ (t.term (eDesc i).succ).subgroupOf (t.term (eDesc i).castSucc)) :=
      QuotientGroup.quotientMulEquivOfEq
        (Subgroup.normalClosure_eq_self
          ((t.term (eDesc i).succ).subgroupOf (t.term (eDesc i).castSucc)))
    rcases hFactorRel with ⟨eFactor⟩
    exact ⟨eS.symm.trans (eFactor.trans eT)⟩


/-- A radical extension is a finite tower of intermediate fields where each step adjoins
a root of positive degree over the preceding field. The universal property in the step
records that the next field is exactly the field generated by the previous one and that root. -/
@[book_ref "ext3B-def-radical"]
def RadicalExtension (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop :=
  ∃ m : ℕ, ∃ tower : Fin (m + 1) → IntermediateField K L,
    tower 0 = ⊥ ∧ tower (Fin.last m) = ⊤ ∧
      ∀ i : Fin m,
        tower i.castSucc ≤ tower i.succ ∧
          ∃ α : L, ∃ n : ℕ, 0 < n ∧ α ∈ tower i.succ ∧
            α ^ n ∈ tower i.castSucc ∧
            ∀ J : IntermediateField K L,
              tower i.castSucc ≤ J → α ∈ J → tower i.succ ≤ J

/-- A polynomial is solvable by radicals when it splits over a radical extension of its base
field; by the universal property of splitting fields, this is equivalent to its splitting field
being contained in that extension. -/
@[book_ref "ext3B-def-radical"]
def SolvableByRadicals {K : Type*} [Field K] (f : Polynomial K) : Prop :=
  ∃ (E : Type*) (hE : Field E) (hKE : Algebra K E),
    letI := hE
    letI := hKE
    RadicalExtension K E ∧ (Polynomial.map (algebraMap K E) f).Splits
/-- Every element of a radical tower belongs to Mathlib's radical-closure field. -/
theorem RadicalExtension.le_solvableByRad {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : RadicalExtension K L) :
    (⊤ : IntermediateField K L) ≤ solvableByRad K L := by
  rcases h with ⟨m, tower, hbot, htop, hstep⟩
  have htower : ∀ i : Fin (m + 1), tower i ≤ solvableByRad K L := by
    intro i
    induction i using Fin.induction with
    | zero =>
        rw [hbot]
        exact bot_le
    | succ i ih =>
        obtain ⟨_, α, n, hn, hα, hpow, hleast⟩ := hstep i
        have hαrad : α ∈ solvableByRad K L :=
          solvableByRad.rad_mem (Nat.ne_of_gt hn) (ih hpow)
        exact hleast (solvableByRad K L) ih hαrad
  simpa [htop] using htower (Fin.last m)

/-- A polynomial splitting over a radical tower has solvable Galois group. -/
theorem radicalExtension_gal_isSolvable_of_splits {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hrad : RadicalExtension K E) (f : Polynomial K)
    (hs : (f.map (algebraMap K E)).Splits) : Group.IsSolvable f.Gal := by
  have hroot : ∀ x : E, x ∈ solvableByRad K E := by
    intro x
    exact hrad.le_solvableByRad (by simp)
  let motive : Polynomial K → Prop := fun q =>
    (q.map (algebraMap K E)).Splits → Group.IsSolvable q.Gal
  have hfactor : motive f := by
    refine WfDvdMonoid.induction_on_irreducible f ?_ ?_ ?_
    · intro _
      exact gal_zero_isSolvable
    · intro u hu _
      obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp hu
      rw [← hcu]
      exact gal_C_isSolvable c
    · intro a i ha0 hi ih hprod
      have hprod0 : (Polynomial.map (algebraMap K E) (i * a)) ≠ 0 := by
        rw [Polynomial.map_mul]
        exact mul_ne_zero (Polynomial.map_ne_zero hi.ne_zero) (Polynomial.map_ne_zero ha0)
      have hsplitI : (Polynomial.map (algebraMap K E) i).Splits := by
        apply hprod.of_dvd hprod0
        exact ⟨Polynomial.map (algebraMap K E) a, by rw [Polynomial.map_mul]⟩
      have hsplitA : (Polynomial.map (algebraMap K E) a).Splits := by
        apply hprod.of_dvd hprod0
        refine ⟨Polynomial.map (algebraMap K E) i, ?_⟩
        rw [Polynomial.map_mul]
        exact mul_comm _ _
      have hiDegree : i.degree ≠ 0 :=
        ne_of_gt (Polynomial.degree_pos_of_irreducible hi)
      have hiDegreeMap : (i.map (algebraMap K E)).degree ≠ 0 := by
        simpa only [Polynomial.degree_map] using hiDegree
      obtain ⟨x, hx⟩ := Polynomial.Splits.exists_eval_eq_zero hsplitI hiDegreeMap
      rw [Polynomial.eval_map_algebraMap] at hx
      have hiSolv : Group.IsSolvable i.Gal :=
        isSolvable_gal_of_irreducible (hroot x) hi hx
      exact gal_mul_isSolvable hiSolv (ih hsplitA)
  exact hfactor hs

@[book_ref "ext3B-thm-radicals-solvable"]
theorem solvableByRadicals_gal_isSolvable {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : SolvableByRadicals f) : Group.IsSolvable f.Gal := by
  rcases hf with ⟨E, hE, hKE, hrad, hsplit⟩
  letI : Field E := hE
  letI : Algebra K E := hKE
  exact radicalExtension_gal_isSolvable_of_splits hrad f hsplit


open Polynomial Set

/-- The quintic used for the classical nonsolvability example. -/
noncomputable def quintic : ℚ[X] := X ^ 5 - C 4 * X + C 2

lemma quintic_ne_zero : quintic ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff 5) h
  norm_num [quintic, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at hc

lemma quintic_natDegree : quintic.natDegree = 5 := by
  unfold quintic
  have h₁ : (X ^ 5 - C 4 * X : ℚ[X]).natDegree = 5 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_C_mul_X 4 (by norm_num : (4 : ℚ) ≠ 0), natDegree_X_pow]
    decide
  rw [natDegree_add_eq_left_of_natDegree_lt, h₁]
  simp [h₁]

lemma quintic_aeval (x : ℝ) : aeval x quintic = x ^ 5 - 4 * x + 2 := by
  norm_num [quintic]

lemma quintic_derivative_aeval (x : ℝ) : aeval x quintic.derivative = 5 * x ^ 4 - 4 := by
  norm_num [quintic, derivative_add, derivative_sub, derivative_mul, derivative_pow]

lemma quintic_derivative_card_rootSet_le_two : Fintype.card (quintic.derivative.rootSet ℝ) ≤ 2 := by
  classical
  by_cases h : Nonempty (quintic.derivative.rootSet ℝ)
  · obtain ⟨a⟩ := h
    have power (x : quintic.derivative.rootSet ℝ) : (x : ℝ) ^ 4 = 4 / 5 := by
      have hx := aeval_eq_zero_of_mem_rootSet x.property
      rw [quintic_derivative_aeval] at hx
      linarith
    let S : Finset ℝ := {(a : ℝ), -(a : ℝ)}
    have sub : (quintic.derivative.rootSet ℝ).toFinset ⊆ S := by
      intro x hx
      have hx₁ : x ∈ quintic.derivative.rootSet ℝ := Set.mem_toFinset.mp hx
      have hpow : x ^ 4 = (a : ℝ) ^ 4 := (power ⟨x, hx₁⟩).trans (power a).symm
      have hs : x ^ 2 = (a : ℝ) ^ 2 := (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp (by simpa [← pow_mul] using hpow)
      have hmul : (x - (a : ℝ)) * (x + (a : ℝ)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with hx | hx
      · have : x = (a : ℝ) := sub_eq_zero.mp hx
        simp [S, this]
      · have : x = -(a : ℝ) := eq_neg_of_add_eq_zero_left hx
        simp [S, this]
    rw [← Set.toFinset_card]
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  · let : IsEmpty (quintic.derivative.rootSet ℝ) := not_nonempty_iff.mp h
    simp

lemma quintic_card_rootSet_real : Fintype.card (quintic.rootSet ℝ) = 3 := by
  classical
  apply le_antisymm
  · exact (card_rootSet_le_derivative quintic).trans (Nat.add_le_add_right quintic_derivative_card_rootSet_le_two 1)
  · let f (x : ℝ) := x ^ 5 - 4 * x + 2
    have hc : Continuous f := by fun_prop
    have neg : 0 ∈ Ioo (f (-2)) (f (-1)) := by norm_num [f]
    have mid : 0 ∈ Ioo (f 1) (f 0) := by norm_num [f]
    have pos : 0 ∈ Ioo (f 1) (f 2) := by norm_num [f]
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hc.continuousOn neg
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn mid
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn pos
    have root (x : ℝ) (hx : f x = 0) : x ∈ (quintic.rootSet ℝ).toFinset := by
      rw [Set.mem_toFinset, mem_rootSet_of_ne quintic_ne_zero, quintic_aeval]
      exact hx
    have hab : a ≠ b := ne_of_lt (by linarith [ha.2, hb.1])
    have hac : a ≠ c := ne_of_lt (by linarith [ha.2, hc.1])
    have hbc : b ≠ c := ne_of_lt (lt_trans hb.2 hc.1)
    have hsub : ({a, b, c} : Finset ℝ) ⊆ (quintic.rootSet ℝ).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact root x hfa
      · exact root x hfb
      · exact root x hfc
    have hcard := Finset.card_le_card hsub
    simpa [Finset.card_insert_of_notMem, hab, hac, hbc] using hcard

/-- Eisenstein at 2 proves irreducibility of the exact rational quintic. -/
lemma quintic_irreducible : Irreducible quintic := by
  let g : ℤ[X] := X ^ 5 - C 4 * X + C 2
  have hg : g.map (Int.castRingHom ℚ) = quintic := by norm_num [g, quintic, C_ofNat]
  have hdeg : g.natDegree = 5 := by
    rw [← Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) g, hg, quintic_natDegree]
  have hmonic : g.Monic := by
    rw [Monic, leadingCoeff, hdeg]
    norm_num [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  rw [← hg]
  apply AlgebraAndRepresentation.RingsAndFields.eisenstein_criterion g 2 Nat.prime_two
  · omega
  · rw [hmonic.leadingCoeff]
    norm_num
  · intro i hi
    rw [hdeg] at hi
    interval_cases i <;> norm_num [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  · norm_num [g, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  · exact hmonic.isPrimitive

/-- The complex root set has exactly five elements. -/
lemma quintic_card_rootSet_complex : Fintype.card (quintic.rootSet ℂ) = 5 := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map, quintic_natDegree]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr quintic_irreducible.separable)

/-- The quintic's Galois group is the full symmetric group on five symbols. -/
noncomputable def quintic_galEquiv : quintic.Gal ≃* Equiv.Perm (Fin 5) := by
  let : Fact ((quintic.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hp : quintic.natDegree.Prime := by rw [quintic_natDegree]; decide
  have hbij := Gal.galActionHom_bijective_of_prime_degree quintic_irreducible hp (by
    rw [quintic_card_rootSet_complex, quintic_card_rootSet_real])
  let rootsEquiv := (Fintype.equivFin (quintic.rootSet ℂ)).trans (finCongr quintic_card_rootSet_complex)
  exact (MulEquiv.ofBijective (Gal.galActionHom quintic ℂ) hbij).trans rootsEquiv.permCongrHom

/-- The exact quintic `X^5 - 4X + 2` is irreducible, has Galois group `S₅`, and is not solvable by radicals. -/
@[book_ref "ext3B-prop-quintic"]
theorem quintic_not_solvable_by_radicals :
    Irreducible quintic ∧ Nonempty (quintic.Gal ≃* Equiv.Perm (Fin 5)) ∧
      ¬ SolvableByRadicals quintic := by
  refine ⟨quintic_irreducible, ⟨quintic_galEquiv⟩, ?_⟩
  intro h
  let := solvableByRadicals_gal_isSolvable h
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := quintic_galEquiv.toMonoidHom) quintic_galEquiv.surjective)

/-- A point in the Euclidean plane, represented by its Cartesian coordinates. -/
abbrev StraightedgeCompassPoint := ℝ × ℝ

/-- Collinearity of three points, expressed by the vanishing of the direction determinant. -/
def straightedgeCompassOnLine (a b p : StraightedgeCompassPoint) : Prop :=
  (b.1 - a.1) * (p.2 - a.2) = (b.2 - a.2) * (p.1 - a.1)

/-- Membership in the circle with center `c` and radius the distance between `r` and `s`. -/
def straightedgeCompassOnCircle (c r s p : StraightedgeCompassPoint) : Prop :=
  (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 =
    (r.1 - s.1) ^ 2 + (r.2 - s.2) ^ 2

/-- The direction determinant of two lines represented by pairs of points. -/
def straightedgeCompassDirectionDet (a b c d : StraightedgeCompassPoint) : ℝ :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

/-- Extend the current coordinate field by the two coordinates of a newly constructed point. -/
noncomputable def straightedgeCompassFieldStep (F : IntermediateField ℚ ℝ)
    (p : StraightedgeCompassPoint) : IntermediateField ℚ ℝ :=
  (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)).restrictScalars ℚ

theorem straightedgeCompassFieldStep_mono (F : IntermediateField ℚ ℝ)
    (p : StraightedgeCompassPoint) : F ≤ straightedgeCompassFieldStep F p := by
  rw [straightedgeCompassFieldStep, IntermediateField.restrictScalars_adjoin_eq_sup]
  exact le_sup_left

theorem straightedgeCompassFieldStep_fst_mem (F : IntermediateField ℚ ℝ)
    (p : StraightedgeCompassPoint) : p.1 ∈ straightedgeCompassFieldStep F p := by
  simp only [straightedgeCompassFieldStep, IntermediateField.mem_restrictScalars]
  exact IntermediateField.subset_adjoin F ({p.1, p.2} : Set ℝ)
    (by simp : p.1 ∈ ({p.1, p.2} : Set ℝ))

theorem straightedgeCompassFieldStep_snd_mem (F : IntermediateField ℚ ℝ)
    (p : StraightedgeCompassPoint) : p.2 ∈ straightedgeCompassFieldStep F p := by
  simp only [straightedgeCompassFieldStep, IntermediateField.mem_restrictScalars]
  exact IntermediateField.subset_adjoin F ({p.1, p.2} : Set ℝ)
    (by simp : p.2 ∈ ({p.1, p.2} : Set ℝ))

/-- A finite construction state stores exactly the points already made and the field they generate. -/
structure StraightedgeCompassConfiguration where
  field : IntermediateField ℚ ℝ
  points : List StraightedgeCompassPoint
  coords_mem : ∀ p ∈ points, p.1 ∈ field ∧ p.2 ∈ field

/-- The initial configuration consists of the origin and the unit point on the x-axis. -/
noncomputable def straightedgeCompassInitial : StraightedgeCompassConfiguration where
  field := ⊥
  points := [(0, 0), (1, 0)]
  coords_mem := by
    intro p hp
    have hp' : p = (0, 0) ∨ p = (1, 0) := by simpa using hp
    rcases hp' with rfl | rfl <;> simp

/-- The standard upper-half-plane point at sixty degrees from the unit x-axis. -/
noncomputable def straightedgeCompassSixtyDegreePoint : StraightedgeCompassPoint :=
  (Real.cos (Real.pi / 3), Real.sin (Real.pi / 3))

/-- Append one point and enlarge the coordinate field by its two coordinates. -/
noncomputable def StraightedgeCompassConfiguration.addPoint (C : StraightedgeCompassConfiguration)
    (p : StraightedgeCompassPoint) : StraightedgeCompassConfiguration where
  field := straightedgeCompassFieldStep C.field p
  points := p :: C.points
  coords_mem := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨straightedgeCompassFieldStep_fst_mem C.field q,
        straightedgeCompassFieldStep_snd_mem C.field q⟩
    · exact ⟨straightedgeCompassFieldStep_mono C.field p (C.coords_mem q hq).1,
        straightedgeCompassFieldStep_mono C.field p (C.coords_mem q hq).2⟩

/-- A construction step uses only lines through distinct prior points and circles whose radii are
distances between distinct prior points (which need not include the center). The determinant guard
makes line-line intersections unique; proper line-circle intersections and intersections of circles
with different centers are finite, so every adjoined point is isolated. The excluded coincident-object
cases have no isolated intersections. -/
inductive StraightedgeCompassConstruction : StraightedgeCompassConfiguration → Prop where
  | initial : StraightedgeCompassConstruction straightedgeCompassInitial
  | lineLine {C : StraightedgeCompassConfiguration}
      (hC : StraightedgeCompassConstruction C)
      (a b c d p : StraightedgeCompassPoint)
      (ha : a ∈ C.points) (hb : b ∈ C.points)
      (hc : c ∈ C.points) (hd : d ∈ C.points)
      (hab : a ≠ b) (hcd : c ≠ d)
      (hdet : straightedgeCompassDirectionDet a b c d ≠ 0)
      (h₁ : straightedgeCompassOnLine a b p)
      (h₂ : straightedgeCompassOnLine c d p) :
      StraightedgeCompassConstruction (C.addPoint p)
  | lineCircle {C : StraightedgeCompassConfiguration}
      (hC : StraightedgeCompassConstruction C)
      (a b c r s p : StraightedgeCompassPoint)
      (ha : a ∈ C.points) (hb : b ∈ C.points)
      (hc : c ∈ C.points) (hr : r ∈ C.points) (hs : s ∈ C.points)
      (hab : a ≠ b) (hrs : r ≠ s)
      (hline : straightedgeCompassOnLine a b p)
      (hcircle : straightedgeCompassOnCircle c r s p) :
      StraightedgeCompassConstruction (C.addPoint p)
  | circleCircle {C : StraightedgeCompassConfiguration}
      (hC : StraightedgeCompassConstruction C)
      (c₁ r₁ s₁ c₂ r₂ s₂ p : StraightedgeCompassPoint)
      (hc₁ : c₁ ∈ C.points) (hr₁ : r₁ ∈ C.points) (hs₁ : s₁ ∈ C.points)
      (hc₂ : c₂ ∈ C.points) (hr₂ : r₂ ∈ C.points) (hs₂ : s₂ ∈ C.points)
      (hr₁s₁ : r₁ ≠ s₁) (hr₂s₂ : r₂ ≠ s₂) (hc₁c₂ : c₁ ≠ c₂)
      (h₁ : straightedgeCompassOnCircle c₁ r₁ s₁ p)
      (h₂ : straightedgeCompassOnCircle c₂ r₂ s₂ p) :
      StraightedgeCompassConstruction (C.addPoint p)

/-- A real is constructible when the point `(x,0)` occurs in a finite geometric construction. -/
def IsStraightedgeCompassConstructible (x : ℝ) : Prop :=
  ∃ C : StraightedgeCompassConfiguration,
    StraightedgeCompassConstruction C ∧ (x, 0) ∈ C.points

/-- A root of a monic polynomial of degree at most two generates a field of relative dimension at
most two. This is the algebraic step used below after deriving the polynomial from incidence. -/
theorem straightedgeCompassSimpleFinrank_le_two {F : Type*} [Field F] [Algebra F ℝ]
    {x : ℝ} {q : F[X]} (hq : q.Monic) (hdeg : q.natDegree ≤ 2)
    (hroot : Polynomial.aeval x q = 0) :
    Module.finrank F (IntermediateField.adjoin F ({x} : Set ℝ)) ≤ 2 := by
  have hx : IsIntegral F x := ⟨q, hq, hroot⟩
  rw [IntermediateField.adjoin.finrank hx]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F x hroot) hq.ne_zero).trans hdeg

/-- Intersecting a line and a proper circle adjoins at most one quadratic parameter. The second
coordinate is solved linearly from the incidence equation; the circle equation then supplies the
monic quadratic. -/
theorem straightedgeCompassLineCircle_adjoin_finrank_le_two
    (F : IntermediateField ℚ ℝ) {α β γ cx cy ρ : ℝ}
    (hα : α ∈ F) (hβ : β ∈ F) (hγ : γ ∈ F)
    (hcx : cx ∈ F) (hcy : cy ∈ F) (hρ : ρ ∈ F)
    {p : StraightedgeCompassPoint} (hnormal : α ≠ 0 ∨ β ≠ 0)
    (hline : α * p.1 + β * p.2 + γ = 0)
    (hcircle : (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 = ρ) :
    FiniteDimensional F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ∧
      Module.finrank F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ≤ 2 := by
  let αF : F := ⟨α, hα⟩
  let βF : F := ⟨β, hβ⟩
  let γF : F := ⟨γ, hγ⟩
  let cxF : F := ⟨cx, hcx⟩
  let cyF : F := ⟨cy, hcy⟩
  let ρF : F := ⟨ρ, hρ⟩
  by_cases hβ0 : β = 0
  · have hα0 : α ≠ 0 := by
      rcases hnormal with h | h
      · exact h
      · exact (h hβ0).elim
    have hline0 : α * p.1 + γ = 0 := by simpa [hβ0] using hline
    have hx : p.1 = -(γ / α) := by
      field_simp [hα0]
      nlinarith [hline0]
    let xF : F := -γF / αF
    have hxF : (xF : ℝ) = -(γ / α) := by
      change algebraMap F ℝ (-γF / αF) = -(γ / α)
      simp [γF, αF, _root_.map_div, _root_.map_neg]
      ring
    let q : F[X] := X ^ 2 + Polynomial.C (-cyF - cyF) * X +
      Polynomial.C (cyF ^ 2 - ρF + (xF - cxF) ^ 2)
    have hquad : (p.2 - cy) ^ 2 = ρ - (p.1 - cx) ^ 2 := by nlinarith [hcircle]
    have hpolyReal : p.2 ^ 2 + (-cy - cy) * p.2 +
        (cy ^ 2 - ρ + ((xF : ℝ) - cx) ^ 2) = 0 := by
      have hx' : p.1 = (xF : ℝ) := hx.trans hxF.symm
      rw [hx'] at hquad
      nlinarith [hquad]
    have hroot : Polynomial.aeval p.2 q = 0 := by
      simp [q, Polynomial.aeval_def, cxF, cyF, ρF]
      norm_num
      linear_combination hpolyReal
    have hqdata : Polynomial.IsMonicOfDegree q 2 := by
      change Polynomial.IsMonicOfDegree
        (X ^ 2 + Polynomial.C (-cyF - cyF) * X +
          Polynomial.C (cyF ^ 2 - ρF + (xF - cxF) ^ 2)) 2
      exact Polynomial.isMonicOfDegree_add_add_two (-cyF - cyF)
        (cyF ^ 2 - ρF + (xF - cxF) ^ 2)
    have htint : IsIntegral F p.2 := ⟨q, hqdata.monic, hroot⟩
    let T := IntermediateField.adjoin F ({p.2} : Set ℝ)
    have hTfinite : FiniteDimensional F T := IntermediateField.adjoin.finiteDimensional htint
    letI : FiniteDimensional F T := hTfinite
    have hTdim : Module.finrank F T ≤ 2 := by
      exact straightedgeCompassSimpleFinrank_le_two hqdata.monic hqdata.natDegree_eq.le hroot
    have hpxT : p.1 ∈ T := by
      have hx' : p.1 = (xF : ℝ) := hx.trans hxF.symm
      rw [hx']
      simpa using IntermediateField.algebraMap_mem T xF
    have hpyT : p.2 ∈ T := IntermediateField.mem_adjoin_simple_self F p.2
    have hsub : IntermediateField.adjoin F ({p.1, p.2} : Set ℝ) ≤ T := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hpxT
      · exact hpyT
    have hpxInt : IsIntegral F p.1 := IntermediateField.isIntegral_iff.mp
      (IsIntegral.of_finite F (⟨p.1, hpxT⟩ : T))
    have hpyInt : IsIntegral F p.2 := IntermediateField.isIntegral_iff.mp
      (IsIntegral.of_finite F (⟨p.2, hpyT⟩ : T))
    refine ⟨IntermediateField.finiteDimensional_adjoin_pair hpxInt hpyInt, ?_⟩
    exact (IntermediateField.finrank_le_of_le_right hsub).trans hTdim
  · let D : F := αF ^ 2 + βF ^ 2
    let L : F := -(βF ^ 2 * cxF) - βF ^ 2 * cxF +
      αF * (γF + βF * cyF) + αF * (γF + βF * cyF)
    let K : F := βF ^ 2 * cxF ^ 2 + (γF + βF * cyF) ^ 2 - βF ^ 2 * ρF
    have hDpos : 0 < (D : ℝ) := by
      dsimp [D, αF, βF]
      exact add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_ne_zero hβ0)
    have hDreal : (D : ℝ) ≠ 0 := hDpos.ne'
    have hD : D ≠ 0 := by
      intro h
      apply hDreal
      simpa using congrArg (fun z : F => (z : ℝ)) h
    have hy : β * (p.2 - cy) = -(α * p.1 + γ + β * cy) := by nlinarith [hline]
    have hySq : β ^ 2 * (p.2 - cy) ^ 2 = (α * p.1 + γ + β * cy) ^ 2 := by
      calc
        β ^ 2 * (p.2 - cy) ^ 2 = (β * (p.2 - cy)) ^ 2 := by ring
        _ = (-(α * p.1 + γ + β * cy)) ^ 2 := by rw [hy]
        _ = (α * p.1 + γ + β * cy) ^ 2 := by ring
    have hquad : β ^ 2 * (p.1 - cx) ^ 2 + (α * p.1 + γ + β * cy) ^ 2 = β ^ 2 * ρ := by
      calc
        _ = β ^ 2 * ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) := by rw [← hySq]; ring
        _ = β ^ 2 * ρ := by rw [hcircle]
    have hExpanded : (α ^ 2 + β ^ 2) * p.1 ^ 2 +
        (-2 * β ^ 2 * cx + 2 * α * (γ + β * cy)) * p.1 +
        (β ^ 2 * cx ^ 2 + (γ + β * cy) ^ 2 - β ^ 2 * ρ) = 0 := by
      nlinarith [hquad]
    have hDval : (D : ℝ) = α ^ 2 + β ^ 2 := by simp [D, αF, βF]
    have hLval : (L : ℝ) = -(β ^ 2 * cx) - β ^ 2 * cx +
        α * (γ + β * cy) + α * (γ + β * cy) := by
      simp [L, αF, βF, γF, cxF, cyF]
    have hKval : (K : ℝ) = β ^ 2 * cx ^ 2 + (γ + β * cy) ^ 2 - β ^ 2 * ρ := by
      simp [K, βF, γF, cxF, cyF, ρF]
    have hExpandedF : (D : ℝ) * p.1 ^ 2 + (L : ℝ) * p.1 + (K : ℝ) = 0 := by
      rw [hDval, hLval, hKval]
      linear_combination hExpanded
    let q : F[X] := X ^ 2 + Polynomial.C (L / D) * X + Polynomial.C (K / D)
    have hpolyRealDiv : p.1 ^ 2 + ((L : ℝ) / (D : ℝ)) * p.1 +
        ((K : ℝ) / (D : ℝ)) = 0 := by
      calc
        _ = ((D : ℝ) * p.1 ^ 2 + (L : ℝ) * p.1 + (K : ℝ)) / (D : ℝ) := by
          field_simp [hDreal]
        _ = 0 := by rw [hExpandedF]; simp [hDreal]
    have hpolyReal : p.1 ^ 2 + ((L / D : F) : ℝ) * p.1 + ((K / D : F) : ℝ) = 0 := by
      convert hpolyRealDiv using 1 <;> simp
    have hroot : Polynomial.aeval p.1 q = 0 := by
      simpa [q, Polynomial.aeval_def] using hpolyReal
    have hqdata : Polynomial.IsMonicOfDegree q 2 := by
      change Polynomial.IsMonicOfDegree
        (X ^ 2 + Polynomial.C (L / D) * X + Polynomial.C (K / D)) 2
      exact Polynomial.isMonicOfDegree_add_add_two (L / D) (K / D)
    have htint : IsIntegral F p.1 := ⟨q, hqdata.monic, hroot⟩
    let T := IntermediateField.adjoin F ({p.1} : Set ℝ)
    have hTfinite : FiniteDimensional F T := IntermediateField.adjoin.finiteDimensional htint
    letI : FiniteDimensional F T := hTfinite
    have hTdim : Module.finrank F T ≤ 2 := by
      exact straightedgeCompassSimpleFinrank_le_two hqdata.monic hqdata.natDegree_eq.le hroot
    have hyDiv : p.2 = -((α * p.1 + γ) / β) := by
      have hm : β * p.2 = -(α * p.1 + γ) := by nlinarith [hline]
      calc
        p.2 = (β * p.2) / β := by field_simp [hβ0]
        _ = -((α * p.1 + γ) / β) := by rw [hm]; ring
    have hαT : α ∈ T := by simpa [αF] using IntermediateField.algebraMap_mem T αF
    have hβT : β ∈ T := by simpa [βF] using IntermediateField.algebraMap_mem T βF
    have hγT : γ ∈ T := by simpa [γF] using IntermediateField.algebraMap_mem T γF
    have hp1T : p.1 ∈ T := IntermediateField.mem_adjoin_simple_self F p.1
    have hpyT : p.2 ∈ T := by
      rw [hyDiv]
      have hmem : (-(α * p.1 + γ)) / β ∈ T :=
        T.div_mem (T.neg_mem (T.add_mem (T.mul_mem hαT hp1T) hγT)) hβT
      have hEq : (-(α * p.1 + γ)) / β = -((α * p.1 + γ) / β) := by ring
      rw [← hEq]
      exact hmem
    have hsub : IntermediateField.adjoin F ({p.1, p.2} : Set ℝ) ≤ T := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hp1T
      · exact hpyT
    have hp1Int : IsIntegral F p.1 := IntermediateField.isIntegral_iff.mp
      (IsIntegral.of_finite F (⟨p.1, hp1T⟩ : T))
    have hp2Int : IsIntegral F p.2 := IntermediateField.isIntegral_iff.mp
      (IsIntegral.of_finite F (⟨p.2, hpyT⟩ : T))
    refine ⟨IntermediateField.finiteDimensional_adjoin_pair hp1Int hp2Int, ?_⟩
    exact (IntermediateField.finrank_le_of_le_right hsub).trans hTdim

/-- The intersection of two lines with nonzero direction determinant has coordinates in the field
generated by their endpoints. -/
theorem straightedgeCompassLineLine_coords_mem (F : IntermediateField ℚ ℝ)
    {a b c d p : StraightedgeCompassPoint}
    (ha₁ : a.1 ∈ F) (ha₂ : a.2 ∈ F) (hb₁ : b.1 ∈ F) (hb₂ : b.2 ∈ F)
    (hc₁ : c.1 ∈ F) (hc₂ : c.2 ∈ F) (hd₁ : d.1 ∈ F) (hd₂ : d.2 ∈ F)
    (hdet : straightedgeCompassDirectionDet a b c d ≠ 0)
    (h₁ : straightedgeCompassOnLine a b p) (h₂ : straightedgeCompassOnLine c d p) :
    p.1 ∈ F ∧ p.2 ∈ F := by
  let A₁ := a.2 - b.2
  let B₁ := b.1 - a.1
  let C₁ := b.2 * a.1 - b.1 * a.2
  let A₂ := c.2 - d.2
  let B₂ := d.1 - c.1
  let C₂ := d.2 * c.1 - d.1 * c.2
  let D := A₁ * B₂ - A₂ * B₁
  let Nx := B₁ * C₂ - B₂ * C₁
  let Ny := A₂ * C₁ - A₁ * C₂
  have hA₁ : A₁ ∈ F := F.sub_mem ha₂ hb₂
  have hB₁ : B₁ ∈ F := F.sub_mem hb₁ ha₁
  have hC₁ : C₁ ∈ F := F.sub_mem (F.mul_mem hb₂ ha₁) (F.mul_mem hb₁ ha₂)
  have hA₂ : A₂ ∈ F := F.sub_mem hc₂ hd₂
  have hB₂ : B₂ ∈ F := F.sub_mem hd₁ hc₁
  have hC₂ : C₂ ∈ F := F.sub_mem (F.mul_mem hd₂ hc₁) (F.mul_mem hd₁ hc₂)
  have hDmem : D ∈ F := F.sub_mem (F.mul_mem hA₁ hB₂) (F.mul_mem hA₂ hB₁)
  have hNxmem : Nx ∈ F := F.sub_mem (F.mul_mem hB₁ hC₂) (F.mul_mem hB₂ hC₁)
  have hNymem : Ny ∈ F := F.sub_mem (F.mul_mem hA₂ hC₁) (F.mul_mem hA₁ hC₂)
  have hD_eq : D = straightedgeCompassDirectionDet a b c d := by
    dsimp [D, A₁, B₁, A₂, B₂, straightedgeCompassDirectionDet]
    ring
  have hDne : D ≠ 0 := by rw [hD_eq]; exact hdet
  have hline₁ : A₁ * p.1 + B₁ * p.2 + C₁ = 0 := by
    dsimp [A₁, B₁, C₁, straightedgeCompassOnLine] at h₁ ⊢
    linear_combination h₁
  have hline₂ : A₂ * p.1 + B₂ * p.2 + C₂ = 0 := by
    dsimp [A₂, B₂, C₂, straightedgeCompassOnLine] at h₂ ⊢
    linear_combination h₂
  have hrelX : D * p.1 - Nx = 0 := by
    dsimp [D, Nx]
    linear_combination B₂ * hline₁ - B₁ * hline₂
  have hrelY : D * p.2 - Ny = 0 := by
    dsimp [D, Ny]
    linear_combination A₁ * hline₂ - A₂ * hline₁
  have hx : p.1 = Nx / D := by
    field_simp [hDne]
    nlinarith [hrelX]
  have hy : p.2 = Ny / D := by
    field_simp [hDne]
    nlinarith [hrelY]
  exact ⟨by rw [hx]; exact F.div_mem hNxmem hDmem,
    by rw [hy]; exact F.div_mem hNymem hDmem⟩

/-- A geometric line-circle incidence has degree at most two over the field of its defining points. -/
theorem straightedgeCompassLineCircle_incidence_finrank_le_two
    (F : IntermediateField ℚ ℝ) {a b c r s p : StraightedgeCompassPoint}
    (ha : a.1 ∈ F ∧ a.2 ∈ F) (hb : b.1 ∈ F ∧ b.2 ∈ F)
    (hc : c.1 ∈ F ∧ c.2 ∈ F) (hr : r.1 ∈ F ∧ r.2 ∈ F)
    (hs : s.1 ∈ F ∧ s.2 ∈ F) (hab : a ≠ b)
    (hline : straightedgeCompassOnLine a b p)
    (hcircle : straightedgeCompassOnCircle c r s p) :
    FiniteDimensional F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ∧
      Module.finrank F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ≤ 2 := by
  let α := b.2 - a.2
  let β := a.1 - b.1
  let γ := (b.1 - a.1) * a.2 - (b.2 - a.2) * a.1
  let ρ := (r.1 - s.1) ^ 2 + (r.2 - s.2) ^ 2
  have hα : α ∈ F := F.sub_mem hb.2 ha.2
  have hβ : β ∈ F := F.sub_mem ha.1 hb.1
  have hγ : γ ∈ F := by
    dsimp [γ]
    exact F.sub_mem (F.mul_mem (F.sub_mem hb.1 ha.1) ha.2)
      (F.mul_mem (F.sub_mem hb.2 ha.2) ha.1)
  have hcx : c.1 ∈ F := hc.1
  have hcy : c.2 ∈ F := hc.2
  have hρ : ρ ∈ F := by
    dsimp [ρ]
    have hrx : r.1 - s.1 ∈ F := F.sub_mem hr.1 hs.1
    have hry : r.2 - s.2 ∈ F := F.sub_mem hr.2 hs.2
    have hrx2 : (r.1 - s.1) ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hrx hrx
    have hry2 : (r.2 - s.2) ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hry hry
    exact F.add_mem hrx2 hry2
  have hnormal : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨hα0, hβ0⟩
    apply hab
    apply Prod.ext
    · dsimp [β] at hβ0
      linarith
    · dsimp [α] at hα0
      linarith
  have hlinear : α * p.1 + β * p.2 + γ = 0 := by
    dsimp [α, β, γ, straightedgeCompassOnLine] at *
    nlinarith [hline]
  have hcircle' : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = ρ := by
    simpa [straightedgeCompassOnCircle, ρ] using hcircle
  exact straightedgeCompassLineCircle_adjoin_finrank_le_two F hα hβ hγ hcx hcy hρ
    hnormal hlinear hcircle'

/-- Distinct-center circle intersections reduce to a line-circle intersection by subtracting the
circle equations, so their coordinates also have relative degree at most two. -/
theorem straightedgeCompassCircleCircle_incidence_finrank_le_two
    (F : IntermediateField ℚ ℝ) {c₁ r₁ s₁ c₂ r₂ s₂ p : StraightedgeCompassPoint}
    (hc₁ : c₁.1 ∈ F ∧ c₁.2 ∈ F) (hr₁ : r₁.1 ∈ F ∧ r₁.2 ∈ F)
    (hs₁ : s₁.1 ∈ F ∧ s₁.2 ∈ F) (hc₂ : c₂.1 ∈ F ∧ c₂.2 ∈ F)
    (hr₂ : r₂.1 ∈ F ∧ r₂.2 ∈ F) (hs₂ : s₂.1 ∈ F ∧ s₂.2 ∈ F)
    (hc₁c₂ : c₁ ≠ c₂)
    (h₁ : straightedgeCompassOnCircle c₁ r₁ s₁ p)
    (h₂ : straightedgeCompassOnCircle c₂ r₂ s₂ p) :
    FiniteDimensional F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ∧
      Module.finrank F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ≤ 2 := by
  let ρ₁ := (r₁.1 - s₁.1) ^ 2 + (r₁.2 - s₁.2) ^ 2
  let ρ₂ := (r₂.1 - s₂.1) ^ 2 + (r₂.2 - s₂.2) ^ 2
  let α := 2 * (c₂.1 - c₁.1)
  let β := 2 * (c₂.2 - c₁.2)
  let γ := (c₁.1 ^ 2 + c₁.2 ^ 2 - ρ₁) - (c₂.1 ^ 2 + c₂.2 ^ 2) + ρ₂
  have hρ₁ : ρ₁ ∈ F := by
    dsimp [ρ₁]
    have hx : r₁.1 - s₁.1 ∈ F := F.sub_mem hr₁.1 hs₁.1
    have hy : r₁.2 - s₁.2 ∈ F := F.sub_mem hr₁.2 hs₁.2
    have hx2 : (r₁.1 - s₁.1) ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hx hx
    have hy2 : (r₁.2 - s₁.2) ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hy hy
    exact F.add_mem hx2 hy2
  have hρ₂ : ρ₂ ∈ F := by
    dsimp [ρ₂]
    have hx : r₂.1 - s₂.1 ∈ F := F.sub_mem hr₂.1 hs₂.1
    have hy : r₂.2 - s₂.2 ∈ F := F.sub_mem hr₂.2 hs₂.2
    have hx2 : (r₂.1 - s₂.1) ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hx hx
    have hy2 : (r₂.2 - s₂.2) ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hy hy
    exact F.add_mem hx2 hy2
  have hα : α ∈ F := F.mul_mem (by norm_num : (2 : ℝ) ∈ F) (F.sub_mem hc₂.1 hc₁.1)
  have hβ : β ∈ F := F.mul_mem (by norm_num : (2 : ℝ) ∈ F) (F.sub_mem hc₂.2 hc₁.2)
  have hγ : γ ∈ F := by
    dsimp [γ]
    have hc₁x2 : c₁.1 ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hc₁.1 hc₁.1
    have hc₁y2 : c₁.2 ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hc₁.2 hc₁.2
    have hc₂x2 : c₂.1 ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hc₂.1 hc₂.1
    have hc₂y2 : c₂.2 ^ 2 ∈ F := by
      simpa only [pow_two] using F.mul_mem hc₂.2 hc₂.2
    have hc₁norm : c₁.1 ^ 2 + c₁.2 ^ 2 ∈ F := F.add_mem hc₁x2 hc₁y2
    have hc₂norm : c₂.1 ^ 2 + c₂.2 ^ 2 ∈ F := F.add_mem hc₂x2 hc₂y2
    have hγprefix : c₁.1 ^ 2 + c₁.2 ^ 2 - ρ₁ - (c₂.1 ^ 2 + c₂.2 ^ 2) ∈ F :=
      F.sub_mem (F.sub_mem hc₁norm hρ₁) hc₂norm
    exact F.add_mem hγprefix hρ₂
  have hnormal : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨hα0, hβ0⟩
    apply hc₁c₂
    apply Prod.ext <;> dsimp [α, β] at * <;> nlinarith [hα0, hβ0]
  have hline : α * p.1 + β * p.2 + γ = 0 := by
    dsimp [α, β, γ, ρ₁, ρ₂, straightedgeCompassOnCircle] at *
    nlinarith [h₁, h₂]
  have hcircle : (p.1 - c₁.1) ^ 2 + (p.2 - c₁.2) ^ 2 = ρ₁ := by
    simpa [straightedgeCompassOnCircle, ρ₁] using h₁
  exact straightedgeCompassLineCircle_adjoin_finrank_le_two F hα hβ hγ hc₁.1 hc₁.2 hρ₁
    hnormal hline hcircle

/-- Nonparallel line intersections lie in the existing field, so their coordinate adjunction is
the trivial extension. -/
theorem straightedgeCompassLineLine_incidence_finiteDimensional
    (F : IntermediateField ℚ ℝ) {a b c d p : StraightedgeCompassPoint}
    (ha₁ : a.1 ∈ F) (ha₂ : a.2 ∈ F) (hb₁ : b.1 ∈ F) (hb₂ : b.2 ∈ F)
    (hc₁ : c.1 ∈ F) (hc₂ : c.2 ∈ F) (hd₁ : d.1 ∈ F) (hd₂ : d.2 ∈ F)
    (hdet : straightedgeCompassDirectionDet a b c d ≠ 0)
    (h₁ : straightedgeCompassOnLine a b p) (h₂ : straightedgeCompassOnLine c d p) :
    FiniteDimensional F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ∧
      Module.finrank F (IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)) ≤ 2 := by
  have hp := straightedgeCompassLineLine_coords_mem F ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hd₁ hd₂
    hdet h₁ h₂
  let T := IntermediateField.adjoin F ({p.1, p.2} : Set ℝ)
  have hpxbot : p.1 ∈ (⊥ : IntermediateField F ℝ) := by
    let xF : F := ⟨p.1, hp.1⟩
    simpa [xF] using IntermediateField.algebraMap_mem (⊥ : IntermediateField F ℝ) xF
  have hpybot : p.2 ∈ (⊥ : IntermediateField F ℝ) := by
    let yF : F := ⟨p.2, hp.2⟩
    simpa [yF] using IntermediateField.algebraMap_mem (⊥ : IntermediateField F ℝ) yF
  have hTle : T ≤ (⊥ : IntermediateField F ℝ) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hpxbot
    · exact hpybot
  have hTeq : T = ⊥ := le_antisymm hTle bot_le
  constructor
  · change FiniteDimensional F T
    rw [hTeq]
    infer_instance
  · change Module.finrank F T ≤ 2
    rw [hTeq, IntermediateField.finrank_bot]
    norm_num

/-- Enlarging a finite construction field by one admissible intersection multiplies its degree by
one or two, preserving the power-of-two form. -/
theorem straightedgeCompassAddPoint_finrank_pow_two
    (C : StraightedgeCompassConfiguration) (p : StraightedgeCompassPoint)
    (hCfinite : FiniteDimensional ℚ C.field)
    (hCpow : ∃ n, Module.finrank ℚ C.field = 2 ^ n)
    (hstep : FiniteDimensional C.field
        (IntermediateField.adjoin C.field ({p.1, p.2} : Set ℝ)) ∧
      Module.finrank C.field (IntermediateField.adjoin C.field ({p.1, p.2} : Set ℝ)) ≤ 2) :
    FiniteDimensional ℚ (C.addPoint p).field ∧
      ∃ n, Module.finrank ℚ (C.addPoint p).field = 2 ^ n := by
  let T := IntermediateField.adjoin C.field ({p.1, p.2} : Set ℝ)
  letI : FiniteDimensional ℚ C.field := hCfinite
  letI : FiniteDimensional C.field T := hstep.1
  letI : FiniteDimensional ℚ T := FiniteDimensional.trans ℚ C.field T
  have hdegreepos : 0 < Module.finrank C.field T := Module.finrank_pos
  have hdegree_le : Module.finrank C.field T ≤ 2 := hstep.2
  have hdegree_cases : Module.finrank C.field T = 1 ∨ Module.finrank C.field T = 2 := by
    omega
  have hmul : Module.finrank ℚ C.field * Module.finrank C.field T = Module.finrank ℚ T :=
    Module.finrank_mul_finrank ℚ C.field T
  change FiniteDimensional ℚ T ∧ ∃ n, Module.finrank ℚ T = 2 ^ n
  refine ⟨inferInstance, ?_⟩
  rcases hCpow with ⟨n, hn⟩
  rcases hdegree_cases with hdegree1 | hdegree2
  · refine ⟨n, ?_⟩
    calc
      Module.finrank ℚ T = Module.finrank ℚ C.field * Module.finrank C.field T := hmul.symm
      _ = 2 ^ n := by rw [hn, hdegree1]; simp
  · refine ⟨n + 1, ?_⟩
    calc
      Module.finrank ℚ T = Module.finrank ℚ C.field * Module.finrank C.field T := hmul.symm
      _ = 2 ^ n * 2 := by rw [hn, hdegree2]
      _ = 2 ^ (n + 1) := by rw [pow_succ]

/-- Every finite construction configuration has a finite coordinate field whose degree over `ℚ` is
 a power of two. -/
theorem straightedgeCompassConstruction_field_finrank_pow_two
    {C : StraightedgeCompassConfiguration} (hC : StraightedgeCompassConstruction C) :
    FiniteDimensional ℚ C.field ∧ ∃ n, Module.finrank ℚ C.field = 2 ^ n := by
  induction hC with
  | initial =>
    constructor
    · change FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℝ)
      infer_instance
    · refine ⟨0, ?_⟩
      change Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) = 1
      exact IntermediateField.finrank_bot
  | lineLine hC a b c d p ha hb hc hd hab hcd hdet h₁ h₂ ih =>
    rename_i Cstep
    have hstep := straightedgeCompassLineLine_incidence_finiteDimensional Cstep.field
      (Cstep.coords_mem a ha).1 (Cstep.coords_mem a ha).2
      (Cstep.coords_mem b hb).1 (Cstep.coords_mem b hb).2
      (Cstep.coords_mem c hc).1 (Cstep.coords_mem c hc).2
      (Cstep.coords_mem d hd).1 (Cstep.coords_mem d hd).2 hdet h₁ h₂
    exact straightedgeCompassAddPoint_finrank_pow_two Cstep p ih.1 ih.2 hstep
  | lineCircle hC a b c r s p ha hb hc hr hs hab hrs hline hcircle ih =>
    rename_i Cstep
    have hstep := straightedgeCompassLineCircle_incidence_finrank_le_two Cstep.field
      (Cstep.coords_mem a ha) (Cstep.coords_mem b hb) (Cstep.coords_mem c hc)
      (Cstep.coords_mem r hr) (Cstep.coords_mem s hs) hab hline hcircle
    exact straightedgeCompassAddPoint_finrank_pow_two Cstep p ih.1 ih.2 hstep
  | circleCircle hC c₁ r₁ s₁ c₂ r₂ s₂ p hc₁ hr₁ hs₁ hc₂ hr₂ hs₂ hr₁s₁ hr₂s₂ hc₁c₂ h₁ h₂ ih =>
    rename_i Cstep
    have hstep := straightedgeCompassCircleCircle_incidence_finrank_le_two Cstep.field
      (Cstep.coords_mem c₁ hc₁) (Cstep.coords_mem r₁ hr₁) (Cstep.coords_mem s₁ hs₁)
      (Cstep.coords_mem c₂ hc₂) (Cstep.coords_mem r₂ hr₂) (Cstep.coords_mem s₂ hs₂) hc₁c₂ h₁ h₂
    exact straightedgeCompassAddPoint_finrank_pow_two Cstep p ih.1 ih.2 hstep

/-- Every element of a construction field has degree a power of two, by divisibility of
intermediate-field degrees. -/
theorem straightedgeCompassFieldElement_finrank_pow_two
    (F : IntermediateField ℚ ℝ) (hfinite : FiniteDimensional ℚ F)
    (hpow : ∃ n, Module.finrank ℚ F = 2 ^ n) {x : ℝ} (hx : x ∈ F) :
    ∃ n, Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set ℝ)) = 2 ^ n := by
  have hsub : IntermediateField.adjoin ℚ ({x} : Set ℝ) ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hx
  have hdvd := IntermediateField.finrank_dvd_of_le_right hsub
  rcases hpow with ⟨n, hn⟩
  rw [hn] at hdvd
  obtain ⟨k, _, hdegree⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hdegree⟩

private theorem three_ne_two_pow {n : ℕ} (h : 3 = 2 ^ n) : False := by
  by_cases hn : n = 0
  · simp [hn] at h
  · have hdiv : 2 ∣ 2 ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      refine ⟨2 ^ m, ?_⟩
      rw [pow_succ]
      ring
    rw [← h] at hdiv
    norm_num at hdiv

private noncomputable def straightedgeCompassCubePolynomialInt : Polynomial ℤ := X ^ 3 - C 2

private noncomputable def straightedgeCompassCubePolynomial : Polynomial ℚ :=
  straightedgeCompassCubePolynomialInt.map (Int.castRingHom ℚ)

private theorem straightedgeCompassCubePolynomialInt_irreducible_map :
    Irreducible straightedgeCompassCubePolynomial := by
  let f : Polynomial ℤ := straightedgeCompassCubePolynomialInt
  have hmonic : f.Monic := by
    exact Polynomial.monic_X_pow_sub_C 2 (by norm_num : 3 ≠ 0)
  have hdegree : f.natDegree = 3 := by
    simpa [f, straightedgeCompassCubePolynomialInt] using
      (Polynomial.natDegree_X_pow_sub_C (n := 3) (r := (2 : ℤ)))
  have hlead : ¬ (2 : ℤ) ∣ f.leadingCoeff := by
    rw [hmonic]
    norm_num
  have hcoeff : ∀ i, i < f.natDegree → (2 : ℤ) ∣ f.coeff i := by
    intro i hi
    rw [hdegree] at hi
    interval_cases i <;> norm_num [f, straightedgeCompassCubePolynomialInt]
  have hconst : ¬ (2 : ℤ) ^ 2 ∣ f.coeff 0 := by
    norm_num [f, straightedgeCompassCubePolynomialInt]
  have hirr := AlgebraAndRepresentation.RingsAndFields.eisenstein_criterion f 2
    Nat.prime_two (by rw [hdegree]; norm_num) hlead hcoeff hconst hmonic.isPrimitive
  simpa [straightedgeCompassCubePolynomial, straightedgeCompassCubePolynomialInt, f] using hirr

private theorem straightedgeCompassCubePolynomial_monic :
    straightedgeCompassCubePolynomial.Monic := by
  exact (Polynomial.monic_X_pow_sub_C 2 (by norm_num : 3 ≠ 0)).map
    (Int.castRingHom ℚ)

private theorem straightedgeCompassCubePolynomial_natDegree :
    straightedgeCompassCubePolynomial.natDegree = 3 := by
  change (straightedgeCompassCubePolynomialInt.map (Int.castRingHom ℚ)).natDegree = 3
  rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℚ) (by
    have hmonic : straightedgeCompassCubePolynomialInt.Monic :=
      Polynomial.monic_X_pow_sub_C 2 (by norm_num : 3 ≠ 0)
    rw [hmonic]
    norm_num)]
  simpa [straightedgeCompassCubePolynomialInt] using
    (Polynomial.natDegree_X_pow_sub_C (n := 3) (r := (2 : ℤ)))

private theorem straightedgeCompassCubePolynomial_root {x : ℝ} (hx : x ^ 3 = 2) :
    Polynomial.aeval x straightedgeCompassCubePolynomial = 0 := by
  have hEval : Polynomial.aeval x straightedgeCompassCubePolynomial = x ^ 3 - 2 := by
    simp [straightedgeCompassCubePolynomial, straightedgeCompassCubePolynomialInt,
      Polynomial.aeval_def, Polynomial.eval_map]
  rw [hEval]
  nlinarith [hx]

private theorem straightedgeCompassCubeRoot_adjoin_finrank_eq_three {x : ℝ}
    (hx : x ^ 3 = 2) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set ℝ)) = 3 := by
  have hroot := straightedgeCompassCubePolynomial_root hx
  have hxint : IsIntegral ℚ x :=
    ⟨straightedgeCompassCubePolynomial, straightedgeCompassCubePolynomial_monic, hroot⟩
  have hmin : minpoly ℚ x = straightedgeCompassCubePolynomial :=
    (minpoly.eq_of_irreducible_of_monic straightedgeCompassCubePolynomialInt_irreducible_map
      hroot straightedgeCompassCubePolynomial_monic).symm
  rw [IntermediateField.adjoin.finrank hxint, hmin]
  exact straightedgeCompassCubePolynomial_natDegree

private noncomputable def straightedgeCompassTrisectPolynomialInt : Polynomial ℤ :=
  X ^ 3 - (C 3 * X + C 1)

private noncomputable def straightedgeCompassTrisectPolynomial : Polynomial ℚ :=
  straightedgeCompassTrisectPolynomialInt.map (Int.castRingHom ℚ)

private theorem straightedgeCompassTrisectPolynomialInt_monic :
    straightedgeCompassTrisectPolynomialInt.Monic := by
  apply Polynomial.monic_X_pow_sub
  have hlinear : (C (3 : ℤ) * X + C (1 : ℤ)).degree ≤ 1 := by
    calc
      (C (3 : ℤ) * X + C (1 : ℤ)).degree ≤
          max (C (3 : ℤ) * X).degree (C (1 : ℤ)).degree := Polynomial.degree_add_le _ _
      _ ≤ 1 := max_le (Polynomial.degree_C_mul_X_le _)
        (Polynomial.degree_C_le.trans (by norm_num))
  exact lt_of_le_of_lt hlinear (by norm_num)

private theorem straightedgeCompassTrisectPolynomialInt_natDegree :
    straightedgeCompassTrisectPolynomialInt.natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [straightedgeCompassTrisectPolynomialInt, Polynomial.degree_sub_eq_left_of_degree_lt]
  · simp
  · calc
      (C (3 : ℤ) * X + C (1 : ℤ)).degree ≤ 1 := by
        calc
          _ ≤ max (C (3 : ℤ) * X).degree (C (1 : ℤ)).degree := Polynomial.degree_add_le _ _
          _ ≤ 1 := max_le (Polynomial.degree_C_mul_X_le _)
            (Polynomial.degree_C_le.trans (by norm_num))
      _ < (X ^ 3 : Polynomial ℤ).degree := by norm_num

private theorem straightedgeCompassTrisectPolynomialInt_irreducible_map :
    Irreducible straightedgeCompassTrisectPolynomial := by
  have hdegree : straightedgeCompassTrisectPolynomial.natDegree = 3 := by
    change (straightedgeCompassTrisectPolynomialInt.map (Int.castRingHom ℚ)).natDegree = 3
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℚ) (by
      rw [straightedgeCompassTrisectPolynomialInt_monic]
      norm_num)]
    exact straightedgeCompassTrisectPolynomialInt_natDegree
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hdegree]
    norm_num
  · intro r hr
    have hrootInt : Polynomial.aeval r straightedgeCompassTrisectPolynomialInt = 0 := by
      simpa [straightedgeCompassTrisectPolynomial, Polynomial.aeval_def, Polynomial.eval_map]
        using hr
    obtain ⟨z, hrz, hzdvd⟩ := exists_integer_of_is_root_of_monic
      straightedgeCompassTrisectPolynomialInt_monic hrootInt
    have hzdiv : z ∣ (-1 : ℤ) := by
      simpa [straightedgeCompassTrisectPolynomialInt] using hzdvd
    have hzunit : IsUnit z := isUnit_of_dvd_unit hzdiv (by norm_num)
    have hzsq : z ^ 2 = 1 := Int.isUnit_sq hzunit
    have hrootQ : r ^ 3 - 3 * r - 1 = 0 := by
      have hrootQ' : r ^ 3 - (3 * r + 1) = 0 := by
        simpa [Polynomial.aeval_def, straightedgeCompassTrisectPolynomialInt] using hrootInt
      nlinarith [hrootQ']
    have hrootZQ' : (algebraMap ℤ ℚ z) ^ 3 - 3 * (algebraMap ℤ ℚ z) - 1 = 0 := by
      rw [← hrz]
      exact hrootQ
    have hrootZQ : (z : ℚ) ^ 3 - 3 * (z : ℚ) - 1 = 0 := by
      simpa using hrootZQ'
    have hrootZ : z ^ 3 - 3 * z - 1 = 0 := by
      exact_mod_cast hrootZQ
    have hfactor : (z - 1) * (z + 1) = 0 := by
      nlinarith [hzsq]
    rcases mul_eq_zero.mp hfactor with h | h
    · have hz : z = 1 := by linarith
      subst z
      norm_num at hrootZ
    · have hz : z = -1 := by linarith
      subst z
      norm_num at hrootZ

private theorem straightedgeCompassTrisectPolynomial_monic :
    straightedgeCompassTrisectPolynomial.Monic :=
  straightedgeCompassTrisectPolynomialInt_monic.map (Int.castRingHom ℚ)

private theorem straightedgeCompassTrisectPolynomial_natDegree :
    straightedgeCompassTrisectPolynomial.natDegree = 3 := by
  change (straightedgeCompassTrisectPolynomialInt.map (Int.castRingHom ℚ)).natDegree = 3
  rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℚ) (by
    rw [straightedgeCompassTrisectPolynomialInt_monic]
    norm_num)]
  exact straightedgeCompassTrisectPolynomialInt_natDegree

private theorem straightedgeCompassTrisectCubic_root :
    (2 * Real.cos (Real.pi / 9)) ^ 3 -
      3 * (2 * Real.cos (Real.pi / 9)) - 1 = 0 := by
  let θ : ℝ := Real.pi / 9
  have htriple : 4 * Real.cos θ ^ 3 - 3 * Real.cos θ = 1 / 2 := by
    calc
      4 * Real.cos θ ^ 3 - 3 * Real.cos θ = Real.cos (3 * θ) :=
        (Real.cos_three_mul θ).symm
      _ = Real.cos (Real.pi / 3) := by rw [show 3 * θ = Real.pi / 3 by dsimp [θ]; ring]
      _ = 1 / 2 := Real.cos_pi_div_three
  have htriple' : 4 * Real.cos (Real.pi / 9) ^ 3 - 3 * Real.cos (Real.pi / 9) = 1 / 2 := by
    simpa [θ] using htriple
  nlinarith [htriple']

private theorem straightedgeCompassTrisectPolynomial_root :
    Polynomial.aeval (2 * Real.cos (Real.pi / 9)) straightedgeCompassTrisectPolynomial = 0 := by
  have hEval : Polynomial.aeval (2 * Real.cos (Real.pi / 9))
      straightedgeCompassTrisectPolynomial =
      (2 * Real.cos (Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (Real.pi / 9)) - 1 := by
    simp [straightedgeCompassTrisectPolynomial, straightedgeCompassTrisectPolynomialInt,
      Polynomial.aeval_def]
    ring
  rw [hEval]
  nlinarith [straightedgeCompassTrisectCubic_root]

private theorem straightedgeCompassTrisectRoot_adjoin_finrank_eq_three :
    Module.finrank ℚ (IntermediateField.adjoin ℚ
      ({2 * Real.cos (Real.pi / 9)} : Set ℝ)) = 3 := by
  have hroot := straightedgeCompassTrisectPolynomial_root
  have hxint : IsIntegral ℚ (2 * Real.cos (Real.pi / 9)) :=
    ⟨straightedgeCompassTrisectPolynomial, straightedgeCompassTrisectPolynomial_monic, hroot⟩
  have hmin : minpoly ℚ (2 * Real.cos (Real.pi / 9)) = straightedgeCompassTrisectPolynomial :=
    (minpoly.eq_of_irreducible_of_monic straightedgeCompassTrisectPolynomialInt_irreducible_map
      hroot straightedgeCompassTrisectPolynomial_monic).symm
  rw [IntermediateField.adjoin.finrank hxint, hmin]
  exact straightedgeCompassTrisectPolynomial_natDegree

/-- A finite construction retains both seed points. -/
theorem straightedgeCompassConstruction_initial_points_mem
    {C : StraightedgeCompassConfiguration} (hC : StraightedgeCompassConstruction C) :
    ((0 : ℝ), 0) ∈ C.points ∧ ((1 : ℝ), 0) ∈ C.points := by
  induction hC with
  | initial => simp [straightedgeCompassInitial]
  | lineLine hC a b c d p ha hb hc hd hab hcd hdet h₁ h₂ ih =>
    exact ⟨List.mem_cons_of_mem p ih.1, List.mem_cons_of_mem p ih.2⟩
  | lineCircle hC a b c r s p ha hb hc hr hs hab hrs hline hcircle ih =>
    exact ⟨List.mem_cons_of_mem p ih.1, List.mem_cons_of_mem p ih.2⟩
  | circleCircle hC c₁ r₁ s₁ c₂ r₂ s₂ p hc₁ hr₁ hs₁ hc₂ hr₂ hs₂ hr₁s₁ hr₂s₂ hc₁c₂ h₁ h₂ ih =>
    exact ⟨List.mem_cons_of_mem p ih.1, List.mem_cons_of_mem p ih.2⟩

/-- The standard sixty-degree point is the upper intersection of the two unit circles centered at
the seed points, so the initial configuration with this input adjoined is constructible. -/
theorem straightedgeCompass_construct_sixty_degree_input :
    0 < straightedgeCompassSixtyDegreePoint.2 ∧
      StraightedgeCompassConstruction
        (straightedgeCompassInitial.addPoint straightedgeCompassSixtyDegreePoint) := by
  let O : StraightedgeCompassPoint := (0, 0)
  let I : StraightedgeCompassPoint := (1, 0)
  let P : StraightedgeCompassPoint := straightedgeCompassSixtyDegreePoint
  have hO : O ∈ straightedgeCompassInitial.points := by simp [O, straightedgeCompassInitial]
  have hI : I ∈ straightedgeCompassInitial.points := by simp [I, straightedgeCompassInitial]
  have hOI : O ≠ I := by norm_num [O, I]
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hOcircle : straightedgeCompassOnCircle O O I P := by
    dsimp [straightedgeCompassOnCircle, P, O, I, straightedgeCompassSixtyDegreePoint]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 3), hcos]
  have hIcircle : straightedgeCompassOnCircle I O I P := by
    dsimp [straightedgeCompassOnCircle, P, O, I, straightedgeCompassSixtyDegreePoint]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 3), hcos]
  refine ⟨?_, ?_⟩
  · change 0 < Real.sin (Real.pi / 3)
    rw [Real.sin_pi_div_three]
    positivity
  · exact StraightedgeCompassConstruction.circleCircle
      (C := straightedgeCompassInitial) StraightedgeCompassConstruction.initial
      O O I I O I P hO hO hI hI hO hI hOI hOI hOI hOcircle hIcircle

/-- Intersect a constructed positive ray with the unit circle. The result is the forward
intersection `(v.1, v.2)`; the circle radius is the seed segment from the origin to `(1,0)`. -/
theorem straightedgeCompass_construct_unit_ray_point
    {C : StraightedgeCompassConfiguration} (hC : StraightedgeCompassConstruction C)
    {q v : StraightedgeCompassPoint} (hq : q ∈ C.points) (t : ℝ) (ht : 0 < t)
    (hqray : q = (t * v.1, t * v.2)) (hunit : v.1 ^ 2 + v.2 ^ 2 = 1) :
    ∃ Cnew, StraightedgeCompassConstruction Cnew ∧ v ∈ Cnew.points := by
  let O : StraightedgeCompassPoint := (0, 0)
  let I : StraightedgeCompassPoint := (1, 0)
  have hseed := straightedgeCompassConstruction_initial_points_mem hC
  have hO : O ∈ C.points := by simpa [O] using hseed.1
  have hI : I ∈ C.points := by simpa [I] using hseed.2
  have hOI : O ≠ I := by norm_num [O, I]
  have hOq : O ≠ q := by
    intro heq
    rw [hqray] at heq
    have hx : (0 : ℝ) = t * v.1 := by simpa [O] using congrArg Prod.fst heq
    have hy : (0 : ℝ) = t * v.2 := by simpa [O] using congrArg Prod.snd heq
    have htne : t ≠ 0 := ne_of_gt ht
    have hv₁ : v.1 = 0 := (mul_eq_zero.mp hx.symm).resolve_left htne
    have hv₂ : v.2 = 0 := (mul_eq_zero.mp hy.symm).resolve_left htne
    nlinarith [hunit]
  have hline : straightedgeCompassOnLine O q v := by
    rw [hqray]
    dsimp [straightedgeCompassOnLine, O]
    ring
  have hcircle : straightedgeCompassOnCircle O O I v := by
    norm_num [straightedgeCompassOnCircle, O, I]
    nlinarith [hunit]
  refine ⟨C.addPoint v, ?_, ?_⟩
  · exact StraightedgeCompassConstruction.lineCircle hC O q O O I v
      hO hq hO hO hI hOq hOI hline hcircle
  · simp [StraightedgeCompassConfiguration.addPoint]

/-- The degree of every straightedge-and-compass constructible real is a power of two. -/
@[book_ref "ext3B-thm-constructible-degree"]
theorem straightedgeCompass_constructible_degree {x : ℝ}
    (hx : IsStraightedgeCompassConstructible x) :
    ∃ n, Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set ℝ)) = 2 ^ n := by
  rcases hx with ⟨C, hC, hpoint⟩
  have hfield := straightedgeCompassConstruction_field_finrank_pow_two hC
  have hxfield : x ∈ C.field := by
    simpa using (C.coords_mem (x, 0) hpoint).1
  exact straightedgeCompassFieldElement_finrank_pow_two C.field hfield.1 hfield.2 hxfield

/-- A constructed side length whose cube has twice the unit cube volume. -/
def IsStraightedgeCompassDoublingCube : Prop :=
  ∃ x : ℝ, 0 < x ∧ IsStraightedgeCompassConstructible x ∧ x ^ 3 = 2

/-- A construction retains the standard sixty-degree input and contains a forward point on its
one-third-angle ray. -/
def IsStraightedgeCompassTrisectSixtyDegree : Prop :=
  ∃ C : StraightedgeCompassConfiguration, StraightedgeCompassConstruction C ∧
    straightedgeCompassSixtyDegreePoint ∈ C.points ∧
      ∃ q : StraightedgeCompassPoint, q ∈ C.points ∧
        ∃ t : ℝ, 0 < t ∧ q = (t * Real.cos (Real.pi / 9), t * Real.sin (Real.pi / 9))

/-- The side length required to double the unit cube has cubic degree, which is not a power of
two, so it cannot occur in a straightedge-and-compass construction. -/
theorem straightedgeCompass_cube_doubling_impossible :
    ¬ IsStraightedgeCompassDoublingCube := by
  rintro ⟨x, hxpos, hxconstructible, hxcube⟩
  have hdegree := straightedgeCompassCubeRoot_adjoin_finrank_eq_three hxcube
  rcases straightedgeCompass_constructible_degree hxconstructible with ⟨n, hn⟩
  exact three_ne_two_pow (hdegree.symm.trans hn)

/-- A construction containing the standard sixty-degree input and a trisected ray at twenty degrees
also contains `(cos (π/9), sin (π/9))`; doubling its first coordinate has irreducible cubic degree three. -/
theorem straightedgeCompass_sixty_degree_trisection_impossible :
    ¬ IsStraightedgeCompassTrisectSixtyDegree := by
  rintro ⟨C, hC, hsixty, q, hq, t, ht, hqray⟩
  let θ : ℝ := Real.pi / 9
  let v : StraightedgeCompassPoint := (Real.cos θ, Real.sin θ)
  have hqray' : q = (t * v.1, t * v.2) := by
    simpa [v, θ] using hqray
  have hvunit : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    dsimp [v, θ]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 9)]
  obtain ⟨Cnew, hCnew, hv⟩ :=
    straightedgeCompass_construct_unit_ray_point hC hq t ht hqray' hvunit
  have hfield := straightedgeCompassConstruction_field_finrank_pow_two hCnew
  have hcos : Real.cos θ ∈ Cnew.field := by
    simpa [v] using (Cnew.coords_mem v hv).1
  have hdoubleCos : 2 * Real.cos θ ∈ Cnew.field := by
    exact Cnew.field.mul_mem (by norm_num) hcos
  have hpow := straightedgeCompassFieldElement_finrank_pow_two Cnew.field hfield.1 hfield.2
    hdoubleCos
  rcases hpow with ⟨n, hn⟩
  have hdegree := straightedgeCompassTrisectRoot_adjoin_finrank_eq_three
  exact three_ne_two_pow (hdegree.symm.trans hn)

/-- Doubling the cube and trisecting the sixty-degree angle are both impossible by
straightedge and compass. -/
@[book_ref "ext3B-cor-impossible"]
theorem straightedgeCompass_classical_impossibilities :
    ¬ IsStraightedgeCompassDoublingCube ∧ ¬ IsStraightedgeCompassTrisectSixtyDegree := by
  exact ⟨straightedgeCompass_cube_doubling_impossible,
    straightedgeCompass_sixty_degree_trisection_impossible⟩

end AlgebraAndRepresentation.GroupTheory
