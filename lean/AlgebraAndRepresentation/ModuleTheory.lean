module

public import Mathlib
public meta import WebMeta
public import AlgebraAndRepresentation.RingsAndFields
public import AlgebraAndRepresentation.ModulesAndVectorSpaces



@[expose] public section

namespace AlgebraAndRepresentation.ModuleTheory

universe u v w

open scoped BigOperators
open scoped DirectSum

/-- For any ring and any map from the indexing set to a module, the free module of finitely supported functions has the stated universal property. -/
@[book_ref "ext3C-thm-free-universal"]
theorem free_universal_property {R : Type u} [Ring R] {S : Type v}
    {M : Type w} [AddCommGroup M] [Module R M] (φ : S → M) :
    ∃! F : (S →₀ R) →ₗ[R] M,
      (∀ f : S →₀ R, f = f.sum fun s r => Finsupp.single s r) ∧
      (∀ s, F (Finsupp.single s 1) = φ s) ∧
      (∀ f : S →₀ R, F f = f.sum fun s r => r • φ s) := by
  refine ⟨Finsupp.linearCombination R φ, ?_, ?_⟩
  · constructor
    · intro f
      exact (Finsupp.sum_single f).symm
    constructor
    · intro s
      simp
    · intro f
      simp [Finsupp.linearCombination_apply]
  · intro F hF
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext
    intro r
    change F (Finsupp.single s r) =
      Finsupp.linearCombination R φ (Finsupp.single s r)
    calc
      F (Finsupp.single s r) = F (r • Finsupp.single s 1) := by simp
      _ = r • φ s := by rw [map_smul, hF.2.1 s]
      _ = Finsupp.linearCombination R φ (Finsupp.single s r) := by simp

/-- The rank of a free module is the cardinality of a basis. -/
@[book_ref "ext3C-def-rank"]
noncomputable def freeRank {R : Type u} [CommRing R] [Nontrivial R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] : Cardinal :=
  Module.rank R M

/-- For a finitely generated free module, the basis cardinality is the least cardinality of a finite generating set. -/
@[book_ref "ext3C-def-rank"]
theorem finrank_is_minimal_generator_cardinality {R : Type u} [CommRing R] [Nontrivial R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    (∀ s : Finset M, Submodule.span R (s : Set M) = ⊤ → Module.finrank R M ≤ s.card) ∧
      (∃ s : Finset M, Submodule.span R (s : Set M) = ⊤ ∧
        s.card = Module.finrank R M) := by
  constructor
  · intro s hs
    rw [← finrank_top R M, ← hs]
    simpa [Set.finrank] using finrank_span_finset_le_card (R := R) s
  · classical
    let b := Module.Free.chooseBasis R M
    let s : Finset M := Finset.univ.image b
    refine ⟨s, ?_, ?_⟩
    · have hs : (s : Set M) = Set.range b := by
        ext x
        simp [s]
      rw [hs]
      exact b.span_eq
    · change (Finset.univ.image b).card = Module.finrank R M
      rw [Finset.card_image_of_injective _ b.injective]
      exact (Module.finrank_eq_card_chooseBasisIndex R M).symm

/-- Finite free modules over a nontrivial commutative ring have invariant basis number. -/
@[book_ref "ext3C-thm-rank"]
theorem fin_rank_eq_of_equiv {R : Type u} [CommRing R] [Nontrivial R] {m n : ℕ}
    (e : (Fin m → R) ≃ₗ[R] (Fin n → R)) : m = n := by
  have h := e.finrank_eq
  simpa only [Module.finrank_fin_fun] using h

/-- Projectivity is equivalent to splitting every surjection onto the module and being a direct summand of a free module. -/
@[book_ref "ext3C-thm-projective"]
theorem projective_characterization {R : Type u} [CommRing R]
    {P : Type v} [AddCommGroup P] [Module R P] :
    Module.Projective R P ↔
      (∀ {B : Type (max u v)} [AddCommGroup B] [Module R B] (q : B →ₗ[R] P),
        Function.Surjective q → ∃ s : P →ₗ[R] B, q.comp s = LinearMap.id) ∧
      (∃ i : P →ₗ[R] (P →₀ R), ∃ r : (P →₀ R) →ₗ[R] P,
        r.comp i = LinearMap.id) := by
  constructor
  · intro hP
    constructor
    · intro B _ _ q hq
      exact Module.projective_lifting_property (R := R) (P := P) (h := hP) q LinearMap.id hq
    · obtain ⟨i, hi⟩ := hP.out
      refine ⟨i, Finsupp.linearCombination R id, ?_⟩
      ext p
      exact hi p
  · rintro ⟨hsections, _⟩
    apply Module.Projective.of_lifting_property''
    intro f hf
    exact hsections f hf

/-- Over a field every subspace has a complement, and every surjective linear map has a section. -/
@[book_ref "ext3C-cor-field-splits"]
theorem field_short_exact_sequences_split (K : Type u) [Field K]
    {V : Type v} [AddCommGroup V] [Module K V] :
    (∀ U : Submodule K V, ∃ W : Submodule K V, IsCompl U W) ∧
    (∀ {B : Type w} [AddCommGroup B] [Module K B] (q : B →ₗ[K] V),
      Function.Surjective q → ∃ s : V →ₗ[K] B, q.comp s = LinearMap.id) := by
  constructor
  · intro U
    exact Submodule.exists_isCompl U
  · intro B _ _ q hq
    have hP : Module.Projective K V :=
      Module.Projective.of_basis (Module.Basis.ofVectorSpace K V)
    exact Module.projective_lifting_property (R := K) (P := V) (h := hP) q LinearMap.id hq

/-- The doubling map and reduction modulo two form the canonical short exact sequence over `ℤ`. -/
def intDouble : ℤ →ₗ[ℤ] ℤ where
  toFun z := 2 * z
  map_add' x y := by ring
  map_smul' r x := by
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

def intModTwo : ℤ →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The standard short exact sequence over `ℤ` does not split, and its image `2ℤ` has no complement. -/
@[book_ref "ext3C-cor-z-splits"]
theorem integer_short_exact_sequence_does_not_split :
    Function.Injective intDouble ∧ Function.Surjective intModTwo ∧
      LinearMap.range intDouble = LinearMap.ker intModTwo ∧
      (¬ ∃ s : ZMod 2 →ₗ[ℤ] ℤ, intModTwo.comp s = LinearMap.id) ∧
      (¬ ∃ C : Submodule ℤ ℤ, IsCompl (Submodule.span ℤ ({(2 : ℤ)} : Set ℤ)) C) := by
  have hinj : Function.Injective intDouble := by
    intro x y h
    dsimp [intDouble] at h
    omega
  have hsurj : Function.Surjective intModTwo := by
    simpa [intModTwo] using (ZMod.intCast_surjective : Function.Surjective (fun z : ℤ => (z : ZMod 2)))
  have hexact : LinearMap.range intDouble = LinearMap.ker intModTwo := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change ((2 * x : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) 2).2 ⟨x, by ring⟩
    · intro hz
      have hdiv : (2 : ℤ) ∣ z := by
        change (z : ZMod 2) = 0 at hz
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 hz
      rcases hdiv with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      dsimp [intDouble]
      omega
  have hnotsection : ¬ ∃ s : ZMod 2 →ₗ[ℤ] ℤ, intModTwo.comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    have hkill : (2 : ℤ) • s 1 = 0 := by
      calc
        (2 : ℤ) • s 1 = s ((2 : ℤ) • (1 : ZMod 2)) := by rw [map_smul]
        _ = s 0 := by rw [AlgebraAndRepresentation.ModulesAndVectorSpaces.zmod_two_scalar]
        _ = 0 := map_zero s
    have hz : s 1 = 0 := by
      change 2 * s 1 = 0 at hkill
      omega
    have hsection := congrArg (fun f : ZMod 2 →ₗ[ℤ] ZMod 2 => f 1) hs
    rw [LinearMap.comp_apply, LinearMap.id_apply, hz] at hsection
    simp [intModTwo] at hsection
  exact ⟨hinj, hsurj, hexact, hnotsection,
    AlgebraAndRepresentation.ModulesAndVectorSpaces.even_integers_not_a_direct_summand⟩

/-- Mathlib's PID structure theorem in elementary-divisor form, retained untagged because the chapter states the invariant-factor form and its uniqueness. -/
theorem pid_elementary_divisor_decomposition {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (ι : Type u) (_ : Fintype ι) (p : ι → R)
      (_ : ∀ i, Irreducible <| p i) (e : ι → ℕ),
      Nonempty <| M ≃ₗ[R] (Fin n →₀ R) × ⨁ i : ι, R ⧸ R ∙ p i ^ e i :=
  Module.equiv_free_prod_directSum (R := R) (M := M)

/-- Mathlib's finite abelian group theorem gives existence of a primary cyclic decomposition; uniqueness of the summands is not asserted here. -/
theorem finite_abelian_group_primary_decomposition {A : Type u} [AddCommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ)
      (_ : ∀ i, Nat.Prime <| p i) (e : ι → ℕ),
      Nonempty <| A ≃+ ⨁ i : ι, ZMod (p i ^ e i) :=
  AddCommGroup.equiv_directSum_zmod_of_finite A

end AlgebraAndRepresentation.ModuleTheory
