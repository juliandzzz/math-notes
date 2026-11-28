module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.NoetherianRingsAndNakayama

@[book_ref "ag-c3-def-noetherian"]
theorem noetherianModule_iff_submodules_fg {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsNoetherian R M ↔ ∀ P : Submodule R M, P.FG :=
  isNoetherian_def

@[book_ref "ag-c3-def-noetherian"]
theorem noetherianRing_iff_ideals_fg (R : Type*) [Semiring R] :
    IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG :=
  isNoetherianRing_iff_ideal_fg R

@[book_ref "ag-c3-ex-first-noetherian"]
theorem field_isNoetherianRing (K : Type*) [Field K] : IsNoetherianRing K :=
  inferInstance

@[book_ref "ag-c3-ex-first-noetherian"]
theorem principalIdealRing_isNoetherianRing (R : Type*) [CommRing R] [IsPrincipalIdealRing R] :
    IsNoetherianRing R := inferInstance

@[book_ref "ag-c3-ex-first-noetherian"]
theorem integers_isNoetherianRing : IsNoetherianRing ℤ := inferInstance

@[book_ref "ag-c3-thm-acc"]
theorem noetherian_iff_ascending_chain_stabilizes {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] :
    IsNoetherian R M ↔ ∀ C : ℕ →o Submodule R M, ∃ n, ∀ m, n ≤ m → C n = C m :=
  (@monotone_stabilizes_iff_noetherian R M _ _ _).symm

@[book_ref "ag-c3-thm-acc"]
theorem noetherianRing_iff_ascending_chain_stabilizes (R : Type*) [Semiring R] :
    IsNoetherianRing R ↔
      ∀ C : ℕ →o Ideal R, ∃ n, ∀ m, n ≤ m → C n = C m := by
  simpa only [isNoetherianRing_iff] using
    (noetherian_iff_ascending_chain_stabilizes (R := R) (M := R))

@[book_ref "ag-c3-lem-finite-module"]
theorem finite_module_over_noetherian_isNoetherian (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] [Module.Finite R M] : IsNoetherian R M :=
  inferInstance

@[book_ref "ag-c3-thm-hilbert"]
theorem polynomialRing_isNoetherian (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (Polynomial R) :=
  Polynomial.isNoetherianRing

@[book_ref "ag-c3-ex-hilbert-concrete"]
theorem two_not_mem_span_X_over_int :
    (Polynomial.C (2 : ℤ) : Polynomial ℤ) ∉ Ideal.span ({Polynomial.X} : Set (Polynomial ℤ)) := by
  intro h
  have hm : (Polynomial.evalRingHom (0 : ℤ)) (Polynomial.C (2 : ℤ)) ∈
      Ideal.map (Polynomial.evalRingHom (0 : ℤ)) (Ideal.span ({Polynomial.X} : Set (Polynomial ℤ))) :=
    Ideal.mem_map_of_mem _ h
  rw [Ideal.map_span] at hm
  simp at hm

@[book_ref "ag-c3-ex-hilbert-concrete"]
theorem ideal_two_X_strictly_contains_span_X :
    Ideal.span ({Polynomial.C (2 : ℤ), Polynomial.X} : Set (Polynomial ℤ)) ≠
      Ideal.span ({Polynomial.X} : Set (Polynomial ℤ)) := by
  intro h
  have htwo : (Polynomial.C (2 : ℤ) : Polynomial ℤ) ∈
      Ideal.span ({Polynomial.C (2 : ℤ), Polynomial.X} : Set (Polynomial ℤ)) :=
    Ideal.subset_span (by simp)
  rw [h] at htwo
  exact two_not_mem_span_X_over_int htwo

@[book_ref "ag-c3-thm-noeth-permanence"]
theorem noetherian_quotient_module {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) [IsNoetherian R M] : IsNoetherian R (M ⧸ N) :=
  inferInstance

@[book_ref "ag-c3-thm-noeth-permanence"]
theorem noetherian_quotient_ring (R : Type*) [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (R ⧸ I) :=
  inferInstance

@[book_ref "ag-c3-thm-noeth-permanence"]
theorem noetherian_localization_ring (R : Type*) [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) : IsNoetherianRing (Localization S) :=
  inferInstance

@[book_ref "ag-c3-def-jacobson"]
theorem jacobson_radical_as_intersection (R : Type*) [CommRing R] [Nontrivial R] :
    Ring.jacobson R = sInf {I : Ideal R | I.IsMaximal} :=
  Ring.jacobson_eq_sInf_isMaximal R

@[book_ref "ag-c3-thm-nakayama"]
theorem nakayama_eq_bot {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) (hI : I ≤ Ring.jacobson R)
    (hM : I • (⊤ : Submodule R M) = ⊤) : (⊤ : Submodule R M) = ⊥ := by
  have hI' : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
    simpa only [Ideal.jacobson_bot] using hI
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I ⊤ Module.Finite.fg_top hM.ge hI'

@[book_ref "ag-c3-thm-nakayama"]
theorem nakayama_eq_top_of_sup_smul_eq_top {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R)
    (hI : I ≤ Ring.jacobson R) (N : Submodule R M)
    (h : N ⊔ I • (⊤ : Submodule R M) = ⊤) : N = ⊤ := by
  have hI' : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
    simpa only [Ideal.jacobson_bot] using hI
  have hle : (⊤ : Submodule R M) ≤ N ⊔ I • (⊤ : Submodule R M) := by rw [h]
  have htop : (⊤ : Submodule R M) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hI' hle
  exact top_le_iff.mp htop

@[book_ref "ag-c3-cor-local-nakayama"]
theorem nakayama_local_eq_bot {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤) :
    (⊤ : Submodule R M) = ⊥ := by
  exact nakayama_eq_bot (R := R) (M := M) (I := IsLocalRing.maximalIdeal R)
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal R]) hM

@[book_ref "ag-c3-cor-local-nakayama"]
theorem nakayama_local_eq_top_of_sup_smul_eq_top {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M)
    (h : N ⊔ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤) : N = ⊤ := by
  exact nakayama_eq_top_of_sup_smul_eq_top (R := R) (M := M) (I := IsLocalRing.maximalIdeal R)
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal R]) N h

@[book_ref "ag-c3-exer-acc"]
theorem acc_iff_every_submodule_fg {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    (∀ C : ℕ →o Submodule R M, ∃ n, ∀ m, n ≤ m → C n = C m) ↔
      ∀ P : Submodule R M, P.FG := by
  rw [← noetherian_iff_ascending_chain_stabilizes, isNoetherian_def]

@[book_ref "ag-c3-exer-hilbert-many"]
theorem finite_variable_polynomial_ring_isNoetherian (R : Type*) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) : IsNoetherianRing (MvPolynomial (Fin n) R) :=
  inferInstance

@[book_ref "ag-c3-rem-jacobson-essential"]
theorem two_not_mem_jacobson_int : (2 : ℤ) ∉ Ring.jacobson ℤ := by
  intro htwo
  let m : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hm : m.IsMaximal := by
    change (Ideal.span {(3 : ℤ)}).IsMaximal
    exact @Int.ideal_span_isMaximal_of_prime 3 ⟨by norm_num⟩
  have htwo' : (2 : ℤ) ∈ sInf {I : Ideal ℤ | I.IsMaximal} := by
    simpa only [Ring.jacobson_eq_sInf_isMaximal] using htwo
  have hmem : (2 : ℤ) ∈ m := (Ideal.mem_sInf.mp htwo') hm
  have hdiv : (3 : ℤ) ∣ (2 : ℤ) := Ideal.mem_span_singleton.mp hmem
  norm_num at hdiv

@[book_ref "ag-c3-rem-jacobson-essential"]
theorem ideal_two_not_le_jacobson_int :
    ¬ (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≤ Ring.jacobson ℤ := by
  intro hI
  apply two_not_mem_jacobson_int
  exact hI (Ideal.subset_span (by simp))

@[book_ref "ag-c3-rem-jacobson-essential"]
theorem two_smul_top_zmod_three :
    (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ZMod 3)) = ⊤ := by
  apply top_unique
  intro x _
  have h4 : (4 : ZMod 3) = 1 :=
    (ZMod.natCast_eq_natCast_iff' 4 1 3).2 (by norm_num)
  have h2 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by
    calc
      (2 : ZMod 3) * (2 : ZMod 3) = (4 : ZMod 3) := by norm_num
      _ = 1 := h4
  have h2Int : ((2 : ℤ) : ZMod 3) * ((2 : ℤ) : ZMod 3) = 1 := by
    simpa only [Int.cast_ofNat] using h2
  have hx : (x : ZMod 3) = (2 : ℤ) • ((2 : ℤ) • x) := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 3) 2, ← Int.cast_smul_eq_zsmul (ZMod 3) 2]
    simp only [smul_eq_mul]
    rw [← mul_assoc, h2Int, one_mul]
  rw [hx]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) (by simp)

@[book_ref "ag-c3-rem-jacobson-essential"]
theorem zmod_three_as_integer_module_is_nonzero :
    (⊤ : Submodule ℤ (ZMod 3)) ≠ ⊥ := by
  exact top_ne_bot

@[book_ref "ag-c3-rem-jacobson-essential"]
theorem zmod_three_is_finitely_generated_over_int : Module.Finite ℤ (ZMod 3) :=
  inferInstance

@[book_ref "ag-c3-rem-jacobson-essential"]
theorem nakayama_jacobson_hypothesis_is_essential :
    (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ZMod 3)) = ⊤ ∧
      (⊤ : Submodule ℤ (ZMod 3)) ≠ ⊥ ∧
      ¬ (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≤ Ring.jacobson ℤ := by
  exact ⟨two_smul_top_zmod_three, zmod_three_as_integer_module_is_nonzero,
    ideal_two_not_le_jacobson_int⟩

end AlgebraicGeometryAndNumberTheory.NoetherianRingsAndNakayama
