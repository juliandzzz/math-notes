module

public import Mathlib
public import Mathlib.NumberTheory.Ostrowski
public import FLT.DedekindDomain.Completion.BaseChange
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.ValuationsAndLocalFields

universe u

open scoped WithZero

/-- A real-valued absolute value satisfying the ultrametric inequality. -/
@[book_ref "ant6-def-absolute-value"]
structure NonarchimedeanAbsoluteValue (K : Type*) [Field K] extends AbsoluteValue K ℝ where
  ultrametric : ∀ x y : K, toAbsoluteValue (x + y) ≤ max (toAbsoluteValue x) (toAbsoluteValue y)

/-- The completion of a field with respect to a real absolute value, using Mathlib's canonical
uniform-space completion (equivalent to the Cauchy-sequence quotient for this metrizable topology). -/
@[book_ref "ant6-def-completion"]
abbrev absoluteValueCompletion {K : Type*} [Field K] (abv : AbsoluteValue K ℝ) :=
  AbsoluteValue.Completion abv

theorem absoluteValueCompletion_complete {K : Type*} [Field K] (abv : AbsoluteValue K ℝ) :
    CompleteSpace (absoluteValueCompletion abv) := by
  infer_instance

theorem absoluteValueCompletion_dense {K : Type*} [Field K] (abv : AbsoluteValue K ℝ) :
    DenseRange (fun x : K => (x : absoluteValueCompletion abv)) := by
  exact (UniformSpace.Completion.denseRange_coe (α := WithAbs abv)).comp
    (WithAbs.toAbs_surjective abv).denseRange
    (UniformSpace.Completion.continuous_coe (α := WithAbs abv))

/-- The power criterion for equivalence of two absolute values. -/
@[book_ref "ant6-def-absolute-value"]
def AbsoluteValuesEquivalent {K : Type*} [Field K] (abv₁ abv₂ : AbsoluteValue K ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x : K, abv₂ x = abv₁ x ^ s

/-- An integer-valued valuation on the nonzero elements of a field. -/
@[book_ref "ant6-def-absolute-value"]
structure IntegerValuation (K : Type*) [Field K] where
  toFun : Kˣ → ℤ
  map_mul : ∀ x y : Kˣ, toFun (x * y) = toFun x + toFun y
  add_le_min : ∀ (x y : Kˣ) (hxy : (x : K) + (y : K) ≠ 0),
    toFun (Units.mk0 ((x : K) + (y : K)) hxy) ≥ min (toFun x) (toFun y)

/-- A discrete valuation is normalized when its value group is all of `ℤ`. -/
@[book_ref "ant6-def-absolute-value"]
def IntegerValuation.IsNormalized {K : Type*} [Field K] (v : IntegerValuation K) : Prop :=
  Function.Surjective v.toFun

/-- The rational `p`-adic absolute value, using Mathlib's real-valued normalization. -/
@[book_ref "ant6-def-padic"]
noncomputable abbrev rationalPadicAbsoluteValue (p : ℕ) [Fact p.Prime] : AbsoluteValue ℚ ℝ :=
  Rat.AbsoluteValue.padic p

/-- The `p`-adic absolute value is the power of `p` given by the negative valuation. -/
@[book_ref "ant6-def-padic"]
theorem rationalPadicAbsoluteValue_formula (p : ℕ) [Fact p.Prime] (q : ℚ) :
  rationalPadicAbsoluteValue p q =
      (if q = 0 then (0 : ℝ) else (p : ℝ) ^ (-padicValRat p q)) := by
  by_cases hq : q = 0
  · simp [rationalPadicAbsoluteValue, hq, Rat.AbsoluteValue.padic]
  · simp [rationalPadicAbsoluteValue, Rat.AbsoluteValue.padic, padicNorm, hq]

local instance factTwoPrime : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance factThreePrime : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance factFivePrime : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The valuations and absolute values of `12/35` at 2 and 5. -/
@[book_ref "ant6-ex-q-valuations"]
theorem valuations_of_twelve_over_thirty_five :
    padicValRat 2 (12 / 35 : ℚ) = 2 ∧ padicValRat 5 (12 / 35 : ℚ) = -1 ∧
      Rat.AbsoluteValue.padic 2 (12 / 35 : ℚ) = (1 / 4 : ℝ) ∧
      Rat.AbsoluteValue.padic 5 (12 / 35 : ℚ) = 5 := by
  have h12_2 : padicValRat 2 (12 : ℚ) = 2 := by
    change padicValRat 2 ((12 : ℕ) : ℚ) = 2
    rw [padicValRat.of_nat]
    norm_cast
    calc
      padicValNat 2 12 = padicValNat 2 (2 ^ 2 * 3) := by norm_num
      _ = padicValNat 2 (2 ^ 2) + padicValNat 2 3 :=
        padicValNat.mul (by norm_num) (by norm_num)
      _ = 2 := by
        rw [padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 3)]
  have h35_2 : padicValRat 2 (35 : ℚ) = 0 := by
    change padicValRat 2 ((35 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    norm_cast
    calc
      padicValNat 2 35 = padicValNat 2 (5 * 7) := by norm_num
      _ = padicValNat 2 5 + padicValNat 2 7 :=
        padicValNat.mul (by norm_num) (by norm_num)
      _ = 0 := by simp [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 5),
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 7)]
  have h12_5 : padicValRat 5 (12 : ℚ) = 0 := by
    change padicValRat 5 ((12 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    norm_cast
    calc
      padicValNat 5 12 = padicValNat 5 (3 * 4) := by norm_num
      _ = padicValNat 5 3 + padicValNat 5 4 :=
        padicValNat.mul (by norm_num) (by norm_num)
      _ = 0 := by simp [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (5 : ℕ) ∣ 3),
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (5 : ℕ) ∣ 4)]
  have h35_5 : padicValRat 5 (35 : ℚ) = 1 := by
    change padicValRat 5 ((35 : ℕ) : ℚ) = 1
    rw [padicValRat.of_nat]
    norm_cast
    calc
      padicValNat 5 35 = padicValNat 5 (5 * 7) := by norm_num
      _ = padicValNat 5 5 + padicValNat 5 7 :=
        padicValNat.mul (by norm_num) (by norm_num)
      _ = 1 := by simp [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (5 : ℕ) ∣ 7)]
  have hval2 : padicValRat 2 (12 / 35 : ℚ) = 2 := by
    rw [padicValRat.div (by norm_num) (by norm_num), h12_2, h35_2]
    norm_num
  have hval5 : padicValRat 5 (12 / 35 : ℚ) = -1 := by
    rw [padicValRat.div (by norm_num) (by norm_num), h12_5, h35_5]
    norm_num
  refine ⟨hval2, hval5, ?_, ?_⟩
  · rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by norm_num), hval2]
    norm_num
  · rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by norm_num), hval5]
    norm_num

/-- The displayed 2-adic ultrametric equality for `3 + 4`. -/
@[book_ref "ant6-ex-q-valuations"]
theorem twoAdic_ultrametric_three_four :
    Rat.AbsoluteValue.padic 2 (3 + 4 : ℚ) = 1 ∧
      Rat.AbsoluteValue.padic 2 (3 + 4 : ℚ) =
        max (Rat.AbsoluteValue.padic 2 (3 : ℚ)) (Rat.AbsoluteValue.padic 2 (4 : ℚ)) := by
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    change padicValRat 2 ((3 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    norm_cast
    exact padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 3)
  have h4 : padicValRat 2 (4 : ℚ) = 2 := by
    change padicValRat 2 ((4 : ℕ) : ℚ) = 2
    rw [padicValRat.of_nat]
    norm_cast
    calc
      padicValNat 2 4 = padicValNat 2 (2 ^ 2) := by norm_num
      _ = 2 := by rw [padicValNat.prime_pow]
  have hnorm3 : padicNorm 2 (3 : ℚ) = 1 := by
    rw [padicNorm.eq_zpow_of_nonzero (by norm_num), h3]
    norm_num
  have hnorm4 : padicNorm 2 (4 : ℚ) = 1 / 4 := by
    rw [padicNorm.eq_zpow_of_nonzero (by norm_num), h4]
    norm_num
  have hne : padicNorm 2 (3 : ℚ) ≠ padicNorm 2 (4 : ℚ) := by
    rw [hnorm3, hnorm4]
    norm_num
  have hsum := padicNorm.add_eq_max_of_ne hne
  refine ⟨?_, ?_⟩
  · rw [Rat.AbsoluteValue.padic_eq_padicNorm, hsum, hnorm3, hnorm4]
    norm_num
  · change (padicNorm 2 (3 + 4 : ℚ) : ℝ) =
      max (padicNorm 2 (3 : ℚ) : ℝ) (padicNorm 2 (4 : ℚ) : ℝ)
    exact_mod_cast hsum

/-- The finite alternating expansion of `1/4` through degree `N`. -/
def alternatingThreeAdicPartialSum : ℕ → ℚ
  | 0 => 1
  | n + 1 => alternatingThreeAdicPartialSum n + (-3 : ℚ) ^ (n + 1)

/-- The finite alternating expansion has its usual closed form. -/
@[book_ref "ant6-ex-3adic"]
theorem alternatingThreeAdicPartialSum_formula (N : ℕ) :
    alternatingThreeAdicPartialSum N = (1 - (-3 : ℚ) ^ (N + 1)) / 4 := by
  induction N with
  | zero => simp [alternatingThreeAdicPartialSum]; norm_num
      | succ N ih =>
      rw [alternatingThreeAdicPartialSum, ih]
      have hpow : (-3 : ℚ) ^ (N + 2) = (-3 : ℚ) ^ (N + 1) * (-3) := by
        calc
          (-3 : ℚ) ^ (N + 2) = (-3 : ℚ) ^ ((N + 1) + 1) := by congr 1
          _ = (-3 : ℚ) ^ (N + 1) * (-3) := by rw [pow_succ]
      rw [hpow]
      ring

/-- The error of the alternating expansion has exactly the expected 3-adic valuation. -/
@[book_ref "ant6-ex-3adic"]
theorem alternatingThreeAdicPartialSum_error_valuation (N : ℕ) :
    padicValRat 3 (alternatingThreeAdicPartialSum N - (1 / 4 : ℚ)) = (N : ℤ) + 1 := by
  have herror : alternatingThreeAdicPartialSum N - (1 / 4 : ℚ) =
      -((-3 : ℚ) ^ (N + 1) / 4) := by
    rw [alternatingThreeAdicPartialSum_formula]
    ring
  have hthree : padicValRat 3 (-3 : ℚ) = 1 := by
    rw [padicValRat.neg]
    exact padicValRat.self (by norm_num)
  have hfour : padicValRat 3 (4 : ℚ) = 0 := by
    change padicValRat 3 ((4 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    norm_cast
    calc
      padicValNat 3 4 = padicValNat 3 (2 * 2) := by norm_num
      _ = padicValNat 3 2 + padicValNat 3 2 := padicValNat.mul (by norm_num) (by norm_num)
      _ = 0 := by simp [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (3 : ℕ) ∣ 2)]
  rw [herror, padicValRat.neg]
  rw [padicValRat.div (pow_ne_zero _ (by norm_num : (-3 : ℚ) ≠ 0)) (by norm_num : (4 : ℚ) ≠ 0)]
  rw [padicValRat.pow, hthree, hfour]
  push_cast
  ring

/-- The normalized valuation of an integral element at a height-one prime, represented by its prime-ideal multiplicity.
For zero this is `⊤`, so taking an infimum over a nonzero ideal can harmlessly include zero. -/
noncomputable def primeIdealValuationOnIntegers {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : IsDedekindDomain.HeightOneSpectrum R) (x : R) : ℕ∞ :=
  emultiplicity P.asIdeal (Ideal.span {x})

/-- The exponent of a height-one prime in an integral ideal, as an extended natural number. -/
noncomputable def primeIdealExponent {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : IsDedekindDomain.HeightOneSpectrum R) (I : Ideal R) : ℕ∞ :=
  emultiplicity P.asIdeal I

/-- For nonzero `x`, the element valuation is the ordinary natural multiplicity of `P` in `(x)`. -/
theorem primeIdealValuationOnIntegers_eq_multiplicity {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : IsDedekindDomain.HeightOneSpectrum R) (x : R) (hx : x ≠ 0) :
    primeIdealValuationOnIntegers P x =
      (multiplicity P.asIdeal (Ideal.span {x}) : ℕ∞) := by
  unfold primeIdealValuationOnIntegers
  have hxI : Ideal.span {x} ≠ ⊥ := by
    intro h
    exact hx (Ideal.span_singleton_eq_bot.mp h)
  exact (FiniteMultiplicity.of_prime_left P.prime hxI).emultiplicity_eq_multiplicity

/-- An ideal's extended exponent is finite exactly as specified by the usual Dedekind multiplicity. -/
theorem primeIdealExponent_eq_multiplicity {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : IsDedekindDomain.HeightOneSpectrum R) (I : Ideal R) (hI : I ≠ ⊥) :
    primeIdealExponent P I = (multiplicity P.asIdeal I : ℕ∞) := by
  unfold primeIdealExponent
  exact (FiniteMultiplicity.of_prime_left P.prime hI).emultiplicity_eq_multiplicity

/-- In a nonzero integral ideal, the least prime-ideal valuation of its nonzero elements is the
prime exponent of the ideal. The infimum is over nonzero elements, and is equal to the minimum
over any finite nonzero generating set, since Dedekind domains are Noetherian. -/
@[book_ref "ant6-thm-ideal-valuations"]
theorem ideal_exponents_are_valuations {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : IsDedekindDomain.HeightOneSpectrum R) (I : Ideal R) (hI : I ≠ ⊥) :
    primeIdealExponent P I =
      ⨅ x : {x : R // x ∈ I ∧ x ≠ 0}, primeIdealValuationOnIntegers P (x : R) := by
  classical
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  let G := {x : s // (x : R) ≠ 0}
  let S := {x : R // x ∈ I ∧ x ≠ 0}
  have hspanG : (⨆ x : G, Ideal.span {(x : R)}) = I := by
    apply le_antisymm
    · refine iSup_le fun x => Ideal.span_le.2 ?_
      exact Set.singleton_subset_iff.mpr (by
        rw [← hs]
        exact Ideal.subset_span x.1.2)
    · rw [← hs]
      refine Ideal.span_le.2 ?_
      intro y hy
      simp only [SetLike.mem_coe] at hy
      by_cases hy0 : y = 0
      · simp [hy0]
      · exact Submodule.mem_iSup_of_mem (⟨⟨y, hy⟩, hy0⟩ : G)
          (Ideal.subset_span (by simp))
  have hgen : primeIdealExponent P I =
      ⨅ x : G, primeIdealValuationOnIntegers P (x : R) := by
    unfold primeIdealExponent primeIdealValuationOnIntegers
    calc
      emultiplicity P.asIdeal I = emultiplicity P.asIdeal (⨆ x : G, Ideal.span {(x : R)}) :=
        congrArg (emultiplicity P.asIdeal) hspanG.symm
      _ = ⨅ x : G, emultiplicity P.asIdeal (Ideal.span {(x : R)}) := P.emultiplicity_iSup _
  have h_lower (x : S) : primeIdealExponent P I ≤ primeIdealValuationOnIntegers P (x : R) := by
    rw [primeIdealExponent_eq_multiplicity P I hI,
      primeIdealValuationOnIntegers_eq_multiplicity P x.1 x.2.2]
    have hxspan : Ideal.span {(x : R)} ≠ ⊥ := by
      intro h
      exact x.2.2 (Ideal.span_singleton_eq_bot.mp h)
    exact_mod_cast P.multiplicity_le_of_ideal_ge
      (Ideal.span_le.2 (Set.singleton_subset_iff.mpr x.2.1)) hxspan
  apply le_antisymm
  · exact le_iInf h_lower
  · calc
      (⨅ x : S, primeIdealValuationOnIntegers P (x : R)) ≤
          ⨅ x : G, primeIdealValuationOnIntegers P (x : R) := by
        refine le_iInf fun x => ?_
        have hxI : (x : R) ∈ I := by
          rw [← hs]
          exact Ideal.subset_span x.1.2
        exact iInf_le _ (⟨(x : R), hxI, x.2⟩ : S)
      _ = primeIdealExponent P I := hgen.symm


/-- A normalized discrete valuation in Mathlib's multiplicative convention: values lie in
`ℤᵐ⁰` and are surjective. The value `exp (-1)` corresponds to additive valuation `1`. -/
structure NormalizedDiscreteValuation (K : Type*) [Field K] where
  toValuation : Valuation K ℤᵐ⁰
  isRankOneDiscrete : Valuation.IsRankOneDiscrete toValuation
  surjective : Function.Surjective toValuation

namespace NormalizedDiscreteValuation

variable {K : Type u} [Field K] (v : NormalizedDiscreteValuation K)

/-- The valuation ring `O = {0} ∪ {x : v(x) ≤ 1}` in Mathlib's multiplicative convention. -/
abbrev valuationRing : ValuationSubring K := v.toValuation.valuationSubring

/-- The maximal ideal of the valuation ring. -/
abbrev maximalIdeal : Ideal v.valuationRing := IsLocalRing.maximalIdeal v.valuationRing

/-- The residue field of the valuation ring. -/
abbrev residueField := IsLocalRing.ResidueField (↥(v.valuationRing))

/-- A uniformizer selected by surjectivity, with multiplicative valuation `exp (-1)`. -/
noncomputable def uniformizer : v.valuationRing := by
  classical
  let h := v.surjective (WithZero.exp (-1 : ℤ))
  refine ⟨Classical.choose h, ?_⟩
  change v.toValuation (Classical.choose h) ≤ 1
  rw [Classical.choose_spec h]
  norm_num

theorem uniformizer_value : v.toValuation (v.uniformizer : K) = WithZero.exp (-1 : ℤ) := by
  classical
  change v.toValuation (Classical.choose (v.surjective (WithZero.exp (-1 : ℤ)))) = _
  exact Classical.choose_spec (v.surjective (WithZero.exp (-1 : ℤ)))

private theorem uniformizer_isUniformizer :
    letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
    Valuation.IsUniformizer v.toValuation (v.uniformizer : K) := by
  letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v := v.toValuation) v.surjective]
  exact v.uniformizer_value

private theorem uniformizer_ne_zero : (v.uniformizer : K) ≠ 0 := by
  letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
  exact v.uniformizer_isUniformizer.ne_zero

/-- The valuation-ring package consisting of `O`, its maximal ideal, residue field, and
uniformizer. The uniformizer is normalized to have valuation `exp (-1)`. -/
@[book_ref "ant6-def-val-ring"]
noncomputable def valuationRingData :
    Σ O : ValuationSubring K, Σ _ : Ideal O, Σ _ : Type u, O :=
  ⟨v.valuationRing, v.maximalIdeal, v.residueField, v.uniformizer⟩


theorem isUnit_iff_valuation_eq_one (x : v.valuationRing) :
    IsUnit x ↔ v.valuationRing.valuation (x : K) = 1 :=
  v.valuationRing.valuation_eq_one_iff x

theorem exists_unit_mul_pow_uniformizer (x : v.valuationRing) (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : v.valuationRingˣ, x = (v.uniformizer ^ n) * u := by
  let val := v.toValuation
  letI : Valuation.IsRankOneDiscrete val := v.isRankOneDiscrete
  let π : Valuation.Uniformizer val := Valuation.Uniformizer.mk' (v := val)
    v.uniformizer_isUniformizer
  obtain ⟨n, u, hu⟩ := Valuation.exists_pow_Uniformizer (v := val) (r := x) hx π
  refine ⟨n, u, ?_⟩
  apply Subtype.ext
  simpa [π, Valuation.Uniformizer.mk', valuationRing] using hu

/-- The maximal ideal is the set of elements of strictly positive additive valuation,
including zero (multiplicative valuation zero). -/
@[book_ref "ant6-def-val-ring"]
theorem mem_maximalIdeal_iff (x : v.valuationRing) :
    x ∈ v.maximalIdeal ↔ v.toValuation (x : K) < 1 :=
  v.toValuation.mem_maximalIdeal_iff

/-- Units in the valuation ring have additive valuation zero. -/
@[book_ref "ant6-def-val-ring"]
theorem isUnit_iff_toValuation_eq_one (x : v.valuationRing) :
    IsUnit x ↔ v.toValuation (x : K) = 1 :=
  (Valuation.integer.integers v.toValuation).isUnit_iff_valuation_eq_one

/-- In the uniformizer decomposition the exponent is exactly the additive valuation.
The equality with `exp (-n)` translates between the two valuation conventions. -/
@[book_ref "ant6-def-val-ring"]
theorem exists_unit_mul_uniformizer_pow_valuation (x : v.valuationRing) (hx : x ≠ 0) :
    ∃ n : ℕ, v.toValuation (x : K) = WithZero.exp (-(n : ℤ)) ∧
      ∃ u : v.valuationRingˣ, x = v.uniformizer ^ n * u := by
  obtain ⟨n, u, h⟩ := v.exists_unit_mul_pow_uniformizer x hx
  refine ⟨n, ?_, u, h⟩
  calc
    v.toValuation (x : K) =
        v.toValuation (v.uniformizer : K) ^ n * v.toValuation ((u : v.valuationRing) : K) := by
          rw [h]
          simp
    _ = WithZero.exp (-(n : ℤ)) := by
      rw [v.uniformizer_value, (v.isUnit_iff_toValuation_eq_one u).mp u.isUnit, mul_one]
      simp [← WithZero.exp_nsmul]

private theorem mem_maximalIdeal_pow_iff (n : ℕ) (x : v.valuationRing) :
    x ∈ v.maximalIdeal ^ n ↔
      v.toValuation (x : K) ≤ v.toValuation (v.uniformizer : K) ^ n := by
  letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
  have hgen := Valuation.IsUniformizer.is_generator v.uniformizer_isUniformizer
  change x ∈ IsLocalRing.maximalIdeal v.toValuation.valuationSubring ^ n ↔ _
  rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow]
    exact mul_le_of_le_one_right zero_le y.property
  · intro hx
    have hn := pow_ne_zero n v.uniformizer_ne_zero
    refine ⟨⟨(x : K) / (v.uniformizer : K) ^ n, ?_⟩, ?_⟩
    · change v.toValuation ((x : K) / (v.uniformizer : K) ^ n) ≤ 1
      rw [map_div₀, map_pow]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr (pow_ne_zero n (by simp [v.uniformizer_value])))).mpr hx
    · apply Subtype.ext
      change (x : K) = (v.uniformizer : K) ^ n * ((x : K) / (v.uniformizer : K) ^ n)
      rw [mul_comm ((v.uniformizer : K) ^ n), div_mul_cancel₀ _ hn]


/-- A normalized discrete valuation has a discrete valuation ring as its valuation ring. -/
theorem isDiscreteValuationRing : IsDiscreteValuationRing v.valuationRing := by
  letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
  exact Valuation.valuationSubring_isDiscreteValuationRing v.toValuation

end NormalizedDiscreteValuation

private theorem normalizedValuation_eq_adic
    {K : Type*} [Field K] (v : NormalizedDiscreteValuation K) :
    letI : IsDiscreteValuationRing v.valuationRing := v.isDiscreteValuationRing
    v.toValuation = (IsDiscreteValuationRing.maximalIdeal v.valuationRing).valuation K := by
  classical
  letI : IsDiscreteValuationRing v.valuationRing := v.isDiscreteValuationRing
  letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
  let p : IsDedekindDomain.HeightOneSpectrum v.valuationRing :=
    IsDiscreteValuationRing.maximalIdeal v.valuationRing
  let w : Valuation K ℤᵐ⁰ := p.valuation K
  have hgen : IsLocalRing.maximalIdeal v.valuationRing =
      Ideal.span {(v.uniformizer : v.valuationRing)} := by
    simpa [NormalizedDiscreteValuation.valuationRing] using
      (Valuation.IsUniformizer.is_generator v.uniformizer_isUniformizer)
  have hπ0 : (v.uniformizer : K) ≠ 0 := v.uniformizer_isUniformizer.ne_zero
  have hπA : v.uniformizer ≠ 0 := by
    intro h
    exact hπ0 (by simpa using congrArg (fun z : v.valuationRing => (z : K)) h)

  have hπw : w (v.uniformizer : K) = WithZero.exp (-1 : ℤ) := by
    change p.valuation K (algebraMap v.valuationRing K v.uniformizer) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton p hπA hgen
  have hunit (u : v.valuationRingˣ) : w (u : K) = 1 := by
    change p.valuation K (algebraMap v.valuationRing K (u : v.valuationRing)) = 1
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    change (u : v.valuationRing) ∉ IsLocalRing.maximalIdeal v.valuationRing
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    simpa using u.isUnit
  have hvalue (a : v.valuationRing) (ha : a ≠ 0) :
      w (a : K) = v.toValuation (a : K) := by
    obtain ⟨n, hn, u, hu⟩ := v.exists_unit_mul_uniformizer_pow_valuation a ha
    have hw : w (a : K) = WithZero.exp (-(n : ℤ)) := by
      rw [show (a : K) = (v.uniformizer : K) ^ n * (u : K) from
        congrArg (fun z : v.valuationRing => (z : K)) hu, map_mul, map_pow, hπw, hunit u]
      simp [← WithZero.exp_nsmul]
    exact hw.trans hn.symm
  ext x
  by_cases hx : x = 0
  · simp [hx, w]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := v.valuationRing) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha : a = 0
  · simp [ha, w]
  calc
    v.toValuation ((a : v.valuationRing) / b) =
        v.toValuation (a : K) / v.toValuation (b : K) := map_div₀ _ _ _
    _ = w (a : K) / w (b : K) := by rw [hvalue a ha, hvalue b hb0]
    _ = w ((a : v.valuationRing) / b) := (map_div₀ _ _ _).symm

private theorem normalized_value_map_eq_pow_ramificationIdx
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation] :
    letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
    letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
    ∀ x : K, vL.toValuation (algebraMap K L x) =
      (vK.toValuation x) ^
        ((IsDiscreteValuationRing.maximalIdeal vK.valuationRing).asIdeal.ramificationIdx'
          (IsDiscreteValuationRing.maximalIdeal vL.valuationRing).asIdeal) := by
  letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
  letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
  letI : Module.IsTorsionFree vK.valuationRing vL.valuationRing :=
    Module.IsTorsionFree.of_smul_eq_zero fun r a h => by
      have hm : algebraMap K L (r : K) * (a : L) = 0 := by
        simpa [Valuation.HasExtension.val_smul, Algebra.smul_def] using
          congrArg (fun z : vL.valuationRing => (z : L)) h
      rcases mul_eq_zero.mp hm with hr | ha
      · left
        apply Subtype.ext
        exact FaithfulSMul.algebraMap_injective K L (by simpa using hr)
      · right
        exact Subtype.ext ha
  let p : IsDedekindDomain.HeightOneSpectrum vK.valuationRing :=
    IsDiscreteValuationRing.maximalIdeal vK.valuationRing
  let q : IsDedekindDomain.HeightOneSpectrum vL.valuationRing :=
    IsDiscreteValuationRing.maximalIdeal vL.valuationRing
  letI : q.asIdeal.LiesOver p.asIdeal := by
    change (IsLocalRing.maximalIdeal vL.valuationRing).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationRing)
    infer_instance
  have hp0 : p.asIdeal ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hidx : p.asIdeal.ramificationIdx' q.asIdeal =
      q.asIdeal.ramificationIdx vK.valuationRing :=
    Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal q.asIdeal hp0
  intro x
  have h := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L p q x
  rw [← normalizedValuation_eq_adic vK, ← normalizedValuation_eq_adic vL] at h
  simpa [p, q, hidx] using h.symm

private theorem normalized_value_group_range_eq_zmultiples
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation] :
    letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
    letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
    let e := (IsDiscreteValuationRing.maximalIdeal vK.valuationRing).asIdeal.ramificationIdx'
      (IsDiscreteValuationRing.maximalIdeal vL.valuationRing).asIdeal
    Set.range (fun x : Kˣ => -WithZero.log
      (vL.toValuation (algebraMap K L (x : K)))) =
      (AddSubgroup.zmultiples (e : ℤ) : Set ℤ) := by
  letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
  letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
  let e : ℕ := (IsDiscreteValuationRing.maximalIdeal vK.valuationRing).asIdeal.ramificationIdx'
    (IsDiscreteValuationRing.maximalIdeal vL.valuationRing).asIdeal
  have hpow (x : Kˣ) : vL.toValuation (algebraMap K L (x : K)) =
      (vK.toValuation (x : K)) ^ e := by
    simpa [e] using normalized_value_map_eq_pow_ramificationIdx vK vL (x : K)
  have hlog (x : Kˣ) : -WithZero.log (vL.toValuation (algebraMap K L (x : K))) =
      (e : ℤ) * (-WithZero.log (vK.toValuation (x : K))) := by
    calc
      -WithZero.log (vL.toValuation (algebraMap K L (x : K))) =
      -WithZero.log ((vK.toValuation (x : K)) ^ e) := by rw [hpow x]
      _ = -((e : ℤ) * WithZero.log (vK.toValuation (x : K))) := by
        simp [WithZero.log_pow]
      _ = (e : ℤ) * (-WithZero.log (vK.toValuation (x : K))) := by ring
  change Set.range (fun x : Kˣ => -WithZero.log
    (vL.toValuation (algebraMap K L (x : K)))) =
    (AddSubgroup.zmultiples (e : ℤ) : Set ℤ)
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change -WithZero.log (vL.toValuation (algebraMap K L (x : K))) ∈
      AddSubgroup.zmultiples (e : ℤ)
    rw [Int.mem_zmultiples_iff]
    refine ⟨-WithZero.log (vK.toValuation (x : K)), ?_⟩
    rw [hlog x]
  · intro hz
    change z ∈ AddSubgroup.zmultiples (e : ℤ) at hz
    rw [Int.mem_zmultiples_iff] at hz
    obtain ⟨t, ht⟩ := hz
    obtain ⟨x, hx⟩ := vK.surjective (WithZero.exp (-t : ℤ))
    have hx0 : x ≠ 0 := by
      intro hx0
      have hexp0 : WithZero.exp (-t : ℤ) = 0 := by simpa [hx0] using hx.symm
      exact WithZero.exp_ne_zero hexp0
    let u : Kˣ := Units.mk0 x hx0
    have hvInt : -WithZero.log (vK.toValuation (u : K)) = t := by
      simp [u, hx]
    refine ⟨u, ?_⟩
    calc
      -WithZero.log (vL.toValuation (algebraMap K L (u : K))) =
          (e : ℤ) * t := by rw [hlog u, hvInt]
      _ = z := ht.symm

private theorem normalized_value_group_index_eq_ramificationIdx
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation] :
    letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
    letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
    let e := (IsDiscreteValuationRing.maximalIdeal vK.valuationRing).asIdeal.ramificationIdx'
      (IsDiscreteValuationRing.maximalIdeal vL.valuationRing).asIdeal
    (AddSubgroup.closure (Set.range (fun x : Kˣ => -WithZero.log
      (vL.toValuation (algebraMap K L (x : K)))))).index = e := by
  letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
  letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
  let e : ℕ := (IsDiscreteValuationRing.maximalIdeal vK.valuationRing).asIdeal.ramificationIdx'
    (IsDiscreteValuationRing.maximalIdeal vL.valuationRing).asIdeal
  let f : Kˣ → ℤ := fun x => -WithZero.log
    (vL.toValuation (algebraMap K L (x : K)))
  have hG : AddSubgroup.closure (Set.range f) = AddSubgroup.zmultiples (e : ℤ) := by
    rw [show Set.range f = (AddSubgroup.zmultiples (e : ℤ) : Set ℤ) by
      simpa [f, e] using normalized_value_group_range_eq_zmultiples vK vL]
    exact AddSubgroup.closure_eq _
  change (AddSubgroup.closure (Set.range f)).index = e
  rw [hG]
  simpa using (Int.index_zmultiples (e : ℤ))

/-- The uniform structure induced by a valuation. -/
@[instance_reducible] noncomputable def valuationUniformSpace {K : Type*} [Field K] (v : NormalizedDiscreteValuation K) :
    UniformSpace K := (Valued.mk' v.toValuation).toUniformSpace

open scoped Topology in
private theorem valuationRing_isAdicComplete {K : Type*} [Field K]
    (v : NormalizedDiscreteValuation K) (hK : @CompleteSpace K (valuationUniformSpace v)) :
    IsAdicComplete v.maximalIdeal v.valuationRing := by
  letI : Valued K ℤᵐ⁰ := Valued.mk' v.toValuation
  letI : CompleteSpace K := hK
  letI : IsUniformAddGroup v.valuationRing := v.valuationRing.toSubring.toAddSubgroup.isUniformAddGroup
  letI : IsTopologicalRing v.valuationRing := by
    change IsTopologicalRing ↥v.valuationRing.toSubring
    infer_instance
  have hO : CompleteSpace v.valuationRing :=
    (Valued.isClosed_valuationSubring K).isComplete.completeSpace_coe
  suffices h : IsAdic v.maximalIdeal from h.isAdicComplete_iff.mpr ⟨hO, inferInstance⟩
  apply isAdic_iff.mpr
  constructor
  · intro n
    let r := v.toValuation.restrict ((v.uniformizer : K) ^ n)
    have hr : r ≠ 0 := ne_of_gt <| (Valuation.restrict_pos_iff _ _).mpr (by
      rw [map_pow, v.uniformizer_value]
      exact pow_pos WithZero.exp_pos _)
    convert (Valued.isOpen_closedBall (R := K) hr).preimage continuous_subtype_val using 1
    ext x
    change x ∈ v.maximalIdeal ^ n ↔ v.toValuation.restrict (x : K) ≤ r
    rw [show r = v.toValuation.restrict ((v.uniformizer : K) ^ n) from rfl,
      Valuation.restrict_le_iff, map_pow, v.mem_maximalIdeal_pow_iff]
  · intro s hs
    have hBasis := (Valued.hasBasis_nhds_zero K ℤᵐ⁰).comap
      (Subtype.val : v.valuationRing → K)
    rw [nhds_subtype_eq_comap, Subring.coe_zero] at hs
    obtain ⟨γ, -, hγ⟩ := hBasis.mem_iff.mp hs
    let e := MonoidWithZeroHom.ValueGroup₀.embedding (f := (v.toValuation : K →*₀ ℤᵐ⁰))
    have hπ : v.toValuation (v.uniformizer : K) < 1 := by simp [v.uniformizer_value]
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ (Units.map e.toMonoidHom γ)
    refine ⟨n, fun x hx ↦ hγ ?_⟩
    change v.toValuation.restrict (x : K) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact ((v.mem_maximalIdeal_pow_iff n x).mp hx).trans_lt hn

-- As in Mathlib’s adic Henselian instance, use Newton corrections and adic
-- completeness. The quadratic Taylor remainder makes this work for arbitrary
-- polynomials, without requiring the leading coefficient to be a unit.
open Polynomial in
private theorem hensel_unique_of_adicComplete {R : Type*} [CommRing R] [IsLocalRing R]
    [h : IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (f : R[X]) (a₀ : R) (hroot : f.eval a₀ ∈ IsLocalRing.maximalIdeal R)
    (hsimple : f.derivative.eval a₀ ∉ IsLocalRing.maximalIdeal R) :
    ∃! a : R, f.eval a = 0 ∧ a - a₀ ∈ IsLocalRing.maximalIdeal R := by
  let I := IsLocalRing.maximalIdeal R
  have eval_sub_mem {J : Ideal R} {x y : R} (p : R[X]) (hxy : x - y ∈ J) :
      p.eval x - p.eval y ∈ J :=
    SModEq.sub_mem.mp ((SModEq.sub_mem.mpr hxy).eval p)
  have unit_at (x : R) (hx : x - a₀ ∈ I) : IsUnit (f.derivative.eval x) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hfx
    apply hsimple
    simpa only [sub_sub_cancel] using I.sub_mem hfx (eval_sub_mem f.derivative hx)
  let δ (x : R) := -(f.eval x * Ring.inverse (f.derivative.eval x))
  let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ x => x + δ x
  have step (n : ℕ) : c (n + 1) = c n + δ (c n) := rfl
  have correction (n : ℕ) (x : R) (hx : f.eval x ∈ I ^ n) : δ x ∈ I ^ n :=
    (I ^ n).neg_mem ((I ^ n).mul_mem_right _ hx)
  have invariant (n : ℕ) : c n - a₀ ∈ I ∧ f.eval (c n) ∈ I ^ (n + 1) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change a₀ - a₀ ∈ I
        rw [sub_self]
        exact I.zero_mem
      · simpa only [c, Nat.rec_zero, zero_add, pow_one] using hroot
    | succ n ih =>
      have hd := correction (n + 1) (c n) ih.2
      have hu := unit_at (c n) ih.1
      rw [step n]
      refine ⟨?_, ?_⟩
      · have hdI : δ (c n) ∈ I := by
          simpa only [pow_one] using Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n)) hd
        convert I.add_mem ih.1 hdI using 1
        ring
      · obtain ⟨b, hb⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add (c n) (δ (c n))
        rw [← hb]
        have hcancel : f.derivative.eval (c n) * δ (c n) = - f.eval (c n) := by
          unfold δ
          rw [mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
        rw [hcancel, ← sub_eq_add_neg, sub_add_cancel]
        have hsq : δ (c n) ^ 2 ∈ I ^ ((n + 1) * 2) := by
          rw [pow_mul]
          exact Ideal.pow_mem_pow hd 2
        exact (I ^ (n + 2)).mul_mem_left _ (Ideal.pow_le_pow_right (by omega) hsq)
  have increments (m n : ℕ) (hmn : m ≤ n) : c n - c m ∈ I ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := correction (m + k + 1) (c (m + k)) (invariant (m + k)).2
      rw [← Nat.add_assoc, step (m + k)]
      have hdI : δ (c (m + k)) ∈ I ^ m := Ideal.pow_le_pow_right (by omega) hd
      convert (I ^ m).add_mem ih hdI using 1
      ring
  obtain ⟨a, ha⟩ := IsPrecomplete.prec h.toIsPrecomplete (f := c) (by
    intro m n hmn
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, neg_sub] using
      (I ^ m).neg_mem (increments m n hmn))
  have congruence (n : ℕ) : c n - a ∈ I ^ n := by
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using ha n
  have ha₀ : a - a₀ ∈ I := by
    have hh : c 1 - a ∈ I := by simpa using congruence 1
    simpa only [sub_sub_sub_cancel_left] using I.sub_mem (invariant 1).1 hh
  have haroot : f.eval a = 0 := by
    apply IsHausdorff.haus h.toIsHausdorff
    intro n
    simp only [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
    have hcn := Ideal.pow_le_pow_right (Nat.le_succ n) (invariant n).2
    simpa only [sub_sub_cancel] using (I ^ n).sub_mem hcn (eval_sub_mem f (congruence n))
  refine ⟨a, ⟨haroot, ha₀⟩, ?_⟩
  rintro b ⟨hbroot, hb₀⟩
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hbroot haroot
  · intro hu
    apply IsLocalRing.notMem_maximalIdeal.mpr hu
    simpa only [sub_sub_sub_cancel_right] using I.sub_mem hb₀ ha₀
  · exact unit_at b hb₀

/-- Hensel’s simple-root lifting theorem, with no monicity or residue-finiteness assumption. -/
@[book_ref "ant6-thm-hensel"]
theorem hensel_simple_root {K : Type*} [Field K] (v : NormalizedDiscreteValuation K)
    (hK : @CompleteSpace K (valuationUniformSpace v)) (f : Polynomial v.valuationRing)
    (a₀ : v.valuationRing) (hroot : f.eval a₀ ∈ v.maximalIdeal)
    (hsimple : f.derivative.eval a₀ ∉ v.maximalIdeal) :
    ∃! a : v.valuationRing, f.eval a = 0 ∧ a - a₀ ∈ v.maximalIdeal := by
  letI := valuationRing_isAdicComplete v hK
  exact hensel_unique_of_adicComplete f a₀ hroot hsimple

/-- A nonarchimedean local field is a field complete for a normalized discrete valuation
and having finite residue field. -/
@[book_ref "ant6-def-local-field"]
def IsNonarchimedeanLocalField (K : Type*) [Field K] : Prop :=
  ∃ v : NormalizedDiscreteValuation K,
    @CompleteSpace K (valuationUniformSpace v) ∧ Finite (NormalizedDiscreteValuation.residueField v)

/-- The subspace topology on a valuation ring induced by its inclusion into the valued field. -/
noncomputable abbrev valuationRingTopology {K : Type*} [Field K]
    (v : NormalizedDiscreteValuation K) : TopologicalSpace v.valuationRing :=
  TopologicalSpace.induced (fun x : v.valuationRing => (x : K))
    (valuationUniformSpace v).toTopologicalSpace

set_option linter.style.haveILetI false in
private theorem valuationRing_compactSpace_of_complete_finiteResidueField
    {K : Type*} [Field K] (v : NormalizedDiscreteValuation K)
    (hK : @CompleteSpace K (valuationUniformSpace v))
    (hres : Finite (NormalizedDiscreteValuation.residueField v)) :
    @CompactSpace v.valuationRing (valuationRingTopology v) := by
  letI : TopologicalSpace v.valuationRing := valuationRingTopology v
  letI : UniformSpace K := valuationUniformSpace v
  letI : Valued K ℤᵐ⁰ := Valued.mk' v.toValuation
  letI : Valuation.IsRankOneDiscrete v.toValuation := v.isRankOneDiscrete
  letI : Valuation.RankOne v.toValuation :=
    Valuation.IsRankOneDiscrete.rankOne (v := v.toValuation) (e := 2) (by norm_num)
  letI : CompleteSpace K := hK
  have hO : CompleteSpace v.valuationRing :=
    (Valued.isClosed_valuationSubring K).isComplete.completeSpace_coe
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := K)).mpr ⟨hO, v.isDiscreteValuationRing, hres⟩

/-- A valuation of `K` extends to some valuation subring of every field extension `L`.
This follows by extending the local map from the base valuation ring to a valuation subring of `L`; the result does not assert that the extension is discrete or normalized. -/
theorem exists_valuation_extension_from_valuationRing
    {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (vK : Valuation K Γ) :
    ∃ A : ValuationSubring L, Valuation.HasExtension vK A.valuation := by
  let f : vK.integer →+* L := (algebraMap K L).comp vK.integer.subtype
  obtain ⟨A, hA, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  have hcomap : A.valuation.integer.comap (algebraMap K L) = vK.integer := by
    ext x
    change A.valuation (algebraMap K L x) ≤ 1 ↔ vK x ≤ 1
    constructor
    · intro hxA
      by_contra hxK
      have hxgt : 1 < vK x := lt_of_not_ge hxK
      have hx0 : x ≠ 0 := by
        intro hx
        subst x
        exact hxK (by simp)
      have hinv : vK (x⁻¹) < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hxgt
      let y : vK.integer := ⟨x⁻¹, le_of_lt hinv⟩
      have hyNotUnit : ¬ IsUnit y := by
        rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
        exact hinv
      have hyImageNotUnit : ¬ IsUnit (f.codRestrict A.toSubring hA y) := by
        intro hyImageUnit
        exact hyNotUnit (hlocal.map_nonunit y hyImageUnit)
      have hxmem : algebraMap K L x ∈ A.toSubring := (A.valuation_le_one_iff _).mp hxA
      have hyImageUnit : IsUnit (f.codRestrict A.toSubring hA y) := by
        apply isUnit_iff_exists_inv.mpr
        refine ⟨⟨algebraMap K L x, hxmem⟩, ?_⟩
        apply Subtype.ext
        change algebraMap K L (x⁻¹) * algebraMap K L x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      exact hyImageNotUnit hyImageUnit
    · intro hxK
      exact (A.valuation_le_one_iff _).2 (hA ⟨x, hxK⟩)
  exact ⟨A, Valuation.HasExtension.ofComapInteger hcomap⟩

/-- In a zero evaluation of a monic polynomial at a nonzero point, the valuation of the
evaluated terms cannot have a unique maximum. This is the cancellation step used to bound
extension values by algebraic degree. -/
private theorem valuation_sum_has_tied_terms
    {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (f : Polynomial K) (x : L)
    (hroot : f.eval₂ (algebraMap K L) x = 0) (hf : f.Monic) (hx : x ≠ 0) :
    ∃ i j : ℕ, i ∈ Finset.range (f.natDegree + 1) ∧
      j ∈ Finset.range (f.natDegree + 1) ∧ i ≠ j ∧
      v (algebraMap K L (f.coeff i) * x ^ i) =
        v (algebraMap K L (f.coeff j) * x ^ j) ∧
      0 < v (algebraMap K L (f.coeff i) * x ^ i) := by
  classical
  let term : ℕ → L := fun i => algebraMap K L (f.coeff i) * x ^ i
  let s : Finset ℕ := Finset.range (f.natDegree + 1)
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (term i)) ⟨0, by simp [s]⟩
  have hnonzero : term f.natDegree ≠ 0 := by
    apply mul_ne_zero
    · apply (map_ne_zero_iff (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)).mpr
      simpa only [f.coeff_natDegree, hf.leadingCoeff] using one_ne_zero
    · exact pow_ne_zero _ hx
  have hpos : 0 < v (term f.natDegree) := (v.pos_iff).2 hnonzero
  have hposj : 0 < v (term j) :=
    lt_of_lt_of_le hpos (hmax f.natDegree (by simp [s]))
  by_contra hnone
  have hsum : v (∑ i ∈ s, term i) = v (term j) :=
    v.map_sum_eq_of_lt hj (by
      intro i hi
      have hi' : i ∈ s ∧ i ≠ j := by simpa using hi
      have hneq : v (term i) ≠ v (term j) := by
        intro heq
        have hposi : 0 < v (term i) := by rw [heq]; exact hposj
        exact hnone ⟨i, j, hi'.1, hj, hi'.2, heq, hposi⟩
      exact lt_of_le_of_ne (hmax i hi'.1) hneq)
  have hroot' : (∑ i ∈ s, term i) = 0 := by
    simpa [term, s, Polynomial.eval₂_eq_sum_range] using hroot
  have hsumzero : v (∑ i ∈ s, term i) = 0 := by rw [hroot', map_zero]
  have hcontr : False := by
    rw [hsum] at hsumzero
    exact (ne_of_gt hposj) hsumzero
  exact False.elim hcontr

private theorem normalized_value_group_units_isCyclic
    {K : Type*} [Field K] (v : NormalizedDiscreteValuation K) :
    IsCyclic ((MonoidWithZeroHom.ValueGroup₀ v.toValuation.toMonoidWithZeroHom)ˣ) := by
  have htop : MonoidWithZeroHom.valueGroup v.toValuation.toMonoidWithZeroHom = ⊤ := by
    apply Subgroup.ext
    intro u
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨x, hx⟩ := v.surjective (u : ℤᵐ⁰)
      exact MonoidWithZeroHom.mem_valueGroup v.toValuation.toMonoidWithZeroHom ⟨x, hx⟩
  have hcyc : IsCyclic (MonoidWithZeroHom.valueGroup v.toValuation.toMonoidWithZeroHom) := by
    rw [htop]
    infer_instance
  let e : (MonoidWithZeroHom.ValueGroup₀ v.toValuation.toMonoidWithZeroHom)ˣ ≃*
      MonoidWithZeroHom.valueGroup v.toValuation.toMonoidWithZeroHom :=
    WithZero.unitsWithZeroEquiv
  exact isCyclic_of_injective e.toMonoidHom e.injective

private noncomputable def valuation_valueGroup_units_map
    {K L ΓK ΓL : Type*} [CommRing K] [Ring L] [Algebra K L]
    [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL) [vK.HasExtension vL] :
    (MonoidWithZeroHom.ValueGroup₀ vK.toMonoidWithZeroHom)ˣ →*
      (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ :=
  Units.map (Valuation.HasExtension.mapValueGroup₀ vK vL).toMonoidHom

/-- For an algebraic value, a power bounded by the field degree lies in the image of the base
value group. The exponent is the gap between two terms tied by cancellation in a minimal-polynomial
relation. -/
private theorem extension_value_power_mem_base_range
    {K L ΓL : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [LinearOrderedCommGroupWithZero ΓL]
    (vK : NormalizedDiscreteValuation K) (vL : Valuation L ΓL)
    [Valuation.HasExtension vK.toValuation vL]
    (f : Polynomial K) (x : L)
    (hroot : f.eval₂ (algebraMap K L) x = 0) (hf : f.Monic) (hx : x ≠ 0)
    (hdeg : f.natDegree ≤ Module.finrank K L) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank K L ∧
      (Units.mk0 (vL.restrict x)
        ((Valuation.restrict_eq_zero_iff vL).not.mpr (vL.ne_zero_iff.mpr hx))) ^ m ∈
        (valuation_valueGroup_units_map vK.toValuation vL).range := by
  classical
  let wK := vK.toValuation.restrict
  let wL := vL.restrict
  let φ := valuation_valueGroup_units_map vK.toValuation vL
  let term : ℕ → L := fun i => algebraMap K L (f.coeff i) * x ^ i
  obtain ⟨i, j, hi, hj, hij, heq, hpos⟩ :=
    valuation_sum_has_tied_terms wL f x hroot hf hx
  have hterm_i : term i ≠ 0 := (wL.pos_iff).mp hpos
  have hcoeff_i : f.coeff i ≠ 0 := by
    have hmap : algebraMap K L (f.coeff i) ≠ 0 := by
      intro hzero
      apply hterm_i
      simp [term, hzero]
    exact (map_ne_zero_iff (algebraMap K L)
      (FaithfulSMul.algebraMap_injective K L)).mp hmap
  have hmul : wL (term i) = wL (term j) := by
    simpa [term] using heq
  have hposj : 0 < wL (term j) := by rw [← hmul]; exact hpos
  have hterm_j : term j ≠ 0 := (wL.pos_iff).mp hposj
  have hcoeff_j : f.coeff j ≠ 0 := by
    have hmap : algebraMap K L (f.coeff j) ≠ 0 := by
      intro hzero
      apply hterm_j
      simp [term, hzero]
    exact (map_ne_zero_iff (algebraMap K L)
      (FaithfulSMul.algebraMap_injective K L)).mp hmap
  have hwt_i : wL (term i) = wL (algebraMap K L (f.coeff i)) * wL x ^ i := by
    simp [term, map_mul, map_pow]
  have hwt_j : wL (term j) = wL (algebraMap K L (f.coeff j)) * wL x ^ j := by
    simp [term, map_mul, map_pow]
  have hvaleq : wL (algebraMap K L (f.coeff i)) * wL x ^ i =
      wL (algebraMap K L (f.coeff j)) * wL x ^ j := by
    rw [← hwt_i, ← hwt_j]
    exact heq
  have hwi : wL (algebraMap K L (f.coeff i)) ≠ 0 := by
    exact (Valuation.restrict_eq_zero_iff vL).not.mpr
      (vL.ne_zero_iff.mpr
        ((map_ne_zero_iff (algebraMap K L)
          (FaithfulSMul.algebraMap_injective K L)).mpr hcoeff_i))
  have hwj : wL (algebraMap K L (f.coeff j)) ≠ 0 := by
    exact (Valuation.restrict_eq_zero_iff vL).not.mpr
      (vL.ne_zero_iff.mpr
        ((map_ne_zero_iff (algebraMap K L)
          (FaithfulSMul.algebraMap_injective K L)).mpr hcoeff_j))
  have hwKi : wK (f.coeff i) ≠ 0 := by
    exact (Valuation.restrict_eq_zero_iff vK.toValuation).not.mpr
      (vK.toValuation.ne_zero_iff.mpr hcoeff_i)
  have hwKj : wK (f.coeff j) ≠ 0 := by
    exact (Valuation.restrict_eq_zero_iff vK.toValuation).not.mpr
      (vK.toValuation.ne_zero_iff.mpr hcoeff_j)
  let ux : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ :=
    Units.mk0 (wL x) ((Valuation.restrict_eq_zero_iff vL).not.mpr
      (vL.ne_zero_iff.mpr hx))
  let ui : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ :=
    Units.mk0 (wL (algebraMap K L (f.coeff i))) hwi
  let uj : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ :=
    Units.mk0 (wL (algebraMap K L (f.coeff j))) hwj
  let uki : (MonoidWithZeroHom.ValueGroup₀ vK.toValuation.toMonoidWithZeroHom)ˣ :=
    Units.mk0 (wK (f.coeff i)) hwKi
  let ukj : (MonoidWithZeroHom.ValueGroup₀ vK.toValuation.toMonoidWithZeroHom)ˣ :=
    Units.mk0 (wK (f.coeff j)) hwKj
  have hunitval : ui * ux ^ i = uj * ux ^ j := by
    apply Units.ext
    simpa [ui, uj, ux, map_mul, map_pow] using hvaleq
  have hmap_i : φ uki = ui := by
    apply Units.ext
    change (Valuation.HasExtension.mapValueGroup₀ vK.toValuation vL)
        (wK (f.coeff i)) = wL (algebraMap K L (f.coeff i))
    exact Valuation.HasExtension.mapValueGroup₀_apply_restrict
      vK.toValuation vL (f.coeff i)
  have hmap_j : φ ukj = uj := by
    apply Units.ext
    change (Valuation.HasExtension.mapValueGroup₀ vK.toValuation vL)
        (wK (f.coeff j)) = wL (algebraMap K L (f.coeff j))
    exact Valuation.HasExtension.mapValueGroup₀_apply_restrict
      vK.toValuation vL (f.coeff j)
  have hiBound : i ≤ f.natDegree := by have := Finset.mem_range.mp hi; omega
  have hjBound : j ≤ f.natDegree := by have := Finset.mem_range.mp hj; omega
  by_cases hijlt : i < j
  · refine ⟨j - i, by omega, ?_, ?_⟩
    · omega
    · have hdecomp : j = (j - i) + i := by omega
      have hpow_decomp : ux ^ j = ux ^ (j - i) * ux ^ i := by
        calc
          ux ^ j = ux ^ ((j - i) + i) := by congr 1 <;> omega
          _ = ux ^ (j - i) * ux ^ i := by rw [pow_add]
      have hcancel : ui * ux ^ i = (uj * ux ^ (j - i)) * ux ^ i := by
        calc
          ui * ux ^ i = uj * ux ^ j := hunitval
          _ = uj * (ux ^ (j - i) * ux ^ i) := by rw [hpow_decomp]
          _ = (uj * ux ^ (j - i)) * ux ^ i := by ac_rfl
      have hright : ui = uj * ux ^ (j - i) := mul_right_cancel hcancel
      have hpow₀ : ux ^ (j - i) = ui * uj⁻¹ := by
        calc
          ux ^ (j - i) = (uj⁻¹ * uj) * ux ^ (j - i) := by simp
          _ = uj⁻¹ * (uj * ux ^ (j - i)) := by ac_rfl
          _ = uj⁻¹ * ui := by rw [← hright]
          _ = ui * uj⁻¹ := mul_comm _ _
      have hpow₁ := hpow₀
      rw [← hmap_i, ← hmap_j] at hpow₁
      have hpow : φ (uki * ukj⁻¹) = ux ^ (j - i) := by
        rw [map_mul, map_inv]
        exact hpow₁.symm
      exact ⟨uki * ukj⁻¹, hpow⟩
  · have hjilt : j < i := by omega
    refine ⟨i - j, by omega, ?_, ?_⟩
    · omega
    · have hdecomp : i = (i - j) + j := by omega
      have hpow_decomp : ux ^ i = ux ^ (i - j) * ux ^ j := by
        calc
          ux ^ i = ux ^ ((i - j) + j) := by congr 1 <;> omega
          _ = ux ^ (i - j) * ux ^ j := by rw [pow_add]
      have hcancel : uj * ux ^ j = (ui * ux ^ (i - j)) * ux ^ j := by
        calc
          uj * ux ^ j = ui * ux ^ i := hunitval.symm
          _ = ui * (ux ^ (i - j) * ux ^ j) := by rw [hpow_decomp]
          _ = (ui * ux ^ (i - j)) * ux ^ j := by ac_rfl
      have hright : uj = ui * ux ^ (i - j) := mul_right_cancel hcancel
      have hpow₀ : ux ^ (i - j) = uj * ui⁻¹ := by
        calc
          ux ^ (i - j) = (ui⁻¹ * ui) * ux ^ (i - j) := by simp
          _ = ui⁻¹ * (ui * ux ^ (i - j)) := by ac_rfl
          _ = ui⁻¹ * uj := by rw [← hright]
          _ = uj * ui⁻¹ := mul_comm _ _
      have hpow₁ := hpow₀
      rw [← hmap_j, ← hmap_i] at hpow₁
      have hpow : φ (ukj * uki⁻¹) = ux ^ (i - j) := by
        rw [map_mul, map_inv]
        exact hpow₁.symm
      exact ⟨ukj * uki⁻¹, hpow⟩

private theorem finite_extension_valueGroup_isCyclic
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {ΓL : Type*} [LinearOrderedCommGroupWithZero ΓL]
    (vK : NormalizedDiscreteValuation K) (vL : Valuation L ΓL)
    [Valuation.HasExtension vK.toValuation vL] :
    IsCyclic (MonoidWithZeroHom.valueGroup vL.toMonoidWithZeroHom) := by
  classical
  let φ := valuation_valueGroup_units_map vK.toValuation vL
  let H := φ.range
  let n := (Module.finrank K L).factorial
  have hbase : IsCyclic ((MonoidWithZeroHom.ValueGroup₀
      vK.toValuation.toMonoidWithZeroHom)ˣ) := normalized_value_group_units_isCyclic vK
  letI : IsCyclic ((MonoidWithZeroHom.ValueGroup₀
      vK.toValuation.toMonoidWithZeroHom)ˣ) := hbase
  letI : IsCyclic H := isCyclic_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hpowers : ∀ u : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ,
      u ^ n ∈ H := by
    intro u
    obtain ⟨x, hxval⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      vL.toMonoidWithZeroHom (u : MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)
    have hxval' : vL.restrict x = (u : MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom) := by
      simpa [Valuation.restrict_def] using hxval
    have hxValNe : vL.restrict x ≠ 0 := by rw [hxval']; exact Units.ne_zero u
    have hx0 : x ≠ 0 := by
      intro hzero
      have hzeroVal : vL.restrict x = 0 := by rw [hzero]; simp
      exact hxValNe hzeroVal
    let f : Polynomial K := minpoly K x
    have hfInt : IsIntegral K x := IsIntegral.of_finite K x
    have hf : f.Monic := by simpa [f] using minpoly.monic hfInt
    have hroot : f.eval₂ (algebraMap K L) x = 0 := by
      simpa [f, Polynomial.aeval_def] using minpoly.aeval K x
    have hdegree : f.natDegree ≤ Module.finrank K L := by
      simpa [f] using (minpoly.natDegree_le (A := K) x)
    obtain ⟨m, hmPos, hmLe, hmPow⟩ :=
      extension_value_power_mem_base_range vK vL f x hroot hf hx0 hdegree
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hmPos hmLe
    let ux : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ :=
      Units.mk0 (vL.restrict x)
        ((Valuation.restrict_eq_zero_iff vL).not.mpr (vL.ne_zero_iff.mpr hx0))
    have hmPow' : ux ^ m ∈ H := by
      change ux ^ m ∈ (valuation_valueGroup_units_map vK.toValuation vL).range
      simpa [ux] using hmPow
    have hpowN : ux ^ n ∈ H := by
      rw [show n = m * k from by simpa [n] using hk, pow_mul]
      exact H.pow_mem hmPow' k
    have hux : ux = u := by
      apply Units.ext
      exact hxval'
    rw [← hux]
    exact hpowN
  let powMap : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ →* H := {
    toFun := fun u => ⟨u ^ n, hpowers u⟩
    map_one' := by simp
    map_mul' := by
      intro a b
      apply Subtype.ext
      simp [mul_pow]
  }
  let e : (MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ ≃*
      MonoidWithZeroHom.valueGroup vL.toMonoidWithZeroHom := WithZero.unitsWithZeroEquiv
  have hinj : Function.Injective powMap := by
    intro a b hab
    have hab' : a ^ n = b ^ n := congrArg Subtype.val hab
    have heq : e a ^ n = e b ^ n := by simpa using congrArg e hab'
    have hstrict : StrictMono (fun z : MonoidWithZeroHom.valueGroup
        vL.toMonoidWithZeroHom => z ^ n) :=
      pow_left_strictMono (Nat.factorial_pos (Module.finrank K L)).ne'
    exact e.injective (hstrict.injective heq)
  letI : IsCyclic ((MonoidWithZeroHom.ValueGroup₀ vL.toMonoidWithZeroHom)ˣ) :=
    isCyclic_of_injective powMap hinj
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

/- A finite field extension of a discretely valued field admits a normalized discrete valuation
extending the base valuation. Algebraicity forces the extension value group to be cyclic; the
base uniformizer ensures it is nontrivial, and the rank-one value-group equivalence normalizes it. -/
private theorem exists_normalized_valuation_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) :
    ∃ vL : NormalizedDiscreteValuation L,
      Valuation.HasExtension vK.toValuation vL.toValuation := by
  classical
  obtain ⟨A, hExt⟩ := exists_valuation_extension_from_valuationRing (L := L) vK.toValuation
  let vExt := A.valuation
  letI : Valuation.HasExtension vK.toValuation vExt := hExt
  let π : K := vK.uniformizer
  have hbaseNeZero : vK.toValuation.restrict π ≠ 0 :=
    (Valuation.restrict_eq_zero_iff vK.toValuation).not.mpr
      (vK.toValuation.ne_zero_iff.mpr vK.uniformizer_ne_zero)
  have hbaseNeOne : vK.toValuation.restrict π ≠ 1 := by
    intro h
    have hval := congrArg
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := vK.toValuation.toMonoidWithZeroHom)) h
    rw [Valuation.embedding_restrict] at hval
    rw [show π = (vK.uniformizer : K) by rfl, vK.uniformizer_value] at hval
    norm_num at hval
  let m := Valuation.HasExtension.mapValueGroup₀ vK.toValuation vExt
  let y := m (vK.toValuation.restrict π)
  have hyNeZero : y ≠ 0 := by
    intro h
    apply hbaseNeZero
    apply (Valuation.HasExtension.mapValueGroup₀_strictMono
      vK.toValuation vExt).injective
    simpa [y] using h
  have hyNeOne : y ≠ 1 := by
    intro h
    apply hbaseNeOne
    apply (Valuation.HasExtension.mapValueGroup₀_strictMono
      vK.toValuation vExt).injective
    simpa [y] using h
  let u : (MonoidWithZeroHom.ValueGroup₀ vExt.toMonoidWithZeroHom)ˣ := Units.mk0 y hyNeZero
  let e : (MonoidWithZeroHom.ValueGroup₀ vExt.toMonoidWithZeroHom)ˣ ≃*
      MonoidWithZeroHom.valueGroup vExt.toMonoidWithZeroHom := WithZero.unitsWithZeroEquiv
  have huNeOne : u ≠ 1 := by
    intro h
    apply hyNeOne
    have hval := congrArg (fun z : (MonoidWithZeroHom.ValueGroup₀
        vExt.toMonoidWithZeroHom)ˣ => (z : MonoidWithZeroHom.ValueGroup₀
        vExt.toMonoidWithZeroHom)) h
    simpa [u] using hval
  have heNeOne : e u ≠ 1 := by
    intro h
    apply huNeOne
    exact e.injective (by simpa using h)
  letI : Nontrivial (MonoidWithZeroHom.valueGroup vExt.toMonoidWithZeroHom) :=
    ⟨⟨e u, 1, heNeOne⟩⟩
  letI : IsCyclic (MonoidWithZeroHom.valueGroup vExt.toMonoidWithZeroHom) :=
    finite_extension_valueGroup_isCyclic vK vExt
  letI : Valuation.IsRankOneDiscrete vExt := Valuation.IsRankOneDiscrete.mk' vExt
  let eNorm := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt vExt
  let vNorm : Valuation L ℤᵐ⁰ := vExt.restrict.map (eNorm : _ →*₀o _)
  have hnormLeOne (x : L) : vNorm x ≤ 1 ↔ vExt x ≤ 1 := by
    change eNorm (vExt.restrict x) ≤ 1 ↔ vExt x ≤ 1
    calc
      eNorm (vExt.restrict x) ≤ 1 ↔ eNorm (vExt.restrict x) ≤ eNorm 1 := by simp
      _ ↔ vExt.restrict x ≤ 1 := eNorm.map_le_map_iff'
      _ ↔ vExt x ≤ 1 := Valuation.restrict_le_one_iff vExt
  have hcomap : vNorm.integer.comap (algebraMap K L) = vK.toValuation.integer := by
    ext x
    change vNorm (algebraMap K L x) ≤ 1 ↔ vK.toValuation x ≤ 1
    rw [hnormLeOne]
    exact Valuation.HasExtension.val_map_le_one_iff vK.toValuation vExt x
  have hsurj : Function.Surjective vNorm := by
    intro z
    obtain ⟨y, hy⟩ := eNorm.surjective z
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      vExt.toMonoidWithZeroHom y
    refine ⟨x, ?_⟩
    change eNorm (vExt.restrict x) = z
    exact (congrArg eNorm hx).trans hy
  have htop : MonoidWithZeroHom.valueGroup vNorm.toMonoidWithZeroHom = ⊤ := by
    apply Subgroup.ext
    intro z
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨x, hx⟩ := hsurj (z : ℤᵐ⁰)
      exact MonoidWithZeroHom.mem_valueGroup vNorm.toMonoidWithZeroHom ⟨x, hx⟩
  letI : IsCyclic (MonoidWithZeroHom.valueGroup vNorm.toMonoidWithZeroHom) := by
    rw [htop]
    infer_instance
  letI : Nontrivial (MonoidWithZeroHom.valueGroup vNorm.toMonoidWithZeroHom) := by
    rw [htop]
    infer_instance
  refine ⟨⟨vNorm, Valuation.IsRankOneDiscrete.mk' vNorm, hsurj⟩, ?_⟩
  exact Valuation.HasExtension.ofComapInteger hcomap

set_option linter.style.haveILetI false in
private theorem normalized_extension_complete_of_complete_base
    {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation]
    (hK : @CompleteSpace K (valuationUniformSpace vK)) :
    @CompleteSpace L (valuationUniformSpace vL) := by
  let fieldK : Field K := inferInstance
  let fieldL : Field L := inferInstance
  let algebraKL : Algebra K L := inferInstance
  letI : Valuation.IsRankOneDiscrete vK.toValuation := vK.isRankOneDiscrete
  letI : Valuation.IsRankOneDiscrete vL.toValuation := vL.isRankOneDiscrete
  let valK : Valued K ℤᵐ⁰ := Valued.mk' vK.toValuation
  letI : Valued K ℤᵐ⁰ := valK
  let valL : Valued L ℤᵐ⁰ := Valued.mk' vL.toValuation
  letI : Valued L ℤᵐ⁰ := valL
  let hKRank := Valuation.IsRankOneDiscrete.rankOne (v := vK.toValuation) (e := 2) (by norm_num)
  letI : Valuation.RankOne vL.toValuation :=
    Valuation.IsRankOneDiscrete.rankOne (v := vL.toValuation) (e := 2) (by norm_num)
  letI : Valuation.RankOne vK.toValuation := {
    hom' := (Valuation.RankOne.hom vL.toValuation).comp
      (Valuation.HasExtension.mapValueGroup₀ vK.toValuation vL.toValuation)
    strictMono' := (Valuation.RankOne.strictMono vL.toValuation).comp
      (Valuation.HasExtension.mapValueGroup₀_strictMono vK.toValuation vL.toValuation)
    exists_val_nontrivial := hKRank.exists_val_nontrivial
  }
  letI : UniformSpace K := valuationUniformSpace vK
  letI : CompleteSpace K := hK
  letI : UniformSpace L := valuationUniformSpace vL
  letI : NormedField K := Valued.toNormedField K ℤᵐ⁰
  letI : NormedField L := Valued.toNormedField L ℤᵐ⁰
  have hπ0 : (vK.uniformizer : K) ≠ 0 := by
    intro h
    have hval : 0 < vK.toValuation (vK.uniformizer : K) := by
      rw [vK.uniformizer_value]
      exact WithZero.exp_pos
    exact hval.ne' (by simp [h])
  have hπnorm : ‖(vK.uniformizer : K)‖ ≠ 1 := by
    intro h
    have hv : valK.v (vK.uniformizer : K) = 1 :=
      (Valued.toNormedField.norm_eq_one_iff (val := valK)).mp h
    change vK.toValuation (vK.uniformizer : K) = 1 at hv
    rw [vK.uniformizer_value] at hv
    norm_num at hv
  letI : NontriviallyNormedField K :=
    NontriviallyNormedField.ofNormNeOne ⟨(vK.uniformizer : K), hπ0, hπnorm⟩
  letI : Field K := fieldK
  letI : Field L := fieldL
  letI : Algebra K L := algebraKL
  letI : NormedSpace K L := {
    norm_smul_le := fun a x => by
      rw [Algebra.smul_def, norm_mul]
      have ha : ‖(algebraMap K L) a‖ = ‖a‖ := by
        rw [Valued.toNormedField.norm_def (val := valL) (x := (algebraMap K L) a),
          Valued.toNormedField.norm_def (val := valK) (x := a)]
        congr 1
        change (Valuation.RankOne.hom valL.v
            (valL.v.restrict ((algebraMap K L) a))) =
          (Valuation.RankOne.hom valK.v (valK.v.restrict a))
        rw [← Valuation.HasExtension.mapValueGroup₀_apply_restrict valK.v valL.v a]
        rfl
      rw [ha]
  }
  exact FiniteDimensional.complete K L
set_option linter.style.haveILetI false in
private theorem valuation_extension_coordinate_bound
    {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation]
    (hK : @CompleteSpace K (valuationUniformSpace vK))
    :
    ∀ i : Fin (Module.finrank K L), ∃ n : ℕ,
      ∀ x : vL.valuationRing,
        vK.toValuation ((Module.finBasis K L).coord i (x : L)) ≤
          vK.toValuation (((vK.uniformizer : K)⁻¹) ^ n) := by
  let fieldK : Field K := inferInstance
  let fieldL : Field L := inferInstance
  let algebraKL : Algebra K L := inferInstance
  letI : Valuation.IsRankOneDiscrete vK.toValuation := vK.isRankOneDiscrete
  letI : Valuation.IsRankOneDiscrete vL.toValuation := vL.isRankOneDiscrete
  let valK : Valued K ℤᵐ⁰ := Valued.mk' vK.toValuation
  letI : Valued K ℤᵐ⁰ := valK
  let valL : Valued L ℤᵐ⁰ := Valued.mk' vL.toValuation
  letI : Valued L ℤᵐ⁰ := valL
  let hKRank := Valuation.IsRankOneDiscrete.rankOne (v := vK.toValuation) (e := 2) (by norm_num)
  letI : Valuation.RankOne vL.toValuation :=
    Valuation.IsRankOneDiscrete.rankOne (v := vL.toValuation) (e := 2) (by norm_num)
  letI : Valuation.RankOne vK.toValuation := {
    hom' := (Valuation.RankOne.hom vL.toValuation).comp
      (Valuation.HasExtension.mapValueGroup₀ vK.toValuation vL.toValuation)
    strictMono' := (Valuation.RankOne.strictMono vL.toValuation).comp
      (Valuation.HasExtension.mapValueGroup₀_strictMono vK.toValuation vL.toValuation)
    exists_val_nontrivial := hKRank.exists_val_nontrivial
  }
  letI : UniformSpace K := valuationUniformSpace vK
  letI : CompleteSpace K := hK
  letI : UniformSpace L := valuationUniformSpace vL
  letI : NormedField K := Valued.toNormedField K ℤᵐ⁰
  letI : NormedField L := Valued.toNormedField L ℤᵐ⁰
  have hπ0 : (vK.uniformizer : K) ≠ 0 := by
    intro h
    have hval : 0 < vK.toValuation (vK.uniformizer : K) := by
      rw [vK.uniformizer_value]
      exact WithZero.exp_pos
    exact hval.ne' (by simp [h])
  have hπnorm : ‖(vK.uniformizer : K)‖ ≠ 1 := by
    intro h
    have hv : valK.v (vK.uniformizer : K) = 1 :=
      (Valued.toNormedField.norm_eq_one_iff (val := valK)).mp h
    change vK.toValuation (vK.uniformizer : K) = 1 at hv
    rw [vK.uniformizer_value] at hv
    norm_num at hv
  letI : NontriviallyNormedField K :=
    NontriviallyNormedField.ofNormNeOne ⟨(vK.uniformizer : K), hπ0, hπnorm⟩
  letI : Field K := fieldK
  letI : Field L := fieldL
  letI : Algebra K L := algebraKL
  letI : NormedSpace K L := {
    norm_smul_le := fun a x => by
      rw [Algebra.smul_def, norm_mul]
      have ha : ‖(algebraMap K L) a‖ = ‖a‖ := by
        rw [Valued.toNormedField.norm_def (val := valL) (x := (algebraMap K L) a),
          Valued.toNormedField.norm_def (val := valK) (x := a)]
        congr 1
        change (Valuation.RankOne.hom valL.v
            (valL.v.restrict ((algebraMap K L) a))) =
          (Valuation.RankOne.hom valK.v (valK.v.restrict a))
        rw [← Valuation.HasExtension.mapValueGroup₀_apply_restrict valK.v valL.v a]
        rfl
      rw [ha]
  }
  let B : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L
  letI : TopologicalSpace vL.valuationRing := valuationRingTopology vL
  intro i
  have hcoord : Continuous (fun x : vL.valuationRing => B.coord i (x : L)) := by
    exact (B.coord i).continuous_of_finiteDimensional.comp continuous_subtype_val
  have hO_bdd : Bornology.IsBounded (Set.range fun x : vL.valuationRing => (x : L)) := by
    have hO_subset : Set.range (fun x : vL.valuationRing => (x : L)) ⊆
        Metric.closedBall (0 : L) 1 := by
      rintro y ⟨x, rfl⟩
      have hx : (x : L) ∈ vL.valuationRing := x.property
      change vL.toValuation (x : L) ≤ 1 at hx
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (Valued.toNormedField.norm_le_one_iff (val := valL)).2 hx
    exact (Metric.isBounded_closedBall (x := (0 : L)) (r := (1 : ℝ))).subset hO_subset
  have hcoord_bdd : Bornology.IsBounded (Set.range fun x : vL.valuationRing => B.coord i (x : L)) := by
    have hrange : Set.range (fun x : vL.valuationRing => B.coord i (x : L)) =
        (LinearMap.toContinuousLinearMap (B.coord i)) ''
          Set.range (fun x : vL.valuationRing => (x : L)) := by
      rw [Set.range_comp']
      rfl
    rw [hrange]
    exact hO_bdd.image (LinearMap.toContinuousLinearMap (B.coord i))
  obtain ⟨R, hR, hball⟩ := hcoord_bdd.subset_closedBall_lt 1 0
  have hπlt : ‖(vK.uniformizer : K)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff (val := valK)]
    change vK.toValuation (vK.uniformizer : K) < 1
    simp [vK.uniformizer_value]
  have hinv : 1 < ‖(vK.uniformizer : K)⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hπ0)).2 hπlt
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hinv
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hpow.eventually_gt_atTop R)
  have hRpow : R < ‖(vK.uniformizer : K)⁻¹‖ ^ n := hn n le_rfl
  refine ⟨n, ?_⟩
  intro x
  have hcoord_norm : ‖B.coord i (x : L)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball ⟨x, rfl⟩
  apply (Valued.toNormedField.norm_le_iff (val := valK)).mp
  calc
    ‖B.coord i (x : L)‖ ≤ R := hcoord_norm
    _ ≤ ‖(vK.uniformizer : K)⁻¹‖ ^ n := hRpow.le
    _ = ‖((vK.uniformizer : K)⁻¹) ^ n‖ := by rw [norm_pow]

/-- If `K` is complete, the valuation integers of a finite extension are a finite module over
those of `K`: scale each basis coordinate into `O_K` and embed into a finite free `O_K`-module. -/
private theorem valuation_integer_ring_module_finite_of_complete
    {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation]
    (hK : @CompleteSpace K (valuationUniformSpace vK)) :
    Module.Finite vK.toValuation.integer vL.toValuation.integer := by
  classical
  haveI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
  have hcoord := valuation_extension_coordinate_bound vK vL hK
  let B : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L
  let π : K := (vK.uniformizer : K)
  have hπ0 : π ≠ 0 := by
    have hpos : 0 < vK.toValuation (vK.uniformizer : K) := by
      rw [vK.uniformizer_value]
      exact WithZero.exp_pos
    intro h
    rw [show (vK.uniformizer : K) = π by rfl, h, map_zero] at hpos
    exact (lt_irrefl 0) hpos
  let n : Fin (Module.finrank K L) → ℕ := fun i => Classical.choose (hcoord i)
  have hn (i : Fin (Module.finrank K L)) (x : vL.toValuation.integer) :
      vK.toValuation (B.coord i (x : L)) ≤
        vK.toValuation (π⁻¹ ^ n i) := by
    simpa [B, π, n] using (Classical.choose_spec (hcoord i) x)
  have hprod (i : Fin (Module.finrank K L)) :
      vK.toValuation (π ^ n i) * vK.toValuation (π⁻¹ ^ n i) = 1 := by
    calc
      _ = vK.toValuation (π ^ n i * π⁻¹ ^ n i) :=
        (Valuation.map_mul vK.toValuation (π ^ n i) (π⁻¹ ^ n i)).symm
      _ = vK.toValuation ((π * π⁻¹) ^ n i) := by rw [mul_pow]
      _ = vK.toValuation (1 ^ n i) := by rw [mul_inv_cancel₀ hπ0]
      _ = 1 := by simp
  have hmem (i : Fin (Module.finrank K L)) (x : vL.toValuation.integer) :
      π ^ n i * B.coord i (x : L) ∈ vK.toValuation.integer := by
    change vK.toValuation (π ^ n i * B.coord i (x : L)) ≤ 1
    calc
      _ = vK.toValuation (π ^ n i) * vK.toValuation (B.coord i (x : L)) :=
        Valuation.map_mul _ _ _
      _ ≤ vK.toValuation (π ^ n i) * vK.toValuation (π⁻¹ ^ n i) :=
        mul_le_mul_of_nonneg_left (hn i x) zero_le
      _ = 1 := hprod i
  let φ : vL.toValuation.integer →ₗ[vK.toValuation.integer]
      (Fin (Module.finrank K L) → vK.toValuation.integer) := {
    toFun := fun x i => ⟨π ^ n i * B.coord i (x : L), hmem i x⟩
    map_add' := by
      intro x y
      ext i
      simp [B, mul_add]
    map_smul' := by
      intro r x
      ext i
      simp only [Pi.smul_apply, RingHom.id_apply, Valuation.HasExtension.val_smul,
        (B.coord i).map_smul, smul_eq_mul, Subring.coe_mul]
      ring
  }
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    have hsub0 : (x : L) - (y : L) = 0 := by
      apply (B.forall_coord_eq_zero_iff).1
      intro i
      have hcoeff : π ^ n i * B.coord i (x : L) = π ^ n i * B.coord i (y : L) := by
        have h := congrArg (fun z : vK.toValuation.integer => (z : K)) (congrFun hxy i)
        change π ^ n i * B.coord i (x : L) = π ^ n i * B.coord i (y : L) at h
        exact h
      have hpownz : π ^ n i ≠ 0 := pow_ne_zero _ hπ0
      have hcoord_eq : B.coord i (x : L) = B.coord i (y : L) :=
        mul_left_cancel₀ hpownz hcoeff
      simp [map_sub, hcoord_eq]
    exact sub_eq_zero.mp hsub0
  exact Module.Finite.of_injective φ hinj

set_option linter.style.haveILetI false in
private theorem valuation_integer_ramification_inertia_degree_of_complete
    {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation]
    (hK : @CompleteSpace K (valuationUniformSpace vK)) :
    let p := IsLocalRing.maximalIdeal vK.toValuation.integer
    p.ramificationIdx' (IsLocalRing.maximalIdeal vL.toValuation.integer) *
      Module.finrank vK.residueField vL.residueField = Module.finrank K L := by
  letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
  letI : IsDiscreteValuationRing vL.valuationRing := vL.isDiscreteValuationRing
  letI : Module.Finite vK.toValuation.integer vL.toValuation.integer :=
    valuation_integer_ring_module_finite_of_complete vK vL hK
  let p : Ideal vK.toValuation.integer := IsLocalRing.maximalIdeal _
  haveI : p.IsMaximal := by
    dsimp [p]
    infer_instance
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hres : p.inertiaDeg' (IsLocalRing.maximalIdeal vL.toValuation.integer) =
      Module.finrank vK.residueField vL.residueField := by
    rw [Ideal.inertiaDeg'_algebraMap]
    rfl
  have hdegree : p.ramificationIdx' (IsLocalRing.maximalIdeal vL.toValuation.integer) *
      p.inertiaDeg' (IsLocalRing.maximalIdeal vL.toValuation.integer) = Module.finrank K L := by
    simpa only [p] using (Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing
      (R := vK.toValuation.integer) (S := vL.toValuation.integer) (K := K) (L := L) hp0)
  rw [← hres]
  exact hdegree

/-- The local degree formula for a compatible normalized valuation over a complete base. The
value-group index is computed as the index of the image of `Kˣ` in the additive value group of `L`. -/
theorem local_degree_formula_of_compatible_valuations
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL.toValuation]
    (hK : @CompleteSpace K (valuationUniformSpace vK)) :
    (AddSubgroup.closure (Set.range (fun x : Kˣ => -WithZero.log
      (vL.toValuation (algebraMap K L (x : K)))))).index *
      Module.finrank vK.residueField vL.residueField = Module.finrank K L := by
  rw [normalized_value_group_index_eq_ramificationIdx vK vL]
  exact valuation_integer_ramification_inertia_degree_of_complete vK vL hK

/-- A finite extension of a complete discretely valued field has at most one compatible
normalized valuation. Completeness bounds coordinates of valuation-ring elements, making the
valuation integers finite over the base ring; integrality then forces the rings to coincide. -/
theorem normalized_extension_unique_of_complete
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL₁ vL₂ : NormalizedDiscreteValuation L)
    [Valuation.HasExtension vK.toValuation vL₁.toValuation]
    [Valuation.HasExtension vK.toValuation vL₂.toValuation]
    (hK : @CompleteSpace K (valuationUniformSpace vK)) :
    vL₁.toValuation = vL₂.toValuation := by
  letI : IsDiscreteValuationRing vK.valuationRing := vK.isDiscreteValuationRing
  letI : IsDiscreteValuationRing vL₁.valuationRing := vL₁.isDiscreteValuationRing
  letI : IsDiscreteValuationRing vL₂.valuationRing := vL₂.isDiscreteValuationRing
  letI : Valuation.IsRankOneDiscrete vL₁.toValuation := vL₁.isRankOneDiscrete
  letI : Valuation.IsRankOneDiscrete vL₂.toValuation := vL₂.isRankOneDiscrete
  letI : Module.Finite vK.valuationRing vL₁.valuationRing :=
    valuation_integer_ring_module_finite_of_complete vK vL₁ hK
  letI : Module.Finite vK.valuationRing vL₂.valuationRing :=
    valuation_integer_ring_module_finite_of_complete vK vL₂ hK
  have h₁₂ : vL₁.valuationRing ≤ vL₂.valuationRing := by
    intro x hx
    let a : vL₁.valuationRing := ⟨x, hx⟩
    have ha : IsIntegral vK.valuationRing a := IsIntegral.of_finite _ a
    have ha' : IsIntegral vL₂.valuationRing (x : L) := ha.algebraMap.tower_top
    exact (Valuation.Integers.isIntegral_iff_v_le_one
      (Valuation.integer.integers vL₂.toValuation)).mp ha'
  have h₂₁ : vL₂.valuationRing ≤ vL₁.valuationRing := by
    intro x hx
    let a : vL₂.valuationRing := ⟨x, hx⟩
    have ha : IsIntegral vK.valuationRing a := IsIntegral.of_finite _ a
    have ha' : IsIntegral vL₁.valuationRing (x : L) := ha.algebraMap.tower_top
    exact (Valuation.Integers.isIntegral_iff_v_le_one
      (Valuation.integer.integers vL₁.toValuation)).mp ha'
  let e : vL₁.valuationRing ≃+* vL₂.valuationRing := {
    toFun := fun x => ⟨(x : L), h₁₂ x.2⟩
    invFun := fun x => ⟨(x : L), h₂₁ x.2⟩
    left_inv := fun x => Subtype.ext rfl
    right_inv := fun x => Subtype.ext rfl
    map_mul' := fun x y => Subtype.ext rfl
    map_add' := fun x y => Subtype.ext rfl
  }
  have hgen₁ : IsLocalRing.maximalIdeal vL₁.valuationRing =
      Ideal.span {(vL₁.uniformizer : vL₁.valuationRing)} := by
    simpa [NormalizedDiscreteValuation.valuationRing] using
      (Valuation.IsUniformizer.is_generator vL₁.uniformizer_isUniformizer)
  have hmax := IsLocalRing.map_ringEquiv_maximalIdeal e
  have hgen₂ : IsLocalRing.maximalIdeal vL₂.valuationRing =
      Ideal.span {(e vL₁.uniformizer : vL₂.valuationRing)} := by
    rw [← hmax, hgen₁, Ideal.map_span]
    simp
  have hpi : vL₂.toValuation (vL₁.uniformizer : L) = WithZero.exp (-1 : ℤ) := by
    have huni : Valuation.IsUniformizer vL₂.toValuation (e vL₁.uniformizer) :=
      Valuation.isUniformizer_of_maximalIdeal_eq_span (v := vL₂.toValuation) hgen₂
    have hval := huni
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v := vL₂.toValuation) vL₂.surjective] at hval
    simpa [e] using hval
  have hunit (u : vL₁.valuationRingˣ) : vL₂.toValuation (u : L) = 1 := by
    let u₂ : vL₂.valuationRingˣ := Units.map e u
    have hu₂ : vL₂.toValuation (u₂ : L) = 1 :=
      (vL₂.isUnit_iff_toValuation_eq_one u₂).mp u₂.isUnit
    simpa [u₂, e] using hu₂
  have hvalue (a : vL₁.valuationRing) (ha : a ≠ 0) :
      vL₂.toValuation (a : L) = vL₁.toValuation (a : L) := by
    obtain ⟨n, hn, u, hu⟩ := vL₁.exists_unit_mul_uniformizer_pow_valuation a ha
    have hw : vL₂.toValuation (a : L) = WithZero.exp (-(n : ℤ)) := by
      rw [show (a : L) = (vL₁.uniformizer : L) ^ n * (u : L) from
        congrArg (fun z : vL₁.valuationRing => (z : L)) hu, map_mul, map_pow, hpi, hunit u]
      simp [← WithZero.exp_nsmul]
    exact hw.trans hn.symm
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
    (A := vL₁.valuationRing) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha : a = 0
  · simp [ha]
  calc
    vL₁.toValuation ((a : vL₁.valuationRing) / b) =
        vL₁.toValuation (a : L) / vL₁.toValuation (b : L) := map_div₀ _ _ _
    _ = vL₂.toValuation (a : L) / vL₂.toValuation (b : L) := by rw [hvalue a ha, hvalue b hb0]
    _ = vL₂.toValuation ((a : vL₁.valuationRing) / b) := (map_div₀ _ _ _).symm


/-- The normalized ramification-index times residue-degree equality for a fixed extension valuation. -/
def localDegreeFormulaForExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K) (vL : NormalizedDiscreteValuation L)
    (hExt : Valuation.HasExtension vK.toValuation vL.toValuation) : Prop := by
  letI : Valuation.HasExtension vK.toValuation vL.toValuation := hExt
  exact (AddSubgroup.closure (Set.range (fun x : Kˣ => -WithZero.log
    (vL.toValuation (algebraMap K L (x : K)))))).index *
    Module.finrank vK.residueField vL.residueField = Module.finrank K L

/-- Every finite extension of a complete discretely valued field admits a unique normalized
extension valuation, and its ramification index times residue degree equals its field degree.
The value-group index is the index of the image of `Kˣ` in the additive value group of `L`. -/
@[book_ref "ant6-thm-local-degree"]
theorem finite_extension_local_degree
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (vK : NormalizedDiscreteValuation K)
    (hK : @CompleteSpace K (valuationUniformSpace vK)) :
    ∃! vL : NormalizedDiscreteValuation L,
      ∃ hExt : Valuation.HasExtension vK.toValuation vL.toValuation,
        localDegreeFormulaForExtension vK vL hExt := by
  obtain ⟨vL, hExt⟩ := exists_normalized_valuation_extension (L := L) vK
  letI : Valuation.HasExtension vK.toValuation vL.toValuation := hExt
  have hdegree := local_degree_formula_of_compatible_valuations vK vL hK
  refine ⟨vL, ⟨hExt, ?_⟩, ?_⟩
  · simpa [localDegreeFormulaForExtension] using hdegree
  · intro w hw
    rcases hw with ⟨hWExt, _⟩
    letI : Valuation.HasExtension vK.toValuation w.toValuation := hWExt
    have hval : w.toValuation = vL.toValuation :=
      normalized_extension_unique_of_complete vK w vL hK
    cases w with
    | mk wVal hwRank hwSurj =>
      cases vL with
      | mk vVal hVRank hVSurj =>
        change wVal = vVal at hval
        cases hval
        rfl
section GlobalDecompositionFoundation

open Polynomial
open scoped TensorProduct
open Uniformity

/-- A surjective valuation with values in `ℤᵐ⁰` is rank-one discrete: its value group is the full cyclic unit group. -/
theorem valuation_isRankOneDiscrete_of_surjective
    {R : Type*} [Ring R] (v : Valuation R ℤᵐ⁰) (hsurj : Function.Surjective v) :
    Valuation.IsRankOneDiscrete v := by
  have hGroup : v.valueGroup = ⊤ := by
    ext u
    constructor
    · intro _
      trivial
    · intro _
      rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm]
      rcases hsurj (u : ℤᵐ⁰) with ⟨x, hx⟩
      exact ⟨1, by simp, x, by simp [hx]⟩
  have hCyclic : IsCyclic v.valueGroup := by
    rw [hGroup]
    infer_instance
  have hNontrivial : Nontrivial v.valueGroup := by
    rw [hGroup]
    infer_instance
  exact Valuation.IsRankOneDiscrete.mk' v

/-- The `p`-adic valuation on `ℚ_[p]`, transported from `Rat.padicValuation p` across the canonical
completion equivalence. Its values are normalized so that `p` has value `exp (-1)`. -/
noncomputable def padicValuationQp (p : ℕ) [Fact p.Prime] : Valuation ℚ_[p] ℤᵐ⁰ :=
  ((Valued.v : Valuation (UniformSpace.Completion (WithVal (Rat.padicValuation p))) ℤᵐ⁰).comap
    (Padic.withValRingEquiv (p := p)).symm.toRingHom)

/-- The transported `p`-adic valuation on `ℚ_[p]` is surjective. -/
theorem padicValuationQp_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (padicValuationQp p) := by
  have hcompletion :
      Function.Surjective (Valued.v : UniformSpace.Completion (WithVal (Rat.padicValuation p)) → ℤᵐ⁰) := by
    rw [Valued.valuedCompletion_surjective_iff]
    intro γ
    obtain ⟨x, hx⟩ := Rat.surjective_padicValuation p γ
    exact ⟨WithVal.toVal (Rat.padicValuation p) x, by simpa using hx⟩
  intro γ
  obtain ⟨x, hx⟩ := hcompletion γ
  let e := Padic.withValRingEquiv (p := p)
  refine ⟨e x, ?_⟩
  change Valued.v (e.symm (e x)) = γ
  rw [RingEquiv.symm_apply_apply]
  exact hx

/-- The canonical normalized discrete valuation on `ℚ_[p]`. -/
noncomputable def padicNormalizedValuation (p : ℕ) [Fact p.Prime] :
    NormalizedDiscreteValuation ℚ_[p] where
  toValuation := padicValuationQp p
  isRankOneDiscrete :=
    valuation_isRankOneDiscrete_of_surjective _ (padicValuationQp_surjective p)
  surjective := padicValuationQp_surjective p

/-- The transported normalized `p`-adic valuation sends `p` to `exp (-1)`. -/
theorem padicValuationQp_apply_self (p : ℕ) [Fact p.Prime] :
    padicValuationQp p (p : ℚ_[p]) = WithZero.exp (-1 : ℤ) := by
  let e := Padic.withValRingEquiv (p := p)
  have heq : e ((p : WithVal (Rat.padicValuation p)) : (Rat.padicValuation p).Completion) = (p : ℚ_[p]) := by
    change Padic.withValUniformEquiv (p := p) _ = _
    rw [Padic.withValUniformEquiv_cast_apply]
    simp
  have hring : e ((p : WithVal (Rat.padicValuation p)) : (Rat.padicValuation p).Completion) = (p : ℚ_[p]) := by
    simpa only [Padic.toEquiv_withValUniformEquiv_eq_toEquiv_withValRingEquiv] using heq
  have hsymm : e.symm (p : ℚ_[p]) = ((p : WithVal (Rat.padicValuation p)) : (Rat.padicValuation p).Completion) := by
    simpa using (congrArg e.symm hring).symm
  change Valued.v (e.symm (p : ℚ_[p])) = _
  rw [hsymm, Valued.valuedCompletion_apply]
  exact Rat.padicValuation_self p

/-- For a surjective `ℤᵐ⁰`-valuation, the value-group embedding reaches every ambient value. -/
theorem valueGroupEmbedding_surjective_of_surjective_valuation
    {R : Type*} [Ring R] (v : Valuation R ℤᵐ⁰) (hsurj : Function.Surjective v) :
    Function.Surjective (MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : R →*₀ ℤᵐ⁰))) := by
  intro γ
  by_cases hγ : γ = 0
  · exact ⟨0, by simp [hγ]⟩
  · obtain ⟨x, hx⟩ := hsurj γ
    refine ⟨v.restrict x, ?_⟩
    rw [Valuation.embedding_restrict]
    exact hx

/-- A surjective `ℤᵐ⁰`-valuation has a uniformity basis indexed by ambient value thresholds. -/
theorem valued_hasBasis_uniformity_of_surjective_valuation {R : Type*} [Ring R]
    [Valued R ℤᵐ⁰] (hsurj : Function.Surjective (Valued.v : R → ℤᵐ⁰)) :
    (𝓤 R).HasBasis (fun _ : (ℤᵐ⁰)ˣ => True)
      (fun γ => {z : R × R | Valued.v (z.2 - z.1) < γ.1}) := by
  let v : Valuation R ℤᵐ⁰ := Valued.v
  let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : R →*₀ ℤᵐ⁰))
  have hEmb := valueGroupEmbedding_surjective_of_surjective_valuation v hsurj
  have hOld := Valued.hasBasis_uniformity R ℤᵐ⁰
  refine hOld.to_hasBasis (fun δ _ => ?_) (fun γ _ => ?_)
  · let γ : (ℤᵐ⁰)ˣ := Units.map emb δ
    refine ⟨γ, trivial, ?_⟩
    intro z hz
    change Valued.v (z.2 - z.1) < γ.1 at hz
    change v.restrict (z.2 - z.1) < δ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    simpa [γ, emb, v] using hz
  · obtain ⟨a, ha⟩ := hEmb γ.1
    have ha0 : a ≠ 0 := by
      intro hzero
      have hγzero : γ.1 = 0 := by rw [← ha, hzero]; simp
      exact γ.ne_zero hγzero
    let δ : v.ValueGroup₀ˣ := Units.mk0 a ha0
    refine ⟨δ, trivial, ?_⟩
    intro z hz
    change v.restrict (z.2 - z.1) < δ.1 at hz
    change Valued.v (z.2 - z.1) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding] at hz
    have hEmbVal : emb δ.1 = γ.1 := by simpa [δ, emb] using ha
    rw [← hEmbVal]
    exact hz

set_option linter.style.haveILetI false in
/-- The canonical equivalence from `ℚ_[p]` to the completion is a uniform inducing map for the
transported valuation topology. -/
theorem padicValuationQp_isUniformInducing (p : ℕ) [Fact p.Prime] :
    @IsUniformInducing ℚ_[p] (UniformSpace.Completion (WithVal (Rat.padicValuation p)))
      ((Valued.mk' (padicValuationQp p)).toUniformSpace)
      ((Valued.valuedCompletion : Valued (UniformSpace.Completion (WithVal (Rat.padicValuation p))) ℤᵐ⁰).toUniformSpace)
      (Padic.withValRingEquiv (p := p)).symm := by
  letI : Valued ℚ_[p] ℤᵐ⁰ := Valued.mk' (padicValuationQp p)
  letI : Valued (UniformSpace.Completion (WithVal (Rat.padicValuation p))) ℤᵐ⁰ := Valued.valuedCompletion
  have hSourceSurj : Function.Surjective (Valued.v : ℚ_[p] → ℤᵐ⁰) := by
    change Function.Surjective (padicValuationQp p)
    exact padicValuationQp_surjective p
  have hTargetSurj :
      Function.Surjective (Valued.v : UniformSpace.Completion (WithVal (Rat.padicValuation p)) → ℤᵐ⁰) := by
    rw [Valued.valuedCompletion_surjective_iff]
    intro γ
    obtain ⟨x, hx⟩ := Rat.surjective_padicValuation p γ
    exact ⟨WithVal.toVal (Rat.padicValuation p) x, by simpa using hx⟩
  have hSource := valued_hasBasis_uniformity_of_surjective_valuation hSourceSurj
  have hTarget := valued_hasBasis_uniformity_of_surjective_valuation hTargetSurj
  let e := (Padic.withValRingEquiv (p := p)).symm
  have hmatch (x y : ℚ_[p]) : padicValuationQp p (y - x) = Valued.v (e y - e x) := by
    change Valued.v (e (y - x)) = Valued.v (e y - e x)
    rw [map_sub]
  refine (Filter.HasBasis.isUniformInducing_iff hSource hTarget).2 ?_
  constructor
  · intro γ _
    refine ⟨γ, trivial, ?_⟩
    intro x y hxy
    change padicValuationQp p (y - x) < γ.1 at hxy
    change Valued.v (e y - e x) < γ.1
    rw [← hmatch x y]
    exact hxy
  · intro γ _
    refine ⟨γ, trivial, ?_⟩
    intro x y hxy
    change Valued.v (e y - e x) < γ.1 at hxy
    change padicValuationQp p (y - x) < γ.1
    rw [hmatch x y]
    exact hxy

set_option linter.style.haveILetI false in
/-- The canonical normalized discrete valuation makes `ℚ_[p]` complete for its valuation topology. -/
theorem padicNormalizedValuation_complete (p : ℕ) [Fact p.Prime] :
    @CompleteSpace ℚ_[p] (valuationUniformSpace (padicNormalizedValuation p)) := by
  letI : Valued ℚ_[p] ℤᵐ⁰ := Valued.mk' (padicValuationQp p)
  let e := (Padic.withValRingEquiv (p := p)).symm
  have h : @IsUniformInducing ℚ_[p] (UniformSpace.Completion (WithVal (Rat.padicValuation p)))
      (valuationUniformSpace (padicNormalizedValuation p))
      ((Valued.valuedCompletion : Valued (UniformSpace.Completion (WithVal (Rat.padicValuation p))) ℤᵐ⁰).toUniformSpace) e :=
    padicValuationQp_isUniformInducing p
  exact (h.completeSpace_congr e.surjective).2 inferInstance



/-- Base-changing a finite simple algebra presented by a power basis gives the quotient by its
minimal polynomial transported to the coefficient extension. -/
noncomputable def powerBasis_tensor_equiv_adjoinRoot
    {F E K : Type*} [Field F] [CommRing E] [CommRing K]
    [Algebra F E] [Algebra F K] (pb : PowerBasis F K) :
    E ⊗[F] K ≃ₐ[E]
      AdjoinRoot ((minpoly F pb.gen).map (algebraMap F E)) := by
  let f : Polynomial F := minpoly F pb.gen
  let f' : Polynomial E := f.map (algebraMap F E)
  let q : Polynomial (E ⊗[F] F) :=
    f.map Algebra.TensorProduct.includeRight.toRingHom
  have hroot : aeval (AdjoinRoot.root f) (minpoly F pb.gen) = 0 := by
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hgen : aeval pb.gen f = 0 := minpoly.aeval F pb.gen
  let e : AdjoinRoot f ≃ₐ[F] K := AdjoinRoot.equiv' f pb hroot hgen
  let te : E ⊗[F] AdjoinRoot f ≃ₐ[E] E ⊗[F] K :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
  let qeq : E ⊗[F] AdjoinRoot f ≃ₐ[E] AdjoinRoot q :=
    AdjoinRoot.tensorAlgEquiv f q rfl
  have hcomp :
      ((Algebra.TensorProduct.rid F E E).toRingHom).comp
        Algebra.TensorProduct.includeRight.toRingHom = algebraMap F E := by
    ext x
    change Algebra.TensorProduct.rid F E E (1 ⊗ₜ[F] x) = algebraMap F E x
    rw [Algebra.TensorProduct.rid_tmul]
    simp [Algebra.smul_def]
  have hpoly : q.map (Algebra.TensorProduct.rid F E E).toRingHom = f' := by
    dsimp [q, f']
    rw [Polynomial.map_map]
    exact congrArg (fun g : F →+* E => f.map g) hcomp
  have hassoc : Associated (q.map (Algebra.TensorProduct.rid F E E).toRingHom) f' := by
    rw [hpoly]
  let qe : AdjoinRoot q ≃ₐ[E] AdjoinRoot f' :=
    AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid F E E) q f' hassoc
  simpa [f'] using te.symm.trans (qeq.trans qe)




/-- A polynomial quotient splits as the product of its quotients by pairwise-coprime factors. -/
noncomputable def adjoinRoot_equiv_pi_of_pairwise_coprime_factors
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : Polynomial R) (g : ι → Polynomial R)
    (hprod : f = ∏ i, g i)
    (hcoprime : Pairwise (Function.onFun IsCoprime g)) :
    AdjoinRoot f ≃ₐ[R] (∀ i, AdjoinRoot (g i)) := by
  classical
  have hpair : Pairwise (Function.onFun IsCoprime (fun i =>
      Ideal.span ({g i} : Set (Polynomial R)))) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff (g i) (g j)).2 (hcoprime hij)
  have hspan : Ideal.span ({f} : Set (Polynomial R)) =
      ⨅ i, Ideal.span ({g i} : Set (Polynomial R)) := by
    calc
      Ideal.span {f} = Ideal.span {∏ i, g i} := by rw [hprod]
      _ = ⨅ i, Ideal.span {g i} := by
        symm
        simpa [Finset.inf_eq_iInf] using (Ideal.finset_inf_span_singleton Finset.univ g (by
          intro i hi j hj hij
          exact hcoprime hij))
  let e : AdjoinRoot f ≃+* (∀ i, AdjoinRoot (g i)) :=
    (Ideal.quotEquivOfEq hspan).trans
      (Ideal.quotientInfRingEquivPiQuotient
        (fun i => Ideal.span ({g i} : Set (Polynomial R))) hpair)
  exact AlgEquiv.ofRingEquiv (f := e) (by
    intro x
    ext i
    change (Ideal.quotientInfRingEquivPiQuotient
      (fun j => Ideal.span ({g j} : Set (Polynomial R))) hpair)
      ((Ideal.quotEquivOfEq hspan)
        (Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial R))) (Polynomial.C x))) i
      = Ideal.Quotient.mk (Ideal.span ({g i} : Set (Polynomial R))) (Polynomial.C x)
    simp)

theorem adjoinRoot_equiv_pi_of_pairwise_coprime_factors_root
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : Polynomial R) (g : ι → Polynomial R)
    (hprod : f = ∏ i, g i)
    (hcoprime : Pairwise (Function.onFun IsCoprime g)) (i : ι) :
    adjoinRoot_equiv_pi_of_pairwise_coprime_factors f g hprod hcoprime
      (AdjoinRoot.root f) i = AdjoinRoot.root (g i) := by
  classical
  have hpair : Pairwise (Function.onFun IsCoprime (fun i =>
      Ideal.span ({g i} : Set (Polynomial R)))) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff (g i) (g j)).2 (hcoprime hij)
  have hspan : Ideal.span ({f} : Set (Polynomial R)) =
      ⨅ i, Ideal.span ({g i} : Set (Polynomial R)) := by
    calc
      Ideal.span {f} = Ideal.span {∏ i, g i} := by rw [hprod]
      _ = ⨅ i, Ideal.span {g i} := by
        symm
        simpa [Finset.inf_eq_iInf] using (Ideal.finset_inf_span_singleton Finset.univ g (by
          intro i hi j hj hij
          exact hcoprime hij))
  change (Ideal.quotientInfRingEquivPiQuotient
      (fun j => Ideal.span ({g j} : Set (Polynomial R))) hpair)
    ((Ideal.quotEquivOfEq hspan)
      (Ideal.Quotient.mk (Ideal.span ({f} : Set (Polynomial R))) Polynomial.X)) i
      = Ideal.Quotient.mk (Ideal.span ({g i} : Set (Polynomial R))) Polynomial.X
  rw [Ideal.quotEquivOfEq_mk, Ideal.quotientInfRingEquivPiQuotient_mk_apply]

theorem multiset_prod_eq_toFinset_prod_of_nodup
    {α : Type*} [DecidableEq α] [CommMonoid α] (m : Multiset α) (hm : m.Nodup) :
    m.prod = m.toFinset.prod id := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rcases Multiset.nodup_cons.mp hm with ⟨ha, hm⟩
    simp [Multiset.prod_cons, Multiset.toFinset_cons, ha, ih hm]

/-- A monic separable polynomial quotient splits over its normalized irreducible factors. The
index type contains each factor once, since separability makes the multiset of factors nodup. -/
noncomputable def monic_separable_adjoinRoot_equiv_pi_normalizedFactors
    {E : Type*} [Field E] [DecidableEq E] (f : Polynomial E) (hf : f.Monic)
    (hsep : f.Separable) :
    AdjoinRoot f ≃ₐ[E]
      (∀ i : {g // g ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset},
        AdjoinRoot i.val) := by
  classical
  let m : Multiset (Polynomial E) := UniqueFactorizationMonoid.normalizedFactors f
  let s : Finset (Polynomial E) := m.toFinset
  let ι := {g // g ∈ s}
  let g : ι → Polynomial E := fun i => i.val
  have hnodup : m.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp
      hsep.squarefree
  have hprod_m : m.prod = f := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
    simpa [hf.leadingCoeff] using h
  have hprod_subtype : s.prod id = ∏ i : ι, i.val := by
    exact Finset.prod_subtype (s := s) (p := fun x => x ∈ s) (by intro x; rfl) id
  have hprod_factors : (∏ i : ι, g i) = f := by
    calc
      (∏ i : ι, g i) = s.prod id := by simpa [g] using hprod_subtype.symm
      _ = m.prod := (multiset_prod_eq_toFinset_prod_of_nodup m hnodup).symm
      _ = f := hprod_m
  have hmem (i : ι) : i.val ∈ m := Multiset.mem_toFinset.mp i.property
  have hirred_monic (i : ι) : Irreducible (g i) ∧ (g i).Monic := by
    have h := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).1 (hmem i)
    exact ⟨h.1, h.2.1⟩
  have hcoprime : Pairwise (Function.onFun IsCoprime g) := by
    intro i j hij
    have hnotdiv : ¬ g i ∣ g j := by
      intro hdiv
      have hdiv' : g j ∣ g i := (hirred_monic i).1.dvd_symm (hirred_monic j).1 hdiv
      have heq : g i = g j := eq_of_monic_of_associated
        (hirred_monic i).2 (hirred_monic j).2 (associated_of_dvd_dvd hdiv hdiv')
      exact hij (Subtype.ext heq)
    exact (EuclideanDomain.dvd_or_coprime (g i) (g j) (hirred_monic i).1).resolve_left hnotdiv
  exact adjoinRoot_equiv_pi_of_pairwise_coprime_factors f g hprod_factors.symm hcoprime

/-- Combining the power-basis presentation with CRT gives the product over any explicit
pairwise-coprime factorization of the transported minimal polynomial. -/
noncomputable def powerBasis_tensor_equiv_pi_of_pairwise_coprime_factors
    {F E K ι : Type*} [Field F] [CommRing E] [CommRing K]
    [Fintype ι] [DecidableEq ι] [Algebra F E] [Algebra F K]
    (pb : PowerBasis F K) (g : ι → Polynomial E)
    (hprod : (minpoly F pb.gen).map (algebraMap F E) = ∏ i, g i)
    (hcoprime : Pairwise (Function.onFun IsCoprime g)) :
    E ⊗[F] K ≃ₐ[E] (∀ i, AdjoinRoot (g i)) := by
  exact (powerBasis_tensor_equiv_adjoinRoot pb).trans
    (adjoinRoot_equiv_pi_of_pairwise_coprime_factors _ g hprod hcoprime)

/-- The power-basis tensor presentation followed by the canonical CRT factorization of a monic
separable transported minimal polynomial. -/
noncomputable def powerBasis_tensor_equiv_pi_normalizedFactors
    {F E K : Type*} [Field F] [Field E] [DecidableEq E] [CommRing K]
    [Algebra F E] [Algebra F K] (pb : PowerBasis F K)
    (hmonic : ((minpoly F pb.gen).map (algebraMap F E)).Monic)
    (hsep : ((minpoly F pb.gen).map (algebraMap F E)).Separable) :
    E ⊗[F] K ≃ₐ[E]
      (∀ i : {g // g ∈
        (UniqueFactorizationMonoid.normalizedFactors
          ((minpoly F pb.gen).map (algebraMap F E))).toFinset}, AdjoinRoot i.val) := by
  exact (powerBasis_tensor_equiv_adjoinRoot pb).trans
    (monic_separable_adjoinRoot_equiv_pi_normalizedFactors _ hmonic hsep)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The same presentation with the tensor factors ordered as `K ⊗[F] E`. -/
noncomputable def powerBasis_tensor_left_equiv_adjoinRoot
    {F E K : Type*} [Field F] [CommRing E] [CommRing K]
    [Algebra F E] [Algebra F K] (pb : PowerBasis F K) :
    K ⊗[F] E ≃ₐ[E]
      AdjoinRoot ((minpoly F pb.gen).map (algebraMap F E)) := by
  exact (Algebra.TensorProduct.commRight F E K).symm.trans
    (powerBasis_tensor_equiv_adjoinRoot pb)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The tensor-to-product presentation in the textbook's `K ⊗[F] E` order. -/
noncomputable def powerBasis_tensor_left_equiv_pi_of_pairwise_coprime_factors
    {F E K ι : Type*} [Field F] [CommRing E] [CommRing K]
    [Fintype ι] [DecidableEq ι] [Algebra F E] [Algebra F K]
    (pb : PowerBasis F K) (g : ι → Polynomial E)
    (hprod : (minpoly F pb.gen).map (algebraMap F E) = ∏ i, g i)
    (hcoprime : Pairwise (Function.onFun IsCoprime g)) :
    K ⊗[F] E ≃ₐ[E] (∀ i, AdjoinRoot (g i)) := by
  exact (Algebra.TensorProduct.commRight F E K).symm.trans
    (powerBasis_tensor_equiv_pi_of_pairwise_coprime_factors pb g hprod hcoprime)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- For a number field, the power-basis tensor presentation is available canonically from
separability over `ℚ`. -/
noncomputable def numberField_tensor_equiv_pi_of_pairwise_coprime_factors
    {K E ι : Type*} [Field K] [NumberField K] [CommRing E] [Algebra ℚ E]
    [Fintype ι] [DecidableEq ι] (g : ι → Polynomial E)
    (hprod : (minpoly ℚ (Field.powerBasisOfFiniteOfSeparable ℚ K).gen).map
      (algebraMap ℚ E) = ∏ i, g i)
    (hcoprime : Pairwise (Function.onFun IsCoprime g)) :
    K ⊗[ℚ] E ≃ₐ[E] (∀ i, AdjoinRoot (g i)) := by
  exact powerBasis_tensor_left_equiv_pi_of_pairwise_coprime_factors
    (Field.powerBasisOfFiniteOfSeparable ℚ K) g hprod hcoprime


attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The normalized-factor tensor presentation with the tensor factors ordered as `K ⊗[F] E`. -/
noncomputable def powerBasis_tensor_left_equiv_pi_normalizedFactors
    {F E K : Type*} [Field F] [Field E] [DecidableEq E] [CommRing K]
    [Algebra F E] [Algebra F K] (pb : PowerBasis F K)
    (hmonic : ((minpoly F pb.gen).map (algebraMap F E)).Monic)
    (hsep : ((minpoly F pb.gen).map (algebraMap F E)).Separable) :
    K ⊗[F] E ≃ₐ[E]
      (∀ i : {g // g ∈ (UniqueFactorizationMonoid.normalizedFactors
        ((minpoly F pb.gen).map (algebraMap F E))).toFinset}, AdjoinRoot i.val) := by
  exact (Algebra.TensorProduct.commRight F E K).symm.trans
    (powerBasis_tensor_equiv_pi_normalizedFactors pb hmonic hsep)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The tensor product of a number field with a field factors canonically over the
normalized irreducible factors of the transported minimal polynomial. -/
noncomputable def numberField_tensor_equiv_pi_normalizedFactors
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E] :
    K ⊗[ℚ] E ≃ₐ[E]
      (∀ i : {g // g ∈ (UniqueFactorizationMonoid.normalizedFactors
        ((minpoly ℚ (Field.powerBasisOfFiniteOfSeparable ℚ K).gen).map
          (algebraMap ℚ E))).toFinset}, AdjoinRoot i.val) := by
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hIntegral : IsIntegral ℚ pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  have hmonic : ((minpoly ℚ pb.gen).map (algebraMap ℚ E)).Monic :=
    (minpoly.monic hIntegral).map (algebraMap ℚ E)
  have hsep : ((minpoly ℚ pb.gen).map (algebraMap ℚ E)).Separable := by
    exact (separable_map (algebraMap ℚ E)).2 (minpoly.irreducible hIntegral).separable
  exact powerBasis_tensor_left_equiv_pi_normalizedFactors pb hmonic hsep

/-- The finite index type of normalized irreducible factors after extending the coefficients of a number-field minimal polynomial. -/
abbrev numberFieldNormalizedFactorIndex
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E] :=
  {g // g ∈ (UniqueFactorizationMonoid.normalizedFactors
    ((minpoly ℚ (Field.powerBasisOfFiniteOfSeparable ℚ K).gen).map
      (algebraMap ℚ E))).toFinset}

/-- Every normalized factor indexing the number-field tensor decomposition is irreducible. -/
theorem numberField_normalizedFactor_irreducible
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) : Irreducible i.val := by
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let f : Polynomial E := (minpoly ℚ pb.gen).map (algebraMap ℚ E)
  have hIntegral : IsIntegral ℚ pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  have hf : f.Monic := by
    dsimp [f]
    exact (minpoly.monic hIntegral).map (algebraMap ℚ E)
  have hmem : i.val ∈ UniqueFactorizationMonoid.normalizedFactors f :=
    Multiset.mem_toFinset.mp i.property
  exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hmem).1

/-- Each normalized factor quotient is a field, using irreducibility over the coefficient field. -/
@[instance_reducible]
noncomputable def numberField_normalizedFactorField
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) : Field (AdjoinRoot i.val) := by
  letI : Fact (Irreducible i.val) := ⟨numberField_normalizedFactor_irreducible i⟩
  infer_instance

/-- The canonical embedding of the number field into a chosen factor of its coefficient extension. -/
noncomputable def numberField_normalizedFactor_embedding
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) :
    K →ₐ[ℚ] AdjoinRoot i.val := by
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let f : Polynomial ℚ := minpoly ℚ pb.gen
  let f' : Polynomial E := f.map (algebraMap ℚ E)
  have hIntegral : IsIntegral ℚ pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  have hf' : f'.Monic := by
    dsimp [f', f]
    exact (minpoly.monic hIntegral).map (algebraMap ℚ E)
  have hmem : i.val ∈ UniqueFactorizationMonoid.normalizedFactors f' :=
    Multiset.mem_toFinset.mp i.property
  have hdiv : i.val ∣ f' :=
    ((Polynomial.mem_normalizedFactors_iff hf'.ne_zero).mp hmem).2.2
  have hroot : aeval (AdjoinRoot.root f) (minpoly ℚ pb.gen) = 0 := by
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hgen : aeval pb.gen f = 0 := by
    dsimp [f]
    exact minpoly.aeval ℚ pb.gen
  exact (AdjoinRoot.mapAlgHom (Algebra.ofId ℚ E) f i.val (by
      change i.val ∣ f'
      exact hdiv)).comp
    (AdjoinRoot.equiv' f pb hroot hgen).symm.toAlgHom

/-- The canonical factor embedding sends the primitive element to the corresponding quotient root. -/
@[simp] theorem numberField_normalizedFactor_embedding_powerBasis_gen
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) :
    numberField_normalizedFactor_embedding i
      (Field.powerBasisOfFiniteOfSeparable ℚ K).gen = AdjoinRoot.root i.val := by
  classical
  simp [numberField_normalizedFactor_embedding, AdjoinRoot.equiv'_symm_toAlgHom,
    AdjoinRoot.mapAlgHom]


/-- The factor embedding is injective because its target quotient is a field. -/
theorem numberField_normalizedFactor_embedding_injective
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) :
    Function.Injective (numberField_normalizedFactor_embedding i) := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  exact (numberField_normalizedFactor_embedding i).injective

/-- Every normalized factor of the transported number-field minpoly is monic. -/
theorem numberField_normalizedFactor_monic
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) : i.val.Monic := by
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let f : Polynomial E := (minpoly ℚ pb.gen).map (algebraMap ℚ E)
  have hIntegral : IsIntegral ℚ pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  have hf : f.Monic := by
    dsimp [f]
    exact (minpoly.monic hIntegral).map (algebraMap ℚ E)
  have hmem : i.val ∈ UniqueFactorizationMonoid.normalizedFactors f :=
    Multiset.mem_toFinset.mp i.property
  exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hmem).2.1

/-- A normalized factor quotient is finite-dimensional over its coefficient field. -/
instance numberField_normalizedFactor_finiteDimensional
    {K E : Type*} [Field K] [NumberField K] [Field E] [DecidableEq E] [Algebra ℚ E]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := E)) :
    FiniteDimensional E (AdjoinRoot i.val) := by
  exact (AdjoinRoot.powerBasis (numberField_normalizedFactor_monic i).ne_zero).finite

@[instance_reducible]
noncomputable instance numberField_padicFactor_normedField
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    NormedField (AdjoinRoot i.val) := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  exact spectralNorm.normedField (ℚ_[p]) (AdjoinRoot i.val)

@[instance_reducible]
noncomputable instance numberField_padicFactor_normedAlgebra
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    NormedAlgebra (ℚ_[p]) (AdjoinRoot i.val) := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  exact spectralNorm.normedAlgebra (ℚ_[p]) (AdjoinRoot i.val)

/-- Each normalized local factor over `ℚ_[p]` is complete for its spectral norm. -/
theorem numberField_padicFactor_completeSpace
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    CompleteSpace (AdjoinRoot i.val) := by
  infer_instance

/-- Each normalized factor over `ℚ_[p]` is a finite extension with its unique normalized valuation and local-degree formula. -/
theorem numberField_padicFactor_local_degree
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    ∃! vL : NormalizedDiscreteValuation (AdjoinRoot i.val),
      ∃ hExt : Valuation.HasExtension (padicNormalizedValuation p).toValuation vL.toValuation,
        localDegreeFormulaForExtension (padicNormalizedValuation p) vL hExt := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  exact finite_extension_local_degree (padicNormalizedValuation p)
    (padicNormalizedValuation_complete p)

/-- The integral elements of a number field map into any chosen factor valuation ring. -/
noncomputable def numberField_padicFactor_integerMap
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p]))
    (vL : NormalizedDiscreteValuation (AdjoinRoot i.val)) :
    NumberField.RingOfIntegers K →+* vL.toValuation.valuationSubring := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  let ι := numberField_normalizedFactor_embedding i
  let V := vL.toValuation.valuationSubring
  have hV : vL.toValuation.Integers V := Valuation.valuationSubring.integers vL.toValuation
  have hmem (x : NumberField.RingOfIntegers K) : ι (x : K) ∈ V := by
    letI : IsScalarTower ℤ V (AdjoinRoot i.val) := AddCommGroup.intIsScalarTower
    have hx : IsIntegral ℤ (algebraMap (NumberField.RingOfIntegers K) K x) := NumberField.RingOfIntegers.isIntegral_coe x
    have hxL : IsIntegral ℤ (ι (algebraMap (NumberField.RingOfIntegers K) K x)) := hx.map ι
    have hxV : IsIntegral V (ι (algebraMap (NumberField.RingOfIntegers K) K x)) := hxL.tower_top
    exact (vL.toValuation.mem_valuationSubring_iff _).2 (hV.isIntegral_iff_v_le_one.mp hxV)
  exact (ι.toRingHom.comp (algebraMap (NumberField.RingOfIntegers K) K)).codRestrict V hmem

/-- The prime center of a factor valuation is the contraction of its maximal ideal to `𝓞 K`. -/
noncomputable def numberField_padicFactor_centerIdeal
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p]))
    (vL : NormalizedDiscreteValuation (AdjoinRoot i.val)) : Ideal (NumberField.RingOfIntegers K) :=
  (IsLocalRing.maximalIdeal vL.toValuation.valuationSubring).comap
    (numberField_padicFactor_integerMap p i vL)

/-- The factor-center ideal contains the rational prime `p`. -/
theorem numberField_padicFactor_centerIdeal_mem_p
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p]))
    (vL : NormalizedDiscreteValuation (AdjoinRoot i.val))
    (hExt : Valuation.HasExtension (padicNormalizedValuation p).toValuation vL.toValuation) :
    algebraMap ℤ (NumberField.RingOfIntegers K) (p : ℤ) ∈
      numberField_padicFactor_centerIdeal p i vL := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  letI : Valuation.HasExtension (padicNormalizedValuation p).toValuation vL.toValuation := hExt
  let VQp := (padicNormalizedValuation p).toValuation.valuationSubring
  let VL := vL.toValuation.valuationSubring
  have hpVal : (padicNormalizedValuation p).toValuation (p : ℚ_[p]) < 1 := by
    change padicValuationQp p (p : ℚ_[p]) < 1
    rw [padicValuationQp_apply_self]
    norm_num
  let pQp : VQp := ⟨(p : ℚ_[p]), by
    rw [Valuation.mem_valuationSubring_iff]
    exact hpVal.le⟩
  have hpQp : pQp ∈ IsLocalRing.maximalIdeal VQp := by
    rw [Valuation.mem_maximalIdeal_iff]
    simpa [pQp] using hpVal
  have hpL : algebraMap VQp VL pQp ∈ IsLocalRing.maximalIdeal VL := by
    exact (Valuation.HasExtension.algebraMap_mem_maximalIdeal_iff
      (padicNormalizedValuation p).toValuation vL.toValuation).2 hpQp
  let pO : NumberField.RingOfIntegers K := algebraMap ℤ _ (p : ℤ)
  let φO := numberField_padicFactor_integerMap p i vL
  have hmap : φO pO = algebraMap VQp VL pQp := by
    apply Subtype.ext
    rw [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq]
    simp [φO, numberField_padicFactor_integerMap, pO, pQp]
  change φO pO ∈ IsLocalRing.maximalIdeal VL
  rw [hmap]
  exact hpL

/-- The spectral norm on a factor extends the norm on `ℚ_[p]`. -/
theorem numberField_padicFactor_norm_extends
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) (x : ℚ_[p]) :
    ‖(algebraMap (ℚ_[p]) (AdjoinRoot i.val) x)‖ = ‖x‖ := by
  change spectralNorm (ℚ_[p]) (AdjoinRoot i.val)
    (algebraMap (ℚ_[p]) (AdjoinRoot i.val) x) = ‖x‖
  exact spectralNorm_extends x


/-- A chosen root of each normalized Qp factor in the algebraic closure of Qp. -/
noncomputable def numberField_padicFactorRoot
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    {x : PadicAlgCl p // aeval x i.val = 0} := by
  have hdegree : i.val.degree ≠ 0 :=
    (Polynomial.degree_pos_of_irreducible (numberField_normalizedFactor_irreducible i)).ne'
  have hinj : Function.Injective (algebraMap (ℚ_[p]) (PadicAlgCl p)) :=
    FaithfulSMul.algebraMap_injective (ℚ_[p]) (PadicAlgCl p)
  let hex := IsAlgClosed.exists_aeval_eq_zero_of_injective
    (k := PadicAlgCl p) hinj i.val hdegree
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Each Qp factor embeds as a field into the fixed algebraic closure of Qp. -/
noncomputable def numberField_padicFactor_into_algClosure
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    AdjoinRoot i.val →ₐ[ℚ_[p]] PadicAlgCl p :=
  AdjoinRoot.liftAlgHom i.val (Algebra.ofId (ℚ_[p]) (PadicAlgCl p))
    (numberField_padicFactorRoot p i).val (numberField_padicFactorRoot p i).property

@[simp] theorem numberField_padicFactor_into_algClosure_root
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    numberField_padicFactor_into_algClosure p i (AdjoinRoot.root i.val) =
      (numberField_padicFactorRoot p i).val := by
  rw [numberField_padicFactor_into_algClosure]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem numberField_padicFactor_into_algClosure_injective
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    Function.Injective (numberField_padicFactor_into_algClosure p i) := by
  letI : Field (AdjoinRoot i.val) := numberField_normalizedFactorField i
  exact (numberField_padicFactor_into_algClosure p i).injective

/-- The primitive element embeds into Qp's algebraic closure through the selected factor. -/
noncomputable def numberField_padicFactor_primitiveEmbedding
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    K →ₐ[ℚ] PadicAlgCl p :=
  ((numberField_padicFactor_into_algClosure p i).restrictScalars ℚ).comp
    (numberField_normalizedFactor_embedding (K := K) (E := ℚ_[p]) i)

@[simp] theorem numberField_padicFactor_primitiveEmbedding_powerBasis_gen
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    numberField_padicFactor_primitiveEmbedding p i
      (Field.powerBasisOfFiniteOfSeparable ℚ K).gen = (numberField_padicFactorRoot p i).val := by
  simp [numberField_padicFactor_primitiveEmbedding]

theorem numberField_padicFactor_primitiveEmbedding_injective
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])]
    (i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p])) :
    Function.Injective (numberField_padicFactor_primitiveEmbedding p i) := by
  have hinj₁ := numberField_normalizedFactor_embedding_injective (K := K) (E := ℚ_[p]) i
  have hinj₂ := numberField_padicFactor_into_algClosure_injective (K := K) p i
  intro x y hxy
  apply hinj₁
  apply hinj₂
  exact hxy
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- For each rational prime, base-changing a number field to `ℚ_[p]` splits over its normalized local factors. -/
noncomputable def numberField_tensor_equiv_pi_padicFactors
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℚ_[p])] :
    K ⊗[ℚ] ℚ_[p] ≃ₐ[ℚ_[p]]
      (∀ i : numberFieldNormalizedFactorIndex (K := K) (E := ℚ_[p]), AdjoinRoot i.val) := by
  exact numberField_tensor_equiv_pi_normalizedFactors
end GlobalDecompositionFoundation

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
noncomputable local instance numberField_padicCompletionAlgebra
    {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    (w : ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p).Extension (NumberField.RingOfIntegers K)) :
    Algebra ℚ_[p] (w.1.adicCompletion K) :=
  ((w.adicCompletionSemialgHom ℚ K).toRingHom.comp
    (Padic.adicCompletionEquiv (R := ℤ) p).toRingEquiv.toRingHom).toAlgebra

open scoped TensorProduct TensorProduct.RightActions
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Global-to-local decomposition of a number field at a rational prime. The indexing
type `v.Extension (NumberField.RingOfIntegers K)` is the set of prime ideals of `NumberField.RingOfIntegers K` above the prime `p` of `ℤ`,
and the factor indexed by `w` is its adic completion. -/
@[book_ref "ant6-thm-global-local-decomposition"]
noncomputable def numberField_global_local_decomposition
    {K : Type*} [Field K] [NumberField K] (p : Nat.Primes) :
    K ⊗[ℚ] ℚ_[p] ≃ₐ[ℚ_[p]]
      (∀ w : ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p).Extension (NumberField.RingOfIntegers K),
        w.1.adicCompletion K) := by
  classical
  let v : IsDedekindDomain.HeightOneSpectrum ℤ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p
  let padicEquiv : ℚ_[p] ≃A[ℚ] v.adicCompletion ℚ :=
    Padic.adicCompletionEquiv (R := ℤ) p
  let tensorEquiv : K ⊗[ℚ] ℚ_[p] ≃ₐ[ℚ] K ⊗[ℚ] v.adicCompletion ℚ :=
    AlgEquiv.ofBijective
      (Algebra.TensorProduct.map (AlgHom.id ℚ K) padicEquiv.toAlgEquiv.toAlgHom)
      (Algebra.TensorProduct.map_bijective Function.bijective_id
        padicEquiv.toAlgEquiv.bijective)
  let completionEquiv : K ⊗[ℚ] v.adicCompletion ℚ ≃ₐ[K]
      (∀ w : v.Extension (NumberField.RingOfIntegers K), w.1.adicCompletion K) :=
    IsDedekindDomain.HeightOneSpectrum.adicCompletion.baseChangeAlgEquiv
      (A := ℤ) ℚ K (NumberField.RingOfIntegers K) v
  let rationalEquiv := completionEquiv.restrictScalars ℚ
  let combinedEquiv := tensorEquiv.trans rationalEquiv
  let combinedHom : K ⊗[ℚ] ℚ_[p] →ₐ[ℚ_[p]]
      (∀ w : v.Extension (NumberField.RingOfIntegers K), w.1.adicCompletion K) := {
    toRingHom := combinedEquiv.toAlgHom.toRingHom
    commutes' := by
      intro q
      ext w
      simp [combinedEquiv, tensorEquiv, completionEquiv, rationalEquiv,
        IsDedekindDomain.HeightOneSpectrum.adicCompletion.baseChangeAlgEquiv,
        IsDedekindDomain.HeightOneSpectrum.adicCompletion.baseChange,
        numberField_padicCompletionAlgebra,
        Algebra.TensorProduct.right_algebraMap_apply,
        IsDedekindDomain.HeightOneSpectrum.adicCompletion.baseChange_tmul_apply]
      rfl
  }
  exact AlgEquiv.ofBijective combinedHom combinedEquiv.bijective

end AlgebraicGeometryAndNumberTheory.ValuationsAndLocalFields
