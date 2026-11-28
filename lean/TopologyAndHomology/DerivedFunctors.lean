module

public import Mathlib
public meta import WebMeta
public import TopologyAndHomology.HomologicalAlgebra



@[expose] public section

namespace TopologyAndHomology.DerivedFunctors

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! # Derived functors, Ext, Tor, and spectral sequences -/

/-- The value of the left derived functor in degree `n`, computed on a chosen projective
resolution. This is exactly the homology of the complex obtained by applying the additive
functor to the resolution. -/
@[book_ref "co4-xb-def-derived"]
noncomputable def leftDerivedFunctorAt
    {C : Type u} {D : Type v} [Category.{w} C] [Abelian C] [EnoughProjectives C]
    [Category.{w} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {M : C} (P : CategoryTheory.ProjectiveResolution M) (n : ℕ) : D :=
  ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homology n

/-- The value of the right derived functor in degree `n`, computed on a chosen injective
resolution. -/
@[book_ref "co4-xb-def-derived"]
noncomputable def rightDerivedFunctorAt
    {C : Type u} {D : Type v} [Category.{w} C] [Abelian C] [EnoughInjectives C]
    [Category.{w} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {M : C} (I : CategoryTheory.InjectiveResolution M) (n : ℕ) : D :=
  ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n

/-- A bigraded cohomological spectral sequence starting at page `r₀`, with the differential
bidegree `(r, 1-r)` from the chapter's indexing convention. The pages and their homology
identifications are the bundled Mathlib spectral-sequence data. -/
@[book_ref "co4-xb-def-spectral"]
abbrev BigradedSpectralSequence (C : Type u) [Category.{v} C] [Abelian C] (r₀ : ℤ) :=
  CategoryTheory.CohomologicalSpectralSequence C r₀

/-- A double complex with cohomological bidegrees and anticommuting horizontal and vertical
differentials, as in the chapter. The total complex construction requires coproducts along
diagonals and is not included in this structure. -/
@[book_ref "co4-xb-def-bicomplex"]
structure DoubleComplex (C : Type u) [Category.{v} C] [Preadditive C] where
  X : ℤ → ℤ → C
  d₁ : ∀ p q, X p q ⟶ X (p + 1) q
  d₂ : ∀ p q, X p q ⟶ X p (q + 1)
  d₁_comp_d₁ : ∀ p q, d₁ p q ≫ d₁ (p + 1) q = 0
  d₂_comp_d₂ : ∀ p q, d₂ p q ≫ d₂ p (q + 1) = 0
  d₁_comp_d₂_add_d₂_comp_d₁ : ∀ p q,
    d₁ p q ≫ d₂ (p + 1) q + d₂ p q ≫ d₁ p (q + 1) = 0

/-- If an additive functor is exact and the source has enough projectives, then the positive-degree
left derived objects computed on any projective resolution are zero. -/
@[book_ref "co4-xb-exer-exact"]
theorem exactFunctorLeftHigherDerivedVanishing
    {C : Type u} {D : Type v} [Category.{w} C] [Abelian C] [EnoughProjectives C]
    [Category.{w} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (hF : ∀ S : ShortComplex C, S.Exact → (S.map F).Exact)
    {M : C} (P : CategoryTheory.ProjectiveResolution M) :
    ∀ n : ℕ, n ≠ 0 → IsZero (leftDerivedFunctorAt F P n) := by
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
    have hK : K.ExactAt (n + 1) := by
      rw [HomologicalComplex.exactAt_iff]
      change ((P.complex.sc (n + 1)).map F).Exact
      exact hF _ (P.complex_exactAt_succ n)
    change IsZero (K.homology (n + 1))
    exact hK.isZero_homology

/-- Dually, if the source has enough injectives, then the positive-degree right derived objects
computed on any injective resolution are zero for an exact additive functor. -/
@[book_ref "co4-xb-exer-exact"]
theorem exactFunctorRightHigherDerivedVanishing
    {C : Type u} {D : Type v} [Category.{w} C] [Abelian C] [EnoughInjectives C]
    [Category.{w} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (hF : ∀ S : ShortComplex C, S.Exact → (S.map F).Exact)
    {M : C} (I : CategoryTheory.InjectiveResolution M) :
    ∀ n : ℕ, n ≠ 0 → IsZero (rightDerivedFunctorAt F I n) := by
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    have hK : K.ExactAt (n + 1) := by
      rw [HomologicalComplex.exactAt_iff]
      change ((I.cocomplex.sc (n + 1)).map F).Exact
      exact hF _ (I.cocomplex_exactAt_succ n)
    change IsZero (K.homology (n + 1))
    exact hK.isZero_homology

/-- The first differential in the cochain Hom complex for the free resolution
`ℤ --[2]→ ℤ → ℤ/2` with coefficients in `ZMod 4`. -/
def cyclicExtDifferential : ZMod 4 →+ ZMod 4 where
  toFun x := (2 : ZMod 4) * x
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

/-- Reduction modulo two, used to identify the quotient group in the first Ext computation. -/
def cyclicExtReduction : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom

/-- The differential in degree one of the tensor complex obtained from the free resolution
`ℤ --[4]→ ℤ → ℤ/4` after tensoring with `ZMod 6`. -/
def cyclicTorDifferential : ZMod 6 →+ ZMod 6 where
  toFun x := (4 : ZMod 6) * x
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

/-- The degree-one Ext group from this two-term Hom complex is the cokernel of multiplication
by `2`. -/
@[book_ref "co4-xb-exer-cyclic"]
abbrev cyclicExtResolutionResult := ZMod 4 ⧸ cyclicExtReduction.ker

/-- The degree-one Tor group from this two-term tensor complex is the kernel of multiplication
by `4`. -/
@[book_ref "co4-xb-exer-cyclic"]
abbrev cyclicTorResolutionResult := cyclicTorDifferential.ker

/-- The image of the Hom differential is the two-element subgroup `{0, 2}`. -/
@[book_ref "co4-xb-exer-cyclic"]
theorem cyclicExtResolutionBoundaries (x : ZMod 4) :
    x ∈ cyclicExtDifferential.range ↔ x = 0 ∨ x = 2 := by
  constructor
  · rintro ⟨y, rfl⟩
    fin_cases y <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- The kernel of reduction modulo two consists of the even classes in `ZMod 4`. -/
@[book_ref "co4-xb-exer-cyclic"]
theorem cyclicExtReductionKernel (x : ZMod 4) :
    x ∈ cyclicExtReduction.ker ↔ x = 0 ∨ x = 2 := by
  constructor
  · intro hx
    have hVal : (x.val : ZMod 2) = 0 := by
      change (ZMod.cast x : ZMod 2) = 0 at hx
      rw [ZMod.cast_eq_val] at hx
      exact hx
    rw [ZMod.natCast_eq_zero_iff_even] at hVal
    rcases hVal with ⟨k, hk⟩
    have hxlt := x.val_lt
    have hxval : x.val = 0 ∨ x.val = 2 := by omega
    rcases hxval with h | h
    · left
      calc
        x = (x.val : ZMod 4) := (ZMod.natCast_zmod_val x).symm
        _ = 0 := by simp [h]
    · right
      calc
        x = (x.val : ZMod 4) := (ZMod.natCast_zmod_val x).symm
        _ = 2 := by simp [h]
  · rintro (rfl | rfl)
    · simp [cyclicExtReduction]
    · change (ZMod.cast (2 : ZMod 4) : ZMod 2) = 0
      rw [ZMod.cast_eq_val]
      exact ZMod.natCast_self 2

/-- The cokernel relation in the Hom complex is precisely the kernel of reduction modulo two. -/
@[book_ref "co4-xb-exer-cyclic"]
theorem cyclicExtRangeEqReductionKer :
    cyclicExtDifferential.range = cyclicExtReduction.ker := by
  ext x
  exact (cyclicExtResolutionBoundaries x).trans (cyclicExtReductionKernel x).symm

/-- The first Ext group computed from the displayed free resolution is isomorphic to `ZMod 2`. -/
@[book_ref "co4-xb-exer-cyclic"]
noncomputable def cyclicExtResolutionEquivZModTwo :
    cyclicExtResolutionResult ≃+ ZMod 2 :=
  QuotientAddGroup.quotientKerEquivOfSurjective cyclicExtReduction
    (by
      simpa [cyclicExtReduction] using
        (ZMod.castHom_surjective (show 2 ∣ 4 by norm_num)))

/-- The kernel of multiplication by four on `ZMod 6` is the subgroup `{0, 3}`. -/
@[book_ref "co4-xb-exer-cyclic"]
theorem cyclicTorResolutionCycles (x : ZMod 6) :
    x ∈ cyclicTorDifferential.ker ↔ x = 0 ∨ x = 3 := by
  constructor
  · intro hx
    change (4 : ZMod 6) * x = 0 at hx
    rw [← ZMod.natCast_zmod_val x] at hx
    have hCast : ((4 * x.val : ℕ) : ZMod 6) = 0 := by
      rw [Nat.cast_mul]
      exact hx
    rw [ZMod.natCast_eq_zero_iff] at hCast
    have hxval : x.val = 0 ∨ x.val = 3 := by
      have hxlt := x.val_lt
      interval_cases x.val <;> norm_num at hCast
      all_goals norm_num
    rcases hxval with h | h
    · left
      calc
        x = (x.val : ZMod 6) := (ZMod.natCast_zmod_val x).symm
        _ = 0 := by simp [h]
    · right
      calc
        x = (x.val : ZMod 6) := (ZMod.natCast_zmod_val x).symm
        _ = 3 := by simp [h]
  · rintro (rfl | h)
    · simp [cyclicTorDifferential]
    · subst x
      change (4 : ZMod 6) * (3 : ZMod 6) = 0
      have hmul : (4 : ZMod 6) * (3 : ZMod 6) = 12 := by norm_num
      rw [hmul]
      change ((12 : ℕ) : ZMod 6) = 0
      rw [ZMod.natCast_eq_zero_iff]
      norm_num

end TopologyAndHomology.DerivedFunctors
