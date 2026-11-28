module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace LogicAndComputation.LawvereAndLambek

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w

/-- A Cartesian closed category consists of chosen finite products and internal homs.
Mathlib packages these as `CartesianMonoidalCategory` and `MonoidalClosed`. -/
@[book_ref "p3-lcl-def-ccc"]
noncomputable def cartesianClosedProducts (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] :
    IsTerminal (𝟙_ C) × (∀ A B : C,
      IsLimit (BinaryFan.mk (CartesianMonoidalCategory.fst A B)
        (CartesianMonoidalCategory.snd A B))) := by
  exact ⟨CartesianMonoidalCategory.isTerminalTensorUnit,
    CartesianMonoidalCategory.tensorProductIsBinaryProduct⟩

/-- The exponential object `B^A`, implemented by Mathlib's internal hom functor. -/
@[book_ref "p3-lcl-def-ccc"]
abbrev exponential {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (A B : C) := (ihom A).obj B

/-- Evaluation `A × B^A → B` in the chosen Cartesian monoidal structure. -/
@[book_ref "p3-lcl-def-ccc"]
abbrev evaluation {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (A B : C) : A ⊗ exponential A B ⟶ B := (ihom.ev A).app B

/-- The currying bijection, exposed under its CCC meaning. -/
@[book_ref "p3-lcl-def-ccc"]
abbrev curry {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {A Y X : C} (f : A ⊗ Y ⟶ X) : Y ⟶ exponential A X :=
  MonoidalClosed.curry f

/-- The inverse currying bijection. -/
@[book_ref "p3-lcl-def-ccc"]
abbrev uncurry {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {A Y X : C} (f : Y ⟶ exponential A X) : A ⊗ Y ⟶ X :=
  MonoidalClosed.uncurry f

/-- `Type u` is cartesian closed: products are Cartesian products and exponentials are function types. -/
@[book_ref "p3-lcl-ex-ccc"]
noncomputable def typeCartesianClosed :
    CartesianMonoidalCategory (Type u) × MonoidalClosed (Type u) :=
  ⟨inferInstance, inferInstance⟩

/-- The category of small categories is cartesian closed in the matching universe. -/
@[book_ref "p3-lcl-ex-ccc"]
noncomputable def catCartesianClosed :
    CartesianMonoidalCategory (Cat.{u, u}) × MonoidalClosed (Cat.{u, u}) :=
  ⟨inferInstance, inferInstance⟩

/-- Currying and evaluation in `Type` are the usual function operations. -/
@[book_ref "p3-lcl-ex-ccc"]
def typeCurry {A Y X : Type u} (f : A × Y → X) : Y → A → X :=
  fun y a => f (a, y)

theorem typeCurryApply {A Y X : Type u} (f : A × Y → X) (y : Y) (a : A) :
    typeCurry f y a = f (a, y) := rfl

@[book_ref "p3-lcl-ex-ccc"]
def typeEvaluation {A X : Type u} : (A → X) × A → X :=
  fun p => p.1 p.2

theorem typeEvaluationApply {A X : Type u} (f : A → X) (a : A) :
    typeEvaluation (f, a) = f a := rfl

/-- A map of binary products is weakly point-surjective when every map from `A`
is obtained by fixing its second coordinate at a global point. -/
@[book_ref "p3-lcl-def-point-surjective"]
def WeaklyPointSurjective {C : Type u} [Category.{v} C] [HasTerminal C]
    [HasBinaryProducts C] {A B : C} (φ : A ⨯ A ⟶ B) : Prop :=
  ∀ g : A ⟶ B, ∃ a : ⊤_ C ⟶ A,
    prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ a) ≫ φ = g

/-- An exponential map is point-surjective when it is surjective on global points. -/
@[book_ref "p3-lcl-def-point-surjective"]
def PointSurjective {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {A B : C} (e : A ⟶ exponential A B) : Prop :=
  ∀ h : 𝟙_ C ⟶ exponential A B, ∃ a : 𝟙_ C ⟶ A, a ≫ e = h

/-- The categorical beta equation for uncurrying after currying. -/
@[book_ref "p3-lcl-thm-lambek"]
theorem uncurry_curry {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {A Y X : C} (f : A ⊗ Y ⟶ X) :
    uncurry (curry f) = f := MonoidalClosed.uncurry_curry f

/-- The categorical eta equation for currying after uncurrying. -/
@[book_ref "p3-lcl-thm-lambek"]
theorem curry_uncurry {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {A Y X : C} (f : Y ⟶ exponential A X) :
    curry (uncurry f) = f := MonoidalClosed.curry_uncurry f

/-- Evaluation after applying the curried map is the original map. -/
@[book_ref "p3-lcl-thm-lambek"]
theorem evaluation_curry_beta {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {A Y X : C}
    (f : A ⊗ Y ⟶ X) :
    (A ◁ curry f) ≫ evaluation A X = f := by
  rw [← MonoidalClosed.uncurry_eq (curry f)]
  exact MonoidalClosed.uncurry_curry f

/-- Currying evaluation of an exponential point recovers that point. -/
@[book_ref "p3-lcl-thm-lambek"]
theorem evaluation_curry_eta {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {A Y X : C}
    (h : Y ⟶ exponential A X) :
    curry ((A ◁ h) ≫ evaluation A X) = h := by
  rw [← MonoidalClosed.uncurry_eq h]
  exact MonoidalClosed.curry_uncurry h

/-- Lawvere's fixed-point theorem: weak point-surjectivity forces every endomorphism
to have a global fixed point. -/
@[book_ref "p3-lcl-thm-lawvere"]
theorem lawvereFixedPoint {C : Type u} [Category.{v} C] [HasTerminal C]
    [HasBinaryProducts C] {A B : C} (φ : A ⨯ A ⟶ B)
    (hφ : WeaklyPointSurjective φ) (f : B ⟶ B) :
    ∃ b : ⊤_ C ⟶ B, b ≫ f = b := by
  let Δ : A ⟶ A ⨯ A := prod.lift (𝟙 A) (𝟙 A)
  let d : A ⟶ B := Δ ≫ φ
  obtain ⟨a, ha⟩ := hφ (d ≫ f)
  have hterminal : a ≫ terminalIsTerminal.from A = 𝟙 (⊤_ C) := by
    apply terminal.hom_ext
  have hdiag : a ≫ Δ = prod.lift a a := by
    apply prod.hom_ext <;> simp [Δ]
  have hconstant :
      a ≫ prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ a) = prod.lift a a := by
    apply prod.hom_ext
    · simp
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
      calc
        a ≫ (terminalIsTerminal.from A ≫ a) =
            (a ≫ terminalIsTerminal.from A) ≫ a := by rw [← Category.assoc]
        _ = 𝟙 (⊤_ C) ≫ a := by rw [hterminal]
        _ = a := Category.id_comp _
  have hpre := congrArg (fun q : A ⟶ B => a ≫ q) ha
  have hbase :
      a ≫ (prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ a) ≫ φ) = a ≫ d := by
    calc
      a ≫ (prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ a) ≫ φ)
          = (a ≫ prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ a)) ≫ φ := by
            rw [← Category.assoc]
      _ = prod.lift a a ≫ φ := by rw [hconstant]
      _ = (a ≫ Δ) ≫ φ := by rw [hdiag]
      _ = a ≫ d := by dsimp [d]; rw [Category.assoc]
  have hfixed : (a ≫ d) ≫ f = a ≫ d := by
    calc
      (a ≫ d) ≫ f = a ≫ (d ≫ f) := by simp [Category.assoc]
      _ = a ≫ (prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ a) ≫ φ) := hpre.symm
      _ = a ≫ d := hbase
  exact ⟨a ≫ d, hfixed⟩

/-- Point-surjectivity of an exponential map yields weak point-surjectivity
of its uncurried evaluation map. -/
@[book_ref "p3-lcl-def-point-surjective"]
noncomputable def terminalUnitIso {C : Type u} [Category.{v} C] [HasTerminal C]
    [CartesianMonoidalCategory C] : ⊤_ C ≅ 𝟙_ C :=
  terminalIsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

@[book_ref "p3-lcl-def-point-surjective"]
theorem pointSurjective_implies_weaklyPointSurjective
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [HasTerminal C] [HasBinaryProducts C]
    {A B : C} (e : A ⟶ exponential A B) (he : PointSurjective e) :
    WeaklyPointSurjective
      (((CartesianMonoidalCategory.tensorLeftIsoProd A).app A).inv ≫ uncurry e) := by
  intro g
  let h := curry ((ρ_ A).hom ≫ g)
  obtain ⟨a, ha⟩ := he h
  let tIso := terminalUnitIso (C := C)
  let aPoint := tIso.hom ≫ a
  let comparison := (CartesianMonoidalCategory.tensorLeftIsoProd A).app A
  let restriction := prod.lift (𝟙 A) (terminalIsTerminal.from A ≫ aPoint)
  have hunit : terminalIsTerminal.from A ≫ tIso.hom =
      CartesianMonoidalCategory.toUnit A := by
    exact Subsingleton.elim _ _
  have hunc :
      (A ◁ a) ≫ uncurry e = (ρ_ A).hom ≫ g := by
    calc
      (A ◁ a) ≫ uncurry e = uncurry (a ≫ e) :=
        (MonoidalClosed.uncurry_natural_left a e).symm
      _ = uncurry h := by rw [ha]
      _ = (ρ_ A).hom ≫ g := by simp [h]
  have hcomparisonFst : comparison.inv ≫ CartesianMonoidalCategory.fst A A = prod.fst := by
    dsimp [comparison, CartesianMonoidalCategory.tensorLeftIsoProd]
    exact IsLimit.conePointUniqueUpToIso_inv_comp
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct A A) (limit.isLimit (pair A A))
      ⟨WalkingPair.left⟩
  have hcomparisonSnd : comparison.inv ≫ CartesianMonoidalCategory.snd A A = prod.snd := by
    dsimp [comparison, CartesianMonoidalCategory.tensorLeftIsoProd]
    exact IsLimit.conePointUniqueUpToIso_inv_comp
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct A A) (limit.isLimit (pair A A))
      ⟨WalkingPair.right⟩
  have hcomparison : restriction ≫ comparison.inv =
      CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A ≫ a) := by
    apply CartesianMonoidalCategory.hom_ext
    · calc
        (restriction ≫ comparison.inv) ≫ CartesianMonoidalCategory.fst A A =
            restriction ≫ prod.fst := by rw [Category.assoc, hcomparisonFst]
        _ = 𝟙 A := by simp [restriction]
        _ = CartesianMonoidalCategory.lift (𝟙 A)
            (CartesianMonoidalCategory.toUnit A ≫ a) ≫ CartesianMonoidalCategory.fst A A := by simp
    · calc
        (restriction ≫ comparison.inv) ≫ CartesianMonoidalCategory.snd A A =
            restriction ≫ prod.snd := by rw [Category.assoc, hcomparisonSnd]
        _ = terminalIsTerminal.from A ≫ aPoint := by simp [restriction]
        _ = CartesianMonoidalCategory.toUnit A ≫ a := by
          dsimp [aPoint]
          rw [← Category.assoc, hunit]
        _ = CartesianMonoidalCategory.lift (𝟙 A)
            (CartesianMonoidalCategory.toUnit A ≫ a) ≫ CartesianMonoidalCategory.snd A A := by simp
  have hpair : CartesianMonoidalCategory.lift (𝟙 A)
      (CartesianMonoidalCategory.toUnit A ≫ a) = (ρ_ A).inv ≫ (A ◁ a) := by
    have hrightUnitor : (ρ_ A).inv =
        CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    calc
      CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A ≫ a) =
          CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A) ≫ (A ◁ a) := by
            rw [CartesianMonoidalCategory.lift_whiskerLeft]
      _ = (ρ_ A).inv ≫ (A ◁ a) := by rw [hrightUnitor]
  have hresult : restriction ≫ (comparison.inv ≫ uncurry e) = g := by
    calc
      restriction ≫ (comparison.inv ≫ uncurry e) =
          (restriction ≫ comparison.inv) ≫ uncurry e := by rw [← Category.assoc]
      _ = CartesianMonoidalCategory.lift (𝟙 A)
          (CartesianMonoidalCategory.toUnit A ≫ a) ≫ uncurry e := by rw [hcomparison]
      _ = ((ρ_ A).inv ≫ (A ◁ a)) ≫ uncurry e := by rw [hpair]
      _ = (ρ_ A).inv ≫ ((A ◁ a) ≫ uncurry e) := by rw [Category.assoc]
      _ = (ρ_ A).inv ≫ ((ρ_ A).hom ≫ g) := by rw [hunc]
      _ = g := by simp
  refine ⟨aPoint, ?_⟩
  simpa [restriction, comparison] using hresult

/-- The CCC form of Lawvere's theorem for point-surjective exponentials. -/
@[book_ref "p3-lcl-thm-lawvere"]
theorem lawvereFixedPointOfPointSurjective
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [HasTerminal C] [HasBinaryProducts C]
    {A B : C} (e : A ⟶ exponential A B) (he : PointSurjective e) (f : B ⟶ B) :
    ∃ b : ⊤_ C ⟶ B, b ≫ f = b := by
  exact lawvereFixedPoint
    (((CartesianMonoidalCategory.tensorLeftIsoProd A).app A).inv ≫ uncurry e)
    (pointSurjective_implies_weaklyPointSurjective e he) f

/-- A fixed-point-free endomorphism rules out weak point-surjectivity. -/
@[book_ref "p3-lcl-cor-diagonal-incompleteness"]
theorem noWeaklyPointSurjectiveOfFixedPointFree {C : Type u} [Category.{v} C]
    [HasTerminal C] [HasBinaryProducts C] {A B : C} (f : B ⟶ B)
    (hf : ∀ b : ⊤_ C ⟶ B, b ≫ f ≠ b) :
    ¬ ∃ φ : A ⨯ A ⟶ B, WeaklyPointSurjective φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨b, hb⟩ := lawvereFixedPoint φ hφ f
  exact hf b hb

/-- The ordinary-type specialization of Lawvere's fixed-point theorem. -/
@[book_ref "p3-lcl-thm-lawvere"]
theorem lawvereFixedPointType {A B : Type u} (φ : A ⨯ A ⟶ B)
    (hφ : WeaklyPointSurjective (C := Type u) φ) (f : B → B) : ∃ b : B, f b = b := by
  let f' := TypeCat.ofHom f
  obtain ⟨b, hb⟩ := lawvereFixedPoint φ hφ f'
  refine ⟨b (default : ⊤_ (Type u)), ?_⟩
  simpa [f'] using ConcreteCategory.congr_hom hb (default : ⊤_ (Type u))

private theorem weaklyPointSurjectiveOfSurjective {A B : Type u}
    (e : A → A → B) (he : Function.Surjective e) :
    WeaklyPointSurjective (C := Type u)
      (TypeCat.ofHom fun p : A ⨯ A =>
        e (ConcreteCategory.hom (prod.snd : A ⨯ A ⟶ A) p)
          (ConcreteCategory.hom (prod.fst : A ⨯ A ⟶ A) p)) := by
  intro g
  obtain ⟨a, ha⟩ := he (ConcreteCategory.hom g)
  refine ⟨TypeCat.ofHom fun _ : ⊤_ (Type u) => a, ?_⟩
  ext x
  simp [ha]

/-- Cantor's theorem for maps into Boolean-valued predicates, by Lawvere's theorem. -/
@[book_ref "p3-lcl-cor-cantor"]
theorem noSurjectionToBoolFunctions (A : Type u) :
    ¬ ∃ e : A → (A → Bool), Function.Surjective e := by
  rintro ⟨e, he⟩
  let eLift : A → A → ULift.{u} Bool := fun a x => ULift.up (e a x)
  have heLift : Function.Surjective eLift := by
    intro g
    obtain ⟨a, ha⟩ := he (fun x => (g x).down)
    refine ⟨a, ?_⟩
    funext x
    simp [eLift, ha]
  let φ := TypeCat.ofHom fun p : A ⨯ A =>
    eLift (ConcreteCategory.hom (prod.snd : A ⨯ A ⟶ A) p)
      (ConcreteCategory.hom (prod.fst : A ⨯ A ⟶ A) p)
  have hφ : WeaklyPointSurjective φ := weaklyPointSurjectiveOfSurjective eLift heLift
  let flip : ULift.{u} Bool → ULift.{u} Bool := fun b => ULift.up (Bool.not b.down)
  obtain ⟨b, hb⟩ := lawvereFixedPointType φ hφ flip
  have hfix : Bool.not b.down = b.down := by
    simpa [flip] using congrArg ULift.down hb
  have hnot : Bool.not b.down ≠ b.down := by
    cases b.down <;> decide
  exact hnot hfix

/-- Cantor's theorem for set-valued maps, via a Boolean characteristic diagonal. -/
@[book_ref "p3-lcl-cor-cantor"]
theorem noSurjectionToSet (A : Type u) :
    ¬ ∃ e : A → Set A, Function.Surjective e := by
  classical
  rintro ⟨e, he⟩
  let φ := TypeCat.ofHom fun p : A ⨯ A =>
    ULift.up (if ConcreteCategory.hom (prod.fst : A ⨯ A ⟶ A) p ∈
      e (ConcreteCategory.hom (prod.snd : A ⨯ A ⟶ A) p) then true else false)
  have hφ : WeaklyPointSurjective φ := by
    intro g
    let s : Set A := {y | (ConcreteCategory.hom g y).down = true}
    obtain ⟨a, ha⟩ := he s
    refine ⟨TypeCat.ofHom fun _ : ⊤_ (Type u) => a, ?_⟩
    ext y
    simp [φ, s, ha]
  let flip : ULift.{u} Bool → ULift.{u} Bool := fun b => ULift.up (Bool.not b.down)
  obtain ⟨b, hb⟩ := lawvereFixedPointType φ hφ flip
  have hfix : Bool.not b.down = b.down := by
    simpa [flip] using congrArg ULift.down hb
  have hnot : Bool.not b.down ≠ b.down := by
    cases b.down <;> decide
  exact hnot hfix

/-- A reflexive object carries mutually inverse-on-exponent maps between `D` and `D^D`. -/
@[book_ref "p3-lcl-cor-y-combinator"]
structure ReflexiveObject (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] (D : C) where
  encode : D ⟶ exponential D D
  decode : exponential D D ⟶ D
  decode_encode : decode ≫ encode = 𝟙 (exponential D D)

namespace ReflexiveObject

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] {D : C}

/-- A reflexive encoding is surjective on global points of the exponential. -/
@[book_ref "p3-lcl-cor-y-combinator"]
theorem encodePointSurjective (R : ReflexiveObject C D) : PointSurjective R.encode := by
  intro h
  refine ⟨h ≫ R.decode, ?_⟩
  calc
    (h ≫ R.decode) ≫ R.encode = h ≫ (R.decode ≫ R.encode) := Category.assoc _ _ _
    _ = h := by rw [R.decode_encode, Category.comp_id]

/-- Every endomorphism of a reflexive object has a global fixed point. -/
@[book_ref "p3-lcl-cor-y-combinator"]
theorem fixedPoint [HasTerminal C] [HasBinaryProducts C]
    (R : ReflexiveObject C D) (f : D ⟶ D) :
    ∃ b : ⊤_ C ⟶ D, b ≫ f = b :=
  lawvereFixedPointOfPointSurjective R.encode R.encodePointSurjective f

@[book_ref "p3-lcl-cor-diagonal-incompleteness"]
theorem fixedPointFromReflexiveEncoding [HasTerminal C] [HasBinaryProducts C]
    (R : ReflexiveObject C D) (f : D ⟶ D) :
    ∃ b : ⊤_ C ⟶ D, b ≫ f = b := R.fixedPoint f

end ReflexiveObject

/-- No nontrivial type can be reflexive in `Type`: a two-case diagonal map is fixed-point-free. -/
@[book_ref "p3-lcl-exer-reflexive"]
theorem noNontrivialTypeReflexive {D : Type u} [Nontrivial D] :
    ¬ Nonempty (ReflexiveObject (Type u) D) := by
  classical
  rintro ⟨R⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  let f : D → D := fun z => if z = x then y else x
  obtain ⟨point, hpoint⟩ := R.fixedPoint (TypeCat.ofHom f)
  let z := point (default : ⊤_ (Type u))
  have hz : f z = z := by
    have hz' := ConcreteCategory.congr_hom hpoint (default : ⊤_ (Type u))
    simpa [z] using hz'
  by_cases hzx : z = x
  · have hbad : y = x := by simpa [f, hzx] using hz
    exact hxy hbad.symm
  · have hbad : x = z := by simpa [f, hzx] using hz
    exact hzx hbad.symm

end LogicAndComputation.LawvereAndLambek
