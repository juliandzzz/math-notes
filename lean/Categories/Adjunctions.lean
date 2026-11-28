module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib
public meta import WebMeta
public import Categories.CategoryBasics
public import Categories.Functors
public import Categories.Yoneda
public import Categories.Limits


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Adjunctions: unit, counit, triangle identities, preservation of limits

The unit/counit presentation of an adjunction `F ⊣ G`, its relation to the
hom-set bijection `homEquiv`, the two triangle identities, and the resulting
preservation of limits by the right adjoint `G`.

Everything is stated for an arbitrary adjunction, so the lemmas apply to
`Free ⊣ forgetful` and to every other example in the unit; nothing here is
special to a particular pair of categories.
-/

namespace Categories.Adjunctions

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe v u

section AdjunctionData

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {F : C ⥤ D} {G : D ⥤ C}

-- BEGIN: co2-adjunctions

-- The adjunction is a hypothesis: `adj : F ⊣ G` bundles a unit `η : 𝟭 C ⟶ F ⋙ G`,
-- a counit `ε : G ⋙ F ⟶ 𝟭 D`, and the two triangle identities.
variable (adj : F ⊣ G)

/-- The *left* triangle identity, componentwise: `F (η_A) ≫ ε_{F A} = 1_{F A}`. -/
theorem left_triangle_app (A : C) :
    F.map (adj.unit.app A) ≫ adj.counit.app (F.obj A) = 𝟙 (F.obj A) :=
  Adjunction.left_triangle_components adj A

/-- The *right* triangle identity, componentwise: `η_{G B} ≫ G (ε_B) = 1_{G B}`. -/
theorem right_triangle_app (B : D) :
    adj.unit.app (G.obj B) ≫ G.map (adj.counit.app B) = 𝟙 (G.obj B) :=
  Adjunction.right_triangle_components adj B

/-- The unit component at `A` is the transpose of `1_{F A}`: the bijection
determines the unit. -/
theorem unit_eq_transpose_id (A : C) :
    adj.unit.app A = adj.homEquiv A (F.obj A) (𝟙 (F.obj A)) :=
  (Adjunction.homEquiv_id adj A).symm

/-- Transposing `F g ≫ ε_B` returns `g`: naturality of `η` moves the unit to the
right and the right triangle collapses the composite. -/
theorem homEquiv_comp_counit {A : C} {B : D} (g : A ⟶ G.obj B) :
    adj.homEquiv A B (F.map g ≫ adj.counit.app B) = g := by
  show adj.unit.app A ≫ G.map (F.map g ≫ adj.counit.app B) = g
  calc adj.unit.app A ≫ G.map (F.map g ≫ adj.counit.app B)
      = adj.unit.app A ≫ (G.map (F.map g) ≫ G.map (adj.counit.app B)) := by
        rw [G.map_comp]
    _ = (adj.unit.app A ≫ (F ⋙ G).map g) ≫ G.map (adj.counit.app B) := by
        rw [← Functor.comp_map F G g, ← Category.assoc]
    _ = ((𝟭 C).map g ≫ adj.unit.app (G.obj B)) ≫ G.map (adj.counit.app B) := by
        rw [adj.unit.naturality g]
    _ = g := by
        rw [Category.assoc, right_triangle_app adj B]
        simp

-- END: co2-adjunctions

end AdjunctionData

section AdjunctionLimits

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {F : C ⥤ D} {G : D ⥤ C}

-- BEGIN: co2-adjunctions-limits

/-- A right adjoint preserves limits: `G` preserves every limit that exists in
`D`. This restates mathlib's `Adjunction.rightAdjoint_preservesLimits` at the
size used in this unit. -/
@[book_ref "co2-thm-right-adjoint-limits"]
theorem right_adjoint_preserves_limits (adj : F ⊣ G) : PreservesLimitsOfSize.{v, u} G :=
  Adjunction.rightAdjoint_preservesLimits adj

/-- The componentwise form: for every diagram `K : J ⥤ D`, `G` preserves the
limit of `K`. -/
theorem right_adjoint_preserves_limit (adj : F ⊣ G) {J : Type u} [Category.{v} J]
    (K : J ⥤ D) : PreservesLimit K G := by
  have h := Adjunction.rightAdjoint_preservesLimits adj
  exact (h.preservesLimitsOfShape (J := J)).preservesLimit (K := K)

-- END: co2-adjunctions-limits

end AdjunctionLimits

end Categories.Adjunctions



@[expose] public section

namespace Categories.Adjunctions

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- The hom-set presentation of an adjunction: a natural family of equivalences
`Hom (F A) B ≃ Hom A (G B)`. Mathlib packages this data as `CoreHomEquiv`. -/
@[book_ref "co2-def-adjunction"]
abbrev HomSetAdjunction (F : C ⥤ D) (G : D ⥤ C) : Prop :=
  Nonempty (Adjunction.CoreHomEquiv F G)

/-- A functor is a left adjoint exactly when it has some right adjoint. -/
@[book_ref "co2-def-left-right"]
theorem isLeftAdjoint_iff_exists_right (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ ∃ G : D ⥤ C, Nonempty (F ⊣ G) := by
  constructor
  · intro h
    exact h.exists_rightAdjoint
  · rintro ⟨G, h⟩
    exact ⟨G, h⟩

/-- A functor is a right adjoint exactly when it has some left adjoint. -/
@[book_ref "co2-def-left-right"]
theorem isRightAdjoint_iff_exists_left (G : D ⥤ C) :
    G.IsRightAdjoint ↔ ∃ F : C ⥤ D, Nonempty (F ⊣ G) := by
  constructor
  · intro h
    exact h.exists_leftAdjoint
  · rintro ⟨F, h⟩
    exact ⟨F, h⟩

/-- The transposition and inverse-transposition formulas determined by an adjunction's
unit and counit. -/
@[book_ref "co2-prop-transposition-formulas"]
theorem homEquiv_transposition_formulas (adj : F ⊣ G) {A : C} {B : D}
    (h : F.obj A ⟶ B) (k : A ⟶ G.obj B) :
    (adj.homEquiv A B h = adj.unit.app A ≫ G.map h) ∧
      ((adj.homEquiv A B).symm k = F.map k ≫ adj.counit.app B) := by
  constructor <;> simp [Adjunction.homEquiv]

/-- The adjunction unit and counit are obtained by transposing the identity maps. -/
@[book_ref "co2-def-unit-counit"]
theorem unit_and_counit_as_transposes (adj : F ⊣ G) (A : C) (B : D) :
    adj.unit.app A = adj.homEquiv A (F.obj A) (𝟙 (F.obj A)) ∧
      adj.counit.app B = (adj.homEquiv (G.obj B) B).symm (𝟙 (G.obj B)) := by
  constructor
  · exact (adj.homEquiv_id A).symm
  · exact (adj.homEquiv_symm_id B).symm

/-- The two componentwise triangle identities of an adjunction. -/
@[book_ref "co2-def-triangle"]
theorem triangle_identities (adj : F ⊣ G) (A : C) (B : D) :
    (F.map (adj.unit.app A) ≫ adj.counit.app (F.obj A) = 𝟙 (F.obj A)) ∧
      (adj.unit.app (G.obj B) ≫ G.map (adj.counit.app B) = 𝟙 (G.obj B)) := by
  exact ⟨adj.left_triangle_components A, adj.right_triangle_components B⟩

/-- An adjunction supplies its unit, counit, and both triangle identities. -/
@[book_ref "co2-thm-hom-to-unitcounit"]
theorem adjunction_to_unit_counit (adj : F ⊣ G) :
    Nonempty (Adjunction.CoreUnitCounit F G) := by
  refine ⟨{ unit := adj.unit, counit := adj.counit, left_triangle := ?_, right_triangle := ?_ }⟩
  · ext A
    simp
  · ext B
    simp

/-- Triangle data constructs an adjunction and hence its natural hom-set equivalence. -/
@[book_ref "co2-thm-unitcounit-to-hom"]
def adjunction_from_unit_counit (data : Adjunction.CoreUnitCounit F G) : F ⊣ G :=
  Adjunction.mkOfUnitCounit data

/-- The unit and counit identities recover the hom-set bijection on identities. -/
theorem transpose_identity_is_unit (adj : F ⊣ G) (A : C) :
    (adj.homEquiv A (F.obj A)) (𝟙 (F.obj A)) = adj.unit.app A :=
  adj.homEquiv_id A

/-- The inverse transpose of the unit is the identity on the image object. -/
theorem transpose_unit_is_identity (adj : F ⊣ G) (A : C) :
    (adj.homEquiv A (F.obj A)).symm (adj.unit.app A) = 𝟙 (F.obj A) :=
  adj.homEquiv_symm_unit A

/-- Mathlib's componentwise left triangle identity, exposed at the chapter's notation. -/
theorem left_triangle (adj : F ⊣ G) (A : C) :
    F.map (adj.unit.app A) ≫ adj.counit.app (F.obj A) = 𝟙 (F.obj A) :=
  adj.left_triangle_components A

/-- Mathlib's componentwise right triangle identity, exposed at the chapter's notation. -/
theorem right_triangle (adj : F ⊣ G) (B : D) :
    adj.unit.app (G.obj B) ≫ G.map (adj.counit.app B) = 𝟙 (G.obj B) :=
  adj.right_triangle_components B


/-- A left adjoint preserves every colimit that exists. -/
@[book_ref "co2-cor-left-adjoint-colimits"]
theorem left_adjoint_preserves_colimits (adj : F ⊣ G) : PreservesColimitsOfSize.{v, u} F :=
  Adjunction.leftAdjoint_preservesColimits adj

/-- The free monoid on `X` is the monoid of finite lists of letters of `X`. -/
@[book_ref "co2-def-free-monoid"]
theorem freeMonoid_is_list (X : Type u) : FreeMonoid X = List X := rfl

/-- The empty list is the empty word, i.e. the identity in the free monoid. -/
@[book_ref "co2-def-free-monoid"]
theorem freeMonoid_empty_word (X : Type u) :
    FreeMonoid.toList (1 : FreeMonoid X) = [] := rfl

/-- The Mathlib free-monoid functor is left adjoint to the forgetful functor. -/
@[book_ref "co2-thm-free-forgetful"]
def free_monoid_left_adjoint :
    MonCat.free ⊣ (forget MonCat : MonCat.{u} ⥤ Type u) :=
  MonCat.adj

/-- The hom-set bijection for free monoids, as an equivalence of functions
and monoid homomorphisms. -/
def free_monoid_hom_equiv {X : Type u} {M : Type v} [Monoid M] :
    (FreeMonoid X →* M) ≃ (X → M) := FreeMonoid.lift.symm

/-- The ceiling map is left adjoint, in the order-theoretic sense, to the
integer inclusion: `ceil x ≤ n` iff `x ≤ n`. -/
@[book_ref "co2-ex-galois-ceil"]
theorem ceiling_galois_connection :
    GaloisConnection (fun x : ℝ => Int.ceil x) (fun n : ℤ => (n : ℝ)) := by
  intro x n
  exact Int.ceil_le

/-- The explicit bijection from maps `X × A → Y` to curried maps `X → A → Y`. -/
@[book_ref "co2-ex-currying-worked"]
def curryEquiv (X A Y : Type u) : ((X × A) → Y) ≃ (X → A → Y) where
  toFun h x a := h (x, a)
  invFun k p := k p.1 p.2
  left_inv h := by
    funext p
    cases p
    rfl
  right_inv k := by
    funext x a
    rfl

/-- Currying is natural under precomposition in `X` and postcomposition in `Y`. -/
@[book_ref "co2-ex-currying-worked"]
theorem curry_naturality {X' X A Y Y' : Type u} (f : X' → X) (g : Y → Y')
    (h : X × A → Y) :
    curryEquiv X' A Y (fun p => h (f p.1, p.2)) =
        (fun x a => curryEquiv X A Y h (f x) a) ∧
      curryEquiv X A Y' (g ∘ h) =
        (fun x a => g (curryEquiv X A Y h x a)) := by
  constructor <;> rfl

/-- The worked two-element example: the two rows of the transposed function. -/
@[book_ref "co2-ex-currying-worked"]
theorem bool_currying_example :
    curryEquiv Bool Bool Bool
      (fun p => match p with
        | (false, false) => false
        | (false, true) => true
        | (true, false) => true
        | (true, true) => true) =
      (fun x a => if x = false then a else true) := by
  funext x a
  cases x <;> cases a <;> rfl

/-- The unit of product--hom currying sends `x` to the pairing function
`a ↦ (x, a)`. -/
def curryingUnit (A X : Type u) : X → (A → X × A) :=
  fun x a => (x, a)

/-- The counit of product--hom currying is evaluation. -/
def curryingCounit (A Y : Type u) : (A → Y) × A → Y :=
  fun p => p.1 p.2

/-- The formula for the currying unit component. -/
@[book_ref "co2-ex-currying-triangles"]
theorem currying_unit_formula (A X : Type u) (x : X) :
    curryingUnit A X x = fun a => (x, a) := rfl

/-- The formula for the currying counit component. -/
@[book_ref "co2-ex-currying-triangles"]
theorem currying_counit_formula (A Y : Type u) (f : A → Y) (a : A) :
    curryingCounit A Y (f, a) = f a := rfl

/-- Evaluation after the unit satisfies both componentwise triangles. -/
@[book_ref "co2-ex-currying-triangles"]
theorem currying_triangle_identities (A X Y : Type u) :
    (∀ x a, curryingCounit A (X × A) (curryingUnit A X x, a) = (x, a)) ∧
      (∀ (f : A → Y) a, curryingCounit A Y (curryingUnit A (A → Y) f a) = f a) := by
  constructor <;> intro x a <;> rfl
/-- The right-triangle-only pair from the textbook: insert `false`, then project. -/
def badUnit (X : Type u) : X → X × Bool := fun x => (x, false)
def badCounit (Y : Type u) : Y × Bool → Y := Prod.fst

/-- The insertion maps commute with every function, so they are natural in the set. -/
@[book_ref "co2-ex-one-triangle-fails"]
theorem badUnit_naturality {X Y : Type u} (f : X → Y) (x : X) :
    (fun p : X × Bool => (f p.1, p.2)) (badUnit X x) = badUnit Y (f x) := rfl

/-- The projection counits commute with every function, so they are natural in the set. -/
@[book_ref "co2-ex-one-triangle-fails"]
theorem badCounit_naturality {X Y : Type u} (f : X → Y) (p : X × Bool) :
    f (badCounit X p) = badCounit Y (f p.1, p.2) := by
  rcases p with ⟨x, b⟩
  rfl

/-- The specified unit and counit satisfy the right triangle. -/
@[book_ref "co2-ex-one-triangle-fails"]
theorem badPair_right_triangle (Y : Type u) (y : Y) :
    badCounit Y (badUnit Y y) = y := rfl

/-- The same pair fails the left triangle at every element, using the second
Boolean coordinate. -/
@[book_ref "co2-ex-one-triangle-fails"]
theorem badPair_left_triangle_fails (X : Type u) (x : X) :
    badCounit (X × Bool) (badUnit X x, true) ≠ (x, true) := by
  simp [badUnit, badCounit]

/-- Two right adjoints of a fixed functor are uniquely isomorphic in a way that
commutes with transposition. -/
@[book_ref "co2-thm-adjoint-unique"]
theorem rightAdjoints_unique_up_to_unique_iso {F : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (adj' : F ⊣ G') :
    ∃! θ : G ≅ G', ∀ A B (h : F.obj A ⟶ B),
      adj'.homEquiv A B h = adj.homEquiv A B h ≫ θ.hom.app B := by
  let θ := Adjunction.rightAdjointUniq adj adj'
  refine ⟨θ, ?_, ?_⟩
  · intro A B h
    change adj'.unit.app A ≫ G'.map h =
      (adj.unit.app A ≫ G.map h) ≫ θ.hom.app B
    calc
      adj'.unit.app A ≫ G'.map h =
          (adj.unit.app A ≫ θ.hom.app (F.obj A)) ≫ G'.map h := by
            rw [← Adjunction.unit_rightAdjointUniq_hom_app adj adj' A]
      _ = adj.unit.app A ≫ (θ.hom.app (F.obj A) ≫ G'.map h) := by simp [Category.assoc]
      _ = adj.unit.app A ≫ (G.map h ≫ θ.hom.app B) := by
            rw [← θ.hom.naturality h]
      _ = (adj.unit.app A ≫ G.map h) ≫ θ.hom.app B := by simp [Category.assoc]
  · intro φ hφ
    apply Iso.ext
    ext B
    have h := hφ (G.obj B) B (adj.counit.app B)
    change adj'.homEquiv (G.obj B) B (adj.counit.app B) =
      adj.homEquiv (G.obj B) B (adj.counit.app B) ≫ φ.hom.app B at h
    have hunit : adj.homEquiv (G.obj B) B (adj.counit.app B) = 𝟙 (G.obj B) := by
      have h := congrArg (adj.homEquiv (G.obj B) B) (adj.homEquiv_symm_id B)
      simpa using h.symm
    have hφ' : adj'.homEquiv (G.obj B) B (adj.counit.app B) = φ.hom.app B := by
      simpa [hunit] using h
    have hcanon := congrArg (adj'.homEquiv (G.obj B) B)
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adj adj' B)
    have hcanon' : adj'.homEquiv (G.obj B) B (adj.counit.app B) = θ.hom.app B := by
      simpa [θ] using hcanon.symm
    exact hφ'.symm.trans hcanon'

/-- A universal arrow from `A` to `G`: a vertex `B` and arrow `A ⟶ G B`
through which every arrow from `A` to an object in the image of `G` factors uniquely. -/
@[book_ref "co2-def-universal-arrow"]
structure UniversalArrowTo (G : D ⥤ C) (A : C) where
  vertex : D
  arrow : A ⟶ G.obj vertex
  isUniversal : ∀ {B : D} (v : A ⟶ G.obj B),
    ∃! g : vertex ⟶ B, arrow ≫ G.map g = v

/-- Every unit component of an adjunction is a universal arrow. -/
theorem adjunction_unit_is_universal (adj : F ⊣ G) (A : C) :
    Nonempty (UniversalArrowTo G A) := by
  refine ⟨{ vertex := F.obj A, arrow := adj.unit.app A, isUniversal := ?_ }⟩
  intro B v
  refine ⟨(adj.homEquiv A B).symm v, ?_, ?_⟩
  · simp [Adjunction.homEquiv]
  · intro g hg
    apply (adj.homEquiv A B).injective
    simpa [Adjunction.homEquiv] using hg

/-- The unique factorization supplied by a universal arrow. -/
noncomputable def universalArrowFactor {A : C} (ua : UniversalArrowTo G A)
    {B : D} (v : A ⟶ G.obj B) : ua.vertex ⟶ B :=
  Classical.choose (ua.isUniversal v).exists

theorem universalArrowFactor_spec {A : C} (ua : UniversalArrowTo G A)
    {B : D} (v : A ⟶ G.obj B) :
    ua.arrow ≫ G.map (universalArrowFactor ua v) = v :=
  Classical.choose_spec (ua.isUniversal v).exists

theorem universalArrowFactor_unique {A : C} (ua : UniversalArrowTo G A)
    {B : D} (v : A ⟶ G.obj B) (k : ua.vertex ⟶ B)
    (hk : ua.arrow ≫ G.map k = v) : universalArrowFactor ua v = k := by
  rcases ua.isUniversal v with ⟨k₀, hk₀, huniq⟩
  have h₁ : universalArrowFactor ua v = k₀ := huniq _ (universalArrowFactor_spec ua v)
  have h₂ : k = k₀ := huniq k hk
  exact h₁.trans h₂.symm

/-- The hom-set equivalence represented by a universal arrow. -/
noncomputable def universalArrowHomEquiv {A : C} (ua : UniversalArrowTo G A) (B : D) :
    (ua.vertex ⟶ B) ≃ (A ⟶ G.obj B) where
  toFun k := ua.arrow ≫ G.map k
  invFun v := universalArrowFactor ua v
  left_inv k := universalArrowFactor_unique ua (ua.arrow ≫ G.map k) k rfl
  right_inv v := universalArrowFactor_spec ua v

/-- The unique arrow induced by a map between source objects. -/
noncomputable def universalArrowMap (ua : ∀ A : C, UniversalArrowTo G A) {A A' : C}
    (f : A ⟶ A') : (ua A).vertex ⟶ (ua A').vertex :=
  universalArrowFactor (ua A) (f ≫ (ua A').arrow)

theorem universalArrowMap_spec (ua : ∀ A : C, UniversalArrowTo G A) {A A' : C}
    (f : A ⟶ A') :
    (ua A).arrow ≫ G.map (universalArrowMap ua f) = f ≫ (ua A').arrow :=
  universalArrowFactor_spec (ua A) (f ≫ (ua A').arrow)

theorem universalArrowMap_unique (ua : ∀ A : C, UniversalArrowTo G A) {A A' : C}
    (f : A ⟶ A') (k : (ua A).vertex ⟶ (ua A').vertex)
    (hk : (ua A).arrow ≫ G.map k = f ≫ (ua A').arrow) : universalArrowMap ua f = k :=
  universalArrowFactor_unique (ua A) (f ≫ (ua A').arrow) k hk

/-- The functor forced by a chosen universal arrow at each object. -/
noncomputable def leftAdjointFromUniversalArrows (ua : ∀ A : C, UniversalArrowTo G A) : C ⥤ D where
  obj A := (ua A).vertex
  map f := universalArrowMap ua f
  map_id := by
    intro A
    exact universalArrowMap_unique ua (𝟙 A) (𝟙 _) (by simp)
  map_comp := by
    intro A B E f g
    apply universalArrowMap_unique ua (f ≫ g)
    calc
      (ua A).arrow ≫ G.map (universalArrowMap ua f ≫ universalArrowMap ua g) =
          (ua A).arrow ≫ (G.map (universalArrowMap ua f) ≫ G.map (universalArrowMap ua g)) := by
            rw [Functor.map_comp]
      _ = ((ua A).arrow ≫ G.map (universalArrowMap ua f)) ≫ G.map (universalArrowMap ua g) := by
            simp [Category.assoc]
      _ = (f ≫ (ua B).arrow) ≫ G.map (universalArrowMap ua g) := by
            rw [universalArrowMap_spec ua f]
      _ = f ≫ ((ua B).arrow ≫ G.map (universalArrowMap ua g)) := by
            simp [Category.assoc]
      _ = (f ≫ g) ≫ (ua E).arrow := by
            rw [universalArrowMap_spec ua g]
            simp [Category.assoc]

/-- The hom-set equivalence determined by a family of universal arrows is natural
in both variables. -/
noncomputable def universalArrowCoreHomEquiv (ua : ∀ A : C, UniversalArrowTo G A) :
    Adjunction.CoreHomEquiv (leftAdjointFromUniversalArrows ua) G where
  homEquiv A B := universalArrowHomEquiv (ua A) B
  homEquiv_naturality_left_symm := by
    intro A' A B f v
    apply universalArrowFactor_unique (ua A') (f ≫ v)
      (universalArrowMap ua f ≫ universalArrowFactor (ua A) v)
    calc
      (ua A').arrow ≫ G.map (universalArrowMap ua f ≫ universalArrowFactor (ua A) v) =
          (ua A').arrow ≫ (G.map (universalArrowMap ua f) ≫
            G.map (universalArrowFactor (ua A) v)) := by rw [Functor.map_comp]
      _ = ((ua A').arrow ≫ G.map (universalArrowMap ua f)) ≫
            G.map (universalArrowFactor (ua A) v) := by simp [Category.assoc]
      _ = (f ≫ (ua A).arrow) ≫ G.map (universalArrowFactor (ua A) v) := by
            rw [universalArrowMap_spec ua f]
      _ = f ≫ v := by
            rw [Category.assoc, universalArrowFactor_spec]
  homEquiv_naturality_right := by
    intro A B B' h k
    change (ua A).vertex ⟶ B at h
    change (ua A).arrow ≫ G.map (h ≫ k) =
      ((ua A).arrow ≫ G.map h) ≫ G.map k
    rw [Functor.map_comp]
    simp [Category.assoc]

/-- A family of chosen universal arrows determines an adjunction. -/
noncomputable def adjunctionFromUniversalArrows (ua : ∀ A : C, UniversalArrowTo G A) :
    leftAdjointFromUniversalArrows ua ⊣ G :=
  Adjunction.mkOfHomEquiv (universalArrowCoreHomEquiv ua)
/-- A functor has a left adjoint exactly when each object has a chosen universal
arrow to it; the reverse implication constructs the left adjoint. -/
@[book_ref "co2-prop-universal-arrows" "co2-exer-universal-adjoint"]
theorem adjunction_iff_universal_arrows (G : D ⥤ C) :
    (∃ F : C ⥤ D, Nonempty (F ⊣ G)) ↔
      ∀ A : C, Nonempty (UniversalArrowTo G A) := by
  constructor
  · rintro ⟨F, ⟨adj⟩⟩ A
    exact adjunction_unit_is_universal adj A
  · intro h
    let ua : ∀ A : C, UniversalArrowTo G A := fun A => Classical.choice (h A)
    exact ⟨leftAdjointFromUniversalArrows ua, ⟨adjunctionFromUniversalArrows ua⟩⟩

/-- A word of length `n` on the singleton alphabet, represented by a list of units. -/
def singletonWord (n : ℕ) : FreeMonoid Unit :=
  FreeMonoid.ofList (List.replicate n ())

/-- The extension of a constant generator-value evaluates on a singleton word by
repeated multiplication in the target monoid. -/
theorem freeMonoid_lift_singletonWord {M : Type*} [Monoid M] (m : M) (n : ℕ) :
    FreeMonoid.lift (fun _ : Unit => m) (singletonWord n) = m ^ n := by
  simp [singletonWord, FreeMonoid.lift_ofList, List.map_replicate, List.prod_replicate]

/-- In the multiplicative copy of the natural numbers, a generator sent to `k`
extends to the map `n ↦ k * n` on word lengths. -/
theorem multNat_generator_map (k n : ℕ) :
    FreeMonoid.lift (fun _ : Unit => Multiplicative.ofAdd k)
      (singletonWord n) = Multiplicative.ofAdd (k * n) := by
  rw [freeMonoid_lift_singletonWord]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      simp [Nat.mul_succ, add_comm, mul_comm]

/-- The free-monoid example transposes a singleton generator sent to `3` to
multiplication by `3`, and conversely recovers `7` from multiplication by `7`. -/
@[book_ref "co2-ex-free-monoid-elements"]
theorem free_monoid_elements_example (n : ℕ) :
    (FreeMonoid.lift (fun _ : Unit => Multiplicative.ofAdd 3)
      (singletonWord n) = Multiplicative.ofAdd (3 * n)) ∧
      (FreeMonoid.lift.symm
        (FreeMonoid.lift (fun _ : Unit => Multiplicative.ofAdd 7)) () =
          Multiplicative.ofAdd 7) := by
  constructor
  · exact multNat_generator_map 3 n
  · rfl

/-- The foundational free-monoid exercise: extension is bijective, the two
specified maps evaluate correctly, generators determine homomorphisms, and a
monoid homomorphism sends the empty word to the identity. -/
@[book_ref "co2-exer-free-bijection"]
theorem free_monoid_elementwise_exercise :
    Function.Bijective
        (FreeMonoid.lift : (Unit → Multiplicative ℕ) →
          (FreeMonoid Unit →* Multiplicative ℕ)) ∧
      (∀ n : ℕ, FreeMonoid.lift (fun _ : Unit => Multiplicative.ofAdd 2)
        (singletonWord n) = Multiplicative.ofAdd (2 * n)) ∧
      (∀ n : ℕ, FreeMonoid.lift (fun _ : Unit => Multiplicative.ofAdd 0)
        (singletonWord n) = Multiplicative.ofAdd (0 * n)) ∧
      (∀ φ ψ : FreeMonoid Unit →* Multiplicative ℕ,
        (∀ x, φ (FreeMonoid.of x) = ψ (FreeMonoid.of x)) → φ = ψ) ∧
      (∀ φ : FreeMonoid Unit →* Multiplicative ℕ, φ 1 = 1) := by
  refine ⟨(FreeMonoid.lift : (Unit → Multiplicative ℕ) ≃
      (FreeMonoid Unit →* Multiplicative ℕ)).bijective, ?_, ?_, ?_, ?_⟩
  · intro n
    exact multNat_generator_map 2 n
  · intro n
    exact multNat_generator_map 0 n
  · intro φ ψ h
    exact FreeMonoid.hom_eq h
  · intro φ
    exact map_one φ

/-- The free-forgetful unit sends a generator to its singleton word. -/
theorem freeMonoid_unit_application (X : Type u) (x : X) :
    TypeCat.homEquiv (MonCat.adj.unit.app X) x = FreeMonoid.of x := by
  change (FreeMonoid.lift.symm (MonoidHom.id (FreeMonoid X))) x = FreeMonoid.of x
  simp [FreeMonoid.lift_symm_apply]

/-- The free-forgetful counit evaluates a singleton word at its letter. -/
theorem freeMonoid_counit_singleton (M : MonCat.{u}) (m : M) :
    (MonCat.adj.counit.app M) (FreeMonoid.of m) = m := by
  change FreeMonoid.lift (fun x : M => x) (FreeMonoid.of m) = m
  simp

/-- The free-forgetful counit sends the empty word to the monoid identity. -/
theorem freeMonoid_counit_empty (M : MonCat.{u}) :
    (MonCat.adj.counit.app M) (1 : FreeMonoid M) = 1 := by
  change FreeMonoid.lift (fun x : M => x) (1 : FreeMonoid M) = 1
  simp

/-- The unit-from-bijection exercise: naturality and the transpose formula follow
from the hom-set equivalence, and the free and currying units are the singleton
word and pairing map respectively. -/
@[book_ref "co2-exer-unit-from-bijection"]
theorem unit_from_bijection_exercise (adj : F ⊣ G) :
    (∀ A, adj.unit.app A = adj.homEquiv A (F.obj A) (𝟙 (F.obj A))) ∧
      (∀ {A A' : C} (f : A ⟶ A'),
        adj.unit.app A ≫ G.map (F.map f) = f ≫ adj.unit.app A') ∧
      (∀ A B (h : F.obj A ⟶ B),
        adj.homEquiv A B h = adj.unit.app A ≫ G.map h) ∧
      (∀ (X : Type u) (x : X),
        TypeCat.homEquiv (MonCat.adj.unit.app X) x = FreeMonoid.of x) ∧
      (∀ (A X : Type u) (x : X) (a : A), curryingUnit A X x a = (x, a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    exact (adj.homEquiv_id A).symm
  · intro A A' f
    exact adj.unit_naturality f
  · intro A B h
    rfl
  · intro X x
    exact freeMonoid_unit_application X x
  · intro A X x a
    rfl

/-- The Lean transpose exercise: the inverse transpose of the unit is the identity,
the forward transpose unfolds to `η ≫ G.map h`, and the left triangle is the
component form of `Adjunction.left_triangle_components`. -/
@[book_ref "co2-exer-lean-transpose"]
theorem lean_transpose_exercise (adj : F ⊣ G) (A : C) (B : D)
    (h : F.obj A ⟶ B) :
    ((adj.homEquiv A (F.obj A)).symm (adj.unit.app A) = 𝟙 (F.obj A)) ∧
      (adj.homEquiv A B h = adj.unit.app A ≫ G.map h) ∧
      (F.map (adj.unit.app A) ≫ adj.counit.app (F.obj A) = 𝟙 (F.obj A)) := by
  exact ⟨adj.homEquiv_symm_unit A, rfl, adj.left_triangle_components A⟩

/-- The free-forgetful exercise records unit and counit values, the empty-word
identity, uniqueness from generators, and both componentwise triangles. -/
@[book_ref "co2-exer-triangle"]
theorem free_monoid_triangle_exercise (X : Type u) (M : MonCat.{u}) :
    (∀ x : X, TypeCat.homEquiv (MonCat.adj.unit.app X) x = FreeMonoid.of x) ∧
      (∀ m : M, (MonCat.adj.counit.app M) (FreeMonoid.of m) = m) ∧
      ((MonCat.adj.counit.app M) (1 : FreeMonoid M) = 1) ∧
        (∀ f g : FreeMonoid M →* M,
          (∀ m, f (FreeMonoid.of m) = g (FreeMonoid.of m)) → f = g) ∧
        (MonCat.free.map (MonCat.adj.unit.app X) ≫ MonCat.adj.counit.app (MonCat.free.obj X) =
          𝟙 (MonCat.free.obj X)) ∧
          (MonCat.adj.unit.app ((forget MonCat).obj M) ≫
          (forget MonCat).map (MonCat.adj.counit.app M) =
            𝟙 ((forget MonCat).obj M)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact freeMonoid_unit_application X
  · exact freeMonoid_counit_singleton M
  · exact freeMonoid_counit_empty M
  · intro f g h
    exact FreeMonoid.hom_eq h
  · exact MonCat.adj.left_triangle_components X
  · exact MonCat.adj.right_triangle_components M

end Categories.Adjunctions
