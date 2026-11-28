module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib
public meta import WebMeta
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Limits and colimits

Formal companion to the *Limits and Colimits* unit of the Core Notes. Mathlib
defines a limit via the universal property of cones (equivalent to being terminal
in the category of cones), so the whole universal-property interface is available
through `Limits.IsLimit`, `Limits.HasLimit` and `Limits.IsTerminal`. The region displayed in the notes
records that interface and proves the two small facts about terminal objects
that the prose uses: their hom-sets are subsingletons, and any two terminal
objects are canonically isomorphic.
-/

namespace Categories.Limits

open _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

-- BEGIN: co2-limits
/-- Every hom-set into a terminal object is a subsingleton: any two morphisms
into a terminal object are equal. -/
theorem terminal_hom_subsingleton {T : C} (hT : Limits.IsTerminal T) (X : C) :
    Subsingleton (X ⟶ T) :=
  ⟨fun f g => hT.hom_ext f g⟩

/-- Any two terminal objects are isomorphic, and the isomorphism is the one
forced by the universal property: its components are the unique morphisms the
two terminal objects provide. -/
def terminalIsoOfIsTerminal {T T' : C} (hT : Limits.IsTerminal T)
    (hT' : Limits.IsTerminal T') : T ≅ T' where
  hom := hT'.from T
  inv := hT.from T'
  hom_inv_id := hT.hom_ext _ _
  inv_hom_id := hT'.hom_ext _ _

/-- A terminal object gives a limit of the empty diagram: from an `IsTerminal T`
witness, the empty cone on `T` is limiting and supplies `HasLimit (Functor.empty C)`. -/
example (T : C) (hT : Limits.IsTerminal T) :
    Limits.HasLimit (Functor.empty.{0} C) :=
  ⟨⟨{ cone := Limits.asEmptyCone T, isLimit := hT }⟩⟩

/-- A chosen limit of a diagram supplies an `IsLimit` structure for its cone;
`Limits.limit.cone` and `Limits.limit.isLimit` are the two projections of that
data. -/
noncomputable example {J : Type v} [SmallCategory J] (F : J ⥤ C) [Limits.HasLimit F] :
    Limits.IsLimit (Limits.limit.cone F) :=
  Limits.limit.isLimit F

/-- Dually, every hom-set out of an initial object is a subsingleton. -/
theorem initial_hom_subsingleton {I : C} (hI : Limits.IsInitial I) (X : C) :
    Subsingleton (I ⟶ X) :=
  ⟨fun f g => hI.hom_ext f g⟩
-- END: co2-limits

end Categories.Limits




@[expose] public section

namespace Categories.Limits

open CategoryTheory
open CategoryTheory.Limits

universe w v u

/-- A diagram is a functor from its indexing category to the target category. -/
@[book_ref "co2-def-diagram"]
abbrev Diagram (J : Type v) (C : Type u) [Category J] [Category C] := J ⥤ C

/-- A finite indexing category has finitely many objects and finitely many arrows between each pair. -/
def IsFiniteShape (J : Type v) [Category J] : Prop :=
  Finite J ∧ ∀ j k : J, Finite (j ⟶ k)

variable {J : Type v} [SmallCategory J] {C : Type u} [Category C]

/-- The category-theoretic cone, with its apex and compatible legs. -/
@[book_ref "co2-def-cone"]
abbrev Cone {F : J ⥤ C} := CategoryTheory.Limits.Cone F

/-- The category-theoretic cocone, dual to a cone. -/
@[book_ref "co2-def-cocone"]
abbrev Cocone {F : J ⥤ C} := CategoryTheory.Limits.Cocone F

/-- The category of cones over a diagram; morphisms are the cone morphisms. -/
@[book_ref "co2-def-cone-category"]
abbrev ConeCategory (F : J ⥤ C) := CategoryTheory.Limits.Cone F

/-- A limit and a colimit are respectively a limiting cone and a colimiting cocone. -/
@[book_ref "co2-def-limit"]
structure LimitData (F : J ⥤ C) where
  cone : CategoryTheory.Limits.Cone F
  isLimit : CategoryTheory.Limits.IsLimit cone

@[book_ref "co2-def-limit"]
structure ColimitData (F : J ⥤ C) where
  cocone : CategoryTheory.Limits.Cocone F
  isColimit : CategoryTheory.Limits.IsColimit cocone

/-- The elementwise universal property of a product of an indexed family. -/
@[book_ref "co2-def-products"]
def IsProductFamily {I : Type w} (X : I → C) (P : C) (π : ∀ i, P ⟶ X i) : Prop :=
  ∀ (Q : C) (f : ∀ i, Q ⟶ X i), ∃! h : Q ⟶ P, ∀ i, h ≫ π i = f i

/-- The binary product universal property with its two projections. -/
@[book_ref "co2-def-products"]
def IsBinaryProduct {X Y P : C} (π₁ : P ⟶ X) (π₂ : P ⟶ Y) : Prop :=
  ∀ (Q : C) (f : Q ⟶ X) (g : Q ⟶ Y),
    ∃! h : Q ⟶ P, h ≫ π₁ = f ∧ h ≫ π₂ = g

/-- The dual universal property of a coproduct of an indexed family. -/
@[book_ref "co2-def-products"]
def IsCoproductFamily {I : Type w} (X : I → C) (S : C) (ι : ∀ i, X i ⟶ S) : Prop :=
  ∀ (Q : C) (f : ∀ i, X i ⟶ Q), ∃! h : S ⟶ Q, ∀ i, ι i ≫ h = f i

/-- The elementwise universal property of an equalizer of a parallel pair. -/
@[book_ref "co2-def-equalizers"]
def IsEqualizerPair {X Y E : C} (f g : X ⟶ Y) (e : E ⟶ X) : Prop :=
  e ≫ f = e ≫ g ∧
    ∀ (Q : C) (h : Q ⟶ X), h ≫ f = h ≫ g → ∃! k : Q ⟶ E, k ≫ e = h

/-- The dual universal property of a coequalizer of a parallel pair. -/
@[book_ref "co2-def-equalizers"]
def IsCoequalizerPair {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q) : Prop :=
  f ≫ q = g ≫ q ∧
    ∀ (Z : C) (h : Y ⟶ Z), f ≫ h = g ≫ h → ∃! k : Q ⟶ Z, q ≫ k = h

/-- The elementwise universal property of a pullback of a cospan. -/
@[book_ref "co2-def-pullbacks"]
def IsPullback {X Y Z P : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  p ≫ f = q ≫ g ∧
    ∀ (Q : C) (h : Q ⟶ X) (k : Q ⟶ Y), h ≫ f = k ≫ g →
      ∃! u : Q ⟶ P, u ≫ p = h ∧ u ≫ q = k

/-- The dual universal property of a pushout of a span. -/
@[book_ref "co2-def-pullbacks"]
def IsPushout {A B D P : C} (f : A ⟶ B) (g : A ⟶ D)
    (i : B ⟶ P) (j : D ⟶ P) : Prop :=
  f ≫ i = g ≫ j ∧
    ∀ (Q : C) (h : B ⟶ Q) (k : D ⟶ Q), f ≫ h = g ≫ k →
      ∃! u : P ⟶ Q, i ≫ u = h ∧ j ≫ u = k

/-- A directed poset is a nonempty partially ordered set in which every pair has an upper bound. -/
@[book_ref "co2-def-directed-colimit"]
def IsDirectedPoset (I : Type w) [PartialOrder I] : Prop :=
  Nonempty I ∧ ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k

/-- The object and parallel-arrow axioms for a filtered category. -/
@[book_ref "co2-def-directed-colimit"]
def IsFilteredIndex (J : Type v) [Category J] : Prop :=
  Nonempty J ∧
    (∀ i j : J, ∃ k : J, Nonempty (i ⟶ k) ∧ Nonempty (j ⟶ k)) ∧
    ∀ (i j : J) (f g : i ⟶ j), ∃ (k : J) (h : j ⟶ k), f ≫ h = g ≫ h

/-- A directed or filtered colimit is a colimit of a diagram indexed by the stated shape. -/
@[book_ref "co2-def-directed-colimit"]
def IsFilteredColimit (_hJ : IsFilteredIndex J) {F : J ⥤ C}
    (c : CategoryTheory.Limits.Cocone F) :=
  CategoryTheory.Limits.IsColimit c

@[book_ref "co2-def-directed-colimit"]
def IsDirectedColimit {I : Type w} [PartialOrder I] [SmallCategory I]
    (_hI : IsDirectedPoset I) {F : I ⥤ C} (c : CategoryTheory.Limits.Cocone F) :=
  CategoryTheory.Limits.IsColimit c

/-- Preservation of a limit means that the image of a limiting cone is limiting. -/
@[book_ref "co2-def-preserves"]
def PreservesDiagramLimit {D : Type w} [Category D] (F : C ⥤ D) {K : Type v}
    [SmallCategory K] (G : K ⥤ C) (c : CategoryTheory.Limits.Cone G)
    (_hc : CategoryTheory.Limits.IsLimit c) : Prop :=
  ∀ s : CategoryTheory.Limits.Cone (G ⋙ F), ∃! h : s.pt ⟶ F.obj c.pt,
    ∀ j, h ≫ F.map (c.π.app j) = s.π.app j

@[book_ref "co2-def-preserves"]
def PreservesDiagramColimit {D : Type w} [Category D] (F : C ⥤ D) {K : Type v}
    [SmallCategory K] (G : K ⥤ C) (c : CategoryTheory.Limits.Cocone G)
    (_hc : CategoryTheory.Limits.IsColimit c) : Prop :=
  ∀ s : CategoryTheory.Limits.Cocone (G ⋙ F), ∃! h : F.obj c.pt ⟶ s.pt,
    ∀ j, F.map (c.ι.app j) ≫ h = s.ι.app j

/-- The terminal-cone definition is equivalent to the unique mediating-arrow formulation. -/
@[book_ref "co2-prop-limit-formulations"]
theorem isLimit_iff_unique_mediator {F : J ⥤ C} (c : CategoryTheory.Limits.Cone F) :
    Nonempty (CategoryTheory.Limits.IsLimit c) ↔
      ∀ s : CategoryTheory.Limits.Cone F, ∃! f : s.pt ⟶ c.pt,
        ∀ j, f ≫ c.π.app j = s.π.app j := by
  constructor
  · rintro ⟨hc⟩ s
    refine ⟨hc.lift s, ?_, ?_⟩
    · intro j; exact hc.fac s j
    · intro f hf; exact hc.uniq s f hf
  · intro h
    refine ⟨⟨fun s => Classical.choose (h s), ?_, ?_⟩⟩
    · intro s j; exact (Classical.choose_spec (h s)).1 j
    · intro s f hf; exact (Classical.choose_spec (h s)).2 f hf

/-- The empty cone is limiting exactly at a terminal object; dually for initial objects. -/
@[book_ref "co2-thm-empty-limit"]
theorem empty_diagram_limit_iff_terminal (T I : C) :
    (Nonempty (CategoryTheory.Limits.IsTerminal T) ↔
      Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.asEmptyCone T))) ∧
    (Nonempty (CategoryTheory.Limits.IsInitial I) ↔
      Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.asEmptyCocone I))) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- In `Type`, the dependent function space is the product of an indexed family. -/
@[book_ref "co2-thm-set-products"]
theorem set_products (I : Type w) (X : I → Type u) :
    ∀ (Q : Type u) (f : ∀ i, Q → X i),
      ∃! h : Q → ∀ i, X i, ∀ i q, h q i = f i q := by
  intro Q f
  refine ⟨fun q i => f i q, ?_, ?_⟩
  · intro i q; rfl
  · intro h hh; funext q i; exact hh i q

/-- In `Type`, Cartesian products and tagged disjoint unions satisfy the binary universal properties. -/
@[book_ref "co2-ex-products-coproducts"]
theorem set_binary_products_and_coproducts (A B : Type u) :
    (∀ (Q : Type u) (f : Q → A) (g : Q → B),
      ∃! h : Q → A × B, (∀ q, (h q).1 = f q) ∧ (∀ q, (h q).2 = g q)) ∧
    ∀ (Q : Type u) (f : A → Q) (g : B → Q),
      ∃! h : A ⊕ B → Q, (∀ a, h (.inl a) = f a) ∧ (∀ b, h (.inr b) = g b) := by
  constructor
  · intro Q f g
    refine ⟨fun q => (f q, g q), ?_, ?_⟩
    · exact ⟨fun q => rfl, fun q => rfl⟩
    · intro h hh; funext q; exact Prod.ext (hh.1 q) (hh.2 q)
  · intro Q f g
    refine ⟨fun x => x.elim f g, ?_, ?_⟩
    · exact ⟨fun a => rfl, fun b => rfl⟩
    · intro h hh; funext x; cases x with
      | inl a => exact hh.1 a
      | inr b => exact hh.2 b

/-- The subtype where two maps agree, with its inclusion, is an equalizer in `Type`. -/
@[book_ref "co2-thm-set-equalizers"]
theorem set_equalizers {X Y : Type u} (f g : X → Y) :
    ∀ (Q : Type u) (h : Q → X), (∀ q, f (h q) = g (h q)) →
      ∃! k : Q → {x : X // f x = g x}, ∀ q, (k q).1 = h q := by
  intro Q h hh
  refine ⟨fun q => ⟨h q, hh q⟩, ?_, ?_⟩
  · intro q; rfl
  · intro k hk; funext q; apply Subtype.ext; exact hk q

/-- A set pullback is the fiber product of the two maps. -/
@[book_ref "co2-ex-set-pullback"]
theorem set_fiber_product_is_pullback {X Y Z : Type u} (f : X → Z) (g : Y → Z) :
    (∀ p : {p : X × Y // f (p.1) = g (p.2)},
      f ((p.val).1) = g ((p.val).2)) ∧
      ∀ (Q : Type u) (h : Q → X) (k : Q → Y),
        (∀ q, f (h q) = g (k q)) →
        ∃! m : Q → {p : X × Y // f (p.1) = g (p.2)},
          (∀ q, (m q).1.1 = h q) ∧ (∀ q, (m q).1.2 = k q) := by
  constructor
  · intro p; exact p.property
  · intro Q h k hEq
    refine ⟨fun q => ⟨(h q, k q), hEq q⟩, ?_, ?_⟩
    · exact ⟨fun q => rfl, fun q => rfl⟩
    · intro m hm; funext q; apply Subtype.ext; apply Prod.ext
      · exact hm.1 q
      · exact hm.2 q

/-- Products and equalizers construct pullbacks by first pairing the cone legs and then equalizing. -/
@[book_ref "co2-thm-pullback-construction"]
theorem pullback_from_product_and_equalizer {X Y Z P E : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (π₁ : P ⟶ X) (π₂ : P ⟶ Y) (e : E ⟶ P)
    (hP : IsBinaryProduct π₁ π₂)
    (hE : IsEqualizerPair (π₁ ≫ f) (π₂ ≫ g) e) :
    IsPullback f g (e ≫ π₁) (e ≫ π₂) := by
  classical
  refine ⟨?_, ?_⟩
  · calc
      (e ≫ π₁) ≫ f = e ≫ (π₁ ≫ f) := Category.assoc _ _ _
      _ = e ≫ (π₂ ≫ g) := hE.1
      _ = (e ≫ π₂) ≫ g := (Category.assoc _ _ _).symm
  · intro Q h k hEq
    let m : Q ⟶ P := Classical.choose (hP Q h k)
    have hm₁ : m ≫ π₁ = h := (Classical.choose_spec (hP Q h k)).1.1
    have hm₂ : m ≫ π₂ = k := (Classical.choose_spec (hP Q h k)).1.2
    have hmEq : m ≫ (π₁ ≫ f) = m ≫ (π₂ ≫ g) := by
      calc
        m ≫ (π₁ ≫ f) = (m ≫ π₁) ≫ f := (Category.assoc _ _ _).symm
        _ = h ≫ f := by rw [hm₁]
        _ = k ≫ g := hEq
        _ = (m ≫ π₂) ≫ g := by rw [hm₂]
        _ = m ≫ (π₂ ≫ g) := Category.assoc _ _ _
    let w : Q ⟶ E := Classical.choose (hE.2 Q m hmEq)
    have hw : w ≫ e = m := (Classical.choose_spec (hE.2 Q m hmEq)).1
    refine ⟨w, ?_, ?_⟩
    · constructor
      · calc
          w ≫ (e ≫ π₁) = (w ≫ e) ≫ π₁ := (Category.assoc _ _ _).symm
          _ = m ≫ π₁ := by rw [hw]
          _ = h := hm₁
      · calc
          w ≫ (e ≫ π₂) = (w ≫ e) ≫ π₂ := (Category.assoc _ _ _).symm
          _ = m ≫ π₂ := by rw [hw]
          _ = k := hm₂
    · intro w' hw'
      have hprod := Classical.choose_spec (hP Q h k)
      have heq : w' ≫ e = m := by
        apply hprod.2 (w' ≫ e)
        constructor
        · calc
            (w' ≫ e) ≫ π₁ = w' ≫ (e ≫ π₁) := Category.assoc _ _ _
            _ = h := hw'.1
        · calc
            (w' ≫ e) ≫ π₂ = w' ≫ (e ≫ π₂) := Category.assoc _ _ _
            _ = k := hw'.2
      exact (Classical.choose_spec (hE.2 Q m hmEq)).2 w' heq

/-- Small products and equalizers suffice for all small limits, as in Mathlib's construction. -/
@[book_ref "co2-thm-complete-from-prod-eq"]
theorem all_small_limits_of_products_and_equalizers (C : Type u) [Category.{v} C]
    [Limits.HasProducts.{v} C] [Limits.HasEqualizers C] :
    Limits.HasLimitsOfSize.{v, v} C := by
  exact Limits.has_limits_of_hasEqualizers_and_products (C := C)

/-- The category of types has all small limits. -/
@[book_ref "co2-cor-set-limits"]
theorem type_has_all_small_limits : Limits.HasLimits (Type u) := by
  infer_instance

/-- A binary product is a pullback over a terminal object, and conversely. -/
@[book_ref "co2-exer-product-terminal"]
theorem product_iff_pullback_over_terminal {X Y T P : C}
    (hT : Limits.IsTerminal T) (p : P ⟶ X) (q : P ⟶ Y) :
    IsBinaryProduct p q ↔
      IsPullback (hT.from X) (hT.from Y) p q := by
  constructor
  · intro hp
    refine ⟨hT.hom_ext _ _, ?_⟩
    intro Q h k _
    exact hp Q h k
  · intro hp Q h k
    exact hp.2 Q h k (hT.hom_ext _ _)

/-- A set-theoretic pullback is stated by its commuting equation and unique mediator. -/
def IsSetPullback {X Y Z : Type u} (f : X → Z) (g : Y → Z) (P : Type u)
    (p : P → X) (q : P → Y) : Prop :=
  (∀ t, f (p t) = g (q t)) ∧
    ∀ (Q : Type u) (h : Q → X) (k : Q → Y), (∀ t, f (h t) = g (k t)) →
      ∃! m : Q → P, (∀ t, p (m t) = h t) ∧ (∀ t, q (m t) = k t)

/-- Cone compatibility for a cospan in the category of sets. -/
def IsSetCospanCone {X Y Z P : Type u} (f : X → Z) (g : Y → Z)
    (a : P → X) (b : P → Y) (c : P → Z) : Prop :=
  (∀ t, f (a t) = c t) ∧ ∀ t, g (b t) = c t

/-- The specified square maps form a cone, while replacing its second leg by the identity fails at `2`. -/
@[book_ref "co2-ex-cones-noncones"]
theorem real_cospan_cone_and_noncone :
    IsSetCospanCone (fun x : ℝ => x ^ 2) (fun y : ℝ => y)
      (fun t : ℝ => t) (fun t => t ^ 2) (fun t => t ^ 2) ∧
    ¬ IsSetCospanCone (fun x : ℝ => x ^ 2) (fun y : ℝ => y)
      (fun t : ℝ => t) (fun t => t) (fun t => t ^ 2) := by
  constructor
  · constructor <;> intro t <;> rfl
  · intro h
    have h₂ := h.2 2
    norm_num at h₂

/-- Intersections and inverse images are the corresponding pullbacks in `Type`. -/
@[book_ref "co2-exer-intersection"]
theorem intersections_and_inverse_images_are_pullbacks {Z X : Type u}
    (A B : Set Z) (f : X → Z) :
    IsSetPullback (fun a : A => (a : Z)) (fun b : B => (b : Z))
      {z : Z // z ∈ A ∧ z ∈ B}
      (fun z => (⟨(z : Z), z.property.1⟩ : A))
      (fun z => (⟨(z : Z), z.property.2⟩ : B)) ∧
    IsSetPullback f (fun b : B => (b : Z)) {x : X // f x ∈ B}
      (fun x => (x : X)) (fun x => (⟨f x, x.property⟩ : B)) := by
  constructor
  · constructor
    · intro z; rfl
    · intro Q h k hEq
      let m : Q → {z : Z // z ∈ A ∧ z ∈ B} := fun t =>
        ⟨(h t : Z), (h t).property, by
          have hval : (h t : Z) = (k t : Z) := hEq t
          simpa only [hval] using (k t).property⟩
      refine ⟨m, ?_, ?_⟩
      · exact ⟨fun t => by apply Subtype.ext; rfl, fun t => by apply Subtype.ext; exact hEq t⟩
      · intro m' hm; funext t; apply Subtype.ext; simpa [m] using congrArg Subtype.val (hm.1 t)
  · constructor
    · intro x; rfl
    · intro Q h k hEq
      let m : Q → {x : X // f x ∈ B} := fun t => ⟨h t, by
        have hval : f (h t) = (k t : Z) := hEq t
        simpa only [hval] using (k t).property⟩
      refine ⟨m, ?_, ?_⟩
      · exact ⟨fun t => rfl, fun t => by apply Subtype.ext; exact hEq t⟩
      · intro m' hm; funext t; apply Subtype.ext; exact hm.1 t

/-- Any two limits of the same diagram have a unique compatible isomorphism of cones. -/
@[book_ref "co2-thm-uniqueness"]
theorem limits_unique_up_to_canonical_iso {F : J ⥤ C}
    {s t : CategoryTheory.Limits.Cone F} (hs : CategoryTheory.Limits.IsLimit s)
    (ht : CategoryTheory.Limits.IsLimit t) :
    ∃! e : s.pt ≅ t.pt, ∀ j, e.hom ≫ t.π.app j = s.π.app j := by
  let hom := ht.lift s
  let inv := hs.lift t
  have hhom : ∀ j, hom ≫ t.π.app j = s.π.app j := fun j => ht.fac s j
  have hinv : ∀ j, inv ≫ s.π.app j = t.π.app j := fun j => hs.fac t j
  have hleft : hom ≫ inv = 𝟙 s.pt := by
    have h₁ : hom ≫ inv = hs.lift s := by
      apply hs.uniq s (hom ≫ inv)
      intro j
      calc
        (hom ≫ inv) ≫ s.π.app j = hom ≫ (inv ≫ s.π.app j) := Category.assoc _ _ _
        _ = hom ≫ t.π.app j := by rw [hinv j]
        _ = s.π.app j := hhom j
    have h₂ : (𝟙 s.pt) = hs.lift s := hs.uniq s (𝟙 s.pt) (by intro j; simp)
    exact h₁.trans h₂.symm
  have hright : inv ≫ hom = 𝟙 t.pt := by
    have h₁ : inv ≫ hom = ht.lift t := by
      apply ht.uniq t (inv ≫ hom)
      intro j
      calc
        (inv ≫ hom) ≫ t.π.app j = inv ≫ (hom ≫ t.π.app j) := Category.assoc _ _ _
        _ = inv ≫ s.π.app j := by rw [hhom j]
        _ = t.π.app j := hinv j
    have h₂ : (𝟙 t.pt) = ht.lift t := ht.uniq t (𝟙 t.pt) (by intro j; simp)
    exact h₁.trans h₂.symm
  let e : s.pt ≅ t.pt := ⟨hom, inv, hleft, hright⟩
  refine ⟨e, ?_, ?_⟩
  · exact hhom
  · intro e' he
    apply Iso.ext
    exact ht.uniq s e'.hom he

/-- The generated equivalence relation on `Y` is the least equivalence relation containing all `(f x, g x)`. -/
def GeneratedRelation {A B : Type u} (f g : A → B) : B → B → Prop :=
  fun y z => ∀ R : Setoid B, (∀ x, R.r (f x) (g x)) → R.r y z

def generatedSetoid {A B : Type u} (f g : A → B) : Setoid B where
  r := GeneratedRelation f g
  iseqv := {
    refl := by intro y R hR; exact R.iseqv.refl y
    symm := by intro y z hyz R hR; exact R.iseqv.symm (hyz R hR)
    trans := by intro x y z hxy hyz R hR; exact R.iseqv.trans (hxy R hR) (hyz R hR)
  }

/-- Coproducts are disjoint unions, and set coequalizers quotient by the generated equivalence relation. -/
@[book_ref "co2-prop-set-colimits"]
theorem coproducts_and_coequalizers_in_Type {I : Type w} (X : I → Type u)
    {A B : Type u} (f g : A → B) :
    (∀ (Q : Type u) (ψ : ∀ i, X i → Q),
      ∃! h : (Σ i, X i) → Q, ∀ i x, h ⟨i, x⟩ = ψ i x) ∧
    ∀ (Q : Type u) (h : B → Q), (∀ x, h (f x) = h (g x)) →
    ∃! k : Quotient (generatedSetoid f g) → Q,
    ∀ y, k (Quotient.mk _ y) = h y := by
  constructor
  · intro Q ψ
    refine ⟨fun p => ψ p.1 p.2, ?_, ?_⟩
    · intro i x; rfl
    · intro h hh; funext p; exact hh p.1 p.2
  · intro Q h hEq
    have respect : ∀ a b, GeneratedRelation f g a b → h a = h b := by
      intro a b hab
      let R : Setoid B := {
        r := fun x y => h x = h y
        iseqv := {
          refl := by intro x; rfl
          symm := by intro x y hxy; exact hxy.symm
          trans := by intro x y z hxy hyz; exact hxy.trans hyz
        }
      }
      exact hab R (by intro x; exact hEq x)
    let k : Quotient (generatedSetoid f g) → Q := Quotient.lift h (by intro a b hab; exact respect a b hab)
    refine ⟨k, ?_, ?_⟩
    · intro y; rfl
    · intro k' hk'; funext z; refine Quotient.inductionOn z ?_
      intro y; rw [hk' y]; rfl

end Categories.Limits

end
