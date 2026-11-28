module

public meta import WebMeta
public import Mathlib



@[expose]
public section

namespace Foundations.FunctionsAndMappings

universe u v w z u_1 v_1

/-! # Functions, mappings, images, and order -/

/-- A relation from `A` to `B` is a function graph when every input has exactly one output. -/
@[book_ref "co4-def-function"]
def FunctionGraph {A : Type u} {B : Type v} (R : Set (A × B)) : Prop :=
  ∀ a : A, ∃! b : B, (a, b) ∈ R

/-- In Lean a map `A → B` carries its domain and codomain in its type; its graph is the relation below. -/
@[book_ref "co4-def-domain-codomain"]
abbrev Map (A : Type u) (B : Type v) := A → B

/-- The graph of a typed function, as a relation on the domain and codomain. -/
def graph {A : Type u} {B : Type v} (f : A → B) : Set (A × B) := {p | p.2 = f p.1}

/-- Every ordinary typed function has a total, single-valued graph. -/
theorem graph_isFunctionGraph {A : Type u} {B : Type v} (f : A → B) : FunctionGraph (graph f) := by
  intro a
  refine ⟨f a, ?_, ?_⟩
  · rfl
  · intro b hb
    exact hb

/-- The constant rule `a ↦ b₀` defines a map, and the identity rule maps each point to itself. -/
@[book_ref "co4-ex-function-examples"]
def constantMap {A : Type u} {B : Type v} (b₀ : B) : A → B := fun _ => b₀

/-- The identity map on an arbitrary type. -/
@[book_ref "co4-ex-function-examples"]
def identityMap (A : Type u) : A → A := fun a => a

/-- The forward image of `S` consists of outputs of inputs in `S`. -/
@[book_ref "co4-def-image"]
def imageOf {A : Type u} {B : Type v} (f : A → B) (S : Set A) : Set B := f '' S

/-- The preimage of `T` consists of inputs whose values belong to `T`. -/
@[book_ref "co4-def-preimage"]
def preimageOf {A : Type u} {B : Type v} (f : A → B) (T : Set B) : Set A := f ⁻¹' T

/-- Under squaring on the integers, `-1` has no preimage and `4` has the two roots `-2,2`. -/
@[book_ref "co4-ex-image-preimage"]
theorem square_preimage_examples :
    (fun n : ℤ => n ^ 2) ⁻¹' ({-1} : Set ℤ) = ∅ ∧
    (fun n : ℤ => n ^ 2) ⁻¹' ({4} : Set ℤ) = {-2, 2} := by
  constructor
  · ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    constructor
    · intro h
      nlinarith [sq_nonneg n]
    · intro h
      exact False.elim h
  · ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have hn : n = 2 ∨ n = -2 := eq_or_eq_neg_of_sq_eq_sq n 2 (by nlinarith)
      rcases hn with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa using h)
    · rintro (rfl | rfl) <;> norm_num

/-- Images preserve binary unions and take intersections into intersections; preimages preserve both. -/
@[book_ref "co4-prop-image-union-intersection", book_ref "co4-exer-image-preimage"]
theorem image_preimage_union_inter {A : Type u} {B : Type v} (f : A → B)
    (S R : Set A) (T U : Set B) :
    f '' (S ∪ R) = f '' S ∪ f '' R ∧
    f '' (S ∩ R) ⊆ f '' S ∩ f '' R ∧
    f ⁻¹' (T ∪ U) = (f ⁻¹' T) ∪ (f ⁻¹' U) ∧
    f ⁻¹' (T ∩ U) = (f ⁻¹' T) ∩ (f ⁻¹' U) := by
  refine ⟨Set.image_union f S R, ?_, (by rw [Set.preimage_union]), (by rw [Set.preimage_inter])⟩
  intro b hb
  rcases hb with ⟨a, ha, rfl⟩
  exact ⟨⟨a, ha.1, rfl⟩, ⟨a, ha.2, rfl⟩⟩

/-- Indexed image-union and preimage identities, indexed-intersection inclusion, and its injective equality case. -/
@[book_ref "co4-prop-indexed-image-preimage"]
theorem indexed_image_preimage {ι : Type u} {A : Type v} {B : Type w} (f : A → B)
    (S : ι → Set A) (T : ι → Set B) :
    f '' (⋃ i, S i) = ⋃ i, f '' S i ∧
    f ⁻¹' (⋃ i, T i) = ⋃ i, f ⁻¹' T i ∧
    f ⁻¹' (⋂ i, T i) = ⋂ i, f ⁻¹' T i ∧
    f '' (⋂ i, S i) ⊆ ⋂ i, f '' S i := by
  refine ⟨?_, ?_, ?_, Set.image_iInter_subset S f⟩
  · rw [Set.image_iUnion]
  · rw [Set.preimage_iUnion]
  · rw [Set.preimage_iInter]

/-- For a nonempty index type, injectivity also makes the image of an indexed intersection equal the intersection of the images. -/
@[book_ref "co4-prop-indexed-image-preimage"]
theorem indexed_image_iInter_of_injective {ι : Type u} {A : Type v} {B : Type w}
    (f : A → B) (hf : Function.Injective f) (S : ι → Set A) [Nonempty ι] :
    f '' (⋂ i, S i) = ⋂ i, f '' S i := by
  classical
  rcases ‹Nonempty ι› with ⟨i₀⟩
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    apply Set.mem_iInter.mpr
    intro i
    exact ⟨a, Set.mem_iInter.mp ha i, rfl⟩
  · intro hb
    obtain ⟨a₀, ha₀, h₀⟩ := (Set.mem_image f (S i₀) b).mp (Set.mem_iInter.mp hb i₀)
    refine ⟨a₀, Set.mem_iInter.mpr ?_, h₀⟩
    intro i
    obtain ⟨aᵢ, haᵢ, hᵢ⟩ := (Set.mem_image f (S i) b).mp (Set.mem_iInter.mp hb i)
    have hEq : aᵢ = a₀ := hf (hᵢ.trans h₀.symm)
    subst aᵢ
    exact haᵢ

/-- Image inclusion is equivalent to inclusion in the preimage. -/
@[book_ref "co4-prop-image-preimage-inclusion"]
theorem image_subset_iff_subset_preimage {A : Type u} {B : Type v} (f : A → B)
    (S : Set A) (T : Set B) : f '' S ⊆ T ↔ S ⊆ f ⁻¹' T := by
  constructor
  · intro h a ha; exact h ⟨a, ha, rfl⟩
  · intro h b hb
    rcases hb with ⟨a, ha, rfl⟩
    exact h ha

/-- The canonical factorization through the range is a surjection followed by an injection. -/
@[book_ref "co4-thm-range-factorization"]
theorem canonical_range_factorization {A : Type u} {B : Type v} (f : A → B) :
    let e : A → {b : B // b ∈ Set.range f} := fun a => ⟨f a, ⟨a, rfl⟩⟩
    let i : {b : B // b ∈ Set.range f} → B := Subtype.val
    Function.Surjective e ∧ Function.Injective i ∧ i ∘ e = f ∧
      ∀ (C : Type w) (e' : A → C) (m : C → B), Function.Surjective e' →
        Function.Injective m → f = m ∘ e' → ∃! u : C → {b : B // b ∈ Set.range f},
          Function.Bijective u ∧ u ∘ e' = e ∧ i ∘ u = m := by
  dsimp
  let e : A → {b : B // b ∈ Set.range f} := fun a => ⟨f a, ⟨a, rfl⟩⟩
  let i : {b : B // b ∈ Set.range f} → B := Subtype.val
  constructor
  · intro y
    rcases y with ⟨b, a, rfl⟩
    exact ⟨a, rfl⟩
  constructor
  · intro x y h; exact Subtype.ext h
  constructor
  · funext a; rfl
  · intro C e' m he' hm hfactor
    let u : C → {b : B // b ∈ Set.range f} := fun c =>
      ⟨m c, by
        obtain ⟨a, ha⟩ := he' c
        refine ⟨a, ?_⟩
        rw [hfactor, Function.comp_apply, ha]⟩
    have hu_bij : Function.Bijective u := by
      constructor
      · intro c₁ c₂ h
        apply hm
        exact congrArg Subtype.val h
      · intro y
        obtain ⟨a, ha⟩ := y.property
        refine ⟨e' a, ?_⟩
        apply Subtype.ext
        change m (e' a) = y.val
        calc
          m (e' a) = f a := (congrFun hfactor a).symm
          _ = y.val := ha
    have hu_e : u ∘ e' = e := by
      funext a
      apply Subtype.ext
      change m (e' a) = f a
      exact (congrFun hfactor a).symm
    have hi_u : i ∘ u = m := by funext c; rfl
    refine ⟨u, ⟨hu_bij, hu_e, hi_u⟩, ?_⟩
    intro v hv
    funext c
    obtain ⟨a, ha⟩ := he' c
    have hve := congrFun hv.2.1 a
    have hve' : v (e' a) = u (e' a) := by
      calc
        v (e' a) = e a := by simpa only [Function.comp_apply] using hve
        _ = u (e' a) := by
          apply Subtype.ext
          change f a = m (e' a)
          exact congrFun hfactor a
    rw [← ha, hve']

/-- Preimages commute with complements; injectivity also gives the image complement identity relative to the range. -/
@[book_ref "co4-prop-complement-identities"]
theorem complement_image_preimage {A : Type u} {B : Type v} (f : A → B)
    (S : Set A) (T : Set B) :
    f ⁻¹' Tᶜ = (f ⁻¹' T)ᶜ ∧
    (Function.Injective f → f '' Sᶜ = {b | b ∈ Set.range f ∧ b ∉ f '' S}) := by
  constructor
  · ext a; simp
  · intro hf
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, rfl⟩, ?_⟩
      rintro ⟨a', ha', hEq⟩
      have : a' = a := hf hEq
      subst a'
      exact ha ha'
    · rintro ⟨⟨a, rfl⟩, hnot⟩
      refine ⟨a, ?_, rfl⟩
      intro ha
      apply hnot
      exact ⟨a, ha, rfl⟩

/-- Function composition is ordinary composition with the rightmost map applied first. -/
@[book_ref "co4-def-composition"]
abbrev compose {A : Type u} {B : Type v} {C : Type w} (g : B → C) (f : A → B) : A → C := g ∘ f

/-- Images and preimages of a composite are obtained by applying the two operations successively. -/
@[book_ref "co4-prop-composition-images"]
theorem image_preimage_composition {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (S : Set A) (T : Set C) :
    (g ∘ f) '' S = g '' (f '' S) ∧
    (g ∘ f) ⁻¹' T = f ⁻¹' (g ⁻¹' T) := by
  constructor
  · ext c; simp
  · ext a; rfl

/-- The identity function sends every point to itself. -/
@[book_ref "co4-def-identity"]
def idMap (A : Type u) : A → A := fun a => a

/-- Function composition is associative. -/
@[book_ref "co4-thm-comp-assoc"]
theorem comp_assoc {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B) (g : B → C) (h : C → D) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  rfl

/-- The identity maps are left and right units for composition. -/
@[book_ref "co4-thm-comp-id"]
theorem comp_id {A : Type u} {B : Type v} (f : A → B) : f ∘ idMap A = f ∧ idMap B ∘ f = f := by
  constructor <;> rfl

/-- Injectivity means equal outputs have equal inputs. -/
@[book_ref "co4-def-injective"]
def IsInjective {A : Type u} {B : Type v} (f : A → B) : Prop := ∀ ⦃a₁ a₂⦄, f a₁ = f a₂ → a₁ = a₂

/-- Surjectivity means every codomain element is attained. -/
@[book_ref "co4-def-surjective"]
def IsSurjective {A : Type u} {B : Type v} (f : A → B) : Prop := ∀ b, ∃ a, f a = b

/-- Bijectivity means both injectivity and surjectivity, equivalently a unique preimage per codomain point. -/
@[book_ref "co4-def-bijective"]
def IsBijective {A : Type u} {B : Type v} (f : A → B) : Prop := IsInjective f ∧ IsSurjective f

/-- On small types, injectivity and surjectivity can fail independently, while an identity is bijective. -/
@[book_ref "co4-ex-injective-surjective"]
theorem independent_injective_surjective_examples :
    (∃ f : Bool → Fin 3, Function.Injective f ∧ ¬ Function.Surjective f) ∧
    (∃ g : Fin 2 → Unit, Function.Surjective g ∧ ¬ Function.Injective g) ∧
    (∀ A : Type u, Function.Bijective (id : A → A)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(fun b => if b then 1 else 0), ?_, ?_⟩
    · intro a b h; cases a <;> cases b <;> simp_all
    · intro hs
      obtain ⟨b, hb⟩ := hs ⟨2, by decide⟩
      cases b <;> simp at hb
  · refine ⟨(fun _ : Fin 2 => ()), ?_, ?_⟩
    · intro u; exact ⟨0, rfl⟩
    · intro hi
      have hne : (0 : Fin 2) ≠ 1 := by decide
      have hEq : (fun _ : Fin 2 => ()) 0 = (fun _ : Fin 2 => ()) 1 := rfl
      exact hne (hi hEq)
  · intro A
    exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

/-- The subtype of integers that are twice another integer. -/
abbrev EvenInteger := {z : ℤ // ∃ k : ℤ, z = 2 * k}

/-- Doubling on `ℤ` is injective but not onto `ℤ`, and is bijective onto the even integers. -/
@[book_ref "co4-ex-codomain-surjectivity"]
theorem codomain_controls_surjectivity :
    Function.Injective (fun n : ℤ => 2 * n) ∧
    ¬ Function.Surjective (fun n : ℤ => 2 * n) ∧
    Function.Bijective (fun n : ℤ => (⟨2 * n, ⟨n, rfl⟩⟩ : EvenInteger)) := by
  constructor
  · intro a b h; nlinarith [h]
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := hs 1
    have hdvd : (2 : ℤ) ∣ 1 := ⟨n, hn.symm⟩
    norm_num at hdvd
  · constructor
    · intro a b h
      nlinarith [congrArg Subtype.val h]
    · intro y
      obtain ⟨n, hn⟩ := y.property
      exact ⟨n, Subtype.ext hn.symm⟩

/-- Finite pigeonhole: for finite types, larger domain forces a collision, smaller domain misses a value, and equal cardinalities identify injectivity with surjectivity. -/
@[book_ref "co3-lem-pigeonhole"]
theorem finite_pigeonhole {A : Type u} {B : Type v} [Fintype A] [Fintype B] (f : A → B) :
    (Fintype.card B < Fintype.card A → ¬ Function.Injective f) ∧
    (Fintype.card A < Fintype.card B → ¬ Function.Surjective f) ∧
    (Fintype.card A = Fintype.card B → (Function.Injective f ↔ Function.Surjective f)) := by
  constructor
  · intro hcard hinj
    have hle := Fintype.card_le_of_injective f hinj
    omega
  constructor
  · intro hcard hsurj
    have hle := Fintype.card_le_of_surjective f hsurj
    omega
  · intro hcard
    constructor
    · intro hinj
      have hle := Fintype.card_le_of_injective f hinj
      have heq : Fintype.card A = Fintype.card B := hcard
      by_contra hsurj
      have hstrict := Fintype.card_lt_of_injective_not_surjective f hinj hsurj
      omega
    · intro hsurj
      have hle := Fintype.card_le_of_surjective f hsurj
      have heq : Fintype.card B = Fintype.card A := hcard.symm
      have hinj : Function.Injective f := by
        by_contra hb
        have hstrict := Fintype.card_lt_of_surjective_not_injective f hsurj hb
        omega
      exact hinj

/-- The three-point/two-point pigeonhole cases and equal finite cardinalities. -/
@[book_ref "co4-ex-finite-pigeonhole"]
theorem finite_pigeonhole_small_cases :
    (∀ f : Fin 3 → Fin 2, ¬ Function.Injective f) ∧
    (∀ g : Fin 2 → Fin 3, ¬ Function.Surjective g) ∧
    (∀ h : Fin 2 → Fin 2, Function.Injective h ↔ Function.Surjective h) := by
  constructor
  · intro f hf
    have := (finite_pigeonhole f).1 (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3)) hf
    exact this.elim
  constructor
  · intro g hg
    have := (finite_pigeonhole g).2.1 (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3)) hg
    exact this.elim
  · intro h; exact (finite_pigeonhole h).2.2 rfl

/-- The map `n ↦ n / 2` takes both `2k` and `2k+1` to `k`, as in the textbook example. -/
@[book_ref "co4-ex-infinite-pigeonhole"]
theorem nat_halving_even (k : ℕ) : (2 * k) / 2 = k := by simp

/-- Odd inputs `2k+1` also map to `k` under integer division by two. -/
@[book_ref "co4-ex-infinite-pigeonhole"]
theorem nat_halving_odd (k : ℕ) : (2 * k + 1) / 2 = k := by omega
/-- The shift misses zero, while the map `n ↦ n / 2` is a surjective two-to-one map on `ℕ`. -/
@[book_ref "co4-ex-infinite-pigeonhole"]
theorem infinite_pigeonhole_examples :
    Function.Injective (fun n : ℕ => n + 1) ∧ ¬ Function.Surjective (fun n : ℕ => n + 1) ∧
    Function.Surjective (fun n : ℕ => n / 2) ∧ ¬ Function.Injective (fun n : ℕ => n / 2) := by
  constructor
  · intro a b h; exact Nat.add_right_cancel h
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := hs 0
    exact (Nat.succ_ne_zero n) hn
  constructor
  · intro k
    refine ⟨2 * k, ?_⟩
    simp
  · intro hinj
    have hne : (0 : ℕ) ≠ 1 := by decide
    apply hne
    apply hinj
    norm_num

/-- Injective postcomposition and surjective precomposition permit cancellation. -/
@[book_ref "co4-prop-cancellation"]
theorem composition_cancellation {A : Type u} {B : Type v} {C : Type w}
    (f g : A → B) (h : B → C) (k : C → A) :
    (Function.Injective h → h ∘ f = h ∘ g → f = g) ∧
    (Function.Surjective k → f ∘ k = g ∘ k → f = g) := by
  constructor
  · intro hh heq
    funext a
    exact hh (congrFun heq a)
  · intro hk heq
    funext a
    obtain ⟨c, rfl⟩ := hk a
    exact congrFun heq c



/-- The set of all function graphs from `A` to `B`, a subset of the power set of `A × B`. -/
@[book_ref "co4-def-function-space"]
def functionSpaceGraphs (A : Type u) (B : Type v) : Set (Set (A × B)) :=
  {R | FunctionGraph R}

/-- Inclusion of a subset, coordinate projections, and the diagonal map. -/
@[book_ref "co4-def-canonical-maps"]
def inclusion {A : Type u} (S : Set A) : S → A := Subtype.val

/-- First coordinate projection on a product. -/
@[book_ref "co4-def-canonical-maps"]
def firstProjection (B : Type u) (C : Type v) : B × C → B := Prod.fst

/-- Second coordinate projection on a product. -/
@[book_ref "co4-def-canonical-maps"]
def secondProjection (B : Type u) (C : Type v) : B × C → C := Prod.snd

/-- The diagonal map sends `a` to `(a,a)`. -/
@[book_ref "co4-def-canonical-maps"]
def diagonal (A : Type u) : A → A × A := fun a => (a, a)

/-- Maps into a product correspond uniquely to their two coordinate maps. -/
@[book_ref "co4-prop-product-universal"]
theorem product_universal {X : Type u} {B : Type v} {C : Type w} (u : X → B) (v : X → C) :
    ∃! p : X → B × C, firstProjection B C ∘ p = u ∧ secondProjection B C ∘ p = v := by
  refine ⟨fun x => (u x, v x), ?_, ?_⟩
  · constructor <;> funext x <;> rfl
  · intro q hq
    funext x
    apply Prod.ext
    · have h := congrFun hq.1 x; simpa [firstProjection, Function.comp_apply] using h
    · have h := congrFun hq.2 x; simpa [secondProjection, Function.comp_apply] using h

/-- Evaluation sends a function and an input to the value of that function. -/
@[book_ref "co4-def-evaluation"]
def evaluation {A : Type u} {B : Type v} : (A → B) × A → B := fun p => p.1 p.2

/-- Currying and uncurrying are mutually inverse, giving the universal property of a function space. -/
def curry {X : Type u} {A : Type v} {B : Type w} (H : X × A → B) : X → A → B :=
  fun x a => H (x, a)

def uncurry {X : Type u} {A : Type v} {B : Type w} (u : X → A → B) : X × A → B :=
  fun p => u p.1 p.2

/-- The two curry/uncurry assignments are inverse bijections. -/
@[book_ref "co4-prop-function-space-universal"]
theorem curry_uncurry {X : Type u} {A : Type v} {B : Type w} :
    Function.LeftInverse (curry (A := A) (B := B)) (uncurry (X := X) (A := A) (B := B)) ∧
    Function.RightInverse (curry (A := A) (B := B)) (uncurry (X := X) (A := A) (B := B)) := by
  constructor
  · intro u; funext x a; rfl
  · intro H; funext p; rcases p with ⟨x, a⟩; rfl

/-- Currying a two-by-two table stores each row as a function. -/
@[book_ref "co4-ex-currying"]
def twoByTwoTable : Bool × Bool → ℕ := fun p =>
  if p.1 then (if p.2 then 4 else 3) else (if p.2 then 2 else 1)

/-- The curried table has the four prescribed row values. -/
@[book_ref "co4-ex-currying"]
theorem twoByTwoTable_rows :
    curry twoByTwoTable false false = 1 ∧ curry twoByTwoTable false true = 2 ∧
    curry twoByTwoTable true false = 3 ∧ curry twoByTwoTable true true = 4 := by
  norm_num [curry, twoByTwoTable]

/-- Gluing functions on a disjoint cover is inverse to restricting to its two pieces. -/
@[book_ref "co4-prop-function-space-partition"]
noncomputable def partitionEquiv {A : Type u} {B : Type v} (S T : Set A)
    (hcover : ∀ a, a ∈ S ∨ a ∈ T) (hdisj : ∀ a, a ∈ S → a ∈ T → False) :
    (A → B) ≃ (S → B) × (T → B) := by
  classical
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · intro f; exact (fun s => f s.1, fun t => f t.1)
  · intro uv a
    exact if h : a ∈ S then uv.1 ⟨a, h⟩ else uv.2 ⟨a, (hcover a).resolve_left h⟩
  · intro f
    funext a
    by_cases h : a ∈ S
    · simp [h]
    · rcases hcover a with hS | hT
      · exact False.elim (h hS)
      · simp [h]
  · intro uv
    apply Prod.ext
    · funext s
      simp [s.property]
    · funext t
      have htS : (t : A) ∉ S := by intro hS; exact hdisj t hS t.property
      simp [htS]

/-- A left inverse `g` satisfies `g ∘ f = id`; the order of arguments is inverse first, map second. -/
@[book_ref "co4-def-left-inverse"]
def IsLeftInverse {A : Type u} {B : Type v} (g : B → A) (f : A → B) : Prop := g ∘ f = idMap A

/-- A right inverse `g` satisfies `f ∘ g = id`. -/
@[book_ref "co4-def-right-inverse"]
def IsRightInverse {A : Type u} {B : Type v} (g : B → A) (f : A → B) : Prop := f ∘ g = idMap B

/-- An injection has a left inverse exactly when its domain is inhabited or its codomain is empty. -/
@[book_ref "co4-prop-left-inverse-characterization"]
theorem injective_has_left_inverse_iff {A : Type u} {B : Type v} (f : A → B)
    (hf : Function.Injective f) :
    (∃ g : B → A, IsLeftInverse g f) ↔ Nonempty A ∨ IsEmpty B := by
  constructor
  · rintro ⟨g, hg⟩
    by_cases hA : Nonempty A
    · exact Or.inl hA
    · right
      refine ⟨fun b => hA ⟨g b⟩⟩
  · rintro (hA | hB)
    · classical
      let a₀ := Classical.choice hA
      let g : B → A := fun b => if h : ∃ a, f a = b then Classical.choose h else a₀
      refine ⟨g, ?_⟩
      funext a
      dsimp [g]
      have hs : ∃ a', f a' = f a := ⟨a, rfl⟩
      rw [dite_eq_left hs]
      exact hf (Classical.choose_spec hs)
    · refine ⟨(fun b => False.elim (hB.false b)), ?_⟩
      funext a
      exact False.elim (hB.false (f a))

/-- The inverse of a bijection is the inverse equivalence supplied by its bijectivity. -/
@[book_ref "co4-def-inverse"]
noncomputable def inverseFunction {A : Type u} {B : Type v} (f : A → B)
    (hf : Function.Bijective f) : B → A := (Equiv.ofBijective f hf).symm

/-- A bijection is precisely a map with a two-sided inverse. -/
@[book_ref "co4-thm-bijection-inverse"]
theorem bijective_iff_twoSidedInverse {A : Type u} {B : Type v} (f : A → B) :
    Function.Bijective f ↔ ∃ g : B → A, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  · intro hf
    let e := Equiv.ofBijective f hf
    refine ⟨e.symm, ?_, ?_⟩
    · funext a
      change e.symm (e a) = a
      exact e.symm_apply_apply a
    · funext b
      change e (e.symm b) = b
      exact e.apply_symm_apply b
  · rintro ⟨g, hleft, hright⟩
    constructor
    · intro a₁ a₂ h
      have hh := congrArg g h
      have h₁ := congrFun hleft a₁
      have h₂ := congrFun hleft a₂
      simpa [Function.comp_apply] using h₁.symm.trans (hh.trans h₂)
    · intro b
      refine ⟨g b, ?_⟩
      simpa [Function.comp_apply] using congrFun hright b

/-- Two two-sided inverses of one function are equal. -/
@[book_ref "co4-thm-inverse-unique"]
theorem twoSidedInverse_unique {A : Type u} {B : Type v} (f : A → B)
    (g h : B → A) (hg : g ∘ f = id ∧ f ∘ g = id)
    (hh : h ∘ f = id ∧ f ∘ h = id) : g = h := by
  funext b
  calc
    g b = g (f (h b)) := congrArg g (congrFun hh.2 b).symm
    _ = h b := by simpa [Function.comp_apply] using congrFun hg.1 (h b)

/-- Restriction keeps the original values and changes the domain to a subtype. -/
@[book_ref "co4-def-restriction"]
def restriction {A : Type u} {B : Type v} (f : A → B) (S : Set A) : S → B := fun s => f s.1

/-- An extension agrees with the given function on every point of its original subdomain. -/
@[book_ref "co4-def-extension"]
def IsExtension {C : Type u} {B : Type v} (S : Set C) (f : S → B) (g : C → B) : Prop :=
  ∀ s : S, g s.1 = f s

/-- Extension by a fixed value outside the original domain always extends a map into a nonempty codomain. -/
@[book_ref "co4-exer-restriction-extension"]
theorem extension_exists {C : Type u} {B : Type v} (S : Set C) (f : S → B) (hB : Nonempty B) :
    ∃ g : C → B, IsExtension S f g := by
  classical
  let b₀ := Classical.choice hB
  let g : C → B := fun c => if h : c ∈ S then f ⟨c, h⟩ else b₀
  refine ⟨g, ?_⟩
  intro s
  simp [g, s.property]

/-- Restricting to a subset of a subtype keeps exactly the original function values. -/
@[book_ref "co4-exer-restriction-extension"]
theorem nested_restriction_eq {A : Type u} {B : Type v} (f : A → B)
    (S : Set A) (T : Set S) :
    (fun t : T => f t.1.1) = (fun t : T => restriction f S t.1) := by
  rfl

/-- Restriction commutes with composition, and a bijection restricts to a bijection onto the image of the restricted domain. -/
@[book_ref "co4-prop-restriction-laws"]
theorem restriction_laws {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : B → C)
    (S : Set A) (hf : Function.Bijective f) :
    restriction (g ∘ f) S = g ∘ restriction f S ∧
    Function.Bijective (fun s : S => (⟨f s.1, ⟨s.1, s.2, rfl⟩⟩ : {b : B // b ∈ f '' S})) := by
  constructor
  · rfl
  · constructor
    · intro s t h
      apply Subtype.ext
      exact hf.1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨a, ha, hfa⟩ := (Set.mem_image f S y.val).mp y.property
      exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩

/-- The bijective restriction `f_S : S → f[S]`. -/
def restrictionIntoImage {A : Type u} {B : Type v} (f : A → B) (S : Set A) :
    S → {b : B // b ∈ f '' S} := fun s => ⟨f s.1, ⟨s.1, s.2, rfl⟩⟩

/-- The restriction of the inverse map to `f[S]`, with codomain `S`. -/
noncomputable def restrictionInverse {A : Type u} {B : Type v} (f : A → B)
    (hf : Function.Bijective f) (S : Set A) : {b : B // b ∈ f '' S} → S := fun y =>
  ⟨inverseFunction f hf y.1, by
    obtain ⟨a, ha, hfa⟩ := (Set.mem_image f S y.1).mp y.2
    have hInv : f (inverseFunction f hf y.1) = y.1 := by
      change (Equiv.ofBijective f hf) ((Equiv.ofBijective f hf).symm y.1) = y.1
      exact (Equiv.ofBijective f hf).apply_symm_apply y.1
    have hEq : inverseFunction f hf y.1 = a := hf.1 (hInv.trans hfa.symm)
    rw [hEq]
    exact ha⟩

/-- The inverse of `f_S` is exactly the restriction of `f⁻¹` to `f[S]`. -/
@[book_ref "co4-prop-restriction-laws"]
theorem restriction_inverse_law {A : Type u} {B : Type v} (f : A → B)
    (hf : Function.Bijective f) (S : Set A) :
    (∀ s : S, restrictionInverse f hf S (restrictionIntoImage f S s) = s) ∧
    (∀ y : {b : B // b ∈ f '' S}, restrictionIntoImage f S (restrictionInverse f hf S y) = y) := by
  constructor
  · intro s
    apply Subtype.ext
    change inverseFunction f hf (f s.1) = s.1
    simp [inverseFunction]
  · intro y
    apply Subtype.ext
    change (Equiv.ofBijective f hf) ((Equiv.ofBijective f hf).symm y.1) = y.1
    exact (Equiv.ofBijective f hf).apply_symm_apply y.1

/-- Totality and single-valuedness are exactly the two conditions defining a functional relation. -/
def RelationTotal {A : Type u} {B : Type v} (R : Set (A × B)) : Prop := ∀ a, ∃ b, (a, b) ∈ R

def RelationSingleValued {A : Type u} {B : Type v} (R : Set (A × B)) : Prop :=
  ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂

/-- Every function graph is exactly a total single-valued relation, with examples separating the conditions. -/
@[book_ref "co4-exer-functional-relation", book_ref "co4-ex-function-examples"]
theorem functional_relation_conditions_and_examples :
    (∀ {A : Type u} {B : Type v} (R : Set (A × B)),
      FunctionGraph R ↔ RelationTotal R ∧ RelationSingleValued R) ∧
    RelationSingleValued (∅ : Set (Unit × Bool)) ∧ ¬ RelationTotal (∅ : Set (Unit × Bool)) ∧
    RelationTotal (Set.univ : Set (Unit × Bool)) ∧ ¬ RelationSingleValued (Set.univ : Set (Unit × Bool)) := by
  constructor
  · intro A B R
    constructor
    · intro h
      constructor
      · intro a; obtain ⟨b, hb, _⟩ := h a; exact ⟨b, hb⟩
      · intro a b₁ b₂ h₁ h₂
        obtain ⟨b, _, huniq⟩ := h a
        exact (huniq b₁ h₁).trans (huniq b₂ h₂).symm
    · rintro ⟨ht, hs⟩ a
      obtain ⟨b, hb⟩ := ht a
      refine ⟨b, hb, ?_⟩
      intro c hc
      exact (hs a b c hb hc).symm
  constructor
  · intro a b₁ b₂ h₁ h₂
    simp at h₁
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h ()
    simp at hb
  constructor
  · intro a; exact ⟨false, by simp⟩
  · intro h
    have h₁ := h () false true (by simp) (by simp)
    exact Bool.false_ne_true h₁

/-- The square map sends the disjoint singleton inputs `{-1}` and `{1}` to the same output. -/
@[book_ref "co4-exer-image-preimage", book_ref "co4-ex-image-preimage"]
theorem square_image_intersection_strict :
    (fun n : ℤ => n ^ 2) '' (({-1} : Set ℤ) ∩ {1}) = ∅ ∧
    (fun n : ℤ => n ^ 2) '' ({-1} : Set ℤ) ∩ (fun n : ℤ => n ^ 2) '' ({1} : Set ℤ) = {1} := by
  constructor
  · have h : ({-1} : Set ℤ) ∩ {1} = ∅ := by ext n; simp
    rw [h]; simp
  · norm_num [Set.ext_iff]

/-- Injectivity of a composite forces its first factor to be injective; surjectivity forces the last factor to be surjective. -/
theorem composite_injective_surjective_factors {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B) (g : B → C) (h : C → D) :
    (Function.Injective (g ∘ f) → Function.Injective f) ∧
    (Function.Surjective (h ∘ g) → Function.Surjective h) := by
  constructor
  · intro hgf a₁ a₂ heq
    apply hgf
    simpa [Function.comp_apply] using congrArg g heq
  · intro hgh d
    obtain ⟨b, hb⟩ := hgh d
    exact ⟨g b, by simpa [Function.comp_apply] using hb⟩

/-- The two cancellation implications hold, while neither reverse implication does. -/
@[book_ref "co4-exer-composition-cancellation"]
theorem composition_cancellation_exercise {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B) (g : B → C) (h : C → D) :
    ((Function.Injective (g ∘ f) → Function.Injective f) ∧
     (Function.Surjective (h ∘ g) → Function.Surjective h)) ∧
    (∃ f : Bool → Bool, ∃ g : Bool → Unit, Function.Injective f ∧ ¬ Function.Injective (g ∘ f)) ∧
    ∃ g : Fin 1 → Fin 2, ∃ h : Fin 2 → Fin 2, Function.Surjective h ∧ ¬ Function.Surjective (h ∘ g) := by
  constructor
  · exact composite_injective_surjective_factors f g h
  constructor
  · refine ⟨id, (fun _ : Bool => ()), ?_, ?_⟩
    · exact fun _ _ hEq => hEq
    · intro hinj
      have hne : false ≠ true := by decide
      exact hne (hinj rfl)
  · refine ⟨(fun _ : Fin 1 => (0 : Fin 2)), id, ?_, ?_⟩
    · intro b; exact ⟨b, rfl⟩
    · intro hsurj
      obtain ⟨x, hx⟩ := hsurj (1 : Fin 2)
      norm_num at hx

/-- A left inverse implies injectivity, and a right inverse implies surjectivity. -/
@[book_ref "co4-exer-one-sided-inverse"]
theorem one_sided_inverse_implications {A : Type u} {B : Type v} (f : A → B) (g : B → A) :
    (IsLeftInverse g f → Function.Injective f) ∧ (IsRightInverse g f → Function.Surjective f) := by
  constructor
  · intro hg a₁ a₂ h
    have h' := congrArg g h
    have h₁ : g (f a₁) = a₁ := by simpa [Function.comp_apply, idMap] using congrFun hg a₁
    have h₂ : g (f a₂) = a₂ := by simpa [Function.comp_apply, idMap] using congrFun hg a₂
    exact h₁.symm.trans (h'.trans h₂)
  · intro hg b; refine ⟨g b, ?_⟩; simpa [Function.comp_apply, idMap] using congrFun hg b

/-- Explicit retraction and section examples show that one-sided inverses need not be two-sided. -/
@[book_ref "co4-ex-one-sided-inverse"]
theorem one_sided_inverse_examples :
    (∃ i : Bool → Fin 3, ∃ r : Fin 3 → Bool, IsLeftInverse r i ∧ ¬ IsRightInverse r i) ∧
    (∃ f : Fin 3 → Bool, ∃ s : Bool → Fin 3, IsRightInverse s f ∧ ¬ IsLeftInverse s f) := by
  refine ⟨?_, ?_⟩
  · let i : Bool → Fin 3 := fun b => if b then 1 else 0
    let r : Fin 3 → Bool := fun n => n = 1
    refine ⟨i, r, ?_, ?_⟩
    · funext b; cases b <;> simp [i, r, Function.comp_apply, idMap]
    · intro h
      have hv := congrFun h (2 : Fin 3)
      norm_num [IsRightInverse, Function.comp_apply, i, r, idMap] at hv
  · let f : Fin 3 → Bool := fun n => n ≠ 0
    let s : Bool → Fin 3 := fun b => if b then 1 else 0
    refine ⟨f, s, ?_, ?_⟩
    · funext b; cases b <;> simp [f, s, Function.comp_apply, idMap]
    · intro h
      have hv := congrFun h (2 : Fin 3)
      norm_num [IsLeftInverse, Function.comp_apply, f, s, idMap] at hv

/-- For a bijection, the image of a complement is the complement of the image in the full codomain. -/
@[book_ref "co4-exer-bijection-complement"]
theorem bijection_complement_identity {A : Type u} {B : Type v} (f : A → B)
    (hf : Function.Bijective f) (S : Set A) : f '' Sᶜ = (f '' S)ᶜ := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩ hmem
    rcases hmem with ⟨a', ha', hEq⟩
    have heq : a' = a := hf.1 hEq
    subst a'
    exact ha ha'
  · intro hnot
    obtain ⟨a, rfl⟩ := hf.2 b
    refine ⟨a, ?_, rfl⟩
    intro ha
    exact hnot ⟨a, ha, rfl⟩

/-- The assumption of surjectivity matters: an injection into a larger codomain need not fill its complement. -/
@[book_ref "co4-exer-bijection-complement"]
theorem nonSurjective_complement_counterexample :
    let f : Fin 1 → Fin 2 := fun _ => 0;
    ¬ Function.Surjective f ∧ f '' (Set.univ : Set (Fin 1)) ≠ Set.univ := by
  dsimp
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hs 1
    norm_num at hx
  · intro heq
    have hmem : (1 : Fin 2) ∈ (fun _ : Fin 1 => (0 : Fin 2)) '' Set.univ := by rw [heq]; simp
    rcases hmem with ⟨x, _, hx⟩
    norm_num at hx

/-- The product and function-space exponent laws are explicit equivalences. -/
def productFunctionEquiv {A : Type u} {B : Type v} {C : Type w} :
    (A → B × C) ≃ (A → B) × (A → C) where
  toFun f := (fun a => (f a).1, fun a => (f a).2)
  invFun uv := fun a => (uv.1 a, uv.2 a)
  left_inv f := by funext a; exact Prod.ext rfl rfl
  right_inv uv := by apply Prod.ext <;> rfl

def curryingEquiv {A : Type u} {B : Type v} {C : Type w} : (A × B → C) ≃ (A → B → C) where
  toFun := curry
  invFun := uncurry
  left_inv f := by funext p; rcases p with ⟨a, b⟩; rfl
  right_inv f := by funext a b; rfl

/-- The canonical equivalences implementing the two exponential laws. -/
@[book_ref "co4-exer-exponential-laws"]
def exponential_laws {A : Type u} {B : Type v} {C : Type w} :
    ((A → B × C) ≃ (A → B) × (A → C)) × ((A × B → C) ≃ (A → B → C)) :=
  ⟨productFunctionEquiv (A := A) (B := B) (C := C), curryingEquiv (A := A) (B := B) (C := C)⟩

/-- The diagonal and subset inclusion satisfy their canonical projection and restriction laws. -/
@[book_ref "co4-exer-product-universal"]
theorem canonical_maps_exercise {A : Type u} {B : Type v} {C : Type w} (f : A → B)
    (S : Set A) (u : A → B) (v : A → C) :
    firstProjection A A ∘ diagonal A = id ∧ secondProjection A A ∘ diagonal A = id ∧
    f ∘ inclusion S = restriction f S ∧
    ∃! p : A → B × C, firstProjection B C ∘ p = u ∧ secondProjection B C ∘ p = v := by
  refine ⟨?_, ?_, ?_, product_universal u v⟩ <;> rfl

/-- Currying commutes with precomposition in the first input, the second input, and postcomposition in the output. -/
@[book_ref "co4-prop-currying-naturality"]
theorem currying_naturality {A' : Type u} {A : Type v} {B' : Type w} {B : Type z} {C : Type u_1} {D : Type v_1}
    (r : A' → A) (s : B' → B) (t : C → D) (F : A × B → C) :
    curry (fun p : A' × B' => t (F (r p.1, s p.2))) = fun a' b' => t (F (r a', s b')) := by
  rfl

/-- A two-point antichain used to distinguish monotonicity from order reflection. -/
inductive TwoPointAntichain where
  | left | right
  deriving DecidableEq, Repr

instance : PartialOrder TwoPointAntichain where
  le x y := x = y
  le_refl := by intro x; rfl
  le_trans := by intro x y z hxy hyz; exact hxy.trans hyz
  le_antisymm := by intro x y hxy _; exact hxy

/-- Monotonicity preserves every comparison in the domain preorder. -/
@[book_ref "co3-def-monotone"]
def IsMonotone {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (f : P → Q) : Prop :=
  ∀ x y, x ≤ y → f x ≤ f y

/-- Order reflection, order embedding, and order isomorphism for partially ordered sets. -/
@[book_ref "co3-def-order-embedding"]
def IsOrderReflecting {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] (f : P → Q) : Prop :=
  ∀ x y, f x ≤ f y → x ≤ y

/-- An order embedding preserves and reflects the comparison relation. -/
@[book_ref "co3-def-order-embedding"]
def IsOrderEmbedding {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] (f : P → Q) : Prop :=
  ∀ x y, x ≤ y ↔ f x ≤ f y

/-- An order isomorphism is an order embedding whose image is the whole codomain. -/
@[book_ref "co3-def-order-embedding"]
def IsOrderIsomorphism {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] (f : P → Q) : Prop :=
  IsOrderEmbedding f ∧ Function.Surjective f

def antichainToChain : TwoPointAntichain → Fin 2
  | .left => 0
  | .right => 1

def chainToAntichain : Fin 2 → TwoPointAntichain
  | 0 => .left
  | 1 => .right

/-- The inverse from the two-element chain to the two-point antichain is exactly the inverse of the displayed bijection. -/
@[book_ref "co4-ex-monotone-bijection"]
theorem antichain_chain_inverse :
    Function.LeftInverse chainToAntichain antichainToChain ∧
    Function.RightInverse chainToAntichain antichainToChain := by
  constructor
  · intro a; cases a <;> rfl
  · intro n; fin_cases n <;> rfl
/-- This monotone bijection is not order-reflecting, and its inverse is not monotone. -/
@[book_ref "co4-ex-monotone-bijection"]
theorem monotone_bijection_not_order_isomorphism :
    IsMonotone antichainToChain ∧ Function.Bijective antichainToChain ∧
    ¬ IsOrderEmbedding antichainToChain ∧ ¬ IsMonotone chainToAntichain := by
  constructor
  · intro x y h
    change x = y at h
    subst y
    exact le_rfl
  constructor
  · constructor
    · intro x y h; cases x <;> cases y <;> simp [antichainToChain] at h ⊢
    · intro q
      fin_cases q
      · exact ⟨TwoPointAntichain.left, rfl⟩
      · exact ⟨TwoPointAntichain.right, rfl⟩
  constructor
  · intro hemb
    have h01 : antichainToChain TwoPointAntichain.left ≤ antichainToChain TwoPointAntichain.right := by decide
    have h := (hemb TwoPointAntichain.left TwoPointAntichain.right).2 h01
    change TwoPointAntichain.left = TwoPointAntichain.right at h
    cases h
  · intro hmono
    have h := hmono 0 1 (by decide : (0 : Fin 2) ≤ 1)
    have h' : TwoPointAntichain.left ≤ TwoPointAntichain.right := by simpa [chainToAntichain] using h
    change TwoPointAntichain.left = TwoPointAntichain.right at h'
    cases h'

/-- Mutual comparison is the equivalence relation collapsed by the posetal reflection. -/
def MutuallyComparable {P : Type u} [Preorder P] (x y : P) : Prop := x ≤ y ∧ y ≤ x

def mutualComparisonSetoid (P : Type u) [Preorder P] : Setoid P where
  r := MutuallyComparable
  iseqv := {
    refl := by intro x; exact ⟨le_rfl, le_rfl⟩
    symm := by intro x y h; exact ⟨h.2, h.1⟩
    trans := by intro x y z hxy hyz; exact ⟨le_trans hxy.1 hyz.1, le_trans hyz.2 hxy.2⟩
  }

/-- The quotient of a preorder by mutual comparability. -/
def PosetalReflection (P : Type u) [Preorder P] := Quotient (mutualComparisonSetoid P)

/-- The quotient order is defined by comparison of representatives. -/
def reflectionLE {P : Type u} [Preorder P] (x y : PosetalReflection P) : Prop :=
  Quotient.liftOn₂ x y (fun a b => a ≤ b) (by
    intro a a' b b' haa hbb
    apply propext
    constructor
    · intro hab; exact le_trans haa.2 (le_trans hab hbb.1)
    · intro hab; exact le_trans haa.1 (le_trans hab hbb.2))

/-- The induced relation on the quotient is reflexive, transitive, and antisymmetric. -/
@[book_ref "co3-prop-poset-reflection"]
theorem reflectionLE_partialOrder {P : Type u} [Preorder P] :
    (∀ x : PosetalReflection P, reflectionLE x x) ∧
    (∀ x y z : PosetalReflection P, reflectionLE x y → reflectionLE y z → reflectionLE x z) ∧
    (∀ x y : PosetalReflection P, reflectionLE x y → reflectionLE y x → x = y) := by
  constructor
  · intro x
    induction x using Quotient.inductionOn with | _ a => exact le_rfl
  constructor
  · intro x y z hxy hyz
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        induction z using Quotient.inductionOn with
        | _ c => exact le_trans hxy hyz
  · intro x y hxy hyx
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact Quotient.sound ⟨hxy, hyx⟩

instance posetalReflectionPartialOrder {P : Type u} [Preorder P] : PartialOrder (PosetalReflection P) where
  le := reflectionLE
  le_refl := (reflectionLE_partialOrder (P := P)).1
  le_trans := (reflectionLE_partialOrder (P := P)).2.1
  le_antisymm := (reflectionLE_partialOrder (P := P)).2.2

def posetalQuotient {P : Type u} [Preorder P] (x : P) : PosetalReflection P := Quotient.mk _ x

/-- The canonical quotient map preserves and reflects the induced order. -/
@[book_ref "co3-prop-poset-reflection"]
theorem posetalQuotient_order {P : Type u} [Preorder P] (x y : P) :
    reflectionLE (posetalQuotient x) (posetalQuotient y) ↔ x ≤ y := Iff.rfl

/-- A monotone map into a poset is constant on mutual-comparison classes and factors uniquely through the posetal reflection. -/
@[book_ref "co3-prop-poset-reflection", book_ref "co3-exer-preorder-quotient"]
theorem posetalReflection_universal {P : Type u} [Preorder P] {Q : Type v} [PartialOrder Q]
    (f : P → Q) (hf : IsMonotone f) :
    ∃! g : PosetalReflection P → Q, (∀ x, g (posetalQuotient x) = f x) ∧
      IsMonotone g := by
  let g : PosetalReflection P → Q := Quotient.lift f (by
    intro a b hab
    apply le_antisymm
    · exact hf a b hab.1
    · exact hf b a hab.2)
  refine ⟨g, ?_, ?_⟩
  · constructor
    · intro x; rfl
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b => exact hf a b hxy
  · intro g' hg'
    funext q
    induction q using Quotient.inductionOn with
    | _ a => exact hg'.1 a

/-- Monotonicity into a poset makes every mutual-comparison class constant. -/
@[book_ref "co3-prop-poset-reflection", book_ref "co3-exer-preorder-quotient"]
theorem monotone_constant_on_classes {P : Type u} [Preorder P] {Q : Type v} [PartialOrder Q]
    (f : P → Q) (hf : IsMonotone f) :
    ∀ x y, MutuallyComparable x y → f x = f y := by
  intro x y hxy
  exact le_antisymm (hf x y hxy.1) (hf y x hxy.2)

/-- An order embedding is injective, since it reflects inequalities in both directions. -/
theorem orderEmbedding_injective {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : IsOrderEmbedding f) : Function.Injective f := by
  intro x y hxy
  apply le_antisymm
  · exact (hf x y).2 (by rw [hxy])
  · exact (hf y x).2 (by rw [hxy])

end Foundations.FunctionsAndMappings
