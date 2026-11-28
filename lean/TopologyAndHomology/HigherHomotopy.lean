module

public import Mathlib
public meta import WebMeta



@[expose] public section

open scoped unitInterval

namespace TopologyAndHomology.HigherHomotopy

/-- The carrier of the based homotopy object: path components in degree zero, and based cube maps modulo homotopy relative to the boundary in positive degrees. -/
@[book_ref "co4-xa-def-pi-n"]
def homotopyClasses (X : Type*) [TopologicalSpace X] (x : X) (n : ℕ) : Type _ :=
  match n with
  | 0 => ZerothHomotopy X
  | n + 1 => HomotopyGroup.Pi (n + 1) X x

/-- The distinguished path component in degree zero, and the identity class in positive degrees. -/
@[book_ref "co4-xa-def-pi-n"]
noncomputable def homotopyBasepoint {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) :
    homotopyClasses X x n := by
  cases n with
  | zero => exact ZerothHomotopy.mk x
  | succ n =>
      letI : Nonempty (Fin (n + 1)) := ⟨⟨0, Nat.zero_lt_succ n⟩⟩
      exact (1 : HomotopyGroup.Pi (n + 1) X x)

set_option linter.style.haveILetI false in
/-- For `n ≥ 2`, the `n`th homotopy group is abelian by the Eckmann–Hilton argument. -/
@[book_ref "co4-xa-thm-pi-n-abelian"]
theorem piN_is_abelian {X : Type*} [TopologicalSpace X] (x : X) {n : ℕ} (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    ∀ a b : HomotopyGroup.Pi n X x, a * b = b * a := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  intro a b
  exact mul_comm a b

/-- The standard `k`-sphere, as the unit sphere in Euclidean `(k+1)`-space. -/
abbrev Sphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- A map is nullhomotopic when it is homotopic to a constant map. -/
def IsNullHomotopic {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (f : ContinuousMap S X) : Prop :=
  ∃ x : X, ContinuousMap.Homotopic f (ContinuousMap.const S x)

/-- Every map from a sphere of dimension at most `n` is nullhomotopic, and the space is nonempty. -/
@[book_ref "co4-xa-def-weak-equivalence"]
def IsNConnected (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  Nonempty X ∧ ∀ k : ℕ, k ≤ n → ∀ f : ContinuousMap (Sphere k) X, IsNullHomotopic f

/-- The map on path components induced by a continuous map. -/
def piZeroMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {x y} p => by
      apply ZerothHomotopy.sound
      refine ⟨f.comp p.toContinuousMap, ?_, ?_⟩ <;> simp)

def postcomposeGenLoop {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (f : ContinuousMap X Y) (p : GenLoop N X x) : GenLoop N Y (f x) := by
  refine ⟨f.comp p.1, ?_⟩
  intro t ht
  change f (p t) = f x
  exact congrArg f (p.property t ht)

theorem postcomposeGenLoop_respects {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (f : ContinuousMap X Y) (p q : GenLoop N X x) (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (postcomposeGenLoop f p) (postcomposeGenLoop f q) := by
  change p.1.HomotopicRel q.1 (Cube.boundary N) at h
  change (f.comp p.1).HomotopicRel (f.comp q.1) (Cube.boundary N)
  exact h.comp_continuousMap f

/-- The map on `π_n` induced by postcomposition with a based continuous map. -/
def homotopyMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : ContinuousMap X Y) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map (postcomposeGenLoop f) (fun _ _ h => postcomposeGenLoop_respects f _ _ h)

/-- A continuous map is a weak homotopy equivalence when it is bijective on path components and induces group isomorphisms on all positive homotopy groups at every basepoint. -/
@[book_ref "co4-xa-def-weak-equivalence"]
def IsWeakHomotopyEquivalence {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) : Prop :=
  Function.Bijective (piZeroMap f) ∧
    ∀ (x : X) (n : ℕ) (hn : 1 ≤ n),
      letI : Nonempty (Fin n) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
      ∃ e : HomotopyGroup.Pi n X x ≃* HomotopyGroup.Pi n Y (f x),
        (e : HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x)) = homotopyMap n f x

/-- The closed unit `k`-disk, as a subset of Euclidean `k`-space. -/
abbrev ClosedDisk (k : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Homotopy lifting property with respect to a space `Z`, stated by the lifting square and its initial value. -/
def HasHomotopyLiftingProperty {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ (g : ContinuousMap Z E) (H : ContinuousMap (Z × I) B),
    (∀ z, p (g z) = H (z, 0)) →
      ∃ lift : ContinuousMap (Z × I) E,
        (∀ z t, p (lift (z, t)) = H (z, t)) ∧ (∀ z, lift (z, 0) = g z)

/-- A Serre fibration has the homotopy lifting property for every closed disk. -/
@[book_ref "co4-xa-def-fibration"]
def IsSerreFibration {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ k : ℕ, HasHomotopyLiftingProperty p (ClosedDisk k)

/-- The fiber of a map over a point. -/
@[book_ref "co4-xa-def-fibration"]
def fiber {E B : Type*} (p : E → B) (b₀ : B) : Set E := p ⁻¹' {b₀}

end TopologyAndHomology.HigherHomotopy
