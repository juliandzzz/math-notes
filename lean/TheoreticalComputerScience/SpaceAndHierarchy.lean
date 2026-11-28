module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.SpaceAndHierarchy

open scoped BigOperators

/-- A directed configuration graph with exactly `n` vertices. -/
@[book_ref "tcs-u4-def-space"]
structure ConfigurationGraph (n : Nat) where
  edge : Fin n → Fin n → Prop

/-- A path of exactly `k` transitions in a relation. -/
inductive Walk {α : Type} (r : α → α → Prop) : α → α → Nat → Prop where
  | zero (u : α) : Walk r u u 0
  | step {u v w : α} {k : Nat} : Walk r u v k → r v w → Walk r u w (k + 1)

namespace Walk

theorem append {α : Type} {r : α → α → Prop} {u v w : α} {n m : Nat}
    (first : Walk r u v n) (second : Walk r v w m) : Walk r u w (n + m) := by
  induction second generalizing u n with
  | zero => simpa using first
  | step pathBefore edge ih =>
      have joined := ih first
      simpa [Nat.add_assoc] using Walk.step joined edge

theorem splitAdd {α : Type} {r : α → α → Prop} {u v : α} {n m : Nat}
    (path : Walk r u v (n + m)) : ∃ w, Walk r u w n ∧ Walk r w v m := by
  induction m generalizing u v n with
  | zero =>
      refine ⟨v, ?_, Walk.zero (r := r) v⟩
      simpa using path
  | succ m ih =>
      cases path with
      | step pathBefore edge =>
          rcases ih pathBefore with ⟨w, left, right⟩
          exact ⟨w, left, Walk.step right edge⟩

theorem snoc {α : Type} {r : α → α → Prop} {u v w : α} {n : Nat}
    (path : Walk r u v n) (edge : r v w) : Walk r u w (n + 1) :=
  Walk.step path edge

theorem pad {α : Type} {r : α → α → Prop} {u v : α} {n : Nat}
    (path : Walk r u v n) (refl : ∀ x, r x x) : ∀ extra, Walk r u v (n + extra) := by
  intro extra
  induction extra with
  | zero => simpa using path
  | succ extra ih =>
      have extended := Walk.snoc ih (refl v)
      simpa [Nat.add_assoc] using extended

end Walk

/-- The one-step relation augmented with a stationary transition, so exact-length paths encode bounded paths. -/
@[book_ref "tcs-u4-def-space"]
def ConfigurationStep {n : Nat} (G : ConfigurationGraph n) (u v : Fin n) : Prop :=
  G.edge u v ∨ u = v

/-- Reachability in at most `k` genuine transitions, represented by a padded path of length `k`. -/
@[book_ref "tcs-u4-def-space"]
def Reach {n : Nat} (G : ConfigurationGraph n) (u v : Fin n) (k : Nat) : Prop :=
  Walk (ConfigurationStep G) u v k

/-- Existential bounded-length form equivalent to the padded exact-length relation. -/
@[book_ref "tcs-u4-def-space"]
def BoundedReach {n : Nat} (G : ConfigurationGraph n) (u v : Fin n) (k : Nat) : Prop :=
  ∃ length, length ≤ k ∧ Reach G u v length

/-- Stationary transitions convert bounded padded paths to exact-length paths without changing reachability. -/
theorem reach_iff_bounded {n : Nat} (G : ConfigurationGraph n) (u v : Fin n) (k : Nat) :
    Reach G u v k ↔ BoundedReach G u v k := by
  constructor
  · intro h
    exact ⟨k, le_rfl, h⟩
  · rintro ⟨length, hlength, hpath⟩
    have hsum : length + (k - length) = k := by omega
    rw [← hsum]
    exact Walk.pad hpath (fun x => Or.inr rfl) _

theorem reach_succ_iff {n : Nat} (G : ConfigurationGraph n) (s v : Fin n) (k : Nat) :
    Reach G s v (k + 1) ↔ ∃ u, Reach G s u k ∧ ConfigurationStep G u v := by
  change Walk (ConfigurationStep G) s v (k + 1) ↔
    ∃ u, Walk (ConfigurationStep G) s u k ∧ ConfigurationStep G u v
  constructor
  · intro h
    cases h with
    | step pathBefore edge => exact ⟨_, pathBefore, edge⟩
  · rintro ⟨u, pathBefore, edge⟩
    exact Walk.step pathBefore edge

/-- The midpoint recurrence for exact padded reachability; exact-length padded paths are equivalent to paths of length at most the bound. -/
@[book_ref "tcs-u4-thm-savitch"]
theorem savitch_midpoint {n : Nat} (G : ConfigurationGraph n) (u v : Fin n) (i : Nat) :
    Reach G u v (2 ^ (i + 1)) ↔ ∃ w, Reach G u w (2 ^ i) ∧ Reach G w v (2 ^ i) := by
  have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by simp [pow_succ, Nat.mul_two]
  change Walk (ConfigurationStep G) u v (2 ^ (i + 1)) ↔
    ∃ w, Walk (ConfigurationStep G) u w (2 ^ i) ∧ Walk (ConfigurationStep G) w v (2 ^ i)
  rw [hpow]
  constructor
  · exact Walk.splitAdd
  · rintro ⟨w, left, right⟩
    exact Walk.append left right

theorem relaxWalk {n : Nat} {G : ConfigurationGraph n} {u v : Fin n} {k : Nat}
    (h : Walk G.edge u v k) : Walk (ConfigurationStep G) u v k := by
  induction h with
  | zero => exact Walk.zero (r := ConfigurationStep G) _
  | step pathBefore edge ih => exact Walk.step ih (Or.inl edge)

/-- A genuine path of length at most the vertex bound yields the usual power-of-two reachability certificate. -/
@[book_ref "tcs-u4-thm-savitch"]
theorem savitch_power_complete {n : Nat} (G : ConfigurationGraph n) (u v : Fin n) (k : Nat)
    (path : ∃ length, length ≤ n ∧ Walk G.edge u v length) (bound : n ≤ 2 ^ k) :
    Reach G u v (2 ^ k) := by
  rcases path with ⟨length, hlength, witness⟩
  have hrelaxed : Walk (ConfigurationStep G) u v length := relaxWalk witness
  have hle : length ≤ 2 ^ k := Nat.le_trans hlength bound
  have hsum : length + (2 ^ k - length) = 2 ^ k := by omega
  rw [← hsum]
  exact Walk.pad hrelaxed (fun x => Or.inr rfl) _

/-- Work cells touched by a computation with one new cell per step are bounded by elapsed time. -/
@[book_ref "tcs-u4-prop-time-space"]
theorem timeBoundsSpace (cells : Nat → Nat) (initial : cells 0 = 0)
    (oneNewCellPerStep : ∀ t, cells (t + 1) ≤ cells t + 1) (t : Nat) : cells t ≤ t := by
  induction t with
  | zero => simp [initial]
  | succ t ih =>
      have h := oneNewCellPerStep t
      omega

/-- The finite set of configurations reachable from `s` within `k` steps. -/
@[book_ref "tcs-u4-thm-immerman-szelepcsenyi"]
noncomputable def reachableSet {n : Nat} (G : ConfigurationGraph n) (s : Fin n) (k : Nat) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => Reach G s v k

/-- Exact finite inductive count of configurations in the bounded reachability set. -/
@[book_ref "tcs-u4-thm-immerman-szelepcsenyi"]
noncomputable def reachableCount {n : Nat} (G : ConfigurationGraph n) (s : Fin n) (k : Nat) : Nat :=
  (reachableSet G s k).card

/-- The next reachable layer is certified by checking every counted predecessor. -/
@[book_ref "tcs-u4-thm-immerman-szelepcsenyi"]
theorem nonreach_iff_no_counted_predecessor {n : Nat} (G : ConfigurationGraph n) (s v : Fin n) (k : Nat) :
    v ∉ reachableSet G s (k + 1) ↔
      ∀ u, u ∈ reachableSet G s k → ¬ ConfigurationStep G u v := by
  classical
  constructor
  · intro hv u hu hedge
    have huReach : Reach G s u k := by simpa [reachableSet] using hu
    have hvReach : Reach G s v (k + 1) := (reach_succ_iff G s v k).2 ⟨u, huReach, hedge⟩
    have hvMem : v ∈ reachableSet G s (k + 1) := by simp [reachableSet, hvReach]
    exact hv hvMem
  · intro hnot hv
    have hvReach : Reach G s v (k + 1) := by simpa [reachableSet] using hv
    rcases (reach_succ_iff G s v k).1 hvReach with ⟨u, huReach, hedge⟩
    have huMem : u ∈ reachableSet G s k := by simp [reachableSet, huReach]
    exact hnot u huMem hedge

/-- Truth evaluation for one Boolean quantifier; `existsQuantifier` selects ∃ rather than ∀. -/
@[book_ref "tcs-u4-thm-tqbf"]
def evaluateBooleanQuantifier (existsQuantifier : Bool) (f : Bool → Bool) : Bool :=
  if existsQuantifier then f false || f true else f false && f true

/-- Formula obtained by reusing one recursive reachability predicate at the two midpoint cases. -/
def midpointReuseFormula {α : Type} (P : α → α → Prop) (u v : α) : Prop :=
  ∃ w, ∀ u' v', ((u' = u ∧ v' = w) ∨ (u' = w ∧ v' = v)) → P u' v'

/-- The universal midpoint-reuse formula is equivalent to requiring both recursive subproblems. -/
@[book_ref "tcs-u4-thm-tqbf"]
theorem midpointReuse_iff {α : Type} (P : α → α → Prop) (u v : α) :
    midpointReuseFormula P u v ↔ ∃ w, P u w ∧ P w v := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w, h u w (Or.inl ⟨rfl, rfl⟩), h w v (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨w, huw, hwv⟩
    refine ⟨w, ?_⟩
    intro u' v' hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huw
    · exact hwv

/-- An abstract indexed family of existential-alternation language classes. -/
@[book_ref "tcs-u4-def-ph"]
def SigmaLevel (α : Type) := Nat → Set (α → Prop)

/-- An abstract indexed family of universal-alternation language classes. -/
@[book_ref "tcs-u4-def-ph"]
def PiLevel (α : Type) := Nat → Set (α → Prop)

/-- Polynomial-hierarchy union for an abstract family of alternation levels. -/
@[book_ref "tcs-u4-def-ph"]
def PolynomialHierarchy (α : Type) (sigma : SigmaLevel α) : Set (α → Prop) :=
  {L | ∃ k, L ∈ sigma k}

/-- Existential projection of a class of predicates over pairs. -/
def ExistsProjection {α β : Type} (C : Set ((α × β) → Prop)) : Set (α → Prop) :=
  {L | ∃ R ∈ C, ∀ x, L x ↔ ∃ y, R (x, y)}

/-- One-step collapse of alternating classes under successor and existential-closure laws. -/
@[book_ref "tcs-u4-prop-ph-collapse"]
theorem ph_collapse_step {α β : Type} (k : Nat)
    (Sigma : ∀ {γ : Type}, SigmaLevel γ)
    (Pi : ∀ {γ : Type}, PiLevel γ)
    (sameLevel : Sigma (γ := α × β) k = Pi (γ := α × β) k)
    (successor : Sigma (γ := α) (k + 1) = ExistsProjection (Pi (γ := α × β) k))
    (existsClosed : ExistsProjection (Sigma (γ := α × β) k) = Sigma (γ := α) k) :
    Sigma (γ := α) (k + 1) = Sigma (γ := α) k := by
  calc
    Sigma (γ := α) (k + 1) = ExistsProjection (Pi (γ := α × β) k) := successor
    _ = ExistsProjection (Sigma (γ := α × β) k) := by rw [sameLevel]
    _ = Sigma (γ := α) k := existsClosed

/-- Number of accepting witnesses for a finite verifier, the finite counting core of #P. -/
@[book_ref "tcs-u4-def-sharpp"]
noncomputable def witnessCount {Input Witness : Type} [Fintype Witness]
    (verify : Input → Witness → Bool) (x : Input) : Nat :=
  Fintype.card {w : Witness // verify x w = true}

/-- A finite witness-count function is represented by counting the verifier's accepting witnesses. -/
@[book_ref "tcs-u4-def-sharpp"]
def HasWitnessCount {Input Witness : Type} [Fintype Witness] (f : Input → Nat)
    (verify : Input → Witness → Bool) : Prop := ∀ x, f x = witnessCount verify x

/-- The permanent of a square matrix, with no permutation signs. -/
@[book_ref "tcs-u4-exer-perm-mod2"]
def permanent {R : Type} [CommSemiring R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i

/-- In characteristic two, the determinant and permanent coincide. -/
@[book_ref "tcs-u4-exer-perm-mod2"]
theorem permanent_eq_det_mod_two {n : Nat} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    permanent A = Matrix.det A := by
  classical
  unfold permanent
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hsign : Equiv.Perm.sign σ • (∏ i, A (σ i) i) = ∏ i, A (σ i) i := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · rw [h]
      norm_num
  exact hsign.symm

end TheoreticalComputerScience.SpaceAndHierarchy
