module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DiscreteMathematics.GraphLimitsAndRegularity

open Finset Fintype Finpartition MeasureTheory SimpleGraph SzemerediRegularity

/-!
Finite graph regularity and the basic measurable graphon data for the
graph-limits chapter. The finite regularity and removal results below reuse
Mathlib's formalized Szemerédi regularity and triangle removal arguments.
-/

variable {α : Type*}

/-- Edge density between two vertex sets, viewed as a real number. -/
@[book_ref "p12-gl-def-regularity"]
def edgeDensity (G : SimpleGraph α) [DecidableRel G.Adj] (X Y : Finset α) : ℝ :=
  (G.edgeDensity X Y : ℚ)

/-- A disjoint nonempty pair is `ε`-regular when all sufficiently large
subpairs have density within `ε` of the original density. -/
@[book_ref "p12-gl-def-regularity"]
def IsRegularPair (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ)
    (X Y : Finset α) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
    ∀ A, A ⊆ X → ∀ B, B ⊆ Y →
      (X.card : ℝ) * ε ≤ A.card → (Y.card : ℝ) * ε ≤ B.card →
        |edgeDensity G A B - edgeDensity G X Y| ≤ ε

/-- The ordered pairs of distinct parts of a partition that fail the regular-pair
condition. -/
@[book_ref "p12-gl-def-regularity"]
noncomputable def irregularPairs (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ)
    [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) : Finset (Finset α × Finset α) :=
  by
    classical
    exact P.parts.offDiag.filter fun pair => ¬ IsRegularPair G ε pair.1 pair.2

/-- A partition is `ε`-regular when the total weight of its irregular ordered
pairs is at most `ε |V|²`. -/
@[book_ref "p12-gl-def-regularity"]
def IsRegularPartition (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ)
    [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) : Prop :=
  (∑ pair ∈ irregularPairs G ε P, (pair.1.card : ℝ) * pair.2.card) ≤
    ε * (Fintype.card α : ℝ) ^ 2

/-- The mean-square energy of a vertex partition, including all ordered cells. -/
@[book_ref "p12-gl-def-regularity"]
noncomputable def meanSquareEnergy (G : SimpleGraph α) [DecidableRel G.Adj]
    [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) : ℝ :=
  ∑ X ∈ P.parts, ∑ Y ∈ P.parts,
    (((X.card : ℝ) * Y.card) / (Fintype.card α : ℝ) ^ 2) * (edgeDensity G X Y) ^ 2

/-- Mathlib's strict uniformity criterion implies the non-strict regular-pair
criterion used in the chapter. -/
@[book_ref "p12-gl-def-regularity"]
theorem isRegularPair_of_isUniform {G : SimpleGraph α} [DecidableRel G.Adj]
    {ε : ℝ} {X Y : Finset α} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y) (h : G.IsUniform ε X Y) : IsRegularPair G ε X Y := by
  refine ⟨hX, hY, hXY, ?_⟩
  intro A hA B hB hAcard hBcard
  have h' := h hA hB hAcard hBcard
  simpa [IsRegularPair, edgeDensity] using h'.le

/-- The global energy increment supplied by the finite equipartition
regularity argument in Mathlib. -/
@[book_ref "p12-gl-lem-energy-increment"]
theorem equipartition_energy_increment
    [Fintype α] [DecidableEq α]
    {P : Finpartition (Finset.univ : Finset α)} (hP : P.IsEquipartition)
    (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ)
    (hP₇ : 7 ≤ #P.parts)
    (hPε : 100 ≤ 4 ^ #P.parts * ε ^ 5)
    (hPα : #P.parts * 16 ^ #P.parts ≤ Fintype.card α)
    (hPG : ¬ P.IsUniform G ε) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (P.energy G : ℝ) + ε ^ 5 / 4 ≤
      (SzemerediRegularity.increment hP G ε).energy G := by
  have hαne : Nonempty α := by
    have hparts : 0 < #P.parts := by omega
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hparts
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
    exact ⟨x⟩
  exact @SzemerediRegularity.energy_increment α inferInstance inferInstance P G
    inferInstance ε hαne hP hP₇ hPε hPα hPG hε₀ hε₁

/-- The finite equipartition form of Szemerédi's regularity lemma, with the
explicit Mathlib bound on the number of parts. -/
@[book_ref "p12-gl-thm-regularity"]
theorem szemeredi_regular_partition
    [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ) (m : ℕ)
    (hε : 0 < ε) (hm : m ≤ Fintype.card α) :
    ∃ P : Finpartition (Finset.univ : Finset α),
      P.IsEquipartition ∧ m ≤ #P.parts ∧ #P.parts ≤ SzemerediRegularity.bound ε m ∧
        P.IsUniform G ε :=
  _root_.szemeredi_regularity G hε hm

/-- The triangle counting bound for three pairwise disjoint, uniform, dense
vertex sets. -/
@[book_ref "p12-gl-thm-removal"]
theorem triangle_counting_bound
    [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ)
    (s t u : Finset α)
    (dst : 2 * ε ≤ G.edgeDensity s t) (hst : G.IsUniform ε s t)
    (hstDisj : Disjoint s t)
    (dsu : 2 * ε ≤ G.edgeDensity s u) (hsu : G.IsUniform ε s u)
    (hsuDisj : Disjoint s u)
    (dtu : 2 * ε ≤ G.edgeDensity t u) (htu : G.IsUniform ε t u)
    (htuDisj : Disjoint t u) :
    (1 - 2 * ε) * ε ^ 3 * #s * #t * #u ≤ #(G.cliqueFinset 3) :=
  G.triangle_counting dst hst hstDisj dsu hsu hsuDisj dtu htu htuDisj

/-- The triangle-removal theorem: sufficiently few triangles force a
triangle-free subgraph after deleting few edges. -/
@[book_ref "p12-gl-thm-removal"]
theorem triangle_removal_from_few_triangles
    [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {ε : ℝ}
    (hG : #(G.cliqueFinset 3) < SimpleGraph.triangleRemovalBound ε *
      (Fintype.card α : ℝ) ^ 3) :
    ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
      (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * ((Fintype.card α) ^ 2 : ℕ) ∧
        G'.CliqueFree 3 :=
  G.triangle_removal hG

/-- The unit interval, used as the vertex space of a graphon. -/
@[book_ref "p12-gl-def-graphon"]
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

/-- A graphon represented by a symmetric, measurable, `[0,1]`-valued kernel on
the unit interval. Measurability here is Borel measurability; graphons are
identified up to almost-everywhere equality in the usual measure-theoretic
formulation. -/
@[book_ref "p12-gl-def-graphon"]
structure Graphon where
  kernel : ℝ × ℝ → ℝ
  measurable_kernel : Measurable kernel
  symmetric : ∀ x ∈ UnitInterval, ∀ y ∈ UnitInterval,
    kernel (x, y) = kernel (y, x)
  range_mem : ∀ x ∈ UnitInterval, ∀ y ∈ UnitInterval,
    kernel (x, y) ∈ Set.Icc 0 1

/-- The homomorphism density of a finite graph in a graphon, integrated over
the product Lebesgue measure on the unit cube. Each undirected edge is included
once using the natural order on `Fin k`. -/
@[book_ref "p12-gl-def-graphon"]
noncomputable def homDensity {k : ℕ} (F : SimpleGraph (Fin k)) (W : Graphon) : ℝ := by
  classical
  exact ∫ x : Fin k → ℝ,
    ∏ e ∈ ((Finset.univ : Finset (Fin k × Fin k)).filter
      fun e => e.1 < e.2 ∧ F.Adj e.1 e.2), W.kernel (x e.1, x e.2)
    ∂ Measure.pi (fun _ : Fin k => volume.restrict UnitInterval)

/-- The cut norm of an integrable kernel on the unit square. -/
@[book_ref "p12-gl-def-graphon"]
noncomputable def cutNorm (U : ℝ × ℝ → ℝ) (_hU : Integrable U volume) : ℝ :=
  sSup {r : ℝ | ∃ S T : Set ℝ, MeasurableSet S ∧ MeasurableSet T ∧
    S ⊆ UnitInterval ∧ T ⊆ UnitInterval ∧
      r = |∫ p in Set.prod S T, U p ∂ volume|}

end DiscreteMathematics.GraphLimitsAndRegularity
