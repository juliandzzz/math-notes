module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.GeodesicsAndCompleteness

open Filter
open scoped Topology

universe u

variable {M : Type u} [MetricSpace M]

/-- The metric space `(M, d)` is complete when every Cauchy sequence in it converges in `M`. -/
@[book_ref "dg-extA-def-metric-completeness"]
def MetricComplete : Prop :=
  ∀ s : ℕ → M, CauchySeq s → ∃ x : M, Tendsto s atTop (𝓝 x)

end DifferentialGeometry.GeodesicsAndCompleteness
