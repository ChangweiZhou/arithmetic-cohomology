module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGlobalGraph
public import RequestProject.Archimedean.HilbertCompactGraphEstimate

/-!
# Closed range of the actual integrated global differential

Apply the compact-graph theorem to the genuine Hilbert graph constructed from
literal smooth dbar. Every analytic hypothesis is supplied by proved geometric
and graph results; no elliptic estimate, kernel dimension, or closed range is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreIntegratedGlobalGraphDerivative_isClosed_range :
    IsClosed (Set.range (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H)) := by
  apply isClosed_range_of_compact_graph_estimate
    (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H)
    (complexFibreIntegratedGlobalGraphInput 𝔛 P A H)
    (complexFibreIntegratedGlobalGraphInput_isCompactOperator 𝔛 P A H)
    (C := 1) zero_lt_one
  intro g
  simpa only [one_mul] using complexFibreIntegratedGlobalGraph_norm_le 𝔛 P A H g

theorem complexFibreIntegratedGlobalGraphDerivative_bound_on_orthogonal_ker :
    ∃ c : ℝ, 0 < c ∧ ∀ g ∈
      (LinearMap.ker (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H).toLinearMap)ᗮ,
      c * ‖g‖ ≤ ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g‖ := by
  apply exists_pos_bound_on_orthogonal_ker_of_compact_estimate
    (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H)
    (complexFibreIntegratedGlobalGraphInput 𝔛 P A H)
    (complexFibreIntegratedGlobalGraphInput_isCompactOperator 𝔛 P A H)
    (C := 1) zero_lt_one
  intro g
  simpa only [one_mul] using complexFibreIntegratedGlobalGraph_norm_le 𝔛 P A H g

end ArithCoh.Archimedean.AtlasPort