module

public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph
public import RequestProject.Archimedean.HilbertCompactGraphEstimate

/-!
# Closed range of the actual integrated global differential

Apply the compact-graph theorem to the genuine Hilbert graph constructed from
literal smooth dbar. Every analytic hypothesis is supplied by proved geometric
and graph results; no elliptic estimate, kernel dimension, or closed range is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedGlobalClosedRangePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreIntegratedGlobalGraphDerivative_isClosed_range :
    IsClosed (Set.range (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H)) := by
  apply isClosed_range_of_compact_graph_estimate
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphInput_isCompactOperator C σ hSmooth L P A H)
    (C := 1) zero_lt_one
  intro g
  simpa only [one_mul] using complexFibreIntegratedGlobalGraph_norm_le C σ hSmooth L P A H g

theorem complexFibreIntegratedGlobalGraphDerivative_bound_on_orthogonal_ker :
    ∃ c : ℝ, 0 < c ∧ ∀ g ∈
      (LinearMap.ker (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap)ᗮ,
      c * ‖g‖ ≤ ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g‖ := by
  apply exists_pos_bound_on_orthogonal_ker_of_compact_estimate
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphInput_isCompactOperator C σ hSmooth L P A H)
    (C := 1) zero_lt_one
  intro g
  simpa only [one_mul] using complexFibreIntegratedGlobalGraph_norm_le C σ hSmooth L P A H g

end ArithCoh.Archimedean
