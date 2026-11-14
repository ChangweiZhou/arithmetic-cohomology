module

public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothLineMetric
public import RequestProject.Archimedean.ChartMetricEnergy

/-!
# Local L2 graph estimates for the curve's actual line coefficient metric

The open sets are targets of the already constructed complex line-frame
charts. The metric is the genuine smooth positive coefficient metric, and
the differential is the original Wirtinger operator on test coefficients.
Compact-patch comparison and Rellich constants are derived from positivity;
no elliptic or compactness hypothesis is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory Set

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The actual coordinate target, regarded as an open set of the complex plane. -/
def complexFibreLineFrameTarget (i : 𝔛.ι) : Opens ℂ :=
  ⟨(complexFibreLineFrameChart 𝔛 i).target,
    (complexFibreLineFrameChart 𝔛 i).open_target⟩

/-- Literal weighted coefficient energy, using complex-plane volume. -/
def complexFibreLineMetricTestNormSq
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι)
    (f : 𝓓(complexFibreLineFrameTarget 𝔛 i, ℂ)) : ℝ :=
  chartWeightedNormSq (H.weight i) f

theorem complexFibreLineMetricTestNormSq_integrable
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι)
    (f : 𝓓(complexFibreLineFrameTarget 𝔛 i, ℂ)) :
    Integrable (fun z => H.weight i z * ‖f z‖ ^ 2) :=
  integrable_weighted_test_norm_sq (H.smooth i).continuousOn f

/-- The same proved constants compare both the original coefficient and its
actual dbar derivative with the constructed metric on a compact patch. -/
theorem complexFibreLineMetric_localGraph_bounds
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι)
    {T : Set ℂ} (hT : IsCompact T)
    (hsub : T ⊆ (complexFibreLineFrameChart 𝔛 i).target) :
    ∃ c > 0, ∃ A, c ≤ A ∧
      ∀ f : 𝓓(complexFibreLineFrameTarget 𝔛 i, ℂ), tsupport f ⊆ T →
        (c * ‖chartTestL2 f‖ ^ 2 ≤ complexFibreLineMetricTestNormSq 𝔛 H i f ∧
          complexFibreLineMetricTestNormSq 𝔛 H i f ≤ A * ‖chartTestL2 f‖ ^ 2) ∧
        (c * ‖chartTestL2 (chartDbar _ f)‖ ^ 2 ≤
            complexFibreLineMetricTestNormSq 𝔛 H i (chartDbar _ f) ∧
          complexFibreLineMetricTestNormSq 𝔛 H i (chartDbar _ f) ≤
            A * ‖chartTestL2 (chartDbar _ f)‖ ^ 2) :=
  exists_chartWeightedGraph_bounds (H.smooth i).continuousOn (H.positive i) hT hsub

/-- Rellich on an actual line chart, with bounds on the actual weighted
coefficient energies. The lower comparison constant is proved to exist. -/
theorem complexFibreLineMetric_localRellich
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι)
    {T : Set ℂ} (hT : IsCompact T)
    (hsub : T ⊆ (complexFibreLineFrameChart 𝔛 i).target)
    (S : Set (𝓓(complexFibreLineFrameTarget 𝔛 i, ℂ))) {M B : ℝ}
    (hsupport : ∀ f ∈ S, tsupport f ⊆ T)
    (hnorm : ∀ f ∈ S, complexFibreLineMetricTestNormSq 𝔛 H i f ≤ M)
    (henergy : ∀ f ∈ S,
      complexFibreLineMetricTestNormSq 𝔛 H i (chartDbar _ f) ≤ B) :
    IsCompact (closure (chartTestL2 '' S)) :=
  isCompact_closure_chartTestL2_of_weighted (H.smooth i).continuousOn (H.positive i)
    hT hsub S hsupport hnorm henergy

end ArithCoh.Archimedean.AtlasPort