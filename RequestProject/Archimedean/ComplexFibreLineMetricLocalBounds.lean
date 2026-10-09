module

public import RequestProject.Archimedean.ComplexFibreSmoothLineMetric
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

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance localMetricBoundsPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual coordinate target, regarded as an open set of the complex plane. -/
def complexFibreLineFrameTarget (i : ComplexFibreLineFrameChartIndex C σ L) : Opens ℂ :=
  ⟨(complexFibreLineFrameChart C σ hSmooth L i).target,
    (complexFibreLineFrameChart C σ hSmooth L i).open_target⟩

/-- Literal weighted coefficient energy, using complex-plane volume. -/
def complexFibreLineMetricTestNormSq
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (f : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) : ℝ :=
  chartWeightedNormSq (H.weight i) f

theorem complexFibreLineMetricTestNormSq_integrable
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (f : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    Integrable (fun z => H.weight i z * ‖f z‖ ^ 2) :=
  integrable_weighted_test_norm_sq (H.smooth i).continuousOn f

/-- The same proved constants compare both the original coefficient and its
actual dbar derivative with the constructed metric on a compact patch. -/
theorem complexFibreLineMetric_localGraph_bounds
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    {T : Set ℂ} (hT : IsCompact T)
    (hsub : T ⊆ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    ∃ c > 0, ∃ A, c ≤ A ∧
      ∀ f : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ), tsupport f ⊆ T →
        (c * ‖chartTestL2 f‖ ^ 2 ≤ complexFibreLineMetricTestNormSq C σ hSmooth L H i f ∧
          complexFibreLineMetricTestNormSq C σ hSmooth L H i f ≤ A * ‖chartTestL2 f‖ ^ 2) ∧
        (c * ‖chartTestL2 (chartDbar _ f)‖ ^ 2 ≤
            complexFibreLineMetricTestNormSq C σ hSmooth L H i (chartDbar _ f) ∧
          complexFibreLineMetricTestNormSq C σ hSmooth L H i (chartDbar _ f) ≤
            A * ‖chartTestL2 (chartDbar _ f)‖ ^ 2) :=
  exists_chartWeightedGraph_bounds (H.smooth i).continuousOn (H.positive i) hT hsub

/-- Rellich on an actual line chart, with bounds on the actual weighted
coefficient energies. The lower comparison constant is proved to exist. -/
theorem complexFibreLineMetric_localRellich
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    {T : Set ℂ} (hT : IsCompact T)
    (hsub : T ⊆ (complexFibreLineFrameChart C σ hSmooth L i).target)
    (S : Set (𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))) {M B : ℝ}
    (hsupport : ∀ f ∈ S, tsupport f ⊆ T)
    (hnorm : ∀ f ∈ S, complexFibreLineMetricTestNormSq C σ hSmooth L H i f ≤ M)
    (henergy : ∀ f ∈ S,
      complexFibreLineMetricTestNormSq C σ hSmooth L H i (chartDbar _ f) ≤ B) :
    IsCompact (closure (chartTestL2 '' S)) :=
  isCompact_closure_chartTestL2_of_weighted (H.smooth i).continuousOn (H.positive i)
    hT hsub S hsupport hnorm henergy

/-- No externally supplied metric is required: use the metric constructed from
the actual finite subordinate partition of the curve's line frames. -/
theorem complexFibre_constructedLineMetric_localRellich (hL : LocallyRankOne L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    {T : Set ℂ} (hT : IsCompact T)
    (hsub : T ⊆ (complexFibreLineFrameChart C σ hSmooth L i).target)
    (S : Set (𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))) {M B : ℝ}
    (hsupport : ∀ f ∈ S, tsupport f ⊆ T)
    (hnorm : ∀ f ∈ S, complexFibreLineMetricTestNormSq C σ hSmooth L
      (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL) i f ≤ M)
    (henergy : ∀ f ∈ S, complexFibreLineMetricTestNormSq C σ hSmooth L
      (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL) i (chartDbar _ f) ≤ B) :
    IsCompact (closure (chartTestL2 '' S)) :=
  complexFibreLineMetric_localRellich C σ hSmooth L
    (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL) i
    hT hsub S hsupport hnorm henergy

end ArithCoh.Archimedean
