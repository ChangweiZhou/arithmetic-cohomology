module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Archimedean.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Archimedean.HeatVolterraRangeProjection

/-! The actual corrected counted operator has range in the original
coordinate projection. This is a left-range statement for the genuine
synthesis and analysis maps, with no orthogonality hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedRangePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedRangeIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "J" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "Proj" => complexFibreFrozenChartProjection C σ hSmooth L P A H
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H

theorem complexFibreFrozenChartProjection_correction
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    Proj (Correction t u) = Correction t u := by
  rw [complexFibreFrozenVolterraCorrectionArray_eq_convolution C σ hSmooth L P A H ht htτ u]
  exact projected_timeConvolution Proj Q Φ t u
    (fun s _ v => complexFibreFrozenChartProjection_kernel C σ hSmooth L P A H s v)
    (complexFibreFrozenChartResolvent_convolution_integrable C σ hSmooth L P A H ht htτ u)

def complexFibreFrozenCountedProjection : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (U).comp ((Proj).comp V)

theorem complexFibreFrozenCountedProjection_eq_analysis_synthesis :
    complexFibreFrozenCountedProjection C σ hSmooth L P A H =
      ((U).comp J).comp ((R).comp V) := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem complexFibreFrozenCountedProjection_corrected
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (complexFibreFrozenCountedProjection C σ hSmooth L P A H).comp
        (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator =
      (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator := by
  let S := (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator
  have hUV (w : Lp ℂ 2 μ) : U (V w) = w := finiteChartPlaneL2Assemble_slices P.frames w
  have harray := complexFibreFrozenCorrectedArray_eq_counted_comp C σ hSmooth L P A H t ht htτ
  apply ContinuousLinearMap.ext
  intro u
  have hV : V (S u) = Q t (V u) - Correction t (V u) := by
    have h := congrArg (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => T (V u)) harray
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hUV] using h.symm
  change U (Proj (V (S u))) = S u
  calc
    _ = U (V (S u)) := by
      congr 1
      rw [hV, map_sub, complexFibreFrozenChartProjection_kernel,
        complexFibreFrozenChartProjection_correction C σ hSmooth L P A H ht htτ]
    _ = S u := hUV _

end ArithCoh.Archimedean
