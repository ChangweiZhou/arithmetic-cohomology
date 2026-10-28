module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraCorrectionOperator
public import RequestProject.Archimedean.HeatVolterraRangeProjection

/-! The actual corrected counted operator has range in the original
coordinate projection. This is a left-range statement for the genuine
synthesis and analysis maps, with no orthogonality hypothesis. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance correctedRangeIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "J" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "Proj" => complexFibreFrozenChartProjection 𝔛 P A H
local notation "Q" => complexFibreFrozenChartKernelOperator 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray 𝔛 P A H

theorem complexFibreFrozenChartProjection_correction
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    Proj (Correction t u) = Correction t u := by
  rw [complexFibreFrozenVolterraCorrectionArray_eq_convolution 𝔛 P A H ht htτ u]
  exact projected_timeConvolution Proj Q Φ t u
    (fun s _ v => complexFibreFrozenChartProjection_kernel 𝔛 P A H s v)
    (complexFibreFrozenChartResolvent_convolution_integrable 𝔛 P A H ht htτ u)

def complexFibreFrozenCountedProjection : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (U).comp ((Proj).comp V)

theorem complexFibreFrozenCountedProjection_eq_analysis_synthesis :
    complexFibreFrozenCountedProjection 𝔛 P A H =
      ((U).comp J).comp ((R).comp V) := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem complexFibreFrozenCountedProjection_corrected
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (complexFibreFrozenCountedProjection 𝔛 P A H).comp
        (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator =
      (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator := by
  let S := (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator
  have hUV (w : Lp ℂ 2 μ) : U (V w) = w := finiteChartPlaneL2Assemble_slices P.frames w
  have harray := complexFibreFrozenCorrectedArray_eq_counted_comp 𝔛 P A H t ht htτ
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
        complexFibreFrozenChartProjection_correction 𝔛 P A H ht htτ]
    _ = S u := hUV _

end ArithCoh.Archimedean.AtlasPort