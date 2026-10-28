module

public import RequestProject.Archimedean.FiniteChartPlaneSchurFactorization
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenSchurMatrixCompatibility
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The literal original corrected operator factors through the actual
counted-plane Schur operator. The finite chart product retains its usual
norm, and the original synthesis and analysis maps are unchanged. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance correctedCarrierIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "J" => complexFibreLineL2FiniteCoordinates 𝔛 P A H

theorem complexFibreFrozenChartKernelOperator_counted
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    finiteChartSchurOperator P.frames
      (measureHeatEnvelopeSchurKernel μ
        (ED.envQ) ht ht1) =
      complexFibreFrozenChartKernelOperator 𝔛 P A H t := by
  apply ContinuousLinearMap.ext
  intro u
  funext i
  apply Lp.ext
  exact (finiteChartSchurOperator_ae_eq_integral P.frames _ u i).trans
    (complexFibreFrozenChartKernelOperator_ae_eq_integral 𝔛 P A H t ht ht1 u i).symm

theorem complexFibreFrozenCorrectedArray_eq_counted_comp
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    complexFibreFrozenChartKernelOperator 𝔛 P A H t -
        complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED t =
      (V).comp ((complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).operator.comp U) := by
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED)
  have hdiff :
      (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).operator =
        (measureHeatEnvelopeSchurKernel μ
          (ED.envQ) ht ht1).operator -
        (complexFibreFrozenVolterraCorrectionSchur 𝔛 P A H ED t ht htτ).operator :=
    measureHeatCorrectedSchurKernel_operator μ _ _ _ _ _ _ _
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hdiff, map_sub]
  rw [← finiteChartSchurOperator_counted_factorization,
    ← finiteChartSchurOperator_counted_factorization,
    complexFibreFrozenChartKernelOperator_counted]
  rw [complexFibreFrozenVolterraCorrectionArray, dif_pos ⟨ht,htτ⟩]

def complexFibreFrozenCorrectedOperator (t : ℝ) :
    ComplexFibreLineL2 𝔛 P A H →L[ℂ]
      ComplexFibreLineL2 𝔛 P A H :=
  complexFibreFrozenHeatParametrix 𝔛 P A H t -
    (R).comp ((complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED t).comp J)

theorem complexFibreFrozenCorrectedOperator_eq_counted_comp
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    complexFibreFrozenCorrectedOperator 𝔛 P A H ED t =
      ((R).comp V).comp
        ((complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t ht htτ).operator.comp
          ((U).comp J)) := by
  have hc := complexFibreFrozenCorrectedArray_eq_counted_comp 𝔛 P A H ED t ht htτ
  apply ContinuousLinearMap.ext
  intro f
  have hv := congrArg (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => R (T (J f))) hc
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub] at hv
  rw [complexFibreFrozenChartKernelOperator_coordinates,
    complexFibreFiniteChartSynthesis_coordinates] at hv
  exact hv

end ArithCoh.Archimedean.AtlasPort.UHG