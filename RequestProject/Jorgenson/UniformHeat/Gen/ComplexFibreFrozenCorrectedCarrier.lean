module

public import RequestProject.Archimedean.FiniteChartPlaneSchurFactorization
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Archimedean.ComplexFibreFrozenSchurMatrixCompatibility
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The literal original corrected operator factors through the actual
counted-plane Schur operator. The finite chart product retains its usual
norm, and the original synthesis and analysis maps are unchanged. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedCarrierPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance correctedCarrierIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "J" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H

theorem complexFibreFrozenChartKernelOperator_counted
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    finiteChartSchurOperator P.frames
      (measureHeatEnvelopeSchurKernel μ
        (ED.envQ) ht ht1) =
      complexFibreFrozenChartKernelOperator C σ hSmooth L P A H t := by
  apply ContinuousLinearMap.ext
  intro u
  funext i
  apply Lp.ext
  exact (finiteChartSchurOperator_ae_eq_integral P.frames _ u i).trans
    (complexFibreFrozenChartKernelOperator_ae_eq_integral C σ hSmooth L P A H t ht ht1 u i).symm

theorem complexFibreFrozenCorrectedArray_eq_counted_comp
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    complexFibreFrozenChartKernelOperator C σ hSmooth L P A H t -
        complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED t =
      (V).comp ((complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).operator.comp U) := by
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
  have hdiff :
      (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).operator =
        (measureHeatEnvelopeSchurKernel μ
          (ED.envQ) ht ht1).operator -
        (complexFibreFrozenVolterraCorrectionSchur C σ hSmooth L P A H ED t ht htτ).operator :=
    measureHeatCorrectedSchurKernel_operator μ _ _ _ _ _ _ _
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hdiff, map_sub]
  rw [← finiteChartSchurOperator_counted_factorization,
    ← finiteChartSchurOperator_counted_factorization,
    complexFibreFrozenChartKernelOperator_counted]
  rw [complexFibreFrozenVolterraCorrectionArray, dif_pos ⟨ht,htτ⟩]

def complexFibreFrozenCorrectedOperator (t : ℝ) :
    ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ]
      ComplexFibreLineL2 C σ hSmooth L P A H :=
  complexFibreFrozenHeatParametrix C σ hSmooth L P A H t -
    (R).comp ((complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED t).comp J)

theorem complexFibreFrozenCorrectedOperator_eq_counted_comp
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED t =
      ((R).comp V).comp
        ((complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).operator.comp
          ((U).comp J)) := by
  have hc := complexFibreFrozenCorrectedArray_eq_counted_comp C σ hSmooth L P A H ED t ht htτ
  apply ContinuousLinearMap.ext
  intro f
  have hv := congrArg (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => R (T (J f))) hc
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub] at hv
  rw [complexFibreFrozenChartKernelOperator_coordinates,
    complexFibreFiniteChartSynthesis_coordinates] at hv
  exact hv

end ArithCoh.Archimedean.UHG