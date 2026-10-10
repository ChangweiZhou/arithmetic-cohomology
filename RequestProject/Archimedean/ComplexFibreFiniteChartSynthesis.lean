module

public import RequestProject.Archimedean.ComplexFibrePartitionChartReconstruction

/-! The genuine finite receiving map and its analysis projection. The target
uses the ordinary finite Pi norm. Reconstruction is proved first on original
smooth sections and then on their Hilbert completion; no orthogonality or
identity of the full-array projection is asserted. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteChartSynthesisPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreFiniteChartSynthesis :
    (P.frames → ChartL2) →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  ∑ j : P.frames, (complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)).comp
      (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2)

@[simp] theorem complexFibreFiniteChartSynthesis_apply (u : P.frames → ChartL2) :
    complexFibreFiniteChartSynthesis C σ hSmooth L P A H u =
      ∑ j : P.frames, complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
        (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) (u j) := by
  classical
  simp only [complexFibreFiniteChartSynthesis, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

theorem complexFibreFiniteChartSynthesis_coordinates_coe
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreFiniteChartSynthesis C σ hSmooth L P A H
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreLineL2Embedding C σ hSmooth L P A H f)) =
      complexFibreLineL2Embedding C σ hSmooth L P A H f := by
  classical
  rw [complexFibreLineL2FiniteCoordinates_coe, complexFibreFiniteChartSynthesis_apply]
  let s := complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f
  change (∑ j : P.frames, complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)
      (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j s))) = _
  calc
    _ = ∑ j : P.frames, complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
          (complexFibreGlobalChartTestSection C σ hSmooth L j.val
            (complexFibrePartitionCoefficientTest C σ hSmooth L P j s))) := by
      apply Finset.sum_congr rfl
      intro j _
      exact complexFibreGlobalChartL2Lift_largerCutoff C σ hSmooth L P A H j _
        (complexFibrePartitionCoefficientTest_support_targetCutoff C σ hSmooth L P j s)
    _ = complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
          (∑ j : P.frames, complexFibreGlobalChartTestSection C σ hSmooth L j.val
            (complexFibrePartitionCoefficientTest C σ hSmooth L P j s))) := by
      simp only [map_sum]
    _ = _ := by
      rw [complexFibreGlobalChartTestSection_sum_partition]
      exact congrArg (complexFibreLineL2Embedding C σ hSmooth L P A H)
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm_apply_apply f)

theorem complexFibreFiniteChartSynthesis_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreFiniteChartSynthesis C σ hSmooth L P A H
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) = f := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) = f) f
  · exact isClosed_eq
      ((complexFibreFiniteChartSynthesis C σ hSmooth L P A H).continuous.comp
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).continuous) continuous_id
  · exact complexFibreFiniteChartSynthesis_coordinates_coe C σ hSmooth L P A H

def complexFibreFrozenChartProjection : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).comp
    (complexFibreFiniteChartSynthesis C σ hSmooth L P A H)

theorem complexFibreFrozenChartProjection_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreFrozenChartProjection C σ hSmooth L P A H
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f := by
  change complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
    (complexFibreFiniteChartSynthesis C σ hSmooth L P A H
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f)) = _
  rw [complexFibreFiniteChartSynthesis_coordinates]

theorem complexFibreFrozenChartProjection_idempotent (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection C σ hSmooth L P A H
      (complexFibreFrozenChartProjection C σ hSmooth L P A H u) =
      complexFibreFrozenChartProjection C σ hSmooth L P A H u :=
  complexFibreFrozenChartProjection_coordinates C σ hSmooth L P A H
    (complexFibreFiniteChartSynthesis C σ hSmooth L P A H u)

theorem complexFibreFrozenChartProjection_range :
    Set.range (complexFibreFrozenChartProjection C σ hSmooth L P A H) =
      Set.range (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H) := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨complexFibreFiniteChartSynthesis C σ hSmooth L P A H v, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f,
      complexFibreFrozenChartProjection_coordinates C σ hSmooth L P A H f⟩

end ArithCoh.Archimedean
