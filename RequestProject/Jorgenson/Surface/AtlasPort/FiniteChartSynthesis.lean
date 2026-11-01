module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionChartReconstruction

/-! The genuine finite receiving map and its analysis projection. The target
uses the ordinary finite Pi norm. Reconstruction is proved first on original
smooth sections and then on their Hilbert completion; no orthogonality or
identity of the full-array projection is asserted. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreFiniteChartSynthesis :
    (P.frames → ChartL2) →L[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  ∑ j : P.frames, (complexFibreGlobalChartL2Lift 𝔛 P A H j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j)).comp
      (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2)

@[simp] theorem complexFibreFiniteChartSynthesis_apply (u : P.frames → ChartL2) :
    complexFibreFiniteChartSynthesis 𝔛 P A H u =
      ∑ j : P.frames, complexFibreGlobalChartL2Lift 𝔛 P A H j
        (complexFibrePartitionLargerTargetCutoff 𝔛 P j) (u j) := by
  classical
  simp only [complexFibreFiniteChartSynthesis, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

theorem complexFibreFiniteChartSynthesis_coordinates_coe
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreFiniteChartSynthesis 𝔛 P A H
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreLineL2Embedding 𝔛 P A H f)) =
      complexFibreLineL2Embedding 𝔛 P A H f := by
  classical
  rw [complexFibreLineL2FiniteCoordinates_coe, complexFibreFiniteChartSynthesis_apply]
  let s := complexFibreLineEnergySectionEquiv 𝔛 P A H f
  change (∑ j : P.frames, complexFibreGlobalChartL2Lift 𝔛 P A H j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j)
      (chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P j s))) = _
  calc
    _ = ∑ j : P.frames, complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
          (complexFibreGlobalChartTestSection 𝔛 j.val
            (complexFibrePartitionCoefficientTest 𝔛 P j s))) := by
      apply Finset.sum_congr rfl
      intro j _
      exact complexFibreGlobalChartL2Lift_largerCutoff 𝔛 P A H j _
        (complexFibrePartitionCoefficientTest_support_targetCutoff 𝔛 P j s)
    _ = complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
          (∑ j : P.frames, complexFibreGlobalChartTestSection 𝔛 j.val
            (complexFibrePartitionCoefficientTest 𝔛 P j s))) := by
      simp only [map_sum]
    _ = _ := by
      rw [complexFibreGlobalChartTestSection_sum_partition]
      exact congrArg (complexFibreLineL2Embedding 𝔛 P A H)
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm_apply_apply f)

theorem complexFibreFiniteChartSynthesis_coordinates
    (f : ComplexFibreLineL2 𝔛 P A H) :
    complexFibreFiniteChartSynthesis 𝔛 P A H
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) = f := by
  apply (complexFibreLineL2Embedding_denseRange 𝔛 P A H).induction_on
    (p := fun f => complexFibreFiniteChartSynthesis 𝔛 P A H
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) = f) f
  · exact isClosed_eq
      ((complexFibreFiniteChartSynthesis 𝔛 P A H).continuous.comp
        (complexFibreLineL2FiniteCoordinates 𝔛 P A H).continuous) continuous_id
  · exact complexFibreFiniteChartSynthesis_coordinates_coe 𝔛 P A H

def complexFibreFrozenChartProjection : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreLineL2FiniteCoordinates 𝔛 P A H).comp
    (complexFibreFiniteChartSynthesis 𝔛 P A H)

theorem complexFibreFrozenChartProjection_coordinates
    (f : ComplexFibreLineL2 𝔛 P A H) :
    complexFibreFrozenChartProjection 𝔛 P A H
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H f := by
  change complexFibreLineL2FiniteCoordinates 𝔛 P A H
    (complexFibreFiniteChartSynthesis 𝔛 P A H
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f)) = _
  rw [complexFibreFiniteChartSynthesis_coordinates]

theorem complexFibreFrozenChartProjection_idempotent (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection 𝔛 P A H
      (complexFibreFrozenChartProjection 𝔛 P A H u) =
      complexFibreFrozenChartProjection 𝔛 P A H u :=
  complexFibreFrozenChartProjection_coordinates 𝔛 P A H
    (complexFibreFiniteChartSynthesis 𝔛 P A H u)

theorem complexFibreFrozenChartProjection_range :
    Set.range (complexFibreFrozenChartProjection 𝔛 P A H) =
      Set.range (complexFibreLineL2FiniteCoordinates 𝔛 P A H) := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨complexFibreFiniteChartSynthesis 𝔛 P A H v, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨complexFibreLineL2FiniteCoordinates 𝔛 P A H f,
      complexFibreFrozenChartProjection_coordinates 𝔛 P A H f⟩

end ArithCoh.Archimedean.AtlasPort