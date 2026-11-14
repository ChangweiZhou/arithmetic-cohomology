module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakAdjoint
public import RequestProject.Archimedean.ChartDbarWeakCore

/-!
# Literal weak localization of the original closed global differential

The existing recovery map into the localized closed graphs gives the weak
chart equation on every genuine global graph vector. The error term is the
bounded extension of the original derivative-of-partition multiplier.
-/

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology Distributions
namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false
variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The actual ith partition derivative error on every completed scalar section. -/
def complexFibreLineL2DbarError (i : P.frames) :
    ComplexFibreLineL2 𝔛 P A H →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.proj i).comp
    ((complexFibreFinitePartitionErrorExtension 𝔛 P).comp
      (complexFibreIntegratedFiniteEquivalence 𝔛 P A H).toContinuousLinearMap)

theorem complexFibreLineL2DbarError_ofSmooth (i : P.frames)
    (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreLineL2DbarError 𝔛 P A H i
      (complexFibreLineL2Embedding 𝔛 P A H s) =
      chartTestL2 (complexFibrePartitionDbarErrorTest 𝔛 P i
        (complexFibreLineEnergySectionEquiv 𝔛 P A H s)) := by
  change complexFibreFinitePartitionErrorExtension 𝔛 P
    (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
      (complexFibreLineL2Embedding 𝔛 P A H s)) i = _
  rw [complexFibreIntegratedFiniteEquivalence_coe,
    complexFibreFinitePartitionErrorExtension_coe]
  rfl

/-- The actual completed global graph satisfies its literal weak local equation. -/
theorem complexFibreIntegratedGlobalGraph_hasWeakDbar (i : P.frames)
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ChartHasWeakDbar
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g) i)
      (complexFibreFormL2FiniteCoordinates 𝔛 P H
        (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g) i +
        complexFibreLineL2DbarError 𝔛 P A H i
          (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)) := by
  apply chartHasWeakDbar_of_closedGraph
  have hc := complexFibreFiniteLocalizedGraph_component_mem 𝔛 P
    (complexFibreIntegratedGlobalGraphRecovery_mem 𝔛 P A H g) i
  change ((complexFibreIntegratedFiniteEquivalence 𝔛 P A H
      (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)).val i,
    (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
      (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g)).val i +
      complexFibreLineL2DbarError 𝔛 P A H i
        (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)) ∈ _ at hc
  rw [complexFibreIntegratedFiniteEquivalence_coordinates,
    complexFibreIntegratedFiniteFormEquivalence_coordinates] at hc
  exact hc

end ArithCoh.Archimedean.AtlasPort