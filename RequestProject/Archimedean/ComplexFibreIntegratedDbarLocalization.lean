module

public import RequestProject.Archimedean.ComplexFibreIntegratedWeakAdjoint
public import RequestProject.Archimedean.ChartDbarWeakCore

/-!
# Literal weak localization of the original closed global differential

The existing recovery map into the localized closed graphs gives the weak
chart equation on every genuine global graph vector. The error term is the
bounded extension of the original derivative-of-partition multiplier.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance integratedDbarLocalizationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The actual ith partition derivative error on every completed scalar section. -/
def complexFibreLineL2DbarError (i : P.frames) :
    ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.proj i).comp
    ((complexFibreFinitePartitionErrorExtension C σ hSmooth L P).comp
      (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H).toContinuousLinearMap)

theorem complexFibreLineL2DbarError_ofSmooth (i : P.frames)
    (s : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreLineL2DbarError C σ hSmooth L P A H i
      (complexFibreLineL2Embedding C σ hSmooth L P A H s) =
      chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H s)) := by
  change complexFibreFinitePartitionErrorExtension C σ hSmooth L P
    (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
      (complexFibreLineL2Embedding C σ hSmooth L P A H s)) i = _
  rw [complexFibreIntegratedFiniteEquivalence_coe,
    complexFibreFinitePartitionErrorExtension_coe]
  rfl

/-- The actual completed global graph satisfies its literal weak local equation. -/
theorem complexFibreIntegratedGlobalGraph_hasWeakDbar (i : P.frames)
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) :
    ChartHasWeakDbar
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g) i)
      (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
        (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g) i +
        complexFibreLineL2DbarError C σ hSmooth L P A H i
          (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)) := by
  apply chartHasWeakDbar_of_closedGraph
  have hc := complexFibreFiniteLocalizedGraph_component_mem C σ hSmooth L P
    (complexFibreIntegratedGlobalGraphRecovery_mem C σ hSmooth L P A H g) i
  change ((complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
      (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)).val i,
    (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g)).val i +
      complexFibreLineL2DbarError C σ hSmooth L P A H i
        (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)) ∈ _ at hc
  rw [complexFibreIntegratedFiniteEquivalence_coordinates,
    complexFibreIntegratedFiniteFormEquivalence_coordinates] at hc
  exact hc

end ArithCoh.Archimedean
