module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGraphIntegral
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

The genuine graph is Polish: both original Hilbert carriers are homeomorphic
to their published finite chart carriers, and plane L2 is second countable.
The injective continuous input map J is consequently a measurable embedding.
Thus measurability of a graph-valued family follows from its actual input,
without assuming continuity or measurability of its unbounded derivative. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ENNReal

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H

local instance reconstructedChartL2SecondCountable : SecondCountableTopology ChartL2 := by
  change SecondCountableTopology (Lp ℂ 2 (volume : Measure ℂ))
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

local instance reconstructedGraphInputSecondCountable : SecondCountableTopology X :=
  (complexFibreIntegratedFiniteEquivalence 𝔛 P A H).toHomeomorph.isEmbedding.secondCountableTopology

local instance reconstructedGraphDerivativeSecondCountable : SecondCountableTopology Y :=
  (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H).toHomeomorph.isEmbedding.secondCountableTopology

local instance reconstructedGraphSecondCountable : SecondCountableTopology G := by
  infer_instance

local instance reconstructedGraphPolish : PolishSpace G := by
  infer_instance

theorem complexFibreLineL2_secondCountableTopology : SecondCountableTopology X :=
  inferInstance

theorem complexFibreFormL2_secondCountableTopology : SecondCountableTopology Y :=
  inferInstance

theorem complexFibreIntegratedGlobalGraph_polishSpace : PolishSpace G :=
  inferInstance

theorem complexFibreIntegratedGraph_aestronglyMeasurable_iff_input
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → G) :
    AEStronglyMeasurable g μ ↔ AEStronglyMeasurable (fun z => J (g z)) μ := by
  constructor
  · intro hg
    exact (J).continuous.comp_aestronglyMeasurable hg
  · intro hJ
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    have he : MeasurableEmbedding (J) :=
      (J).continuous.measurableEmbedding
        (complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H)
    have hg : AEMeasurable g μ := he.aemeasurable_comp_iff.mp hJ.aemeasurable
    exact hg.aestronglyMeasurable

theorem complexFibreIntegratedGraph_integrable_of_integrable_components
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → G)
    (hJ : Integrable (fun z => J (g z)) μ)
    (hD : Integrable (fun z => D (g z)) μ) : Integrable g μ :=
  complexFibreIntegratedGraph_integrable_of_components 𝔛 P A H μ g
    ((complexFibreIntegratedGraph_aestronglyMeasurable_iff_input 𝔛 P A H μ g).mpr
      hJ.aestronglyMeasurable) hJ hD

end ArithCoh.Archimedean.AtlasPort