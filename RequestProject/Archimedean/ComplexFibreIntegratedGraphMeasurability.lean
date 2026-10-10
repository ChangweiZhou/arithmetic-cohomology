module

public import RequestProject.Archimedean.ComplexFibreIntegratedGraphIntegral
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

The genuine graph is Polish: both original Hilbert carriers are homeomorphic
to their published finite chart carriers, and plane L2 is second countable.
The injective continuous input map J is consequently a measurable embedding.
Thus measurability of a graph-valued family follows from its actual input,
without assuming continuity or measurability of its unbounded derivative. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ENNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance reconstructedGraphMeasurabilityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H

local instance reconstructedChartL2SecondCountable : SecondCountableTopology ChartL2 := by
  change SecondCountableTopology (Lp ℂ 2 (volume : Measure ℂ))
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

local instance reconstructedGraphInputSecondCountable : SecondCountableTopology X :=
  (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H).toHomeomorph.isEmbedding.secondCountableTopology

local instance reconstructedGraphDerivativeSecondCountable : SecondCountableTopology Y :=
  (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).toHomeomorph.isEmbedding.secondCountableTopology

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
        (complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H)
    have hg : AEMeasurable g μ := he.aemeasurable_comp_iff.mp hJ.aemeasurable
    exact hg.aestronglyMeasurable

theorem complexFibreIntegratedGraph_integrable_of_integrable_components
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → G)
    (hJ : Integrable (fun z => J (g z)) μ)
    (hD : Integrable (fun z => D (g z)) μ) : Integrable g μ :=
  complexFibreIntegratedGraph_integrable_of_components C σ hSmooth L P A H μ g
    ((complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H μ g).mpr
      hJ.aestronglyMeasurable) hJ hD

end ArithCoh.Archimedean
