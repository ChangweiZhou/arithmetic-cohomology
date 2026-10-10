module

public import RequestProject.Archimedean.ComplexFibreIntegratedDbarOperator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

Bochner integration in the genuine closed graph of the original Dolbeault
operator. Measurability of the graph family and integrability of its two
actual components produce graph integrability. Commuting the bounded J,D
maps with that integral then proves true domain membership and the
derivative formula. No domain membership of the integral is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

private theorem integrable_of_two_component_norms
    {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (j : E → E₁) (d : E → E₂) (hb : ∀ e, ‖e‖ ≤ ‖j e‖ + ‖d e‖)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → E)
    (hgm : AEStronglyMeasurable g μ)
    (hj : Integrable (fun z => j (g z)) μ)
    (hd : Integrable (fun z => d (g z)) μ) : Integrable g μ :=
  (hj.norm.add hd.norm).mono' hgm (Filter.Eventually.of_forall (fun z => hb (g z)))

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance reconstructedGraphIntegralPointTopology :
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

local instance reconstructedGraphIntegralComplex : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)

local instance reconstructedGraphIntegralReal : NormedSpace ℝ G :=
  NormedSpace.restrictScalars ℝ ℂ G

local instance reconstructedGraphIntegralInputReal : NormedSpace ℝ X :=
  NormedSpace.restrictScalars ℝ ℂ X

local instance reconstructedGraphIntegralDerivativeReal : NormedSpace ℝ Y :=
  NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreIntegratedGraph_norm_le_components (g : G) :
    ‖g‖ ≤ ‖J g‖ + ‖D g‖ := by
  simpa only [add_comm] using
    complexFibreIntegratedGlobalGraph_norm_le C σ hSmooth L P A H g

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

theorem complexFibreIntegratedGraph_integrable_of_components
    (g : Z → complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)
    (hgm : AEStronglyMeasurable g μ)
    (hJ : Integrable (fun z => J (g z)) μ)
    (hD : Integrable (fun z => D (g z)) μ) : Integrable g μ := by
  exact integrable_of_two_component_norms (J) (D)
    (complexFibreIntegratedGraph_norm_le_components C σ hSmooth L P A H) μ g hgm hJ hD

theorem complexFibreIntegratedGraph_integral_input
    (g : Z → complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) (hg : Integrable g μ) :
    J (∫ z, g z ∂μ) = ∫ z, J (g z) ∂μ :=
  ((J).integral_comp_comm hg).symm

theorem complexFibreIntegratedGraph_integral_derivative
    (g : Z → complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) (hg : Integrable g μ) :
    D (∫ z, g z ∂μ) = ∫ z, D (g z) ∂μ :=
  ((D).integral_comp_comm hg).symm

theorem complexFibreIntegratedGraph_integral_mem_dbarDomain
    (g : Z → complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) (hg : Integrable g μ) :
    (∫ z, J (g z) ∂μ) ∈ (T).domain := by
  rw [← complexFibreIntegratedGraph_integral_input C σ hSmooth L P A H μ g hg]
  apply LinearPMap.mem_domain_of_mem_graph (f := T)
    (y := D (∫ z, g z ∂μ))
  rw [complexFibreIntegratedDbarOperator_graph]
  exact (∫ z, g z ∂μ).property

theorem complexFibreIntegratedGraph_integral_dbar
    (g : Z → complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) (hg : Integrable g μ) :
    T ⟨∫ z, J (g z) ∂μ,
      complexFibreIntegratedGraph_integral_mem_dbarDomain C σ hSmooth L P A H μ g hg⟩ =
        ∫ z, D (g z) ∂μ := by
  apply (T).mem_graph_snd_inj ((T).mem_graph _) ?_ rfl
  change ((∫ z, J (g z) ∂μ), ∫ z, D (g z) ∂μ) ∈ (T).graph
  rw [← complexFibreIntegratedGraph_integral_input C σ hSmooth L P A H μ g hg,
    ← complexFibreIntegratedGraph_integral_derivative C σ hSmooth L P A H μ g hg,
    complexFibreIntegratedDbarOperator_graph]
  exact (∫ z, g z ∂μ).property

theorem complexFibreIntegratedGraph_integral_domain_of_components
    (g : Z → complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)
    (hgm : AEStronglyMeasurable g μ)
    (hJ : Integrable (fun z => J (g z)) μ)
    (hD : Integrable (fun z => D (g z)) μ) :
    ∃ hv : (∫ z, J (g z) ∂μ) ∈ (T).domain,
      T ⟨∫ z, J (g z) ∂μ, hv⟩ = ∫ z, D (g z) ∂μ := by
  have hg := complexFibreIntegratedGraph_integrable_of_components C σ hSmooth L P A H μ g hgm hJ hD
  exact ⟨complexFibreIntegratedGraph_integral_mem_dbarDomain C σ hSmooth L P A H μ g hg,
    complexFibreIntegratedGraph_integral_dbar C σ hSmooth L P A H μ g hg⟩

end ArithCoh.Archimedean
