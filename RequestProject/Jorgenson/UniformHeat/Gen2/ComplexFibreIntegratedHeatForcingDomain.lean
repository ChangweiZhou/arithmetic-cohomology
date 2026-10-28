module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Archimedean.HeatPositiveStrongAction
public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatForcingDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! Time-dependent half-power forcing under the actual original heat.
Its graph witness uses the accepted corrected graph and the proved spectral
identification. Original input and derivative estimates give a genuine
Bochner graph integral; no unproved spectral-domain package is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean.UHG.L

private theorem integrable_heat_forcing_graph_profile {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 + (Real.sqrt (t-s))⁻¹)*(Real.sqrt s)⁻¹) (Ioo 0 t) := by
  simpa only [add_mul,one_mul] using
    (integrableOn_chartHeatTime_inv_sqrt ht).add (integrableOn_chartHeatTime_inv_sqrt_pair ht)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance heatForcingDomainPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "CG" => complexFibreFrozenCorrectedOriginalGraph C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

local instance heatForcingGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance heatForcingGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance heatForcingInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance heatForcingDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreIntegratedHeatForcingGraphIntegrand (g : ℝ → X) (t s : ℝ) : G :=
  CG (t-s) (g s)

theorem complexFibreIntegratedHeatForcingGraphIntegrand_input
    (g : ℝ → X) {t s : ℝ} (htτ : t ≤ τ) (hs : s ∈ Ioo 0 t) :
    J (complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t s) =
      Heat (t-s) (g s) := by
  have hts : 0 < t-s := sub_pos.mpr hs.2
  have htsτ : t-s ≤ τ := (sub_le_self t hs.1.le).trans htτ
  rw [complexFibreIntegratedHeatForcingGraphIntegrand,
    complexFibreFrozenCorrectedOriginalGraph_input C σ hSmooth L P A H ED hts htsτ,
    complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H ED hts htsτ]

theorem complexFibreIntegratedHeatForcingGraphIntegrand_integrable
    (g : ℝ → X) {N t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) (htτ : t ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hbound : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ N/Real.sqrt s) :
    IntegrableOn (complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t) (Ioo 0 t) ∧
      IntegrableOn (fun s => D
        (complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t s)) (Ioo 0 t) := by
  let F := complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hm := positiveStrongAction_shift_aestronglyMeasurable Heat
    (fun u _ _ => (complexFibreIntegratedHeatReal_continuous C σ hSmooth L P A H u).continuousAt)
    g t hg
  have hJm : AEStronglyMeasurable (fun s => J (F s)) μ := by
    apply hm.congr
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      (complexFibreIntegratedHeatForcingGraphIntegrand_input C σ hSmooth L P A H ED g htτ hs).symm
  have hFm : AEStronglyMeasurable F μ :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H μ F).mpr hJm
  have hJ : Integrable (fun s => J (F s)) μ := by
    apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul N).mono' hJm
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    change ‖J (complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t s)‖ ≤ _
    rw [complexFibreIntegratedHeatForcingGraphIntegrand_input C σ hSmooth L P A H ED g htτ hs]
    simpa only [div_eq_mul_inv] using
      (complexFibreIntegratedHeatReal_norm_apply_le C σ hSmooth L P A H (t-s) (g s)).trans
        (hbound s hs)
  obtain ⟨B,hB,hder⟩ := exists_complexFibreFrozenCorrectedOriginalDerivative_bound C σ hSmooth L P A H ED
  have hD : Integrable (fun s => D (F s)) μ := by
    apply ((integrable_heat_forcing_graph_profile ht).const_mul (B*N)).mono'
      ((D).continuous.comp_aestronglyMeasurable hFm)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have hts : 0 < t-s := sub_pos.mpr hs.2
    have htsτ : t-s ≤ τ := (sub_le_self t hs.1.le).trans htτ
    change ‖complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED (t-s) (g s)‖ ≤ _
    calc
      _ ≤ B*(1+(Real.sqrt (t-s))⁻¹)*‖g s‖ := hder (t-s) hts htsτ (g s)
      _ ≤ B*(1+(Real.sqrt (t-s))⁻¹)*(N/Real.sqrt s) :=
        mul_le_mul_of_nonneg_left (hbound s hs) (by positivity)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  exact ⟨complexFibreIntegratedGraph_integrable_of_components C σ hSmooth L P A H μ F hFm hJ hD,hD⟩

theorem complexFibreIntegratedHeatForcing_integral_mem_dbarDomain
    (g : ℝ → X) {N t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) (htτ : t ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hbound : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ N/Real.sqrt s) :
    ∃ hv : (∫ s in Ioo 0 t, Heat (t-s) (g s)) ∈ (T).domain,
      T ⟨∫ s in Ioo 0 t, Heat (t-s) (g s),hv⟩ =
        ∫ s in Ioo 0 t, D (complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t s) := by
  let F := complexFibreIntegratedHeatForcingGraphIntegrand C σ hSmooth L P A H ED g t
  have hF := (complexFibreIntegratedHeatForcingGraphIntegrand_integrable
    C σ hSmooth L P A H ED g hN ht htτ hg hbound).1
  have he : (∫ s in Ioo 0 t, J (F s)) = ∫ s in Ioo 0 t, Heat (t-s) (g s) := by
    apply integral_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      complexFibreIntegratedHeatForcingGraphIntegrand_input C σ hSmooth L P A H ED g htτ hs
  have h : ∃ hv : (∫ s in Ioo 0 t, J (F s)) ∈ (T).domain,
      T ⟨∫ s in Ioo 0 t, J (F s),hv⟩ = ∫ s in Ioo 0 t, D (F s) :=
    ⟨complexFibreIntegratedGraph_integral_mem_dbarDomain C σ hSmooth L P A H
        (volume.restrict (Ioo 0 t)) F hF,
      complexFibreIntegratedGraph_integral_dbar C σ hSmooth L P A H
        (volume.restrict (Ioo 0 t)) F hF⟩
  simpa only [he] using h

end ArithCoh.Archimedean.UHG.L