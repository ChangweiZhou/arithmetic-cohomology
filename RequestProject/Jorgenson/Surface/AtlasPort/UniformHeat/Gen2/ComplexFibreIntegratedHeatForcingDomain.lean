module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedOriginalDomain
public import RequestProject.Archimedean.HeatPositiveStrongAction
public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatForcingDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! Time-dependent half-power forcing under the actual original heat.
Its graph witness uses the accepted corrected graph and the proved spectral
identification. Original input and derivative estimates give a genuine
Bochner graph integral; no unproved spectral-domain package is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
private theorem integrable_heat_forcing_graph_profile {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 + (Real.sqrt (t-s))⁻¹)*(Real.sqrt s)⁻¹) (Ioo 0 t) := by
  simpa only [add_mul,one_mul] using
    (integrableOn_chartHeatTime_inv_sqrt ht).add (integrableOn_chartHeatTime_inv_sqrt_pair ht)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "CG" => complexFibreFrozenCorrectedOriginalGraph 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

local instance heatForcingGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance heatForcingGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance heatForcingInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance heatForcingDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreIntegratedHeatForcingGraphIntegrand (g : ℝ → X) (t s : ℝ) : G :=
  CG (t-s) (g s)

theorem complexFibreIntegratedHeatForcingGraphIntegrand_input
    (g : ℝ → X) {t s : ℝ} (htτ : t ≤ τ) (hs : s ∈ Ioo 0 t) :
    J (complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t s) =
      Heat (t-s) (g s) := by
  have hts : 0 < t-s := sub_pos.mpr hs.2
  have htsτ : t-s ≤ τ := (sub_le_self t hs.1.le).trans htτ
  rw [complexFibreIntegratedHeatForcingGraphIntegrand,
    complexFibreFrozenCorrectedOriginalGraph_input 𝔛 P A H ED hts htsτ,
    complexFibreFrozenCorrectedOperator_eq_integratedHeat 𝔛 P A H ED hts htsτ]

theorem complexFibreIntegratedHeatForcingGraphIntegrand_integrable
    (g : ℝ → X) {N t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) (htτ : t ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hbound : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ N/Real.sqrt s) :
    IntegrableOn (complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t) (Ioo 0 t) ∧
      IntegrableOn (fun s => D
        (complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t s)) (Ioo 0 t) := by
  let F := complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hm := positiveStrongAction_shift_aestronglyMeasurable Heat
    (fun u _ _ => (complexFibreIntegratedHeatReal_continuous 𝔛 P A H u).continuousAt)
    g t hg
  have hJm : AEStronglyMeasurable (fun s => J (F s)) μ := by
    apply hm.congr
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      (complexFibreIntegratedHeatForcingGraphIntegrand_input 𝔛 P A H ED g htτ hs).symm
  have hFm : AEStronglyMeasurable F μ :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input 𝔛 P A H μ F).mpr hJm
  have hJ : Integrable (fun s => J (F s)) μ := by
    apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul N).mono' hJm
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    change ‖J (complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t s)‖ ≤ _
    rw [complexFibreIntegratedHeatForcingGraphIntegrand_input 𝔛 P A H ED g htτ hs]
    simpa only [div_eq_mul_inv] using
      (complexFibreIntegratedHeatReal_norm_apply_le 𝔛 P A H (t-s) (g s)).trans
        (hbound s hs)
  obtain ⟨B,hB,hder⟩ := exists_complexFibreFrozenCorrectedOriginalDerivative_bound 𝔛 P A H ED
  have hD : Integrable (fun s => D (F s)) μ := by
    apply ((integrable_heat_forcing_graph_profile ht).const_mul (B*N)).mono'
      ((D).continuous.comp_aestronglyMeasurable hFm)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have hts : 0 < t-s := sub_pos.mpr hs.2
    have htsτ : t-s ≤ τ := (sub_le_self t hs.1.le).trans htτ
    change ‖complexFibreFrozenCorrectedOriginalDerivative 𝔛 P A H ED (t-s) (g s)‖ ≤ _
    calc
      _ ≤ B*(1+(Real.sqrt (t-s))⁻¹)*‖g s‖ := hder (t-s) hts htsτ (g s)
      _ ≤ B*(1+(Real.sqrt (t-s))⁻¹)*(N/Real.sqrt s) :=
        mul_le_mul_of_nonneg_left (hbound s hs) (by positivity)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  exact ⟨complexFibreIntegratedGraph_integrable_of_components 𝔛 P A H μ F hFm hJ hD,hD⟩

theorem complexFibreIntegratedHeatForcing_integral_mem_dbarDomain
    (g : ℝ → X) {N t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) (htτ : t ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hbound : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ N/Real.sqrt s) :
    ∃ hv : (∫ s in Ioo 0 t, Heat (t-s) (g s)) ∈ (T).domain,
      T ⟨∫ s in Ioo 0 t, Heat (t-s) (g s),hv⟩ =
        ∫ s in Ioo 0 t, D (complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t s) := by
  let F := complexFibreIntegratedHeatForcingGraphIntegrand 𝔛 P A H ED g t
  have hF := (complexFibreIntegratedHeatForcingGraphIntegrand_integrable
    𝔛 P A H ED g hN ht htτ hg hbound).1
  have he : (∫ s in Ioo 0 t, J (F s)) = ∫ s in Ioo 0 t, Heat (t-s) (g s) := by
    apply integral_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      complexFibreIntegratedHeatForcingGraphIntegrand_input 𝔛 P A H ED g htτ hs
  have h : ∃ hv : (∫ s in Ioo 0 t, J (F s)) ∈ (T).domain,
      T ⟨∫ s in Ioo 0 t, J (F s),hv⟩ = ∫ s in Ioo 0 t, D (F s) :=
    ⟨complexFibreIntegratedGraph_integral_mem_dbarDomain 𝔛 P A H
        (volume.restrict (Ioo 0 t)) F hF,
      complexFibreIntegratedGraph_integral_dbar 𝔛 P A H
        (volume.restrict (Ioo 0 t)) F hF⟩
  simpa only [he] using h

end ArithCoh.Archimedean.AtlasPort.UHG.L