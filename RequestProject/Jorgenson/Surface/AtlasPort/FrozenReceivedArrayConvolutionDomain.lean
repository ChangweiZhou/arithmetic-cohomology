module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrixDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGraphMeasurability
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrixContinuity
public import RequestProject.Archimedean.HeatPositiveStrongAction
public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Archimedean.ChartHeatTimeHalfPowerIntegral

/-! Original-domain membership for the literal Q0*(R Φ u) convolution on every finite chart array input.
The actual graph integrand has an integrable derivative majorant consisting
of s^-1/2 and (t-s)^-1/2 s^-1/2. Graph measurability comes from the original
input, and graph integration gives the domain statement. No identification
with a corrected or spectral heat family is made. Fresh Lean is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

private theorem integrable_received_array_dbar_time_majorant {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) (Ioo 0 t) := by
  simpa only [add_mul, one_mul] using
    (integrableOn_chartHeatTime_inv_sqrt ht).add (integrableOn_chartHeatTime_inv_sqrt_pair ht)

private theorem integral_received_array_dbar_time_majorant {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, (1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) =
      2 * Real.sqrt t + Real.pi := by
  simp only [add_mul, one_mul]
  rw [integral_add (integrableOn_chartHeatTime_inv_sqrt ht)
    (integrableOn_chartHeatTime_inv_sqrt_pair ht),
    integral_chartHeatTime_inv_sqrt ht, integral_chartHeatTime_inv_sqrt_pair ht]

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
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H

local instance receivedArrayConvolutionGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance receivedArrayConvolutionGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance receivedArrayConvolutionInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance receivedArrayConvolutionDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreFrozenReceivedArrayForcingBound : ℝ :=
  ‖complexFibreFiniteChartSynthesis 𝔛 P A H‖ *
    ((Fintype.card P.frames : ℝ) * (2 * complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H))

theorem complexFibreFrozenReceivedArrayForcingBound_nonneg :
    0 ≤ complexFibreFrozenReceivedArrayForcingBound 𝔛 P A H := by
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H
  unfold complexFibreFrozenReceivedArrayForcingBound
  positivity

def complexFibreFrozenReceivedArrayConvolutionGraphIntegrand (t : ℝ) (u : P.frames → ChartL2) (s : ℝ) : G :=
  complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H (t - s) (R (Φ s u))

theorem complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_input
    (t : ℝ) (u : P.frames → ChartL2) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    J (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s) =
      Q₀ (t - s) (R (Φ s u)) :=
  complexFibreFrozenHeatParametrixOriginalGraph_input 𝔛 P A H (sub_pos.mpr hs.2) _

theorem exists_complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_derivative_bound :
    ∃ B > 0, ∀ t (htτ : t ≤ τ) (u : P.frames → ChartL2), ∀ s ∈ Ioo 0 t,
      ‖D (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s)‖ ≤
        (B * complexFibreFrozenReceivedArrayForcingBound 𝔛 P A H * ‖u‖) *
          ((1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound
    𝔛 P A H
  refine ⟨B, hB, ?_⟩
  intro t htτ u s hs
  have hp : 0 ≤ B * (1 + 1 / Real.sqrt (t - s)) := by positivity
  calc
    _ ≤ B * (1 + 1 / Real.sqrt (t - s)) * ‖R (Φ s u)‖ := hb _ (sub_pos.mpr hs.2) _
    _ ≤ B * (1 + 1 / Real.sqrt (t - s)) *
        ((complexFibreFrozenReceivedArrayForcingBound 𝔛 P A H * ‖u‖) * (Real.sqrt s)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (by
          simpa only [complexFibreFrozenReceivedArrayForcingBound, mul_assoc] using
            complexFibreFrozenReceivedArrayResolvent_norm_le 𝔛 P A H u
              hs.1 (hs.2.le.trans htτ)) hp
    _ = _ := by simp only [one_div]; ring

theorem complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u) (Ioo 0 t) ∧
      IntegrableOn (fun s => D
        (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s)) (Ioo 0 t) := by
  let g := complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hm := positiveStrongAction_shift_aestronglyMeasurable Q₀
    (fun v _ hv => complexFibreFrozenHeatParametrix_continuousAt 𝔛 P A H v hv)
    (fun s => R (Φ s u)) t
    (complexFibreFrozenReceivedArrayResolvent_aestronglyMeasurable 𝔛 P A H u t htτ)
  have hJm : AEStronglyMeasurable (fun s => J (g s)) μ := by
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_input 𝔛 P A H t u hs).symm
  have hgm : AEStronglyMeasurable g μ :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input 𝔛 P A H μ g).mpr hJm
  let q := complexFibreFrozenHeatParametrixBound 𝔛 P A H
  have hq : 0 ≤ q := (norm_nonneg (Q₀ 1)).trans
    (complexFibreFrozenHeatParametrix_norm_le 𝔛 P A H 1)
  let N := ‖complexFibreFiniteChartSynthesis 𝔛 P A H‖ *
    ((Fintype.card P.frames : ℝ) * (2 * complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H)) * ‖u‖
  have hF (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖R (Φ s u)‖ ≤ N * (Real.sqrt s)⁻¹ :=
    by simpa only [N, mul_assoc] using
      complexFibreFrozenReceivedArrayResolvent_norm_le 𝔛 P A H u hs.1 (hs.2.le.trans htτ)
  have hJ : Integrable (fun s => J (g s)) μ := by
    apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (q * N)).mono' hJm
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      change ‖J (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s)‖ ≤ _
      rw [complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_input 𝔛 P A H t u hs]
      calc
        _ ≤ ‖Q₀ (t - s)‖ * ‖R (Φ s u)‖ := (Q₀ (t - s)).le_opNorm _
        _ ≤ q * ‖R (Φ s u)‖ := mul_le_mul_of_nonneg_right
          (complexFibreFrozenHeatParametrix_norm_le 𝔛 P A H (t - s)) (norm_nonneg _)
        _ ≤ q * (N * (Real.sqrt s)⁻¹) := mul_le_mul_of_nonneg_left (hF s hs) hq
        _ = _ := by ring
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound 𝔛 P A H
  have hD : Integrable (fun s => D (g s)) μ := by
    apply ((integrable_received_array_dbar_time_majorant ht).const_mul (B * N)).mono'
      ((D).continuous.comp_aestronglyMeasurable hgm)
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      have hp : 0 ≤ B * (1 + 1 / Real.sqrt (t - s)) := by positivity
      calc
        _ ≤ B * (1 + 1 / Real.sqrt (t - s)) * ‖R (Φ s u)‖ := hb (t - s) (sub_pos.mpr hs.2) _
        _ ≤ B * (1 + 1 / Real.sqrt (t - s)) * (N * (Real.sqrt s)⁻¹) :=
          mul_le_mul_of_nonneg_left (hF s hs) hp
        _ = _ := by simp only [one_div]; ring
  exact ⟨complexFibreIntegratedGraph_integrable_of_components 𝔛 P A H μ g hgm hJ hD, hD⟩

theorem complexFibreFrozenReceivedArrayConvolution_input_integral (t : ℝ) (u : P.frames → ChartL2) :
    (∫ s in Ioo 0 t, J (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s)) =
      ∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u)) := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  exact complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_input 𝔛 P A H t u hs

theorem complexFibreFrozenReceivedArrayConvolution_mem_dbarDomain
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    (∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u))) ∈ (T).domain := by
  rw [← complexFibreFrozenReceivedArrayConvolution_input_integral 𝔛 P A H t u]
  exact complexFibreIntegratedGraph_integral_mem_dbarDomain 𝔛 P A H
    (volume.restrict (Ioo 0 t)) _
    (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_integrable 𝔛 P A H ht htτ u).1

theorem complexFibreFrozenReceivedArrayConvolution_dbar
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    T ⟨∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u)),
      complexFibreFrozenReceivedArrayConvolution_mem_dbarDomain 𝔛 P A H ht htτ u⟩ =
      ∫ s in Ioo 0 t, D (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s) := by
  have h := complexFibreIntegratedGraph_integral_dbar 𝔛 P A H
    (volume.restrict (Ioo 0 t)) _
    (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_integrable 𝔛 P A H ht htτ u).1
  simpa only [complexFibreFrozenReceivedArrayConvolution_input_integral 𝔛 P A H t u] using h

theorem exists_complexFibreFrozenReceivedArrayConvolution_derivative_bound :
    ∃ B > 0, ∀ t (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2),
      ‖∫ s in Ioo 0 t, D (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand 𝔛 P A H t u s)‖ ≤
        (B * complexFibreFrozenReceivedArrayForcingBound 𝔛 P A H * ‖u‖) *
          (2 * Real.sqrt t + Real.pi) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_derivative_bound
    𝔛 P A H
  refine ⟨B, hB, ?_⟩
  intro t ht htτ u
  calc
    _ ≤ ∫ s in Ioo 0 t,
        (B * complexFibreFrozenReceivedArrayForcingBound 𝔛 P A H * ‖u‖) *
          ((1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) := by
      apply norm_integral_le_of_norm_le ((integrable_received_array_dbar_time_majorant ht).const_mul _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo (hb t htτ u)
    _ = _ := by rw [integral_const_mul, integral_received_array_dbar_time_majorant ht]

end ArithCoh.Archimedean.AtlasPort