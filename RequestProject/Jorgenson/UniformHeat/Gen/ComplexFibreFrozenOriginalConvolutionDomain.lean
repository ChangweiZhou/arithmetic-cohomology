module

public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrixDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Archimedean.ComplexFibreIntegratedGraphMeasurability
public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrixContinuity
public import RequestProject.Archimedean.HeatPositiveStrongAction
public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Archimedean.ChartHeatTimeHalfPowerIntegral
public import RequestProject.Archimedean.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity

/-! Original-domain membership for the literal Q0*(R Φ C) convolution.
The actual graph integrand has an integrable derivative majorant consisting
of s^-1/2 and (t-s)^-1/2 s^-1/2. Graph measurability comes from the original
input, and graph integration gives the domain statement. No identification
with a corrected or spectral heat family is made. Fresh Lean is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG

private theorem integrable_original_dbar_time_majorant {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) (Ioo 0 t) := by
  simpa only [add_mul, one_mul] using
    (integrableOn_chartHeatTime_inv_sqrt ht).add (integrableOn_chartHeatTime_inv_sqrt_pair ht)

private theorem integral_original_dbar_time_majorant {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, (1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) =
      2 * Real.sqrt t + Real.pi := by
  simp only [add_mul, one_mul]
  rw [integral_add (integrableOn_chartHeatTime_inv_sqrt ht)
    (integrableOn_chartHeatTime_inv_sqrt_pair ht),
    integral_chartHeatTime_inv_sqrt ht, integral_chartHeatTime_inv_sqrt_pair ht]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenOriginalConvolutionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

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
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "F" => complexFibreFrozenOriginalResolvent C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

local instance originalConvolutionGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance originalConvolutionGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance originalConvolutionInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance originalConvolutionDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreFrozenOriginalForcingBound : ℝ :=
  ‖complexFibreFiniteChartSynthesis C σ hSmooth L P A H‖ *
    ((Fintype.card P.frames : ℝ) * (2 * ED.b)) *
    ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖

theorem complexFibreFrozenOriginalForcingBound_nonneg :
    0 ≤ complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H ED := by
  have hb := ED.b_pos
  unfold complexFibreFrozenOriginalForcingBound
  positivity

def complexFibreFrozenOriginalConvolutionGraphIntegrand (t : ℝ) (u : X) (s : ℝ) : G :=
  complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H (t - s) (F s u)

theorem complexFibreFrozenOriginalConvolutionGraphIntegrand_input
    (t : ℝ) (u : X) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    J (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s) =
      Q₀ (t - s) (F s u) :=
  complexFibreFrozenHeatParametrixOriginalGraph_input C σ hSmooth L P A H (sub_pos.mpr hs.2) _

theorem exists_complexFibreFrozenOriginalConvolutionGraphIntegrand_derivative_bound :
    ∃ B > 0, ∀ t (htτ : t ≤ τ) (u : X), ∀ s ∈ Ioo 0 t,
      ‖D (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s)‖ ≤
        (B * complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H ED * ‖u‖) *
          ((1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound
    C σ hSmooth L P A H
  refine ⟨B, hB, ?_⟩
  intro t htτ u s hs
  have hp : 0 ≤ B * (1 + 1 / Real.sqrt (t - s)) := by positivity
  calc
    _ ≤ B * (1 + 1 / Real.sqrt (t - s)) * ‖F s u‖ := hb _ (sub_pos.mpr hs.2) _
    _ ≤ B * (1 + 1 / Real.sqrt (t - s)) *
        ((complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H ED * ‖u‖) * (Real.sqrt s)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (complexFibreFrozenOriginalResolvent_apply_norm_le C σ hSmooth L P A H ED u
          hs.1 (hs.2.le.trans htτ)) hp
    _ = _ := by simp only [one_div]; ring

theorem complexFibreFrozenOriginalConvolutionGraphIntegrand_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : X) :
    IntegrableOn (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u) (Ioo 0 t) ∧
      IntegrableOn (fun s => D
        (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s)) (Ioo 0 t) := by
  let g := complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hm := positiveStrongAction_shift_aestronglyMeasurable Q₀
    (fun v _ hv => complexFibreFrozenHeatParametrix_continuousAt C σ hSmooth L P A H v hv)
    (fun s => F s u) t
    (complexFibreFrozenOriginalResolvent_aestronglyMeasurable C σ hSmooth L P A H ED u t htτ)
  have hJm : AEStronglyMeasurable (fun s => J (g s)) μ := by
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (complexFibreFrozenOriginalConvolutionGraphIntegrand_input C σ hSmooth L P A H ED t u hs).symm
  have hgm : AEStronglyMeasurable g μ :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H μ g).mpr hJm
  let q := complexFibreFrozenHeatParametrixBound C σ hSmooth L P A H
  have hq : 0 ≤ q := (norm_nonneg (Q₀ 1)).trans
    (complexFibreFrozenHeatParametrix_norm_le C σ hSmooth L P A H 1)
  let N := ‖complexFibreFiniteChartSynthesis C σ hSmooth L P A H‖ *
    ((Fintype.card P.frames : ℝ) * (2 * ED.b)) *
    ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖ * ‖u‖
  have hF (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖F s u‖ ≤ N * (Real.sqrt s)⁻¹ :=
    complexFibreFrozenOriginalResolvent_apply_norm_le C σ hSmooth L P A H ED u hs.1 (hs.2.le.trans htτ)
  have hJ : Integrable (fun s => J (g s)) μ := by
    apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (q * N)).mono' hJm
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      change ‖J (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s)‖ ≤ _
      rw [complexFibreFrozenOriginalConvolutionGraphIntegrand_input C σ hSmooth L P A H ED t u hs]
      calc
        _ ≤ ‖Q₀ (t - s)‖ * ‖F s u‖ := (Q₀ (t - s)).le_opNorm _
        _ ≤ q * ‖F s u‖ := mul_le_mul_of_nonneg_right
          (complexFibreFrozenHeatParametrix_norm_le C σ hSmooth L P A H (t - s)) (norm_nonneg _)
        _ ≤ q * (N * (Real.sqrt s)⁻¹) := mul_le_mul_of_nonneg_left (hF s hs) hq
        _ = _ := by ring
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound C σ hSmooth L P A H
  have hD : Integrable (fun s => D (g s)) μ := by
    apply ((integrable_original_dbar_time_majorant ht).const_mul (B * N)).mono'
      ((D).continuous.comp_aestronglyMeasurable hgm)
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      have hp : 0 ≤ B * (1 + 1 / Real.sqrt (t - s)) := by positivity
      calc
        _ ≤ B * (1 + 1 / Real.sqrt (t - s)) * ‖F s u‖ := hb (t - s) (sub_pos.mpr hs.2) _
        _ ≤ B * (1 + 1 / Real.sqrt (t - s)) * (N * (Real.sqrt s)⁻¹) :=
          mul_le_mul_of_nonneg_left (hF s hs) hp
        _ = _ := by simp only [one_div]; ring
  exact ⟨complexFibreIntegratedGraph_integrable_of_components C σ hSmooth L P A H μ g hgm hJ hD, hD⟩

theorem complexFibreFrozenOriginalConvolution_input_integral (t : ℝ) (u : X) :
    (∫ s in Ioo 0 t, J (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s)) =
      ∫ s in Ioo 0 t, Q₀ (t - s) (F s u) := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  exact complexFibreFrozenOriginalConvolutionGraphIntegrand_input C σ hSmooth L P A H ED t u hs

theorem exists_complexFibreFrozenOriginalConvolution_derivative_bound :
    ∃ B > 0, ∀ t (ht : 0 < t) (htτ : t ≤ τ) (u : X),
      ‖∫ s in Ioo 0 t, D (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s)‖ ≤
        (B * complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H ED * ‖u‖) *
          (2 * Real.sqrt t + Real.pi) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenOriginalConvolutionGraphIntegrand_derivative_bound C σ hSmooth L P A H ED
  refine ⟨B, hB, ?_⟩
  intro t ht htτ u
  calc
    _ ≤ ∫ s in Ioo 0 t,
        (B * complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H ED * ‖u‖) *
          ((1 + (Real.sqrt (t - s))⁻¹) * (Real.sqrt s)⁻¹) := by
      apply norm_integral_le_of_norm_le ((integrable_original_dbar_time_majorant ht).const_mul _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo (hb t htτ u)
    _ = _ := by rw [integral_const_mul, integral_original_dbar_time_majorant ht]

end ArithCoh.Archimedean.UHG