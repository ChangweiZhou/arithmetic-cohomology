module

public import RequestProject.Archimedean.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Archimedean.HeatKernelResidualSeriesEquation
public import RequestProject.Archimedean.HeatKernelSchurConvolutionTests
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventFamilies

/-! The literal local scalar residual series solves its actual plane-L2
left resolvent equation. Every interchange follows from the derived
envelopes and the Beta-integrable strong composition. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

local notation "hψC" => chartHeatLocalComplexCutoff_norm_le ψ hψ
local notation "E" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "Eop" => chartCompactResidualSchurFamily A H hA hH hApos hHpos
  (postcompComplex ψ) (postcompComplex ψ) hψC
local notation "Φ" => chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ LD
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD
local notation "b" => LD.Cr
local notation "S" => chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ
local notation "F" => chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD

theorem chartHeatLocalResidualResolvent_kernel_difference
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (x y : ℂ) :
    ((S t).difference (F t)).kernel x y =
      measureHeatConvolution volume (fun s => (S s).kernel) (fun s => (F s).kernel) t x y := by
  have ht1 := htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ LD)
  have hsmall := (chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ LD htτ).trans_lt
    (by norm_num : (1 : ℝ)/2 < 1)
  have hscalar := measureHeatResidualSum_equation volume
    (LD.Cr_nonneg)
    (LD.envR) ht ht1 hsmall x y
  rw [L2SchurKernel.difference_kernel,
    chartHeatLocalResidualSchurFamily_kernel,
    chartHeatLocalResidualResolventSchurFamily_kernel,
    measureHeatResidualSumLocal_eq volume E τ t ht htτ]
  calc
    _ = measureHeatConvolution volume E (measureHeatResidualSum volume E) t x y := by
      apply sub_eq_iff_eq_add.mpr
      exact hscalar.symm.trans (add_comm _ _)
    _ = _ := by
      unfold measureHeatConvolution
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      unfold spatialKernelCompose
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change E (t-s) x z * measureHeatResidualSum volume E s z y =
          (S (t-s)).kernel x z * (F s).kernel z y
        rw [chartHeatLocalResidualSchurFamily_kernel,
          chartHeatLocalResidualResolventSchurFamily_kernel,
          measureHeatResidualSumLocal_eq volume E τ s hs.1 (hs.2.le.trans htτ)]

theorem chartHeatLocalResidualResolvent_vector_equation
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    Φ t u = Eop t u - ∫ s in Ioo 0 t, Eop (t-s) (Φ s u) := by
  have hpq : IntegrableOn (fun s => (b/Real.sqrt (t-s))*(2*b/Real.sqrt s)) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => (b/Real.sqrt (t-s))*(2*b/Real.sqrt s))
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul (2*b*b) using 1
    funext s
    ring
  have hconv := chartSchur_timeConvolution_operator_of_envelopes S F ((S t).difference (F t))
    (chartHeatLocalResidualSchurFamily_envelope A H hA hH hApos hHpos ψ hψ LD)
    (chartHeatLocalResidualResolventSchurFamily_envelope A H hA hH hApos hHpos ψ hψ LD)
    htτ hpq ψ.hasCompactSupport
    (fun s hs hsτ x hx z => by
      rw [chartHeatLocalResidualSchurFamily_kernel]
      exact chartHeatLocalizedFullResidual_target_zero A H hA hH hApos hHpos ψ s hx z)
    (fun x y => chartHeatLocalResidualResolvent_kernel_difference A H hA hH hApos hHpos ψ hψ LD ht htτ x y)
    (fun w => chartHeatLocalResidualResolvent_composition_integrable A H hA hH hApos hHpos ψ hψ LD ht htτ w)
    (fun s => (b/Real.sqrt (t-s))*(2*b/Real.sqrt s)) hpq
    (fun w => ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
      chartHeatLocalResidualResolvent_composition_bound A H hA hH hApos hHpos ψ hψ LD htτ hs w)) u
  rw [L2SchurKernel.difference_operator, ContinuousLinearMap.sub_apply,
    chartHeatLocalResidualSchurFamily_operator A H hA hH hApos hHpos ψ hψ ht,
    chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ LD ht htτ] at hconv
  have hi : (∫ s in Ioo 0 t, (S (t-s)).operator ((F s).operator u)) =
      ∫ s in Ioo 0 t, Eop (t-s) (Φ s u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change (S (t-s)).operator ((F s).operator u) = Eop (t-s) (Φ s u)
    rw [chartHeatLocalResidualSchurFamily_operator A H hA hH hApos hHpos ψ hψ (sub_pos.mpr hs.2),
      chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ LD hs.1 (hs.2.le.trans htτ)]
  rw [hi] at hconv
  apply eq_sub_iff_add_eq.mpr
  rw [← hconv]
  exact (add_comm _ _).trans (sub_add_cancel _ _)

end ArithCoh.Archimedean.AtlasPort.UHG.L