module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedInitial
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Archimedean.ChartSourceFrozenL2Continuity
public import RequestProject.Archimedean.HeatKernelParametrixSeriesEquation
public import RequestProject.Archimedean.HeatKernelSchurConvolutionTests

/-! The literal local full-Volterra Schur action equals its genuine
Bochner Duhamel correction. The actual mass envelopes discharge the
space-time interchange and all-L2 extension. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "Q" => chartSourceFrozenOperatorTotal A hA hApos ψ ψ hψ hψ
local notation "Qker" => chartHeatLocalizedFirstKernel A ψ
local notation "Eker" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "Φ" => chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ
local notation "b" => chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ
local notation "B₀" => chartHeatLocalHeatEnvelopeConstant A H hA hH hApos hHpos ψ hψ
local notation "F" => chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ

def chartHeatLocalHeatSchurFamily (t : ℝ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  if ht : 0 < t then chartSourceFrozenSchur A hA hApos ψ ψ hψ hψ t ht
  else L2SchurKernel.zeroKernel

theorem chartHeatLocalHeatSchurFamily_kernel (t : ℝ) (x y : ℂ) :
    (chartHeatLocalHeatSchurFamily A hA hApos ψ hψ t).kernel x y = Qker t x y := by
  by_cases ht : 0 < t
  · rw [chartHeatLocalHeatSchurFamily, dif_pos ht]
    simp only [chartSourceFrozenSchur_kernel, chartHeatLocalizedFirstKernel, if_pos ht]
  · simp only [chartHeatLocalHeatSchurFamily, dif_neg ht,
      L2SchurKernel.zeroKernel, chartHeatLocalizedFirstKernel, if_neg ht]

theorem chartHeatLocalHeatSchurFamily_operator {t : ℝ} (ht : 0 < t) :
    (chartHeatLocalHeatSchurFamily A hA hApos ψ hψ t).operator = Q t := by
  rw [chartHeatLocalHeatSchurFamily, dif_pos ht,
    chartSourceFrozenOperatorTotal_pos A hA hApos ψ ψ hψ hψ ht]
  rfl

theorem chartHeatLocalHeatSchurFamily_envelope :
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (fun t => (chartHeatLocalHeatSchurFamily A hA hApos ψ hψ t).kernel) (fun _ => B₀) τ := by
  have he : (fun t => (chartHeatLocalHeatSchurFamily A hA hApos ψ hψ t).kernel) = Qker := by
    funext t x y
    exact chartHeatLocalHeatSchurFamily_kernel A hA hApos ψ hψ t x y
  rw [he]
  have h := chartHeatLocalHeat_envelope A H hA hH hApos hHpos ψ hψ
  have hτ := chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ
  exact ⟨h.measurable, fun r hr hrτ => h.nonneg r hr (hrτ.trans hτ),
    fun r hr hrτ => h.row_integrable r hr (hrτ.trans hτ),
    fun r hr hrτ => h.column_integrable r hr (hrτ.trans hτ),
    fun r hr hrτ => h.row_mass r hr (hrτ.trans hτ),
    fun r hr hrτ => h.column_mass r hr (hrτ.trans hτ),
    fun r hr hrτ => h.sup_bound r hr (hrτ.trans hτ)⟩

local notation "S" => chartHeatLocalHeatSchurFamily A hA hApos ψ hψ

theorem chartHeatLocalHeatResolvent_composition_bound
    {t s : ℝ} (htτ : t ≤ τ) (hs : s ∈ Ioo 0 t) (u : ChartL2) :
    ‖(S (t-s)).operator ((F s).operator u)‖ ≤
      (B₀*(2*b/Real.sqrt s))*‖u‖ := by
  have hEnv := chartHeatLocalHeatSchurFamily_envelope A H hA hH hApos hHpos ψ hψ
  have hS : ‖(S (t-s)).operator‖ ≤ B₀ :=
    L2SchurKernel.operator_norm_le_of_mass _
      (chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
      (hEnv.row_mass (t-s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htτ))
      (hEnv.column_mass (t-s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htτ))
  have hF : ‖(F s).operator‖ ≤ 2*b/Real.sqrt s := by
    rw [chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ hs.1 (hs.2.le.trans htτ)]
    exact chartHeatLocalResidualResolvent_norm_le A H hA hH hApos hHpos ψ hψ hs.1 (hs.2.le.trans htτ)
  have hB := chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ
  calc
    _ ≤ ‖(S (t-s)).operator‖ * (‖(F s).operator‖ * ‖u‖) :=
      ((S (t-s)).operator.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((F s).operator.le_opNorm u) (norm_nonneg _))
    _ ≤ B₀*((2*b/Real.sqrt s)*‖u‖) :=
      mul_le_mul hS (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (by positivity) hB
    _ = _ := by ring

theorem chartHeatLocalHeatResolvent_composition_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    IntegrableOn (fun s => (S (t-s)).operator ((F s).operator u)) (Ioo 0 t) := by
  have hm := positiveStrongAction_shift_aestronglyMeasurable Q
    (fun w r hr => chartSourceFrozenOperatorTotal_continuousAt A hA hApos ψ ψ hψ hψ w hr)
    (fun s => Φ s u) t
    (chartHeatLocalResidualResolvent_aestronglyMeasurable A H hA hH hApos hHpos ψ hψ u t htτ)
  have hm' : AEStronglyMeasurable (fun s => (S (t-s)).operator ((F s).operator u))
      (volume.restrict (Ioo 0 t)) := by
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change Q (t-s) (Φ s u) = (S (t-s)).operator ((F s).operator u)
    rw [chartHeatLocalHeatSchurFamily_operator A hA hApos ψ hψ (sub_pos.mpr hs.2),
      chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ hs.1 (hs.2.le.trans htτ)]
  have hi : IntegrableOn (fun s => (B₀*(2*b/Real.sqrt s))*‖u‖) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => (B₀*(2*b/Real.sqrt s))*‖u‖)
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt ht).const_mul (B₀*2*b*‖u‖) using 1
    funext s
    ring
  apply hi.mono' hm'
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
    chartHeatLocalHeatResolvent_composition_bound A H hA hH hApos hHpos ψ hψ htτ hs u)

theorem chartHeatLocalVolterraTailSchur_eq_convolution
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (x y : ℂ) :
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht htτ).kernel x y =
      measureHeatConvolution volume (fun s => (S s).kernel) (fun s => (F s).kernel) t x y := by
  have hscalar := measureHeatConvolution_parametrixResidualSum volume
    (chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalHeat_envelope A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ)
    ht (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ).trans_lt (by norm_num)) x y
  calc
    _ = measureHeatConvolution volume Qker (measureHeatResidualSum volume Eker) t x y := by
      simpa only [chartHeatLocalVolterraTailSchur_kernel,measureHeatParametrixTail,Nat.add_zero] using hscalar.symm
    _ = _ := by
      unfold measureHeatConvolution
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      unfold spatialKernelCompose
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change Qker (t-s) x z * measureHeatResidualSum volume Eker s z y =
          (S (t-s)).kernel x z * (F s).kernel z y
        rw [chartHeatLocalHeatSchurFamily_kernel,
          chartHeatLocalResidualResolventSchurFamily_kernel,
          measureHeatResidualSumLocal_eq volume Eker τ s hs.1 (hs.2.le.trans htτ)]

theorem chartHeatLocalCorrectedOperator_eq_duhamel
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    chartHeatLocalCorrectedOperator A H hA hH hApos hHpos ψ hψ t u =
      Q t u - ∫ s in Ioo 0 t, Q (t-s) (Φ s u) := by
  have hpq : IntegrableOn (fun s => B₀*(2*b/Real.sqrt s)) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => B₀*(2*b/Real.sqrt s))
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt ht).const_mul (B₀*2*b) using 1
    funext s
    ring
  have hconv := chartSchur_timeConvolution_operator_of_envelopes S F
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht htτ)
    (chartHeatLocalHeatSchurFamily_envelope A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidualResolventSchurFamily_envelope A H hA hH hApos hHpos ψ hψ)
    htτ hpq ψ.hasCompactSupport
    (fun s hs hsτ x hx z => by
      rw [chartHeatLocalHeatSchurFamily_kernel]
      simp only [chartHeatLocalizedFirstKernel,if_pos hs,
        chartSourceFrozenHeatKernel_target_zero A ψ ψ s hx z,Complex.ofReal_zero])
    (fun x y => chartHeatLocalVolterraTailSchur_eq_convolution A H hA hH hApos hHpos ψ hψ ht htτ x y)
    (fun w => chartHeatLocalHeatResolvent_composition_integrable A H hA hH hApos hHpos ψ hψ ht htτ w)
    (fun s => B₀*(2*b/Real.sqrt s)) hpq
    (fun w => ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
      chartHeatLocalHeatResolvent_composition_bound A H hA hH hApos hHpos ψ hψ htτ hs w)) u
  rw [chartHeatLocalCorrectedOperator,ContinuousLinearMap.sub_apply,
    chartHeatLocalVolterraCorrectionOperator,dif_pos ⟨ht,htτ⟩,hconv]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change (S (t-s)).operator ((F s).operator u) = Q (t-s) (Φ s u)
  rw [chartHeatLocalHeatSchurFamily_operator A hA hApos ψ hψ (sub_pos.mpr hs.2),
    chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ hs.1 (hs.2.le.trans htτ)]

end ArithCoh.Archimedean

