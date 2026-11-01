module

public import RequestProject.Archimedean.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Archimedean.ChartCompactResidualL2Continuity
public import RequestProject.Archimedean.HeatKernelResidualSeriesEnvelope
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import RequestProject.Archimedean.HeatKernelConvolutionSchur
public import RequestProject.Archimedean.HeatPositiveStrongAction
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity

/-! Literal local residual and resolvent Schur families. Their actual
envelopes and strong action give the genuine Beta-integrable composition. -/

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

def chartHeatLocalResidualResolventSchurFamily (t : ℝ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  if ht : 0 < t ∧ t ≤ τ then
    chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ LD t ht.1 ht.2
  else L2SchurKernel.zeroKernel

theorem chartHeatLocalResidualResolventSchurFamily_kernel (t : ℝ) (x y : ℂ) :
    (chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD t).kernel x y =
      measureHeatResidualSumLocal volume E τ t x y := by
  by_cases ht : 0 < t ∧ t ≤ τ
  · rw [chartHeatLocalResidualResolventSchurFamily, dif_pos ht,
      measureHeatResidualSumLocal_eq volume E τ t ht.1 ht.2]
    rfl
  · simp only [chartHeatLocalResidualResolventSchurFamily, dif_neg ht,
      L2SchurKernel.zeroKernel, measureHeatResidualSumLocal, mem_Ioc, if_neg ht]

theorem chartHeatLocalResidualResolventSchurFamily_operator {t : ℝ} (ht : 0 < t)
    (htτ : t ≤ τ) :
    (chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD t).operator = Φ t := by
  rw [chartHeatLocalResidualResolventSchurFamily, dif_pos ⟨ht,htτ⟩,
    chartHeatLocalResidualResolvent_eq A H hA hH hApos hHpos ψ hψ LD ht htτ]

theorem chartHeatLocalResidualSchurFamily_envelope :
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (fun t => (chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ t).kernel)
      (fun t => b / Real.sqrt t) τ := by
  have he : (fun t => (chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ t).kernel) = E := by
    funext t x y
    exact chartHeatLocalResidualSchurFamily_kernel A H hA hH hApos hHpos ψ hψ t x y
  rw [he]
  have he₀ := LD.envR
  have hτ := chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ LD
  have h : MeasureHeatKernelEnvelope (volume : Measure ℂ) E (heatResidualProfile b 0) τ :=
    ⟨he₀.measurable, fun r hr hrτ => he₀.nonneg r hr (hrτ.trans hτ),
      fun r hr hrτ => he₀.row_integrable r hr (hrτ.trans hτ),
      fun r hr hrτ => he₀.column_integrable r hr (hrτ.trans hτ),
      fun r hr hrτ => he₀.row_mass r hr (hrτ.trans hτ),
      fun r hr hrτ => he₀.column_mass r hr (hrτ.trans hτ),
      fun r hr hrτ => he₀.sup_bound r hr (hrτ.trans hτ)⟩
  have hp : heatResidualProfile b 0 = fun t => b / Real.sqrt t := by
    funext t
    simp only [heatResidualProfile, pow_zero, mul_one]
  rw [hp] at h
  exact h

theorem chartHeatLocalResidualResolventSchurFamily_envelope :
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (fun t => (chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD t).kernel)
      (fun t => 2*b / Real.sqrt t) τ := by
  have he : (fun t => (chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD t).kernel) =
      measureHeatResidualSumLocal volume E τ := by
    funext t x y
    exact chartHeatLocalResidualResolventSchurFamily_kernel A H hA hH hApos hHpos ψ hψ LD t x y
  rw [he]
  exact envelope_measureHeatResidualSumLocal volume
    (LD.Cr_nonneg)
    (LD.envR)
    (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ LD)
    (chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ LD (t := τ) le_rfl)

theorem chartHeatLocalResidualSchurFamily_norm_le {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ‖(chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ t).operator‖ ≤ b / Real.sqrt t :=
  L2SchurKernel.operator_norm_le_of_mass _
    ((chartHeatLocalResidualSchurFamily_envelope A H hA hH hApos hHpos ψ hψ LD).nonneg t ht htτ)
    ((chartHeatLocalResidualSchurFamily_envelope A H hA hH hApos hHpos ψ hψ LD).row_mass t ht htτ)
    ((chartHeatLocalResidualSchurFamily_envelope A H hA hH hApos hHpos ψ hψ LD).column_mass t ht htτ)

theorem chartHeatLocalResidualResolvent_composition_bound {t s : ℝ}
    (htτ : t ≤ τ) (hs : s ∈ Ioo 0 t) (u : ChartL2) :
    ‖(chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ (t-s)).operator
      ((chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD s).operator u)‖ ≤
      ((b / Real.sqrt (t-s))*(2*b / Real.sqrt s))*‖u‖ := by
  let S := chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ (t-s)
  let F := chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD s
  have hF : ‖F.operator‖ ≤ 2*b / Real.sqrt s := by
    change ‖(chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD s).operator‖ ≤ _
    rw [chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ LD hs.1 (hs.2.le.trans htτ)]
    exact chartHeatLocalResidualResolvent_norm_le A H hA hH hApos hHpos ψ hψ LD hs.1 (hs.2.le.trans htτ)
  have hS := chartHeatLocalResidualSchurFamily_norm_le A H hA hH hApos hHpos ψ hψ LD
    (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htτ)
  have hb := LD.Cr_nonneg
  calc
    _ ≤ ‖S.operator‖ * (‖F.operator‖ * ‖u‖) :=
      (S.operator.le_opNorm (F.operator u)).trans
        (mul_le_mul_of_nonneg_left (F.operator.le_opNorm u) (norm_nonneg _))
    _ ≤ (b / Real.sqrt (t-s))*((2*b / Real.sqrt s)*‖u‖) :=
      mul_le_mul hS (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by ring

theorem chartHeatLocalResidualResolvent_composition_integrable {t : ℝ}
    (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    IntegrableOn (fun s =>
      (chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ (t-s)).operator
        ((chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD s).operator u))
      (Ioo 0 t) := by
  have hm := positiveStrongAction_shift_aestronglyMeasurable Eop
    (fun w r hr => chartCompactResidualSchurFamily_continuousAt A H hA hH hApos hHpos
      (postcompComplex ψ) (postcompComplex ψ) hψC w hr)
    (fun s => Φ s u) t
    (chartHeatLocalResidualResolvent_aestronglyMeasurable A H hA hH hApos hHpos ψ hψ LD u t htτ)
  have hm' : AEStronglyMeasurable (fun s =>
      (chartHeatLocalResidualSchurFamily A H hA hH hApos hHpos ψ hψ (t-s)).operator
        ((chartHeatLocalResidualResolventSchurFamily A H hA hH hApos hHpos ψ hψ LD s).operator u))
      (volume.restrict (Ioo 0 t)) := by
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [chartHeatLocalResidualSchurFamily_operator A H hA hH hApos hHpos ψ hψ (sub_pos.mpr hs.2),
      chartHeatLocalResidualResolventSchurFamily_operator A H hA hH hApos hHpos ψ hψ LD hs.1 (hs.2.le.trans htτ)]
  have hi : IntegrableOn (fun s => ((b / Real.sqrt (t-s))*(2*b / Real.sqrt s))*‖u‖) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => ((b / Real.sqrt (t-s))*(2*b / Real.sqrt s))*‖u‖)
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul (2*b*b*‖u‖) using 1
    funext s
    ring
  apply hi.mono' hm'
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
    chartHeatLocalResidualResolvent_composition_bound A H hA hH hApos hHpos ψ hψ LD htτ hs u)

end ArithCoh.Archimedean.AtlasPort.UHG.L