module

public import RequestProject.Archimedean.ChartHeatLocalResidualResolvent
public import RequestProject.Archimedean.ChartSourceFrozenHeatSchur
public import RequestProject.Archimedean.HeatKernelParametrixSchur
public import RequestProject.Archimedean.HeatKernelSchurAlgebra

/-! The selected local full Volterra kernel is a genuine plane Schur
kernel. Its correction is the literal convergent series, with its derived
square-root operator bound. This retains the kernel used in the local
diagonal and weighted trace asymptotics. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

include hA hH hApos hHpos hψ in
theorem exists_chartHeatLocalHeatEnvelope :
    ∃ B ≥ 0, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFirstKernel A ψ) (fun _ => B) 1 := by
  obtain ⟨B,hB,C,hC,hQ,hU,hF,hD⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  exact ⟨B,hB,hQ⟩

def chartHeatLocalHeatEnvelopeConstant : ℝ :=
  (exists_chartHeatLocalHeatEnvelope A H hA hH hApos hHpos ψ hψ).choose

theorem chartHeatLocalHeatEnvelopeConstant_nonneg :
    0 ≤ chartHeatLocalHeatEnvelopeConstant A H hA hH hApos hHpos ψ hψ :=
  (exists_chartHeatLocalHeatEnvelope A H hA hH hApos hHpos ψ hψ).choose_spec.1

theorem chartHeatLocalHeat_envelope :
    MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
      (fun _ => chartHeatLocalHeatEnvelopeConstant A H hA hH hApos hHpos ψ hψ) 1 :=
  (exists_chartHeatLocalHeatEnvelope A H hA hH hApos hHpos ψ hψ).choose_spec.2

local notation "Qker" => chartHeatLocalizedFirstKernel A ψ
local notation "Eker" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ
local notation "b" => chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ
local notation "B₀" => chartHeatLocalHeatEnvelopeConstant A H hA hH hApos hHpos ψ hψ

def chartHeatLocalVolterraTailSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatParametrixSchurKernel volume
    (chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalHeat_envelope A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ)
    ht (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ).trans_lt (by norm_num))

theorem chartHeatLocalVolterraTailSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht htτ).kernel =
      measureHeatParametrixTail volume Qker Eker 0 t := rfl

theorem chartHeatLocalVolterraTailSchur_norm_le
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ‖(chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht htτ).operator‖ ≤
      4*B₀*b*Real.sqrt t :=
  measureHeatParametrixSchurKernel_operator_norm_le volume
    (chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalHeat_envelope A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ)
    ht (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ).trans_lt (by norm_num))
    (chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ)

def chartHeatLocalCorrectedSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  (chartSourceFrozenSchur A hA hApos ψ ψ hψ hψ t ht).difference
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht htτ)

theorem chartHeatLocalCorrectedSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (x y : ℂ) :
    (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ).kernel x y =
      measureHeatCorrectedKernel volume Qker Eker t x y := by
  change (chartSourceFrozenHeatKernel A ψ ψ t x y : ℂ) -
      measureHeatParametrixTail volume Qker Eker 0 t x y =
    measureHeatCorrectedKernel volume Qker Eker t x y
  simp only [measureHeatCorrectedKernel, measureHeatParametrixTail, Nat.add_zero,
    chartHeatLocalizedFirstKernel, if_pos ht]

theorem chartHeatLocalCorrectedSchur_operator
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ).operator =
      chartSourceFrozenOperator A hA hApos ψ ψ hψ hψ t ht -
        (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht htτ).operator :=
  L2SchurKernel.difference_operator _ _

theorem chartHeatLocalCorrectedSchur_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (u : Lp ℂ 2 (volume : Measure ℂ)) :
    ((chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ).operator u : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, measureHeatCorrectedKernel volume Qker Eker t x y * u y := by
  have h := (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ).coeFn_toL2 u
  simpa only [chartHeatLocalCorrectedSchur_kernel] using h

end ArithCoh.Archimedean

