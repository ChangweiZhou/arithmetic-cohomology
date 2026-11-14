module

public import RequestProject.Archimedean.ChartHeatLocalResidualResolvent
public import RequestProject.Archimedean.ChartSourceFrozenHeatSchur
public import RequestProject.Archimedean.HeatKernelParametrixSchur
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import RequestProject.Archimedean.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent

/-! The selected local full Volterra kernel is a genuine plane Schur
kernel. Its correction is the literal convergent series, with its derived
square-root operator bound. This retains the kernel used in the local
diagonal and weighted trace asymptotics. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

local notation "Qker" => chartHeatLocalizedFirstKernel A ψ
local notation "Eker" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD
local notation "b" => LD.Cr
local notation "B₀" => LD.Bh

def chartHeatLocalVolterraTailSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatParametrixSchurKernel volume
    (LD.Bh_nonneg)
    (LD.Cr_nonneg)
    (LD.envH)
    (LD.envR)
    ht (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ LD))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ LD htτ).trans_lt (by norm_num))

theorem chartHeatLocalVolterraTailSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ).kernel =
      measureHeatParametrixTail volume Qker Eker 0 t := rfl

def chartHeatLocalCorrectedSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  (chartSourceFrozenSchur A hA hApos ψ ψ hψ hψ t ht).difference
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ)

theorem chartHeatLocalCorrectedSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (x y : ℂ) :
    (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ).kernel x y =
      measureHeatCorrectedKernel volume Qker Eker t x y := by
  change (chartSourceFrozenHeatKernel A ψ ψ t x y : ℂ) -
      measureHeatParametrixTail volume Qker Eker 0 t x y =
    measureHeatCorrectedKernel volume Qker Eker t x y
  simp only [measureHeatCorrectedKernel, measureHeatParametrixTail, Nat.add_zero,
    chartHeatLocalizedFirstKernel, if_pos ht]

theorem chartHeatLocalCorrectedSchur_operator
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ).operator =
      chartSourceFrozenOperator A hA hApos ψ ψ hψ hψ t ht -
        (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ).operator :=
  L2SchurKernel.difference_operator _ _

end ArithCoh.Archimedean.AtlasPort.UHG.L