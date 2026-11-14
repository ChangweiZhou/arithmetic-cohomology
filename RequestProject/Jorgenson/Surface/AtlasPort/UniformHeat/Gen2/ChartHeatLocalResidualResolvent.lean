module

public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds
public import RequestProject.Archimedean.HeatKernelResidualSchur
public import RequestProject.Archimedean.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base

/-! The literal local residual series as an actual plane L2 operator.
The constant and convergence window are selected from the genuine
compact-cutoff metric envelope. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

def chartHeatLocalResidualResolventTime : ℝ :=
  min 1 (((4*Real.pi*(LD.Cr+1))⁻¹)^2)

theorem chartHeatLocalResidualResolventTime_pos :
    0 < chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD := by
  have hC := LD.Cr_nonneg
  unfold chartHeatLocalResidualResolventTime
  apply lt_min zero_lt_one
  positivity

theorem chartHeatLocalResidualResolventTime_le_one :
    chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD ≤ 1 :=
  min_le_left _ _

theorem chartHeatLocalResidualResolventTime_small {t : ℝ}
    (ht : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD) :
    2*Real.pi*LD.Cr*Real.sqrt t ≤ 1/2 := by
  let C₀ := LD.Cr
  have hC : 0 ≤ C₀ := LD.Cr_nonneg
  let a : ℝ := 4*Real.pi*(C₀+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have htsq : t ≤ (a⁻¹)^2 := ht.trans (min_le_right _ _)
  have hsqrt : Real.sqrt t ≤ a⁻¹ :=
    (Real.sqrt_le_iff).2 ⟨(inv_pos.mpr ha).le,htsq⟩
  calc
    _ ≤ (2*Real.pi*C₀)*a⁻¹ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (2*Real.pi*C₀)/a := by rw [div_eq_mul_inv]
    _ ≤ 1/2 := by
      apply (div_le_iff₀ ha).2
      dsimp [a]
      nlinarith [Real.pi_pos]

def chartHeatLocalResidualResolventSchur (t : ℝ) (ht : 0 < t)
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatResidualSchurKernel volume
    (LD.Cr_nonneg)
    (LD.envR) ht
    (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ LD))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ LD htτ).trans_lt (by norm_num))

def chartHeatLocalResidualResolvent (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  if ht : 0 < t ∧ t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD then
    (chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ LD t ht.1 ht.2).operator
  else 0

theorem chartHeatLocalResidualResolvent_eq {t : ℝ} (ht : 0 < t)
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD) :
    chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ LD t =
      (chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ).operator :=
  dif_pos ⟨ht,htτ⟩

theorem chartHeatLocalResidualResolvent_norm_le {t : ℝ} (ht : 0 < t)
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD) :
    ‖chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ LD t‖ ≤
      2*LD.Cr/Real.sqrt t := by
  rw [chartHeatLocalResidualResolvent_eq A H hA hH hApos hHpos ψ hψ LD ht htτ]
  let S := chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ
  have heq : S.columnConstant = S.rowConstant := rfl
  have hn := S.operator_norm_le
  rw [heq, Real.sqrt_mul_self S.rowConstant_nonneg] at hn
  exact hn.trans (measureHeatResidualSchurKernel_mass_le volume
    (LD.Cr_nonneg)
    (LD.envR) ht
    (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ LD))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ LD htτ).trans_lt (by norm_num))
    (chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ LD htτ))

end ArithCoh.Archimedean.AtlasPort.UHG.L