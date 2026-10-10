module

public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds
public import RequestProject.Archimedean.HeatKernelResidualSchur

/-! The literal local residual series as an actual plane L2 operator.
The constant and convergence window are selected from the genuine
compact-cutoff metric envelope. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

include hψ in
theorem exists_chartHeatLocalResidualEnvelope :
    ∃ C ≥ 0, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile C 0) 1 := by
  obtain ⟨B,hB,C,hC,hQ,hU,hF,hD⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  refine ⟨C,hC,?_⟩
  have hp : heatResidualProfile C 0 = fun t => C / Real.sqrt t := by
    funext t
    simp only [heatResidualProfile, pow_zero, mul_one]
  rw [hp]
  exact hF

def chartHeatLocalResidualEnvelopeConstant : ℝ :=
  (exists_chartHeatLocalResidualEnvelope A H hA hH hApos hHpos ψ hψ).choose

theorem chartHeatLocalResidualEnvelopeConstant_nonneg :
    0 ≤ chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ :=
  (exists_chartHeatLocalResidualEnvelope A H hA hH hApos hHpos ψ hψ).choose_spec.1

theorem chartHeatLocalResidual_envelope :
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile (chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ) 0) 1 :=
  (exists_chartHeatLocalResidualEnvelope A H hA hH hApos hHpos ψ hψ).choose_spec.2

def chartHeatLocalResidualResolventTime : ℝ :=
  min 1 (((4*Real.pi*(chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ+1))⁻¹)^2)

theorem chartHeatLocalResidualResolventTime_pos :
    0 < chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ := by
  have hC := chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ
  unfold chartHeatLocalResidualResolventTime
  apply lt_min zero_lt_one
  positivity

theorem chartHeatLocalResidualResolventTime_le_one :
    chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ ≤ 1 :=
  min_le_left _ _

theorem chartHeatLocalResidualResolventTime_small {t : ℝ}
    (ht : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ) :
    2*Real.pi*chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ*Real.sqrt t ≤ 1/2 := by
  let C₀ := chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ
  have hC : 0 ≤ C₀ := chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ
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
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatResidualSchurKernel volume
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ) ht
    (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ).trans_lt (by norm_num))

def chartHeatLocalResidualResolvent (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  if ht : 0 < t ∧ t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ then
    (chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ t ht.1 ht.2).operator
  else 0

theorem chartHeatLocalResidualResolvent_eq {t : ℝ} (ht : 0 < t)
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ) :
    chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ t =
      (chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ t ht htτ).operator :=
  dif_pos ⟨ht,htτ⟩

theorem chartHeatLocalResidualResolvent_ae_eq_integral {t : ℝ} (ht : 0 < t)
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ t u : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, measureHeatResidualSum volume
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x y * u y := by
  rw [chartHeatLocalResidualResolvent_eq A H hA hH hApos hHpos ψ hψ ht htτ]
  exact (chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ t ht htτ).coeFn_toL2 u

theorem chartHeatLocalResidualResolvent_norm_le {t : ℝ} (ht : 0 < t)
    (htτ : t ≤ chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ) :
    ‖chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ t‖ ≤
      2*chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ/Real.sqrt t := by
  rw [chartHeatLocalResidualResolvent_eq A H hA hH hApos hHpos ψ hψ ht htτ]
  let S := chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ t ht htτ
  have heq : S.columnConstant = S.rowConstant := rfl
  have hn := S.operator_norm_le
  rw [heq, Real.sqrt_mul_self S.rowConstant_nonneg] at hn
  exact hn.trans (measureHeatResidualSchurKernel_mass_le volume
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ) ht
    (htτ.trans (chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ))
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ).trans_lt (by norm_num))
    (chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ htτ))

end ArithCoh.Archimedean

