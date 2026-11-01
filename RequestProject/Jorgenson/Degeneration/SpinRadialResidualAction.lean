module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectionMeasurable
public import RequestProject.Archimedean.HeatKernelResidualSeriesEnvelope
public import RequestProject.Archimedean.HeatKernelEnvelopeSchur
public import RequestProject.Archimedean.HeatPositiveStrongAction

/-! # The actual Volterra residual sum acts measurably on radial L² -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def spinRadialResolventKernel (ℓ k : ℝ) : ℝ → ℝ → ℝ → ℂ :=
  measureHeatResidualSumLocal (volume : Measure ℝ) (spinRadialResidualKernel ℓ k) (spinRadialResidualTime ℓ k)

theorem spinRadialResolventKernel_envelope (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    MeasureHeatKernelEnvelope (volume : Measure ℝ) (spinRadialResolventKernel ℓ k)
      (fun t => 2 * spinRadialResidualConstant ℓ k / Real.sqrt t) (spinRadialResidualTime ℓ k) :=
  envelope_measureHeatResidualSumLocal volume (spinRadialResidualConstant_pos ℓ k).le
    (spinRadialResidual_envelope ℓ k hℓ) (min_le_left _ _) (spinRadialResidual_half ℓ k le_rfl)

def spinRadialResolventSchur (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) :=
  measureHeatEnvelopeSchurKernel volume (spinRadialResolventKernel_envelope ℓ k hℓ) ht hT

def spinRadialResolventAction (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  if h : t ∈ Ioc 0 (spinRadialResidualTime ℓ k) then
    (spinRadialResolventSchur ℓ k hℓ t h.1 h.2).operator else 0

theorem spinRadialResolventAction_ae (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (u : RadialL2) :
    (spinRadialResolventAction ℓ k hℓ t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, spinRadialResolventKernel ℓ k t x y * u y := by
  by_cases h : t ∈ Ioc 0 (spinRadialResidualTime ℓ k)
  · simpa only [spinRadialResolventAction, dif_pos h] using
      (spinRadialResolventSchur ℓ k hℓ t h.1 h.2).coeFn_toL2 u
  · simpa only [spinRadialResolventAction, dif_neg h, ContinuousLinearMap.zero_apply,
      spinRadialResolventKernel, measureHeatResidualSumLocal, if_neg h, zero_mul, integral_zero] using
      (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))

theorem spinRadialResolventAction_stronglyMeasurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    StronglyMeasurable (fun t => spinRadialResolventAction ℓ k hℓ t u) := by
  apply radialL2_stronglyMeasurable_of_joint
    (fun t => spinRadialResolventAction ℓ k hℓ t u)
    (fun t x => ∫ y, spinRadialResolventKernel ℓ k t x y * u y)
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        spinRadialResolventKernel ℓ k p.1.1 p.1.2 p.2 * u p.2) :=
      ((spinRadialResolventKernel_envelope ℓ k hℓ).measurable.comp
        (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) from by fun_prop)).mul
        ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact fun t => spinRadialResolventAction_ae ℓ k hℓ t u

theorem spinRadialResolventAction_norm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ‖spinRadialResolventAction ℓ k hℓ t u‖ ≤
      (2 * spinRadialResidualConstant ℓ k / Real.sqrt t) * ‖u‖ := by
  have hC := spinRadialResidualConstant_pos ℓ k
  by_cases hT : t ≤ spinRadialResidualTime ℓ k
  · rw [spinRadialResolventAction, dif_pos (show t ∈ Ioc 0 (spinRadialResidualTime ℓ k) from ⟨ht, hT⟩)]
    have hn := (spinRadialResolventSchur ℓ k hℓ t ht hT).operator_norm_le
    have he : ‖(spinRadialResolventSchur ℓ k hℓ t ht hT).operator‖ ≤
        2 * spinRadialResidualConstant ℓ k / Real.sqrt t := by
      simpa only [spinRadialResolventSchur, measureHeatEnvelopeSchurKernel, Real.sqrt_mul_self (by positivity :
        0 ≤ 2 * spinRadialResidualConstant ℓ k / Real.sqrt t)] using hn
    exact ((spinRadialResolventSchur ℓ k hℓ t ht hT).operator.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg u))
  · rw [spinRadialResolventAction, dif_neg (show t ∉ Ioc 0 (spinRadialResidualTime ℓ k) from fun h => hT h.2),
      ContinuousLinearMap.zero_apply, norm_zero]
    positivity

end ArithCoh.Jorgenson.Degeneration.Spin
