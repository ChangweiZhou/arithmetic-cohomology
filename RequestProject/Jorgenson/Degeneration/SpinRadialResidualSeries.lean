module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualEnvelope

/-! # Actual convergent spin-potential residual series on a produced time interval -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def spinRadialResidualSum (ℓ k t x y : ℝ) : ℂ :=
  measureHeatResidualSum (volume : Measure ℝ) (spinRadialResidualKernel ℓ k) t x y

theorem spinRadialResidualSeries_summable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    Summable (fun n => measureHeatLeftSignedResidual (volume : Measure ℝ)
      (spinRadialResidualKernel ℓ k) n t x y) := by
  exact summable_measureHeatLeftSignedResidual volume (spinRadialResidualConstant_pos ℓ k).le
    (spinRadialResidual_envelope ℓ k hℓ) ht
    (hT.trans (min_le_left _ _)) (spinRadialResidual_small ℓ k hT) x y

/-- The literal convergent residual sum satisfies the genuine space-time Volterra
identity on a produced nonempty interval. No kernel/solution identity is assumed. -/
theorem spinRadialResidualSum_equation (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    spinRadialResidualSum ℓ k t x y +
      measureHeatConvolution (volume : Measure ℝ) (spinRadialResidualKernel ℓ k)
        (spinRadialResidualSum ℓ k) t x y = spinRadialResidualKernel ℓ k t x y := by
  exact measureHeatResidualSum_equation volume (spinRadialResidualConstant_pos ℓ k).le
    (spinRadialResidual_envelope ℓ k hℓ) ht
    (hT.trans (min_le_left _ _)) (spinRadialResidual_small ℓ k hT) x y

end ArithCoh.Jorgenson.Degeneration.Spin
