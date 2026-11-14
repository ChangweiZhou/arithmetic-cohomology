module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualSeries
public import RequestProject.Archimedean.HeatKernelParametrixSeriesEquation
public import RequestProject.Archimedean.HeatKernelParametrixSchur
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianStrongInitial

/-! # Literal local Volterra correction for the actual spin radial potential

The kernel and its L² integral operator are constructed from convergent actual
space-time integrals. Identification with the original spin heat operator and
bounds uniform in the degenerating length are separate remaining steps.
-/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def spinRadialCorrectedKernel (ℓ k t x y : ℝ) : ℂ :=
  measureHeatCorrectedKernel (volume : Measure ℝ)
    (fun s a b => (radialGaussianKernel s a b : ℂ)) (spinRadialResidualKernel ℓ k) t x y

theorem spinRadialCorrectionTerms_summable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    Summable (fun n => measureHeatParametrixTerm (volume : Measure ℝ)
      (fun s a b => (radialGaussianKernel s a b : ℂ)) (spinRadialResidualKernel ℓ k) n t x y) :=
  summable_measureHeatParametrixTerm volume zero_le_one (spinRadialResidualConstant_pos ℓ k).le
    spinRadialFreeGaussian_envelope (spinRadialResidual_envelope ℓ k hℓ) ht
    (hT.trans (min_le_left _ _)) (spinRadialResidual_small ℓ k hT) x y

theorem spinRadialCorrectedKernel_convolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    spinRadialCorrectedKernel ℓ k t x y = (radialGaussianKernel t x y : ℂ) -
      measureHeatConvolution (volume : Measure ℝ)
        (fun s a b => (radialGaussianKernel s a b : ℂ)) (spinRadialResidualSum ℓ k) t x y :=
  measureHeatCorrectedKernel_eq_sub_convolution volume zero_le_one (spinRadialResidualConstant_pos ℓ k).le
    spinRadialFreeGaussian_envelope (spinRadialResidual_envelope ℓ k hℓ) ht
    (hT.trans (min_le_left _ _)) (spinRadialResidual_small ℓ k hT) x y

def spinRadialCorrectionSchur (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) :=
  measureHeatParametrixSchurKernel volume zero_le_one (spinRadialResidualConstant_pos ℓ k).le
    spinRadialFreeGaussian_envelope (spinRadialResidual_envelope ℓ k hℓ) ht
    (hT.trans (min_le_left _ _)) (spinRadialResidual_small ℓ k hT)

def spinRadialCorrectedOperator (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) : RadialL2 →L[ℂ] RadialL2 :=
  radialGaussianOperator t ht - (spinRadialCorrectionSchur ℓ k hℓ t ht hT).operator

theorem spinRadialCorrectionOperator_norm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) :
    ‖(spinRadialCorrectionSchur ℓ k hℓ t ht hT).operator‖ ≤
      4 * spinRadialResidualConstant ℓ k * Real.sqrt t := by
  simpa only [mul_one] using measureHeatParametrixSchurKernel_operator_norm_le volume zero_le_one
    (spinRadialResidualConstant_pos ℓ k).le spinRadialFreeGaussian_envelope
    (spinRadialResidual_envelope ℓ k hℓ) ht (hT.trans (min_le_left _ _))
    (spinRadialResidual_small ℓ k hT) (spinRadialResidual_half ℓ k hT)

end ArithCoh.Jorgenson.Degeneration.Spin
