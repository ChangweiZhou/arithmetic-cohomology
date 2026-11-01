module
public import RequestProject.Jorgenson.Degeneration.SpinRadialEnvelopeFamilies
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedKernel

/-! # The actual correction and residual-difference kernels are time convolutions -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem spinRadialResolventKernel_eq_sum (ℓ k : ℝ) {s : ℝ} (hs : 0 < s)
    (hsT : s ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    spinRadialResolventKernel ℓ k s x y = spinRadialResidualSum ℓ k s x y :=
  measureHeatResidualSumLocal_eq volume _ _ _ hs hsT x y

theorem spinRadialConvolution_local_sum (ℓ k : ℝ) (K : ℝ → ℝ → ℝ → ℂ)
    {t : ℝ} (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    measureHeatConvolution volume K (spinRadialResidualSum ℓ k) t x y =
      measureHeatConvolution volume K (spinRadialResolventKernel ℓ k) t x y := by
  unfold measureHeatConvolution
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  unfold spatialKernelCompose
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change K (t - s) x z * spinRadialResidualSum ℓ k s z y =
      K (t - s) x z * spinRadialResolventKernel ℓ k s z y
    rw [spinRadialResolventKernel_eq_sum ℓ k hs.1 (hs.2.le.trans hT)]

theorem spinRadialCorrectionSchur_kernel_convolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    (spinRadialCorrectionSchur ℓ k hℓ t ht hT).kernel x y =
      measureHeatConvolution volume (fun s a b => (radialGaussianKernel s a b : ℂ))
        (spinRadialResolventKernel ℓ k) t x y := by
  rw [← spinRadialConvolution_local_sum ℓ k _ hT]
  have hh := measureHeatConvolution_parametrixResidualSum volume zero_le_one
    (spinRadialResidualConstant_pos ℓ k).le spinRadialFreeGaussian_envelope
    (spinRadialResidual_envelope ℓ k hℓ) ht (hT.trans (min_le_left _ _))
    (spinRadialResidual_small ℓ k hT) x y
  exact hh.symm

theorem spinRadialResidualDifference_kernel_convolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    ((spinRadialResidualSchur ℓ k hℓ t ht).difference (spinRadialResolventSchur ℓ k hℓ t ht hT)).kernel x y =
      measureHeatConvolution volume (spinRadialResidualKernel ℓ k)
        (spinRadialResolventKernel ℓ k) t x y := by
  change spinRadialResidualKernel ℓ k t x y - spinRadialResolventKernel ℓ k t x y = _
  rw [spinRadialResolventKernel_eq_sum ℓ k ht hT, ← spinRadialConvolution_local_sum ℓ k _ hT]
  have hh := spinRadialResidualSum_equation ℓ k hℓ ht hT x y
  linear_combination -hh

end ArithCoh.Jorgenson.Degeneration.Spin
