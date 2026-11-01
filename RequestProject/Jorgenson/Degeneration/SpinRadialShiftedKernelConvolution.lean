module
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedKernelEquation
public import RequestProject.Archimedean.HeatKernelMassSupConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The produced normalized-time equation is the standard literal heat
convolution used by the accepted L2 Fubini bridge. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def radialShiftedGaussianComplexKernel (M t x y : ℝ) : ℂ := (radialShiftedGaussianKernel M t x y : ℂ)
def radialPositiveDysonWeightedKernel (ℓ k t x y : ℝ) : ℂ :=
  (radialPositiveWeight ℓ k x : ℂ) * (radialPositiveDysonKernel ℓ k t x y : ℂ)

theorem radialPositiveDysonKernel_standard_convolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (radialPositiveDysonKernel ℓ k t x y : ℂ) -
      radialShiftedGaussianComplexKernel (radialPotentialBound ℓ k) t x y =
    measureHeatConvolution volume (radialShiftedGaussianComplexKernel (radialPotentialBound ℓ k))
      (radialPositiveDysonWeightedKernel ℓ k) t x y := by
  let M := radialPotentialBound ℓ k
  let f : ℝ → ℝ := fun s => ∫ z, radialShiftedGaussianKernel M (t - s) x z *
    radialPositiveWeight ℓ k z * radialPositiveDysonKernel ℓ k s z y
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t
  have hc : t * (∫ u in Ioo (0 : ℝ) 1, f (t * u)) = ∫ s in Ioo 0 t, f s := by
    simpa only [mul_zero,mul_one,intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,smul_eq_mul] using he
  have hf (u : ℝ) : f (t * u) = ∫ z, radialShiftedGaussianKernel M (t * (1 - u)) x z *
      radialPositiveWeight ℓ k z * radialPositiveDysonKernel ℓ k (t * u) z y := by
    dsimp only [f]
    congr 1
    funext z
    congr 3
    ring
  simp_rw [hf] at hc
  have hh := radialPositiveDysonKernel_shifted_equation ℓ k hℓ ht x y
  change radialPositiveDysonKernel ℓ k t x y = radialShiftedGaussianKernel M t x y + _ at hh
  rw [hc] at hh
  have hr : radialPositiveDysonKernel ℓ k t x y - radialShiftedGaussianKernel M t x y =
      ∫ s in Ioo 0 t, f s := by linarith only [hh]
  change (radialPositiveDysonKernel ℓ k t x y : ℂ) - (radialShiftedGaussianKernel M t x y : ℂ) = _
  rw [← Complex.ofReal_sub,hr]
  change (↑(∫ s in Ioo 0 t, f s) : ℂ) = ∫ s in Ioo 0 t, ∫ z,
    (radialShiftedGaussianKernel M (t - s) x z : ℂ) *
      ((radialPositiveWeight ℓ k z : ℂ) * (radialPositiveDysonKernel ℓ k s z y : ℂ))
  simp_rw [← Complex.ofReal_mul,← mul_assoc]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun s => integral_complex_ofReal.symm

end ArithCoh.Jorgenson.Degeneration.Spin
