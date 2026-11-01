module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianBridge
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEnvelope
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveWeight
public import Mathlib.MeasureTheory.Integral.Prod

/-! Actual positive-potential Gaussian compositions. The bound retains the
Gaussian in the distance variable, rather than discarding it for a supremum. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

def radialPositiveGaussianCompose (t s x y : ℝ) : ℝ :=
  ∫ z, radialGaussianKernel t x z * radialPositiveWeight ℓ k z * radialGaussianKernel s z y

include hℓ

theorem radialPositiveGaussianCompose_integrable {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    Integrable (fun z => radialGaussianKernel t x z * radialPositiveWeight ℓ k z * radialGaussianKernel s z y) := by
  have hm : Continuous (fun z => radialGaussianKernel t x z * radialPositiveWeight ℓ k z * radialGaussianKernel s z y) :=
    (((radialGaussianKernel_joint_continuous t).comp (continuous_const.prodMk continuous_id)).mul
      (radialPositiveWeight_contDiff ℓ k hℓ).continuous).mul
        ((radialGaussianKernel_joint_continuous s).comp (continuous_id.prodMk continuous_const))
  apply ((radialGaussianKernel_product_integrable ht hs x y).const_mul (radialPositiveWeightBound ℓ k)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg t x z) (radialPositiveWeight_nonneg ℓ k hℓ z)) (radialGaussianKernel_nonneg s z y))]
    have h := mul_le_mul_of_nonneg_left (radialPositiveWeight_le ℓ k hℓ z) (radialGaussianKernel_nonneg t x z)
    have hh := mul_le_mul_of_nonneg_right h (radialGaussianKernel_nonneg s z y)
    nlinarith only [hh]

theorem radialPositiveGaussianCompose_nonneg (t s x y : ℝ) :
    0 ≤ radialPositiveGaussianCompose ℓ k t s x y := by
  apply integral_nonneg
  intro z
  exact mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg t x z) (radialPositiveWeight_nonneg ℓ k hℓ z)) (radialGaussianKernel_nonneg s z y)

theorem radialPositiveGaussianCompose_bound {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    radialPositiveGaussianCompose ℓ k t s x y ≤
      radialPositiveWeightBound ℓ k * radialGaussianKernel (t + s) x y := by
  calc
    _ ≤ ∫ z, radialPositiveWeightBound ℓ k * (radialGaussianKernel t x z * radialGaussianKernel s z y) := by
      apply integral_mono (radialPositiveGaussianCompose_integrable ℓ k hℓ ht hs x y)
        ((radialGaussianKernel_product_integrable ht hs x y).const_mul _)
      intro z
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (radialPositiveWeight_le ℓ k hℓ z) (radialGaussianKernel_nonneg t x z))
        (radialGaussianKernel_nonneg s z y)
      nlinarith only [hh]
    _ = _ := by rw [integral_const_mul,radialGaussianKernel_spatial_convolution ht hs]

end ArithCoh.Jorgenson.Degeneration.Spin
