module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianBridge
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEnvelope
public import Mathlib.MeasureTheory.Integral.Prod

/-! The actual bridge product is jointly integrable in space and normalized
insertion time, despite the individual endpoint Gaussian singularities. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianTimeBridge (t x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialGaussianKernel (t * (1 - p.1)) x p.2 * radialGaussianKernel (t * p.1) p.2 y

theorem radialGaussianTimeBridge_measurable (t x y : ℝ) :
    Measurable (radialGaussianTimeBridge t x y) := by
  have ha : Measurable (fun p : ℝ × ℝ => (t * (1 - p.1),x,p.2)) := by fun_prop
  have hb : Measurable (fun p : ℝ × ℝ => (t * p.1,p.2,y)) := by fun_prop
  exact (radialGaussianKernel_spaceTime_measurable.comp ha).mul
    (radialGaussianKernel_spaceTime_measurable.comp hb)

theorem radialGaussianTimeBridge_nonneg (t x y : ℝ) (p : ℝ × ℝ) :
    0 ≤ radialGaussianTimeBridge t x y p :=
  mul_nonneg (radialGaussianKernel_nonneg _ _ _) (radialGaussianKernel_nonneg _ _ _)

theorem radialGaussianTimeBridge_row_integral {t : ℝ} (ht : 0 < t) (x y : ℝ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ z, radialGaussianTimeBridge t x y (u,z)) = radialGaussianKernel t x y := by
  have hh := radialGaussianKernel_spatial_convolution (mul_pos ht (sub_pos.mpr hu.2))
    (mul_pos ht hu.1) x y
  convert hh using 1 <;> congr 1 <;> ring

theorem radialGaussianTimeBridge_integrable {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Integrable (radialGaussianTimeBridge t x y)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  apply (integrable_prod_iff (radialGaussianTimeBridge_measurable t x y).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact radialGaussianKernel_product_integrable (mul_pos ht (sub_pos.mpr hu.2)) (mul_pos ht hu.1) x y
  · apply (integrable_const (radialGaussianKernel t x y)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (radialGaussianTimeBridge_nonneg t x y _)]
    exact (radialGaussianTimeBridge_row_integral ht x y hu).symm

end ArithCoh.Jorgenson.Degeneration.Spin
