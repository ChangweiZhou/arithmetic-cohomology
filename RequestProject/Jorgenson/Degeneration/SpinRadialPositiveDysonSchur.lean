module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonMeasurability
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! The actual positive-series integral operator with produced uniform Schur
bounds. Equality with the original spin operator is not assumed. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialPositiveDysonKernel_row_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : Integrable (radialPositiveDysonKernel ℓ k t x) := by
  apply ((radialGaussianKernel_row_integrable t x).const_mul (Real.exp (t / 2))).mono'
    (((radialPositiveDysonKernel_spatial_measurable ℓ k hℓ t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  exact ae_of_all _ fun y => by
    change ‖radialPositiveDysonKernel ℓ k t x y‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht x y)]
    exact radialPositiveDysonKernel_uniform_gaussian ℓ k hℓ ht x y

theorem radialPositiveDysonKernel_column_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (y : ℝ) : Integrable (fun x => radialPositiveDysonKernel ℓ k t x y) := by
  apply ((radialGaussianKernel_column_integrable t y).const_mul (Real.exp (t / 2))).mono'
    (((radialPositiveDysonKernel_spatial_measurable ℓ k hℓ t).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖radialPositiveDysonKernel ℓ k t x y‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht x y)]
    exact radialPositiveDysonKernel_uniform_gaussian ℓ k hℓ ht x y

theorem radialPositiveDysonKernel_row_mass (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, radialPositiveDysonKernel ℓ k t x y) ≤ Real.exp (t / 2) := by
  calc
    _ ≤ ∫ y, Real.exp (t / 2) * radialGaussianKernel t x y :=
      integral_mono (radialPositiveDysonKernel_row_integrable ℓ k hℓ ht x)
        ((radialGaussianKernel_row_integrable t x).const_mul _)
        (fun y => radialPositiveDysonKernel_uniform_gaussian ℓ k hℓ ht x y)
    _ = _ := by rw [integral_const_mul,radialGaussianKernel_row_mass ht,mul_one]

theorem radialPositiveDysonKernel_column_mass (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x, radialPositiveDysonKernel ℓ k t x y) ≤ Real.exp (t / 2) := by
  calc
    _ ≤ ∫ x, Real.exp (t / 2) * radialGaussianKernel t x y :=
      integral_mono (radialPositiveDysonKernel_column_integrable ℓ k hℓ ht y)
        ((radialGaussianKernel_column_integrable t y).const_mul _)
        (fun x => radialPositiveDysonKernel_uniform_gaussian ℓ k hℓ ht x y)
    _ = _ := by rw [integral_const_mul,radialGaussianKernel_column_mass ht,mul_one]

def radialPositiveDysonSchur (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t) :
    ArithCoh.Archimedean.L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) where
  kernel x y := (radialPositiveDysonKernel ℓ k t x y : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp (radialPositiveDysonKernel_spatial_measurable ℓ k hℓ t)
  rowConstant := Real.exp (t / 2)
  columnConstant := Real.exp (t / 2)
  rowConstant_nonneg := (Real.exp_pos _).le
  columnConstant_nonneg := (Real.exp_pos _).le
  row_integrable x := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht x _)]
      using radialPositiveDysonKernel_row_integrable ℓ k hℓ ht x
  column_integrable y := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht _ y)]
      using radialPositiveDysonKernel_column_integrable ℓ k hℓ ht y
  row_bound x := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht x _)]
      using radialPositiveDysonKernel_row_mass ℓ k hℓ ht x
  column_bound y := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht _ y)]
      using radialPositiveDysonKernel_column_mass ℓ k hℓ ht y

def radialPositiveDysonOperator (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t) : RadialL2 →L[ℂ] RadialL2 :=
  (radialPositiveDysonSchur ℓ k hℓ t ht).operator

theorem radialPositiveDysonOperator_norm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t) :
    ‖radialPositiveDysonOperator ℓ k hℓ t ht‖ ≤ Real.exp (t / 2) := by
  simpa only [radialPositiveDysonSchur,← sq,Real.sqrt_sq (Real.exp_pos _).le] using
    (radialPositiveDysonSchur ℓ k hℓ t ht).operator_norm_le

theorem radialPositiveDysonOperator_ae (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t) (u : RadialL2) :
    (radialPositiveDysonOperator ℓ k hℓ t ht u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, (radialPositiveDysonKernel ℓ k t x y : ℂ) * u y :=
  (radialPositiveDysonSchur ℓ k hℓ t ht).coeFn_toL2 u

end ArithCoh.Jorgenson.Degeneration.Spin
