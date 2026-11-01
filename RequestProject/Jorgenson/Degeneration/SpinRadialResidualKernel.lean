module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEnvelope
public import RequestProject.Jorgenson.Degeneration.SpinRadialPotentialMultiplier

/-! # The actual bounded-potential residual of the free radial Gaussian -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

def spinRadialResidualKernel (ℓ k t x y : ℝ) : ℂ :=
  (radialPotential ℓ k x : ℂ) * (radialGaussianKernel t x y : ℂ)

theorem radialPotentialBound_nonneg (ℓ k : ℝ) : 0 ≤ radialPotentialBound ℓ k :=
  add_nonneg (sq_nonneg _) (abs_nonneg _)

theorem spinRadialResidualKernel_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    Measurable (fun v : ℝ × ℝ × ℝ => spinRadialResidualKernel ℓ k v.1 v.2.1 v.2.2) := by
  exact ((Complex.continuous_ofReal.comp (radialPotential_contDiff hℓ k).continuous).measurable.comp
    (measurable_fst.comp measurable_snd)).mul
      (Complex.continuous_ofReal.measurable.comp radialGaussianKernel_spaceTime_measurable)

theorem spinRadialResidualKernel_norm_le (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t x y : ℝ) :
    ‖spinRadialResidualKernel ℓ k t x y‖ ≤ radialPotentialBound ℓ k * radialGaussianKernel t x y := by
  simp only [spinRadialResidualKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (radialGaussianKernel_nonneg t x y)]
  exact mul_le_mul_of_nonneg_right (radialPotential_abs_bound hℓ k x) (radialGaussianKernel_nonneg t x y)

theorem spinRadialResidualKernel_row_integrable (ℓ k : ℝ) (t x : ℝ) :
    Integrable (spinRadialResidualKernel ℓ k t x) :=
  (radialGaussianKernel_row_integrable t x).ofReal.const_mul (radialPotential ℓ k x : ℂ)

theorem spinRadialResidualKernel_column_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t y : ℝ) :
    Integrable (fun x => spinRadialResidualKernel ℓ k t x y) := by
  apply ((radialGaussianKernel_column_integrable t y).const_mul (radialPotentialBound ℓ k)).mono'
  · exact ((Complex.continuous_ofReal.comp (radialPotential_contDiff hℓ k).continuous).mul
      (Complex.continuous_ofReal.comp (radialGaussianKernel_joint_continuous t) |>.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · exact ae_of_all _ (fun x => spinRadialResidualKernel_norm_le ℓ k hℓ t x y)

theorem spinRadialResidualKernel_row_mass (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, ‖spinRadialResidualKernel ℓ k t x y‖) ≤ radialPotentialBound ℓ k := by
  calc
    _ ≤ ∫ y, radialPotentialBound ℓ k * radialGaussianKernel t x y :=
      integral_mono (spinRadialResidualKernel_row_integrable ℓ k t x).norm
        ((radialGaussianKernel_row_integrable t x).const_mul (radialPotentialBound ℓ k))
        (fun y => spinRadialResidualKernel_norm_le ℓ k hℓ t x y)
    _ = _ := by rw [integral_const_mul, radialGaussianKernel_row_mass ht, mul_one]

theorem spinRadialResidualKernel_column_mass (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x, ‖spinRadialResidualKernel ℓ k t x y‖) ≤ radialPotentialBound ℓ k := by
  calc
    _ ≤ ∫ x, radialPotentialBound ℓ k * radialGaussianKernel t x y :=
      integral_mono (spinRadialResidualKernel_column_integrable ℓ k hℓ t y).norm
        ((radialGaussianKernel_column_integrable t y).const_mul (radialPotentialBound ℓ k))
        (fun x => spinRadialResidualKernel_norm_le ℓ k hℓ t x y)
    _ = _ := by rw [integral_const_mul, radialGaussianKernel_column_mass ht, mul_one]

theorem spinRadialResidualKernel_sup (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖spinRadialResidualKernel ℓ k t x y‖ ≤ radialPotentialBound ℓ k / Real.sqrt t := by
  exact (spinRadialResidualKernel_norm_le ℓ k hℓ t x y).trans
    (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (radialGaussianKernel_le_inv_sqrt ht x y) (radialPotentialBound_nonneg ℓ k))

end ArithCoh.Jorgenson.Degeneration.Spin
