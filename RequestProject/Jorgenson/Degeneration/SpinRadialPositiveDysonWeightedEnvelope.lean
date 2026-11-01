module
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedGaussianEnvelope
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonEvolution

/-! The genuine positive-potential times series kernel has produced uniform
row/column/sup bounds for the original L2 time-convolution bridge. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def radialPositiveDysonEnvelopeConstant (ℓ k : ℝ) : ℝ :=
  radialPositiveWeightBound ℓ k * Real.exp (1 / 2)

theorem radialPositiveDysonWeightedKernel_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    Measurable (fun p : ℝ × ℝ × ℝ => radialPositiveDysonWeightedKernel ℓ k p.1 p.2.1 p.2.2) :=
  (((Complex.continuous_ofReal.comp (radialPositiveWeight_contDiff ℓ k hℓ).continuous).measurable).comp
    (measurable_fst.comp measurable_snd)).mul
      (Complex.continuous_ofReal.measurable.comp (radialPositiveDysonKernel_measurable ℓ k hℓ))

theorem radialPositiveDysonWeightedKernel_gaussian (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖radialPositiveDysonWeightedKernel ℓ k t x y‖ ≤
      (radialPositiveWeightBound ℓ k * Real.exp (t / 2)) * radialGaussianKernel t x y := by
  simp only [radialPositiveDysonWeightedKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (radialPositiveWeight_nonneg ℓ k hℓ x),
    abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ k hℓ ht x y)]
  have hh := mul_le_mul (radialPositiveWeight_le ℓ k hℓ x)
    (radialPositiveDysonKernel_uniform_gaussian ℓ k hℓ ht x y)
    (radialPositiveDysonKernel_nonneg ℓ k hℓ ht x y) (radialPositiveWeightBound_nonneg ℓ k)
  simpa only [mul_assoc] using hh

theorem radialPositiveDysonWeightedKernel_row_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : Integrable (radialPositiveDysonWeightedKernel ℓ k t x) := by
  have hm := (radialPositiveDysonWeightedKernel_measurable ℓ k hℓ).comp
    (show Measurable (fun y : ℝ => (t,x,y)) from by fun_prop)
  apply ((radialGaussianKernel_row_integrable t x).const_mul
    (radialPositiveWeightBound ℓ k * Real.exp (t / 2))).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun y => radialPositiveDysonWeightedKernel_gaussian ℓ k hℓ ht x y

theorem radialPositiveDysonWeightedKernel_column_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (y : ℝ) : Integrable (fun x => radialPositiveDysonWeightedKernel ℓ k t x y) := by
  have hm := (radialPositiveDysonWeightedKernel_measurable ℓ k hℓ).comp
    (show Measurable (fun x : ℝ => (t,x,y)) from by fun_prop)
  apply ((radialGaussianKernel_column_integrable t y).const_mul
    (radialPositiveWeightBound ℓ k * Real.exp (t / 2))).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun x => radialPositiveDysonWeightedKernel_gaussian ℓ k hℓ ht x y

theorem radialPositiveDysonWeightedKernel_envelope (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    MeasureHeatKernelEnvelope volume (radialPositiveDysonWeightedKernel ℓ k)
      (fun _ => radialPositiveDysonEnvelopeConstant ℓ k) 1 := by
  have hc {t : ℝ} (ht1 : t ≤ 1) : radialPositiveWeightBound ℓ k * Real.exp (t / 2) ≤
      radialPositiveDysonEnvelopeConstant ℓ k :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (radialPositiveWeightBound_nonneg ℓ k)
  refine ⟨radialPositiveDysonWeightedKernel_measurable ℓ k hℓ,
    fun _ _ _ => mul_nonneg (radialPositiveWeightBound_nonneg ℓ k) (Real.exp_pos _).le,?_,?_,?_,?_,?_⟩
  · exact fun t ht _ x => radialPositiveDysonWeightedKernel_row_integrable ℓ k hℓ ht x
  · exact fun t ht _ y => radialPositiveDysonWeightedKernel_column_integrable ℓ k hℓ ht y
  · intro t ht ht1 x
    calc
      _ ≤ ∫ y, (radialPositiveWeightBound ℓ k * Real.exp (t / 2)) * radialGaussianKernel t x y :=
        integral_mono (radialPositiveDysonWeightedKernel_row_integrable ℓ k hℓ ht x).norm
          ((radialGaussianKernel_row_integrable t x).const_mul _)
          (fun y => radialPositiveDysonWeightedKernel_gaussian ℓ k hℓ ht x y)
      _ = _ := by rw [integral_const_mul,radialGaussianKernel_row_mass ht,mul_one]
      _ ≤ _ := hc ht1
  · intro t ht ht1 y
    calc
      _ ≤ ∫ x, (radialPositiveWeightBound ℓ k * Real.exp (t / 2)) * radialGaussianKernel t x y :=
        integral_mono (radialPositiveDysonWeightedKernel_column_integrable ℓ k hℓ ht y).norm
          ((radialGaussianKernel_column_integrable t y).const_mul _)
          (fun x => radialPositiveDysonWeightedKernel_gaussian ℓ k hℓ ht x y)
      _ = _ := by rw [integral_const_mul,radialGaussianKernel_column_mass ht,mul_one]
      _ ≤ _ := hc ht1
  · intro t ht ht1 x y
    calc
      _ ≤ (radialPositiveWeightBound ℓ k * Real.exp (t / 2)) * radialGaussianKernel t x y :=
        radialPositiveDysonWeightedKernel_gaussian ℓ k hℓ ht x y
      _ ≤ radialPositiveDysonEnvelopeConstant ℓ k * (1 / t) :=
        mul_le_mul (hc ht1) (radialGaussianKernel_le_inv_time ht ht1 x y)
          (radialGaussianKernel_nonneg _ _ _) (mul_nonneg (radialPositiveWeightBound_nonneg ℓ k) (Real.exp_pos _).le)
      _ = _ := by ring

end ArithCoh.Jorgenson.Degeneration.Spin
