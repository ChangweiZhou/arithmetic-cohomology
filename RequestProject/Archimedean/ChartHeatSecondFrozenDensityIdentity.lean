module

public import RequestProject.Archimedean.ChartHeatSecondDiagonalCoefficient
public import RequestProject.Archimedean.ChartHeatSecondDensityRemainder

/-! Exact identification of the frozen metric density with the genuinely
integrable right-associated Q̂*(J*J) coefficient, including both AH weights. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem chartHeatSecondFrozenProduct_density (A H : ℂ → ℝ) (x : ℂ)
    (hAx : A x ≠ 0) (hHx : H x ≠ 0) {u v w : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (p q : ℂ) :
    (((A x * H x) ^ 2 : ℝ) : ℂ) *
      (chartHeatSecondFrozenKernel A H x u 0 p *
        (chartHeatSecondFrozenResidualJet A H x v p q *
          chartHeatSecondFrozenResidualJet A H x w q 0)) =
      chartHeatSecondFrozenMetricDensity A H x u v w p q := by
  have he : (Real.exp (-(A x/u) * ‖p‖^2) : ℂ) *
      (Real.exp (-(A x/v) * ‖p-q‖^2) : ℂ) *
      (Real.exp (-(A x/w) * ‖q‖^2) : ℂ) =
      (Real.exp (-A x * chartHeatSecondGaussianEnergy u v w p q) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    unfold chartHeatSecondGaussianEnergy
    ring
  calc
    _ = (((Real.pi ^ 3 * H x * u * v * w)⁻¹ : ℝ) : ℂ) *
        (chartHeatSecondLinearAmplitude A H x v p q *
          chartHeatSecondLinearAmplitude A H x w q 0) *
        ((Real.exp (-(A x/u) * ‖p‖^2) : ℂ) *
          (Real.exp (-(A x/v) * ‖p-q‖^2) : ℂ) *
          (Real.exp (-(A x/w) * ‖q‖^2) : ℂ)) := by
      unfold chartHeatSecondFrozenKernel chartHeatSecondFrozenResidualJet chartHeatSecondLinearAmplitude
      simp only [zero_sub, norm_neg, sub_zero]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.ofReal_ne_zero.mpr hAx, Complex.ofReal_ne_zero.mpr hHx,
        Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
        Complex.ofReal_ne_zero.mpr hw]
      <;> ring
    _ = _ := by
      rw [he]
      unfold chartHeatSecondFrozenMetricDensity chartHeatSecondFrozenNumerator
      ring

def chartHeatSecondFrozenMetricProduct (A H : ℂ → ℝ) (x : ℂ)
    (z : (ℝ × ℝ) × (ℂ × ℂ)) : ℂ :=
  if z.1.2 < z.1.1 then
    chartHeatSecondFrozenMetricDensity A H x (1-z.1.1) (z.1.1-z.1.2) z.1.2 z.2.1 z.2.2
  else 0

theorem chartHeatSecondFrozenMetricProduct_ae_jet (A H : ℂ → ℝ) (x : ℂ)
    (hAx : A x ≠ 0) (hHx : H x ≠ 0) :
    chartHeatSecondFrozenMetricProduct A H x =ᵐ[chartHeatSecondUnitProductMeasure]
      chartHeatSecondDiagonalJetIntegrand A H x := by
  have htimes : ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2 ∈ Ioo (0 : ℝ) 1 := by
    have h : ∀ᵐ v : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) 1)), v.1 ∈ Ioo (0 : ℝ) 1 ∧ v.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    exact Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [htimes] with z hz
  by_cases hrs : z.1.2 < z.1.1
  · simp only [chartHeatSecondFrozenMetricProduct, chartHeatSecondDiagonalJetIntegrand,
      measureHeatSecondProduct, if_pos hrs]
    exact (chartHeatSecondFrozenProduct_density A H x hAx hHx
      (sub_pos.mpr hz.1.2).ne' (sub_pos.mpr hrs).ne' hz.2.1.ne' z.2.1 z.2.2).symm
  · simp only [chartHeatSecondFrozenMetricProduct, chartHeatSecondDiagonalJetIntegrand,
      measureHeatSecondProduct, if_neg hrs, mul_zero]

end ArithCoh.Archimedean
