module

public import RequestProject.Archimedean.ChartHeatOriginalFirstJointIntegrability
public import RequestProject.Archimedean.ChartHeatOriginalSecondJointIntegrability

/-! Exact cutoff powers and source-density factors for the localized Q and
unit-residual pair. These are algebraic identities of the literal original
weighted densities, with both intermediate AH weights retained. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatFirstDiagonalDensity_squared_localized {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (ψ : 𝓓(Ω, ℝ)) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {x z : ℂ} (hψx : ψ x = 1)
    (hAx : A x ≠ 0) (hHx : H x ≠ 0) (hAz : A z ≠ 0) (hHz : H z ≠ 0) :
    (ψ z : ℂ)^2 * chartHeatFirstDiagonalDensity A H u v x z =
      (((A x*H x : ℝ) : ℂ)⁻¹) *
        (chartHeatLocalizedFirstKernel A ψ u x z * chartHeatLocalizedUnitResidual A H ψ v z x) := by
  unfold chartHeatFirstDiagonalDensity
  rw [chartCutoffFrozenHeatKernel_one]
  simp only [chartHeatLocalizedFirstKernel, chartHeatLocalizedUnitResidual,
    if_pos hu, if_pos hv, chartSourceFrozenHeatKernel, hψx, one_mul, mul_one,
    Complex.ofReal_one]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hAx, Complex.ofReal_ne_zero.mpr hHx,
    Complex.ofReal_ne_zero.mpr hAz, Complex.ofReal_ne_zero.mpr hHz]
  <;> ring

theorem chartHeatSecondDiagonalDensity_squared_localized {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (ψ : 𝓓(Ω, ℝ)) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) {x z y : ℂ} (hψx : ψ x = 1)
    (hAx : A x ≠ 0) (hHx : H x ≠ 0) (hAz : A z ≠ 0) (hHz : H z ≠ 0) :
    ((ψ z : ℂ)^2 * (ψ y : ℂ)^2) * chartHeatSecondDiagonalDensity A H u v w x z y =
      (((A x*H x : ℝ) : ℂ)⁻¹) *
        (chartHeatLocalizedFirstKernel A ψ u x z *
          (chartHeatLocalizedUnitResidual A H ψ v z y * chartHeatLocalizedUnitResidual A H ψ w y x)) := by
  unfold chartHeatSecondDiagonalDensity
  rw [chartCutoffFrozenHeatKernel_one]
  simp only [chartHeatLocalizedFirstKernel, chartHeatLocalizedUnitResidual,
    if_pos hu, if_pos hv, if_pos hw, chartSourceFrozenHeatKernel,
    hψx, one_mul, mul_one, Complex.ofReal_one]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hAx, Complex.ofReal_ne_zero.mpr hHx,
    Complex.ofReal_ne_zero.mpr hAz, Complex.ofReal_ne_zero.mpr hHz]
  <;> ring

end ArithCoh.Archimedean
