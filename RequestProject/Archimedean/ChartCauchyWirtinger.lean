module

public import RequestProject.Archimedean.ChartCauchyKernel
public import RequestProject.Archimedean.ChartWirtinger

/-!
# The literal Wirtinger derivative of the Cauchy transform

The previously fixed coefficient `1/2 (D₁ + i Dᵢ)` commutes with the
proved derivative integral. This reduces the fundamental-solution problem
to the genuine singular-kernel integral against `localDbar f`; it does not
assume or prove that fundamental-solution identity here.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution

namespace ArithCoh.Archimedean

/-- The actual Wirtinger derivative passes under the Cauchy-kernel integral. -/
theorem cauchyTransform_localDbar {f : ℂ → ℂ}
    (hf : HasCompactSupport f) (hcont : ContDiff ℝ 1 f) (z : ℂ) :
    localDbar (cauchyTransform f) z =
      ∫ ζ : ℂ, cauchyKernel ζ * localDbar f (z - ζ) := by
  have hint := (hf.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ)
    cauchyKernel_locallyIntegrable (hcont.continuous_fderiv one_ne_zero) z
  rw [localDbar, (cauchyTransform_hasFDerivAt hf hcont z).fderiv]
  change dbarCoefficient (∫ ζ : ℂ,
    (ContinuousLinearMap.mul ℝ ℂ).precompR ℂ (cauchyKernel ζ)
      (fderiv ℝ f (z - ζ))) = _
  rw [← dbarCoefficient.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards with ζ
  change dbarCoefficient (cauchyKernel ζ • fderiv ℝ f (z - ζ)) = _
  simp only [map_smul, smul_eq_mul, localDbar]

/-- The same derivative identity stated in terms of the actual transform. -/
theorem cauchyTransform_localDbar_eq_transform {f : ℂ → ℂ}
    (hf : HasCompactSupport f) (hcont : ContDiff ℝ 1 f) :
    localDbar (cauchyTransform f) = cauchyTransform (localDbar f) := by
  funext z
  exact cauchyTransform_localDbar hf hcont z

end ArithCoh.Archimedean
