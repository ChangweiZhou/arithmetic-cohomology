module

public import RequestProject.Archimedean.ChartHeatGaussianTranslatedCubic

/-! Exact Gaussian integration of the translated residual polynomial.
The translation, differential and drift are actual arguments; the moment
values and all absolute integrability statements are derived. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

theorem chartHeatGaussian_translated_residual_moment {rate : ℝ} (hrate : 0 < rate)
    (a v : ℝ) (L : ℂ →L[ℝ] ℂ) (c m : ℂ) :
    Integrable (fun z : ℂ =>
      (L (z + m) * ((-1 / v + a * ‖z + m‖ ^ 2 / v ^ 2 : ℝ) : ℂ) +
        ((a / v : ℝ) : ℂ) * c * (z + m)) *
          (Real.exp (-rate * ‖z‖ ^ 2) : ℂ)) ∧
    (∫ z : ℂ,
      (L (z + m) * ((-1 / v + a * ‖z + m‖ ^ 2 / v ^ 2 : ℝ) : ℂ) +
        ((a / v : ℝ) : ℂ) * c * (z + m)) *
          (Real.exp (-rate * ‖z‖ ^ 2) : ℂ)) =
      (Real.pi / rate : ℂ) *
        (L m * ((-1 / v : ℝ) + a / v ^ 2 * ((‖m‖ ^ 2 : ℂ) + 2 / rate)) +
          (a / v : ℂ) * c * m) := by
  let g : ℂ → ℂ := fun z => (Real.exp (-rate * ‖z‖ ^ 2) : ℂ)
  let f₀ : ℂ → ℂ := fun z => ((-1 / v : ℝ) : ℂ) * (L (z + m) * g z)
  let f₁ : ℂ → ℂ := fun z => ((a / v ^ 2 : ℝ) : ℂ) *
    (L (z + m) * (‖z + m‖ ^ 2 : ℂ) * g z)
  let f₂ : ℂ → ℂ := fun z => (((a / v : ℝ) : ℂ) * c) * ((z + m) * g z)
  have h₀ : Integrable f₀ := (integrable_chartHeatGaussian_translated_linear hrate L m).const_mul _
  have h₁ : Integrable f₁ := (chartHeatGaussian_translated_cubic_moment hrate L m).1.const_mul _
  have hid : Integrable (fun z : ℂ => (z + m) * g z) :=
    integrable_chartHeatGaussian_translated_linear hrate (ContinuousLinearMap.id ℝ ℂ) m
  have h₂ : Integrable f₂ := hid.const_mul _
  have heq (z : ℂ) :
      (L (z + m) * ((-1 / v + a * ‖z + m‖ ^ 2 / v ^ 2 : ℝ) : ℂ) +
        ((a / v : ℝ) : ℂ) * c * (z + m)) * g z = f₀ z + f₁ z + f₂ z := by
    dsimp [f₀, f₁, f₂]
    push_cast
    ring
  constructor
  · exact ((h₀.add h₁).add h₂).congr (Filter.Eventually.of_forall fun z => (heq z).symm)
  · have hi₀ : (∫ z, f₀ z) = ((-1 / v : ℝ) : ℂ) * (Real.pi / rate : ℂ) * L m := by
      dsimp [f₀, g]
      rw [integral_const_mul, integral_chartHeatGaussian_translated_linear hrate]
      ring
    have hi₁ : (∫ z, f₁ z) = ((a / v ^ 2 : ℝ) : ℂ) *
        ((Real.pi / rate : ℂ) * L m * ((‖m‖ ^ 2 : ℂ) + 2 / rate)) := by
      dsimp [f₁, g]
      rw [integral_const_mul, (chartHeatGaussian_translated_cubic_moment hrate L m).2]
    have hi₂ : (∫ z, f₂ z) = (((a / v : ℝ) : ℂ) * c) * ((Real.pi / rate : ℂ) * m) := by
      dsimp [f₂, g]
      rw [integral_const_mul]
      exact congrArg (fun t : ℂ => (((a / v : ℝ) : ℂ) * c) * t)
        (integral_chartHeatGaussian_translated_linear hrate (ContinuousLinearMap.id ℝ ℂ) m)
    calc
      _ = ∫ z, f₀ z + f₁ z + f₂ z :=
        integral_congr_ae (Filter.Eventually.of_forall heq)
      _ = (∫ z, f₀ z) + (∫ z, f₁ z) + ∫ z, f₂ z :=
        (integral_add (h₀.add h₁) h₂).trans
          (congrArg (fun t : ℂ => t + ∫ z, f₂ z) (integral_add h₀ h₁))
      _ = _ := by
        rw [hi₀, hi₁, hi₂]
        push_cast
        ring

end ArithCoh.Archimedean
