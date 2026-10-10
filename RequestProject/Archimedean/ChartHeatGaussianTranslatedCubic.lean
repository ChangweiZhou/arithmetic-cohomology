module

public import RequestProject.Archimedean.ChartHeatGaussianLinearMoments
public import RequestProject.Archimedean.ChartHeatGaussianQuadraticContractions

/-! A translated cubic Gaussian moment, derived from the genuine odd,
radial and quadratic moments. This is the conditional plane integral
needed for the second heat coefficient. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

def chartHeatRealDotCLM (m : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (m.re • Complex.reCLM + m.im • Complex.imCLM)

theorem chartHeatRealDotCLM_apply (m z : ℂ) :
    chartHeatRealDotCLM m z = ((z.re * m.re + z.im * m.im : ℝ) : ℂ) := by
  simp [chartHeatRealDotCLM, mul_comm]

theorem chartHeatRealDotCLM_trace (L : ℂ →L[ℝ] ℂ) (m : ℂ) :
    L 1 * chartHeatRealDotCLM m 1 + L Complex.I * chartHeatRealDotCLM m Complex.I =
      L m := by
  rw [chartHeat_realLinear_coordinate_expansion L m]
  simp only [chartHeatRealDotCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_mul, zero_mul, add_zero, zero_add]
  ring

theorem chartHeat_translated_cubic_expansion (L : ℂ →L[ℝ] ℂ) (z m : ℂ) :
    L (z + m) * (‖z + m‖ ^ 2 : ℂ) =
      L z * (‖z‖ ^ 2 : ℂ) + L m * (‖z‖ ^ 2 : ℂ) +
      2 * (L z * chartHeatRealDotCLM m z) +
      (2 * L m) * chartHeatRealDotCLM m z +
      (‖m‖ ^ 2 : ℂ) * L z + L m * (‖m‖ ^ 2 : ℂ) := by
  have hnorm : ‖z + m‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z.re * m.re + z.im * m.im) + ‖m‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im]
    ring
  rw [map_add, ← Complex.ofReal_pow, hnorm, chartHeatRealDotCLM_apply]
  push_cast
  ring

theorem chartHeatGaussian_translated_cubic_moment {a : ℝ} (ha : 0 < a)
    (L : ℂ →L[ℝ] ℂ) (m : ℂ) :
    Integrable (fun z : ℂ => L (z + m) * (‖z + m‖ ^ 2 : ℂ) *
      (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) ∧
    (∫ z : ℂ, L (z + m) * (‖z + m‖ ^ 2 : ℂ) *
      (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) =
      (Real.pi / a : ℂ) * L m * ((‖m‖ ^ 2 : ℂ) + 2 / a) := by
  let g : ℂ → ℂ := fun z => (Real.exp (-a * ‖z‖ ^ 2) : ℂ)
  let d := chartHeatRealDotCLM m
  let f₀ : ℂ → ℂ := fun z => L z * ((‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)
  let f₁ : ℂ → ℂ := fun z => L m * ((‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)
  let f₂ : ℂ → ℂ := fun z => 2 * ((L z * d z) * g z)
  let f₃ : ℂ → ℂ := fun z => (2 * L m) * (d z * g z)
  let f₄ : ℂ → ℂ := fun z => (‖m‖ ^ 2 : ℂ) * (L z * g z)
  let f₅ : ℂ → ℂ := fun z => (L m * (‖m‖ ^ 2 : ℂ)) * g z
  have h₀ : Integrable f₀ := by
    simpa [f₀] using integrable_chartHeatGaussian_linear_weighted ha 1 L
  have h₁ : Integrable f₁ := (integrable_chartHeatGaussian_norm_pow ha 2).ofReal.const_mul _
  have h₂ : Integrable f₂ := by
    simpa [f₂, g] using (integrable_chartHeatGaussian_linear_product_weighted ha 0 L d).const_mul 2
  have h₃ : Integrable f₃ := (integrable_chartHeatGaussian_linear ha d).const_mul _
  have h₄ : Integrable f₄ := (integrable_chartHeatGaussian_linear ha L).const_mul _
  have hg : Integrable g := by
    have hr : Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) := by
      simpa using integrable_chartHeatGaussian_norm_pow ha 0
    exact hr.ofReal
  have h₅ : Integrable f₅ := hg.const_mul _
  have heq (z : ℂ) : L (z + m) * (‖z + m‖ ^ 2 : ℂ) * g z =
      f₀ z + f₁ z + f₂ z + f₃ z + f₄ z + f₅ z := by
    rw [chartHeat_translated_cubic_expansion]
    dsimp [f₀, f₁, f₂, f₃, f₄, f₅, d, g]
    push_cast
    ring
  constructor
  · exact (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅).congr
      (Filter.Eventually.of_forall fun z => (heq z).symm)
  · have hi₀ : (∫ z, f₀ z) = 0 := by
      simpa [f₀] using integral_chartHeatGaussian_linear_weighted a 1 L
    have hi₁ : (∫ z, f₁ z) = L m * (Real.pi / a ^ 2 : ℂ) := by
      simp only [f₁, integral_const_mul, integral_complex_ofReal,
        integral_chartHeatGaussian_norm_sq ha, Complex.ofReal_div, Complex.ofReal_pow]
    have hi₂ : (∫ z, f₂ z) = (Real.pi / a ^ 2 : ℂ) * L m := by
      have h := integral_chartHeatGaussian_linear_product_weighted ha 0 L d
      simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
        pow_zero, one_mul, mul_one] at h
      dsimp [f₂]
      rw [integral_const_mul]
      change 2 * (∫ z : ℂ, (L z * d z) * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) = _
      rw [h, chartHeatRealDotCLM_trace]
      push_cast
      ring
    have hi₃ : (∫ z, f₃ z) = 0 := by
      simp only [f₃, g, integral_const_mul, integral_chartHeatGaussian_linear, mul_zero]
    have hi₄ : (∫ z, f₄ z) = 0 := by
      simp only [f₄, g, integral_const_mul, integral_chartHeatGaussian_linear, mul_zero]
    have hi₅ : (∫ z, f₅ z) = (L m * (‖m‖ ^ 2 : ℂ)) * (Real.pi / a : ℂ) := by
      simp only [f₅, g, integral_const_mul, integral_complex_ofReal,
        integral_chartHeatGaussian_mass ha, Complex.ofReal_div]
    calc
      _ = ∫ z, f₀ z + f₁ z + f₂ z + f₃ z + f₄ z + f₅ z :=
        integral_congr_ae (Filter.Eventually.of_forall heq)
      _ = (∫ z, f₀ z) + (∫ z, f₁ z) + (∫ z, f₂ z) +
          (∫ z, f₃ z) + (∫ z, f₄ z) + (∫ z, f₅ z) := by
        have h01 : (∫ z, f₀ z + f₁ z) = (∫ z, f₀ z) + ∫ z, f₁ z :=
          integral_add h₀ h₁
        have h012 : (∫ z, f₀ z + f₁ z + f₂ z) =
            (∫ z, f₀ z) + (∫ z, f₁ z) + ∫ z, f₂ z :=
          (integral_add (h₀.add h₁) h₂).trans
            (congrArg (fun t : ℂ => t + ∫ z, f₂ z) h01)
        have h0123 : (∫ z, f₀ z + f₁ z + f₂ z + f₃ z) =
            (∫ z, f₀ z) + (∫ z, f₁ z) + (∫ z, f₂ z) + ∫ z, f₃ z :=
          (integral_add ((h₀.add h₁).add h₂) h₃).trans
            (congrArg (fun t : ℂ => t + ∫ z, f₃ z) h012)
        have h01234 : (∫ z, f₀ z + f₁ z + f₂ z + f₃ z + f₄ z) =
            (∫ z, f₀ z) + (∫ z, f₁ z) + (∫ z, f₂ z) + (∫ z, f₃ z) + ∫ z, f₄ z :=
          (integral_add (((h₀.add h₁).add h₂).add h₃) h₄).trans
            (congrArg (fun t : ℂ => t + ∫ z, f₄ z) h0123)
        exact (integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) h₅).trans
          (congrArg (fun t : ℂ => t + ∫ z, f₅ z) h01234)
      _ = _ := by
        rw [hi₀, hi₁, hi₂, hi₃, hi₄, hi₅]
        simp only [div_eq_mul_inv]
        ring

end ArithCoh.Archimedean
