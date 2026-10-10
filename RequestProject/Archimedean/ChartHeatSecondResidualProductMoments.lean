module

public import RequestProject.Archimedean.ChartHeatGaussianQuadraticContractions
public import Mathlib.Tactic.FieldSimp

/-! Exact single-plane contraction of the two residual polynomials remaining
in the conditioned second correction. Integrability and all moment values are
proved from the actual Gaussian contraction producers. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

def chartHeatSecondRadialLinearProduct (L : ℂ →L[ℝ] ℂ)
    (c₀ c₁ c₂ d₀ d₁ d₂ : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  ((c₀ + c₁ * (‖z‖ ^ 2 : ℂ)) * L z + c₂ * z) *
    ((d₀ + d₁ * (‖z‖ ^ 2 : ℂ)) * L z + d₂ * z) *
      (Real.exp (-a * ‖z‖ ^ 2) : ℂ)

/-- Contraction of two cubic residual polynomials. The complex-square drift
term integrates to zero by the actual quadratic contraction formula. -/
theorem chartHeatSecondRadialLinearProduct_moment {a : ℝ} (ha : 0 < a)
    (L : ℂ →L[ℝ] ℂ) (c₀ c₁ c₂ d₀ d₁ d₂ : ℂ) :
    Integrable (chartHeatSecondRadialLinearProduct L c₀ c₁ c₂ d₀ d₁ d₂ a) ∧
    (∫ z : ℂ, chartHeatSecondRadialLinearProduct L c₀ c₁ c₂ d₀ d₁ d₂ a z) =
      (((Real.pi / (2*a^2) : ℝ) : ℂ) * (c₀*d₀) +
        ((Real.pi / a^3 : ℝ) : ℂ) * (c₀*d₁+c₁*d₀) +
        ((3*Real.pi / a^4 : ℝ) : ℂ) * (c₁*d₁)) *
          (L 1 * L 1 + L Complex.I * L Complex.I) +
      (((Real.pi / (2*a^2) : ℝ) : ℂ) * (c₀*d₂+c₂*d₀) +
        ((Real.pi / a^3 : ℝ) : ℂ) * (c₁*d₂+c₂*d₁)) *
          (L 1 + Complex.I * L Complex.I) := by
  let idC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  let W (n : ℕ) (z : ℂ) : ℂ := ((‖z‖ ^ (2*n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)
  let f₀ : ℂ → ℂ := fun z => (c₀*d₀) * ((L z * L z) * W 0 z)
  let f₁ : ℂ → ℂ := fun z => (c₀*d₁+c₁*d₀) * ((L z * L z) * W 1 z)
  let f₂ : ℂ → ℂ := fun z => (c₁*d₁) * ((L z * L z) * W 2 z)
  let f₃ : ℂ → ℂ := fun z => (c₀*d₂+c₂*d₀) * ((L z * idC z) * W 0 z)
  let f₄ : ℂ → ℂ := fun z => (c₁*d₂+c₂*d₁) * ((L z * idC z) * W 1 z)
  let f₅ : ℂ → ℂ := fun z => (c₂*d₂) * ((idC z * idC z) * W 0 z)
  have h₀ : Integrable f₀ := (integrable_chartHeatGaussian_linear_product_weighted ha 0 L L).const_mul _
  have h₁ : Integrable f₁ := (integrable_chartHeatGaussian_linear_product_weighted ha 1 L L).const_mul _
  have h₂ : Integrable f₂ := (integrable_chartHeatGaussian_linear_product_weighted ha 2 L L).const_mul _
  have h₃ : Integrable f₃ := (integrable_chartHeatGaussian_linear_product_weighted ha 0 L idC).const_mul _
  have h₄ : Integrable f₄ := (integrable_chartHeatGaussian_linear_product_weighted ha 1 L idC).const_mul _
  have h₅ : Integrable f₅ := (integrable_chartHeatGaussian_linear_product_weighted ha 0 idC idC).const_mul _
  have h₀₁ : Integrable (fun z => f₀ z + f₁ z) := h₀.add h₁
  have h₀₁₂ : Integrable (fun z => f₀ z + f₁ z + f₂ z) := h₀₁.add h₂
  have h₀₁₂₃ : Integrable (fun z => f₀ z + f₁ z + f₂ z + f₃ z) := h₀₁₂.add h₃
  have h₀₁₂₃₄ : Integrable (fun z => f₀ z + f₁ z + f₂ z + f₃ z + f₄ z) := h₀₁₂₃.add h₄
  have heq (z : ℂ) : chartHeatSecondRadialLinearProduct L c₀ c₁ c₂ d₀ d₁ d₂ a z =
      f₀ z + f₁ z + f₂ z + f₃ z + f₄ z + f₅ z := by
    dsimp [chartHeatSecondRadialLinearProduct, f₀, f₁, f₂, f₃, f₄, f₅, W, idC]
    push_cast
    ring
  refine ⟨(h₀₁₂₃₄.add h₅).congr (Filter.Eventually.of_forall fun z => (heq z).symm), ?_⟩
  have hi₁ : (∫ z, f₀ z + f₁ z) = (∫ z, f₀ z) + ∫ z, f₁ z := integral_add h₀ h₁
  have hi₂ : (∫ z, f₀ z + f₁ z + f₂ z) = (∫ z, f₀ z + f₁ z) + ∫ z, f₂ z := integral_add h₀₁ h₂
  have hi₃ : (∫ z, f₀ z + f₁ z + f₂ z + f₃ z) =
      (∫ z, f₀ z + f₁ z + f₂ z) + ∫ z, f₃ z := integral_add h₀₁₂ h₃
  have hi₄ : (∫ z, f₀ z + f₁ z + f₂ z + f₃ z + f₄ z) =
      (∫ z, f₀ z + f₁ z + f₂ z + f₃ z) + ∫ z, f₄ z := integral_add h₀₁₂₃ h₄
  have hi₅ : (∫ z, f₀ z + f₁ z + f₂ z + f₃ z + f₄ z + f₅ z) =
      (∫ z, f₀ z + f₁ z + f₂ z + f₃ z + f₄ z) + ∫ z, f₅ z := integral_add h₀₁₂₃₄ h₅
  simp_rw [heq]
  rw [hi₅, hi₄, hi₃, hi₂, hi₁]
  dsimp only [f₀, f₁, f₂, f₃, f₄, f₅, W]
  simp only [integral_const_mul]
  rw [integral_chartHeatGaussian_linear_product_weighted ha 0 L L,
    integral_chartHeatGaussian_linear_product_weighted ha 1 L L,
    integral_chartHeatGaussian_linear_product_weighted ha 2 L L,
    integral_chartHeatGaussian_linear_product_weighted ha 0 L idC,
    integral_chartHeatGaussian_linear_product_weighted ha 1 L idC,
    integral_chartHeatGaussian_linear_product_weighted ha 0 idC idC]
  dsimp [idC]
  norm_num [Nat.factorial, Complex.I_mul_I]
  push_cast
  ring

end ArithCoh.Archimedean
