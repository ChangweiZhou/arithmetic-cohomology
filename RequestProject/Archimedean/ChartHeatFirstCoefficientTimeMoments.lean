module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Ring

/-! Exact low-degree time integration used after the genuine planar Gaussian
contractions of the first diagonal coefficient. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem integral_chartHeatTime_complex_pow (n : ℕ) :
    (∫ v in Ioo (0 : ℝ) 1, ((v^n : ℝ) : ℂ)) = ((1 / (n+1 : ℝ) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal]
  have h := _root_.integral_pow (a := (0 : ℝ)) (b := 1) n
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  simp

/-- A finite cubic time polynomial, with complex coefficients. -/
theorem integral_chartHeatTime_complex_cubic (c₀ c₁ c₂ c₃ : ℂ) :
    (∫ v in Ioo (0 : ℝ) 1,
      c₀ * ((v^0 : ℝ) : ℂ) + c₁ * ((v^1 : ℝ) : ℂ) +
        c₂ * ((v^2 : ℝ) : ℂ) + c₃ * ((v^3 : ℝ) : ℂ)) =
      c₀ + c₁/2 + c₂/3 + c₃/4 := by
  have hp (n : ℕ) : IntegrableOn (fun v : ℝ => ((v^n : ℝ) : ℂ)) (Ioo 0 1) :=
    ((Complex.continuous_ofReal.comp (continuous_id.pow n)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have h₀ := (hp 0).const_mul c₀
  have h₁ := (hp 1).const_mul c₁
  have h₂ := (hp 2).const_mul c₂
  have h₃ := (hp 3).const_mul c₃
  have h₀₁ : Integrable (fun v : ℝ =>
      c₀ * ((v^0 : ℝ) : ℂ) + c₁ * ((v^1 : ℝ) : ℂ))
      (volume.restrict (Ioo 0 1)) := h₀.add h₁
  have h₀₁₂ : Integrable (fun v : ℝ =>
      c₀ * ((v^0 : ℝ) : ℂ) + c₁ * ((v^1 : ℝ) : ℂ) + c₂ * ((v^2 : ℝ) : ℂ))
      (volume.restrict (Ioo 0 1)) := h₀₁.add h₂
  calc
    _ = (∫ v in Ioo (0 : ℝ) 1,
        c₀ * ((v^0 : ℝ) : ℂ) + c₁ * ((v^1 : ℝ) : ℂ) + c₂ * ((v^2 : ℝ) : ℂ)) +
        ∫ v in Ioo (0 : ℝ) 1, c₃ * ((v^3 : ℝ) : ℂ) := integral_add h₀₁₂ h₃
    _ = ((∫ v in Ioo (0 : ℝ) 1,
        c₀ * ((v^0 : ℝ) : ℂ) + c₁ * ((v^1 : ℝ) : ℂ)) +
        ∫ v in Ioo (0 : ℝ) 1, c₂ * ((v^2 : ℝ) : ℂ)) +
        ∫ v in Ioo (0 : ℝ) 1, c₃ * ((v^3 : ℝ) : ℂ) := by
      congr 1
      exact integral_add h₀₁ h₂
    _ = (((∫ v in Ioo (0 : ℝ) 1, c₀ * ((v^0 : ℝ) : ℂ)) +
        ∫ v in Ioo (0 : ℝ) 1, c₁ * ((v^1 : ℝ) : ℂ)) +
        ∫ v in Ioo (0 : ℝ) 1, c₂ * ((v^2 : ℝ) : ℂ)) +
        ∫ v in Ioo (0 : ℝ) 1, c₃ * ((v^3 : ℝ) : ℂ) := by
      congr 2
      exact integral_add h₀ h₁
    _ = _ := by
      simp only [integral_const_mul, integral_chartHeatTime_complex_pow]
      norm_num <;> ring

/-- The four endpoint factors appearing in the first-correction coefficient. -/
theorem integral_chartHeatTime_first_coefficient (b d g e : ℂ) :
    (∫ v in Ioo (0 : ℝ) 1,
      (((1-v)*(1-2*v) : ℝ) : ℂ) * b + (((1-v) : ℝ) : ℂ) * d +
      (((1-v)*v*(-2+3*v) : ℝ) : ℂ) * g + (((1-v)*v : ℝ) : ℂ) * e) =
      b/6 + d/2 - g/12 + e/6 := by
  have hsplit (v : ℝ) :
      (((1-v)*(1-2*v) : ℝ) : ℂ) * b + (((1-v) : ℝ) : ℂ) * d +
      (((1-v)*v*(-2+3*v) : ℝ) : ℂ) * g + (((1-v)*v : ℝ) : ℂ) * e =
      (b+d) * ((v^0 : ℝ) : ℂ) + (-3*b-d-2*g+e) * ((v^1 : ℝ) : ℂ) +
        (2*b+5*g-e) * ((v^2 : ℝ) : ℂ) + (-3*g) * ((v^3 : ℝ) : ℂ) := by
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_chartHeatTime_complex_cubic]
  ring

end ArithCoh.Archimedean
