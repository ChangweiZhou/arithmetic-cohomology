module

public import RequestProject.Archimedean.ChartHeatFirstCoefficientTimeMoments

/-! Exact simplex polynomial moments in the original right-associated time
order 0<r<s<1, with u=1-s, v=s-r and w=r. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem integral_chartHeatTime_complex_pow_to {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (∫ r in Ioo (0 : ℝ) s, ((r^n : ℝ) : ℂ)) =
      ((s^(n+1)/(n+1 : ℝ) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal]
  have h := _root_.integral_pow (a := (0 : ℝ)) (b := s) n
  rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  simp

private theorem integral_chartHeatSecondTime_inner {s : ℝ} (hs : 0 ≤ s)
    (a b c : ℂ) :
    (∫ r in Ioo (0 : ℝ) s,
      a + b*((1-s : ℝ) : ℂ) + c*(((s-r)*r : ℝ) : ℂ)) =
      (a+b*((1-s : ℝ) : ℂ))*(s : ℂ) + c*((s^3/6 : ℝ) : ℂ) := by
  let A : ℂ := a+b*((1-s : ℝ) : ℂ)
  let B : ℂ := c*(s : ℂ)
  let C : ℂ := -c
  have hp (n : ℕ) : IntegrableOn (fun r : ℝ => ((r^n : ℝ) : ℂ)) (Ioo 0 s) :=
    ((Complex.continuous_ofReal.comp (continuous_id.pow n)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have h₀ := (hp 0).const_mul A
  have h₁ := (hp 1).const_mul B
  have h₂ := (hp 2).const_mul C
  have h₀₁ : Integrable (fun r : ℝ => A*((r^0 : ℝ) : ℂ)+B*((r^1 : ℝ) : ℂ))
      (volume.restrict (Ioo 0 s)) := h₀.add h₁
  have heq (r : ℝ) : a + b*((1-s : ℝ) : ℂ) + c*(((s-r)*r : ℝ) : ℂ) =
      A*((r^0 : ℝ) : ℂ)+B*((r^1 : ℝ) : ℂ)+C*((r^2 : ℝ) : ℂ) := by
    dsimp [A,B,C]
    push_cast
    ring
  have hi₀₁ : (∫ r in Ioo (0 : ℝ) s, A*((r^0 : ℝ) : ℂ)+B*((r^1 : ℝ) : ℂ)) =
      (∫ r in Ioo (0 : ℝ) s, A*((r^0 : ℝ) : ℂ)) +
      ∫ r in Ioo (0 : ℝ) s, B*((r^1 : ℝ) : ℂ) := integral_add h₀ h₁
  have hi : (∫ r in Ioo (0 : ℝ) s,
      A*((r^0 : ℝ) : ℂ)+B*((r^1 : ℝ) : ℂ)+C*((r^2 : ℝ) : ℂ)) =
      (∫ r in Ioo (0 : ℝ) s, A*((r^0 : ℝ) : ℂ)+B*((r^1 : ℝ) : ℂ)) +
      ∫ r in Ioo (0 : ℝ) s, C*((r^2 : ℝ) : ℂ) := integral_add h₀₁ h₂
  simp_rw [heq]
  rw [hi,hi₀₁]
  simp only [integral_const_mul, integral_chartHeatTime_complex_pow_to hs]
  dsimp [A,B,C]
  norm_num
  push_cast
  ring

/-- The full scalar simplex contraction, retaining the actual nested time order. -/
theorem integral_chartHeatSecondTime_affine_product (a b c : ℂ) :
    (∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s,
      a+b*((1-s : ℝ) : ℂ)+c*(((s-r)*r : ℝ) : ℂ)) = a/2+b/6+c/24 := by
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1,
        (a+b)*((s^1 : ℝ) : ℂ) + (-b)*((s^2 : ℝ) : ℂ) + (c/6)*((s^3 : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [integral_chartHeatSecondTime_inner hs.1.le]
      push_cast
      ring
    _ = _ := by
      have h := integral_chartHeatTime_complex_cubic (0 : ℂ) (a+b) (-b) (c/6)
      simp only [zero_mul, zero_add] at h
      rw [h]
      ring

/-- The precise two simplex factors in the second metric coefficient. -/
theorem integral_chartHeatSecondTime_metric_factors (g d : ℂ) :
    (∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s,
      ((2*(1-s)-1+6*(s-r)*r : ℝ) : ℂ)*g + ((1-s : ℝ) : ℂ)*d) =
      g/12+d/6 := by
  have heq (s r : ℝ) :
      ((2*(1-s)-1+6*(s-r)*r : ℝ) : ℂ)*g + ((1-s : ℝ) : ℂ)*d =
      (-g)+(2*g+d)*((1-s : ℝ) : ℂ)+(6*g)*(((s-r)*r : ℝ) : ℂ) := by
    push_cast
    ring
  simp_rw [heq]
  rw [integral_chartHeatSecondTime_affine_product]
  ring

end ArithCoh.Archimedean
