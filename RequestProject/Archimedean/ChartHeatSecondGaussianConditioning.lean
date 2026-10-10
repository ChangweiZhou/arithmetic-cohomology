module

public import RequestProject.Archimedean.ChartHeatSecondGaussianEnergy
public import Mathlib.Tactic.FieldSimp

/-! Exact completion of the square in the literal three-Gaussian energy.
This reduces the second coefficient to translated single-plane moments. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem chartHeat_two_gaussian_complete_square {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (d e : ℂ) :
    ‖d + e‖ ^ 2 / u + ‖d‖ ^ 2 / v =
      (u + v) / (u * v) * ‖d + (v / (u + v)) • e‖ ^ 2 +
        ‖e‖ ^ 2 / (u + v) := by
  have hb : u + v ≠ 0 := (add_pos hu hv).ne'
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  field_simp [hu.ne', hv.ne', hb]
  <;> ring

theorem chartHeatSecondGaussianEnergy_conditioning {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hsum : u + v + w = 1)
    (d e : ℂ) :
    chartHeatSecondGaussianEnergy u v w (d + e) e =
      (u + v) / (u * v) * ‖d + (v / (u + v)) • e‖ ^ 2 +
        (w * (u + v))⁻¹ * ‖e‖ ^ 2 := by
  have hb : u + v ≠ 0 := (add_pos hu hv).ne'
  have htime : (u + v)⁻¹ + w⁻¹ = (w * (u + v))⁻¹ := by
    field_simp [hb, hw.ne']
    nlinarith [hsum]
  unfold chartHeatSecondGaussianEnergy
  rw [add_sub_cancel_right, chartHeat_two_gaussian_complete_square hu hv]
  calc
    _ = (u + v) / (u * v) * ‖d + (v / (u + v)) • e‖ ^ 2 +
        ((u + v)⁻¹ + w⁻¹) * ‖e‖ ^ 2 := by ring
    _ = _ := by rw [htime]

theorem chartHeatSecondGaussianExponential_conditioning {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hsum : u + v + w = 1)
    (a : ℝ) (d e : ℂ) :
    Real.exp (-a * chartHeatSecondGaussianEnergy u v w (d + e) e) =
      Real.exp (-(a * (u + v) / (u * v)) * ‖d + (v / (u + v)) • e‖ ^ 2) *
      Real.exp (-(a / (w * (u + v))) * ‖e‖ ^ 2) := by
  rw [chartHeatSecondGaussianEnergy_conditioning hu hv hw hsum]
  rw [mul_add, Real.exp_add]
  congr 1 <;> congr 1 <;> ring

end ArithCoh.Archimedean
