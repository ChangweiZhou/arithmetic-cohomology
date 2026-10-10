module

public import RequestProject.Archimedean.ChartHeatSecondGaussianMajorant

/-! Exact Gaussian scaling identities used to transfer the actual local
kernel bounds to the fixed time/space integration domains. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem chartHeatGaussianBase_norm_formula (c : ℝ) {t : ℝ} (ht : 0 < t) (p q : ℂ) :
    ‖chartHeatSecondGaussianBase c t p q‖ = 1/t*Real.exp (-c*‖p-q‖^2/t) := by
  simp only [chartHeatSecondGaussianBase, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos ht, abs_of_pos (Real.exp_pos _), one_div]

theorem chartHeatGaussianResidual_norm_formula (c : ℝ) {t : ℝ} (ht : 0 < t) (p q : ℂ) :
    ‖chartHeatSecondGaussianResidual c t p q‖ =
      (1/Real.sqrt t)/t*Real.exp (-c*‖p-q‖^2/t) := by
  rw [chartHeatSecondGaussianResidual, norm_div, chartHeatGaussianBase_norm_formula c ht]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
  ring

theorem chartHeatGaussianBase_rescale (c : ℝ) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (x p q : ℂ) :
    ε^2 • chartHeatSecondGaussianBase c (ε^2*t) (x+ε • p) (x+ε • q) =
      chartHeatSecondGaussianBase c t p q := by
  have hd : x+ε • p-(x+ε • q) = ε • (p-q) := by rw [smul_sub]; abel
  have hn : ‖x+ε • p-(x+ε • q)‖^2 = ε^2*‖p-q‖^2 := by
    rw [hd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have he : -c*(ε^2*‖p-q‖^2)/(ε^2*t) = -c*‖p-q‖^2/t := by
    field_simp [hε.ne',ht.ne']
    <;> ring
  unfold chartHeatSecondGaussianBase
  rw [hn,he]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hε.ne',Complex.ofReal_ne_zero.mpr ht.ne']
  <;> ring

theorem chartHeatGaussianResidual_rescale (c : ℝ) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (x p q : ℂ) :
    ε^3 • chartHeatSecondGaussianResidual c (ε^2*t) (x+ε • p) (x+ε • q) =
      chartHeatSecondGaussianResidual c t p q := by
  have hs : Real.sqrt (ε^2*t) = ε*Real.sqrt t := by
    rw [Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq_eq_abs,abs_of_pos hε]
  have hb := chartHeatGaussianBase_rescale c hε ht x p q
  unfold chartHeatSecondGaussianResidual
  rw [hs]
  calc
    _ = (ε^2 • chartHeatSecondGaussianBase c (ε^2*t) (x+ε • p) (x+ε • q)) /
        (Real.sqrt t : ℂ) := by
      simp only [Complex.real_smul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne',
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne']
      <;> ring
    _ = _ := by rw [hb]

theorem chartHeat_first_rescaled_product (Q J : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    ε^4 • (Q*J) = ε⁻¹ • ((ε^2 • Q)*(ε^3 • J)) := by
  simp only [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hε]
  <;> ring

theorem chartHeat_second_rescaled_product_difference (Q F₁ F₂ J₁ J₂ : ℂ) (ε : ℝ) :
    ε^8 • (Q*(F₁*F₂-J₁*J₂)) =
      (ε^2 • Q)*((ε^3 • F₁)*(ε^3 • F₂)-(ε^3 • J₁)*(ε^3 • J₂)) := by
  simp only [Complex.real_smul]
  push_cast
  ring

end ArithCoh.Archimedean
