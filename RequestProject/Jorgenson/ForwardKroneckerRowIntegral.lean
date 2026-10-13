module

public import RequestProject.Jorgenson.ForwardKroneckerRowKernel

/-! Source-level actual continuum row evaluation by absolutely integrable
Gamma-Gaussian Fubini, with no assumed integral or determinant value. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardKronecker

theorem reciprocalQuadratic_integrable (p : ℝ) (hp : 1 / 2 < p) :
    Integrable (fun x : ℝ => (1 / (1 + x ^ 2)) ^ p) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hgamma : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp0).ne'
  have h := (rowGammaGaussian_integrable p hp).integral_prod_right
  have hi : Integrable (fun x : ℝ => (1 / (1 + x ^ 2)) ^ p * Real.Gamma p) := by
    apply h.congr
    filter_upwards with x
    exact rowGammaGaussian_integral_t p x hp0
  simpa only [mul_assoc, mul_inv_cancel₀ hgamma, mul_one] using hi.mul_const (Real.Gamma p)⁻¹

theorem reciprocalQuadratic_integral (p : ℝ) (hp : 1 / 2 < p) :
    (∫ x : ℝ, (1 / (1 + x ^ 2)) ^ p) =
      Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hgamma : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp0).ne'
  have hswap := integral_integral_swap
    (f := fun t x : ℝ => rowGammaGaussian p t x)
    (μ := volume.restrict (Ioi 0)) (ν := volume)
    (rowGammaGaussian_integrable p hp)
  have hleft : (∫ t : ℝ in Ioi 0, ∫ x : ℝ, rowGammaGaussian p t x) =
      Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) := by
    calc
      _ = ∫ t : ℝ in Ioi 0, Real.sqrt Real.pi *
          (Real.exp (-t) * t ^ ((p - 1 / 2) - 1)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact rowGammaGaussian_integral_x p ht
      _ = _ := by rw [integral_const_mul, ← Real.Gamma_eq_integral (sub_pos.mpr hp)]
  have hright : (∫ x : ℝ, ∫ t : ℝ in Ioi 0, rowGammaGaussian p t x) =
      (∫ x : ℝ, (1 / (1 + x ^ 2)) ^ p) * Real.Gamma p := by
    simp_rw [rowGammaGaussian_integral_t p _ hp0]
    exact integral_mul_const _ _
  exact (eq_div_iff hgamma).mpr (hright.symm.trans (hswap.symm.trans hleft))

end ArithCoh.Jorgenson.ForwardKronecker
