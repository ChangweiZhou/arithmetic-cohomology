module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Source-level genuine Gamma-Gaussian double integral for the continuum row.
Its absolute integrability is produced before applying Fubini. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardKronecker

def rowGammaGaussian (p t x : ℝ) : ℝ :=
  t ^ (p - 1) * Real.exp (-t) * Real.exp (-t * x ^ 2)

theorem rowGammaGaussian_nonneg {p t x : ℝ} (ht : 0 ≤ t) :
    0 ≤ rowGammaGaussian p t x := by
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le)
    (Real.exp_pos _).le

theorem rowGammaGaussian_integral_x (p : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, rowGammaGaussian p t x) =
      Real.sqrt Real.pi * (Real.exp (-t) * t ^ ((p - 1 / 2) - 1)) := by
  simp only [rowGammaGaussian]
  rw [integral_const_mul, integral_gaussian]
  have hs : Real.sqrt (Real.pi / t) = Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t,
      div_eq_mul_inv, Real.rpow_neg ht.le]
  rw [hs]
  calc
    _ = Real.sqrt Real.pi * Real.exp (-t) * (t ^ (p - 1) * t ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht, show p - 1 + -(1 / 2 : ℝ) = (p - 1 / 2) - 1 by ring]
      ring

theorem rowGammaGaussian_integrable (p : ℝ) (hp : 1 / 2 < p) :
    Integrable (fun z : ℝ × ℝ => rowGammaGaussian p z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (fun z : ℝ × ℝ => rowGammaGaussian p z.1 z.2) := by
    unfold rowGammaGaussian
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integrable_exp_neg_mul_sq ht).const_mul (t ^ (p - 1) * Real.exp (-t))
  · apply ((Real.GammaIntegral_convergent (sub_pos.mpr hp)).const_mul (Real.sqrt Real.pi)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show (fun x : ℝ => ‖rowGammaGaussian p t x‖) =
      (fun x => rowGammaGaussian p t x) by
      funext x; exact Real.norm_of_nonneg (rowGammaGaussian_nonneg ht.le)]
    exact (rowGammaGaussian_integral_x p ht).symm

theorem rowGammaGaussian_integral_t (p x : ℝ) (hp : 0 < p) :
    (∫ t : ℝ in Ioi 0, rowGammaGaussian p t x) =
      (1 / (1 + x ^ 2)) ^ p * Real.Gamma p := by
  have he (t : ℝ) : rowGammaGaussian p t x =
      t ^ (p - 1) * Real.exp (-((1 + x ^ 2) * t)) := by
    unfold rowGammaGaussian
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by positivity)

end ArithCoh.Jorgenson.ForwardKronecker
