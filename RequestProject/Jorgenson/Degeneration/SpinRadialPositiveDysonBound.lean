module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDyson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Gaussian majorants for every actual positive perturbation term. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

private theorem unit_pow_integral (n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, u ^ n) = 1 / (n + 1 : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_pow]
  simp

theorem radialPositiveDysonTerm_gaussian_bound (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    radialPositiveDysonTerm ℓ k n t x y ≤
      radialPositiveWeightBound ℓ k ^ n * t ^ n / n.factorial * radialGaussianKernel t x y := by
  induction n generalizing t x y with
  | zero => simp [radialPositiveDysonTerm]
  | succ n hn =>
    let B := radialPositiveWeightBound ℓ k
    have hB : 0 ≤ B := radialPositiveWeightBound_nonneg ℓ k
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have hsp (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
        (∫ z, radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
          radialPositiveDysonTerm ℓ k n (t * u) z y) ≤
            (B ^ (n + 1) * t ^ n / n.factorial * radialGaussianKernel t x y) * u ^ n := by
      have htu : 0 < t * u := mul_pos ht hu.1
      have htr : 0 < t * (1 - u) := mul_pos ht (sub_pos.mpr hu.2)
      have hsum : t * (1 - u) + t * u = t := by ring
      let C := B * (B ^ n * (t * u) ^ n / n.factorial)
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hi := (radialGaussianKernel_product_integrable htr htu x y).const_mul C
      calc
        _ ≤ ∫ z, C * (radialGaussianKernel (t * (1 - u)) x z * radialGaussianKernel (t * u) z y) := by
          refine integral_mono_of_nonneg ?_ hi ?_
          · exact ae_of_all _ fun z => mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg _ _ _)
              (radialPositiveWeight_nonneg ℓ k hℓ z)) (radialPositiveDysonTerm_nonneg ℓ k hℓ n htu z y)
          · exact ae_of_all _ fun z => by
              have hh := mul_le_mul_of_nonneg_left (hn htu z y)
                (mul_nonneg (radialGaussianKernel_nonneg (t * (1 - u)) x z) (radialPositiveWeight_nonneg ℓ k hℓ z))
              have hh' := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (radialPositiveWeight_le ℓ k hℓ z) (radialGaussianKernel_nonneg (t * (1 - u)) x z))
                (mul_nonneg (by positivity : 0 ≤ B ^ n * (t * u) ^ n / n.factorial)
                  (radialGaussianKernel_nonneg (t * u) z y))
              dsimp [C]
              nlinarith only [hh,hh']
        _ = _ := by
          rw [integral_const_mul,radialGaussianKernel_spatial_convolution htr htu,hsum]
          dsimp [C]
          rw [mul_pow,pow_succ]
          ring
    have him : IntegrableOn (fun u : ℝ =>
        (B ^ (n + 1) * t ^ n / n.factorial * radialGaussianKernel t x y) * u ^ n) (Ioo 0 1) :=
      ((continuous_const.mul (continuous_id.pow n)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have htime :
        (∫ u in Ioo (0 : ℝ) 1, ∫ z,
          radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
            radialPositiveDysonTerm ℓ k n (t * u) z y) ≤
              (B ^ (n + 1) * t ^ n / n.factorial * radialGaussianKernel t x y) / (n + 1) := by
      calc
        _ ≤ ∫ u in Ioo (0 : ℝ) 1,
            (B ^ (n + 1) * t ^ n / n.factorial * radialGaussianKernel t x y) * u ^ n := by
          refine integral_mono_of_nonneg ?_ him ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            apply integral_nonneg
            intro z
            exact mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg _ _ _)
              (radialPositiveWeight_nonneg ℓ k hℓ z)) (radialPositiveDysonTerm_nonneg ℓ k hℓ n (mul_pos ht hu.1) z y)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact hsp u hu
        _ = _ := by rw [integral_const_mul,unit_pow_integral]; ring
    change t * _ ≤ _
    calc
      _ ≤ t * ((B ^ (n + 1) * t ^ n / n.factorial * radialGaussianKernel t x y) / (n + 1)) :=
        mul_le_mul_of_nonneg_left htime ht.le
      _ = _ := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ t]
        dsimp only [B]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

end ArithCoh.Jorgenson.Degeneration.Spin
