module
public import RequestProject.Jorgenson.Degeneration.SpinRadialOriginalGaussianBound
public import RequestProject.Jorgenson.Degeneration.SpinRadialKernelPatchTime

/-! Global positive-time Gaussian domination follows from the SAME native
kernel semigroup and the literal Gaussian bridge, preserving the uniform
exponent through finite subdivision. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem spinRadialCanonicalKernel_gaussian_add (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : ∀ x y, ‖spinRadialCanonicalKernel ℓ hℓ n hs x y‖ ≤ Real.exp (s / 2) * radialGaussianKernel s x y)
    (hT : ∀ x y, ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ≤ Real.exp (t / 2) * radialGaussianKernel t x y)
    (x y : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n (add_pos hs ht) x y‖ ≤
      Real.exp ((s + t) / 2) * radialGaussianKernel (s + t) x y := by
  rw [spinRadialCanonicalKernel_add ℓ hℓ n hs ht]
  have hi := (radialGaussianKernel_product_integrable hs ht x y).const_mul
    (Real.exp (s / 2) * Real.exp (t / 2))
  calc
    _ ≤ ∫ z, (Real.exp (s / 2) * Real.exp (t / 2)) *
        (radialGaussianKernel s x z * radialGaussianKernel t z y) := by
      apply norm_integral_le_of_norm_le hi
      exact ae_of_all _ fun z => by
        rw [norm_mul]
        have hh := mul_le_mul (hS x z) (hT z y) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (radialGaussianKernel_nonneg _ _ _))
        convert hh using 1 <;> ring
    _ = _ := by
      rw [integral_const_mul,radialGaussianKernel_spatial_convolution hs ht,← Real.exp_add]
      congr 2
      ring

theorem spinRadialCanonicalKernel_uniform_gaussian_all_time (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ≤ Real.exp (t / 2) * radialGaussianKernel t x y := by
  let k := Cylinder.frequency n (1 / 2)
  let δ := radialKernelPatchStep ℓ k t
  have hδ : 0 < δ := radialKernelPatchStep_pos ℓ k ht
  have hδ1 : δ ≤ 1 := (radialKernelPatchStep_lt ℓ k t).le.trans (min_le_left _ _)
  have hnat (j : ℕ) : ∀ a b : ℝ,
      ‖spinRadialCanonicalKernel ℓ hℓ n
        (mul_pos (by exact_mod_cast Nat.succ_pos j : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)) hδ) a b‖ ≤
        Real.exp ((((j + 1 : ℕ) : ℝ) * δ) / 2) * radialGaussianKernel (((j + 1 : ℕ) : ℝ) * δ) a b := by
    induction j with
    | zero =>
      simpa only [Nat.zero_add,Nat.cast_one,one_mul] using
        spinRadialCanonicalKernel_uniform_gaussian ℓ hℓ n hδ hδ1
    | succ j hj =>
      have hh := spinRadialCanonicalKernel_gaussian_add ℓ hℓ n
        (mul_pos (by exact_mod_cast Nat.succ_pos j : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)) hδ) hδ hj
        (spinRadialCanonicalKernel_uniform_gaussian ℓ hℓ n hδ hδ1)
      have he : (((j + 1 : ℕ) : ℝ) * δ + δ) = (((j + 1 + 1 : ℕ) : ℝ) * δ) := by push_cast; ring
      simpa only [he] using hh
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (radialKernelPatchCount_pos ℓ k t).ne'
  have he : (((j + 1 : ℕ) : ℝ) * δ) = t := by
    change (j.succ : ℝ) * δ = t
    rw [← hj]
    exact radialKernelPatchStep_total ℓ k t
  simpa only [he] using hnat j x y

theorem spinRadialCanonicalKernel_uniform_gaussian_all_time_formula (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ≤ Real.exp (t / 2) *
      ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - x) ^ 2 / (4 * t))) := by
  rw [← radialGaussianKernel_formula ht]
  exact spinRadialCanonicalKernel_uniform_gaussian_all_time ℓ hℓ n ht x y

end ArithCoh.Jorgenson.Degeneration.Spin
