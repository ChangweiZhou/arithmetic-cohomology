module

public import RequestProject.Archimedean.WentworthCircleFourier

set_option autoImplicit false

/-!
# The maximal |V| operator on the actual circle

This constructs Wentworth's universal Fourier multiplier on geometric circle L².
It is not a construction of the punctured-surface DtN operator. The domain is
precisely the set of boundary functions for which the |n|-weighted Fourier
sequence is square summable. No Green-positivity hypothesis is used.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal

-- Keep the integral identification explicit while working with the spectral API.
attribute [-simp] coeff_eq_integral

/-- Both ±n have frequency |n|, with exactly one zero mode. -/
def frequency (n : ℤ) : ℝ := n.natAbs

@[simp] theorem frequency_zero : frequency 0 = 0 := by simp [frequency]
@[simp] theorem frequency_neg (n : ℤ) : frequency (-n) = frequency n := by simp [frequency]
theorem frequency_nonneg (n : ℤ) : 0 ≤ frequency n := Nat.cast_nonneg _
@[simp] theorem frequency_eq_zero (n : ℤ) : frequency n = 0 ↔ n = 0 := by simp [frequency]

/-- The maximal first-order Fourier domain inside genuine circle L². -/
def absDDomain : Submodule ℂ H where
  carrier := {f | Memℓp (fun n => (frequency n : ℂ) * coeff f n) 2}
  zero_mem' := by
    change Memℓp (fun n => (frequency n : ℂ) * coeff (0 : H) n) 2
    simpa only [coeff_zero, mul_zero] using (zero_memℓp : Memℓp (0 : ℤ → ℂ) (2 : ENNReal))
  add_mem' := by
    intro f g hf hg
    change Memℓp (fun n => (frequency n : ℂ) * coeff (f + g) n) 2
    simpa only [coeff_add, mul_add, Pi.add_apply] using hf.add hg
  smul_mem' := by
    intro c f hf
    change Memℓp (fun n => (frequency n : ℂ) * coeff (c • f) n) 2
    simpa only [coeff_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] using hf.const_smul c

/-- Weighted coefficients, as an actual ℓ² element. -/
def absDCoeff (f : absDDomain) : Coeff := ⟨_, f.property⟩

/-- The unbounded operator |V|, with its domain in the type. -/
def absD (f : absDDomain) : H := transform.symm (absDCoeff f)

@[simp] theorem coeff_absD (f : absDDomain) (n : ℤ) :
    coeff (absD f) n = (frequency n : ℂ) * coeff f.val n := by
  change transform (transform.symm (absDCoeff f)) n = _
  rw [transform.apply_symm_apply]
  rfl

/-- The image has zero average, without imposing a zero-average input. -/
theorem absD_mean_zero (f : absDDomain) : coeff (absD f) 0 = 0 := by simp

/-- The squared graph norm uses both orientations and the exact |n|² weight. -/
theorem absD_norm_sq (f : absDDomain) :
    ‖absD f‖ ^ 2 = ∑' n : ℤ, frequency n ^ 2 * ‖coeff f.val n‖ ^ 2 := by
  rw [norm_sq_eq]
  apply tsum_congr
  intro n
  rw [coeff_absD, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (frequency_nonneg n), mul_pow]

private theorem weighted_inner_re (n : ℤ) (z : ℂ) :
    (inner ℂ z ((frequency n : ℂ) * z)).re = frequency n * ‖z‖ ^ 2 := by
  rw [← smul_eq_mul, inner_smul_right, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simpa only [RCLike.re_eq_complex_re] using
    congrArg (fun x : ℝ => frequency n * x) (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm

/-- The genuine boundary pairing produces the nonnegative weighted energy. -/
theorem absD_energy_hasSum (f : absDDomain) :
    HasSum (fun n : ℤ => frequency n * ‖coeff f.val n‖ ^ 2)
      (inner ℂ f.val (absD f)).re := by
  have h := (Complex.reCLM.hasSum (lp.hasSum_inner (transform f.val)
    (transform (absD f))))
  rw [transform.inner_map_map] at h
  convert h using 1
  ext n
  change _ = (inner ℂ (coeff f.val n) (coeff (absD f) n)).re
  rw [coeff_absD, weighted_inner_re]

/-- Positivity is proved from Fourier/Parseval, not supplied as an assumption. -/
theorem absD_energy_nonneg (f : absDDomain) : 0 ≤ (inner ℂ f.val (absD f)).re := by
  rw [← (absD_energy_hasSum f).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (frequency_nonneg n) (sq_nonneg _)

end ArithCoh.Archimedean.WentworthCircle

end
