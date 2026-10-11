module

public import RequestProject.Archimedean.WentworthCircleSmoothDerivative
public import RequestProject.Archimedean.WentworthCircleAbsD

set_option autoImplicit false

/-!
# Actual smooth circle traces belong to the maximal |V| domain

Fourier differentiation and square summability of the actual derivative trace
prove weighted square summability. This closes the smooth-trace-to-operator
domain bridge without postulating a Sobolev/Fourier identification.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal

attribute [-simp] coeff_eq_integral

/-- Both signs of the integer frequency have precisely the |V| weight. -/
theorem norm_intCast_eq_frequency (n : ℤ) : ‖(n : ℂ)‖ = frequency n := by
  simp only [Complex.norm_intCast, frequency, Nat.cast_natAbs, Int.cast_abs]

/-- Pointwise domination by the coefficients of the actual angular derivative.
The zero mode contributes zero to |V| without any zero-average restriction. -/
theorem weighted_coeff_norm_le_derivative (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    ‖(frequency n : ℂ) * coeff (periodicTrace f hf.continuous hper) n‖ ≤
      ‖coeff (derivativeTrace f hf hper) n‖ := by
  by_cases hn : n = 0
  · subst n
    simp only [frequency_zero, Complex.ofReal_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  · rw [coeff_derivativeTrace_nonzero f hf hper n hn]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      norm_intCast_eq_frequency, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (frequency_nonneg n)]

/-- A genuine C¹ periodic boundary field lies in the exact maximal |V| domain. -/
theorem periodicTrace_mem_absDDomain (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    periodicTrace f hf.continuous hper ∈ absDDomain := by
  change Memℓp (fun n => (frequency n : ℂ) * coeff (periodicTrace f hf.continuous hper) n) 2
  apply memℓp_gen
  have hs := (transform (derivativeTrace f hf hper)).property.summable
    (by norm_num : 0 < (2 : ENNReal).toReal)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro n
  exact Real.rpow_le_rpow (norm_nonneg _)
    (weighted_coeff_norm_le_derivative f hf hper n) (by norm_num)

end ArithCoh.Archimedean.WentworthCircle

end
