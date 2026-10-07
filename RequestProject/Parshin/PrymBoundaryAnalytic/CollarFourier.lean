import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- An actual Fourier function on the angular coordinate of a plumbing collar. -/
def angularMode (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n : ℂ) * θ * Complex.I)

theorem angularMode_continuous (n : ℤ) : Continuous (angularMode n) := by
  unfold angularMode
  fun_prop

theorem angularMode_integral (n : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularMode n θ) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn, angularMode]
  · rw [if_neg hn]
    have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have he : Complex.exp (((n : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      push_cast
      convert Complex.exp_int_mul_two_pi_mul_I n using 1
      congr 1
      ring
    simp only [angularMode]
    conv_lhs => enter [1, θ]; rw [mul_right_comm (n : ℂ) (θ : ℂ) Complex.I]
    rw [integral_exp_mul_complex hc, he]
    simp

theorem angularMode_conj_mul (m n : ℤ) (θ : ℝ) :
    angularMode m θ * star (angularMode n θ) = angularMode (m - n) θ := by
  simp only [angularMode, Complex.star_def, ← Complex.exp_conj, map_mul, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, Int.cast_sub]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem angularMode_orthogonality (m n : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularMode m θ * star (angularMode n θ)) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  simp_rw [angularMode_conj_mul]
  rw [angularMode_integral]
  simp only [sub_eq_zero]

/-- A finite Laurent angular polynomial; this is a function, not an assigned norm. -/
def angularPolynomial (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, a n * angularMode n θ

theorem angularPolynomial_continuous (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (angularPolynomial s a) := by
  unfold angularPolynomial angularMode
  fun_prop

theorem angularMode_weighted_orthogonality (m n : ℤ) (a b : ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (a * angularMode m θ) * star (b * angularMode n θ)) =
      if m = n then (2 * Real.pi : ℂ) * a * star b else 0 := by
  have he : (fun θ : ℝ => (a * angularMode m θ) * star (b * angularMode n θ)) =
      (fun θ => (a * star b) * (angularMode m θ * star (angularMode n θ))) := by
    funext θ
    simp only [star_mul]
    ring
  rw [he, intervalIntegral.integral_const_mul, angularMode_orthogonality]
  split_ifs <;> ring

/-- Finite Parseval is proved for the actual angular interval integral. -/
theorem angularPolynomial_gram_integral (s : Finset ℤ) (a b : ℤ → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      angularPolynomial s a θ * star (angularPolynomial s b θ)) =
      (2 * Real.pi : ℂ) * ∑ n ∈ s, a n * star (b n) := by
  simp only [angularPolynomial, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [angularMode_weighted_orthogonality]
      simp [hm, mul_assoc]
    · intro n hn
      apply Continuous.intervalIntegrable
      unfold angularMode
      fun_prop
  · intro m hm
    apply Continuous.intervalIntegrable
    unfold angularMode
    fun_prop

/-- The same orthogonality calculation for a finite family with distinct integer frequencies. -/
theorem fourierFamily_gram_integral {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (k : ι → ℤ) (hk : Function.Injective k) (a b : ι → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ i ∈ s, a i * angularMode (k i) θ) *
        star (∑ i ∈ s, b i * angularMode (k i) θ)) =
      (2 * Real.pi : ℂ) * ∑ i ∈ s, a i * star (b i) := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [angularMode_weighted_orthogonality, hk.eq_iff]
      simp [hm, mul_assoc]
    · intro n hn
      apply Continuous.intervalIntegrable
      unfold angularMode
      fun_prop
  · intro m hm
    apply Continuous.intervalIntegrable
    unfold angularMode
    fun_prop

end ArithCoh.Parshin.PrymBoundaryAnalytic
