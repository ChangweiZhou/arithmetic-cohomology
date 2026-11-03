import Mathlib

/-! # One-variable Fourier coefficients of periodic holomorphic functions

Analytic input for the Koecher principle (docs/FALTINGS_NOETHER_MODULI_ROWS.md, §K).

* `koecherCoeff φ p k y = ∫₀ᵖ φ(x+iy) e^{-2πik(x+iy)/p} dx`;
* `koecherCoeff_shift`: it does not depend on `y` when `φ` is holomorphic and `p`-periodic
  on the strip (Cauchy on a rectangle, `integral_boundary_rect_eq_zero_of_differentiableOn`);
* `norm_koecherCoeff_le`: `‖koecherCoeff φ p k y‖ ≤ (sup ‖φ‖) · e^{2πky/p} · p`.
-/

open Complex Set intervalIntegral
open scoped Interval Real

noncomputable section
namespace ArithCoh.Siegel

/-- The character `e_p(-k z) = exp(-2πi k z / p)`. -/
def koecherChar (p : ℝ) (k : ℤ) (z : ℂ) : ℂ := Complex.exp (-(2 * π * I * k * z) / p)

/-- The `k`-th Fourier coefficient of a `p`-periodic function along the line `Im z = y`,
normalised by `e_p(-k z)` (so that it does not depend on `y` for holomorphic `φ`). -/
def koecherCoeff (φ : ℂ → ℂ) (p : ℝ) (k : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..p, φ (x + y * I) * koecherChar p k (x + y * I)

theorem koecherChar_add_period {p : ℝ} (hp : 0 < p) (k : ℤ) (z : ℂ) :
    koecherChar p k (p + z) = koecherChar p k z := by
  unfold koecherChar
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show -(2 * π * I * k * (p + z)) / p = -(2 * π * I * k * z) / p + (-k) * (2 * π * I) by
    field_simp; ring]
  rw [Complex.exp_add, show (-(k : ℂ)) * (2 * π * I) = ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_koecherChar (p : ℝ) (hp : 0 < p) (k : ℤ) (x y : ℝ) :
    ‖koecherChar p k (x + y * I)‖ = Real.exp (2 * π * k * y / p) := by
  unfold koecherChar
  rw [Complex.norm_exp]
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show -(2 * π * I * k * (x + y * I)) / p = ((2 * π * k * y / p : ℝ) : ℂ) +
      ((-(2 * π * k * x / p) : ℝ) : ℂ) * I by
      push_cast; field_simp; ring_nf; simp [Complex.I_sq] ]
  simp

theorem differentiable_koecherChar (p : ℝ) (k : ℤ) : Differentiable ℂ (koecherChar p k) := by
  unfold koecherChar; fun_prop

/-- **Shift invariance** of `koecherCoeff` (Cauchy's theorem on a rectangle). -/
theorem koecherCoeff_shift {φ : ℂ → ℂ} {p : ℝ} (hp : 0 < p) (k : ℤ) {y₁ y₂ : ℝ}
    (hd : DifferentiableOn ℂ φ ([[0, p]] ×ℂ [[y₁, y₂]]))
    (hper : ∀ y ∈ [[y₁, y₂]], φ (p + y * I) = φ (y * I)) :
    koecherCoeff φ p k y₁ = koecherCoeff φ p k y₂ := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn
    (fun z => φ z * koecherChar p k z) (y₁ * I) (p + y₂ * I) (by
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
        add_im, mul_im, add_zero, zero_add, mul_one, sub_self]
      exact hd.mul (differentiable_koecherChar p k).differentiableOn)
  simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
    add_im, mul_im, add_zero, zero_add, mul_one, sub_self] at h
  have hv : (∫ y in y₁..y₂, φ (p + y * I) * koecherChar p k (p + y * I)) =
      ∫ y in y₁..y₂, φ ((0:ℝ) + y * I) * koecherChar p k ((0:ℝ) + y * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [ofReal_zero, zero_add]
    rw [hper y hy, koecherChar_add_period hp]
  rw [hv, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, sub_self, add_zero, sub_eq_zero] at h
  exact h

/-- **Coefficient bound.** -/
theorem norm_koecherCoeff_le {φ : ℂ → ℂ} {p : ℝ} (hp : 0 < p) (k : ℤ) (y S : ℝ)
    (hS : ∀ x ∈ [[0, p]], ‖φ (x + y * I)‖ ≤ S) :
    ‖koecherCoeff φ p k y‖ ≤ S * Real.exp (2 * π * k * y / p) * p := by
  unfold koecherCoeff
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := p)
    (f := fun x : ℝ => φ (x + y * I) * koecherChar p k (x + y * I))
    (C := S * Real.exp (2 * π * k * y / p)) (by
      intro x hx
      rw [norm_mul, norm_koecherChar p hp]
      exact mul_le_mul_of_nonneg_right (hS x (Set.uIoc_subset_uIcc hx)) (Real.exp_pos _).le)
  simpa [abs_of_pos hp] using this


end ArithCoh.Siegel
