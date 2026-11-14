module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Uncompiled scalar prerequisite for the eventual Kronecker determinant:
an actual removable formula for the existing Riemann zeta function at zero. -/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardRiemannZetaScalar

theorem gammaReal_two : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
  norm_num [Gammaℝ_def, cpow_neg_one]

/-- This is an identity for Mathlib's actual zeta, not a separately defined continuation. -/
theorem riemannZeta_zero_regularization (s : ℂ) :
    riemannZeta s =
      (s * (completedRiemannZeta₀ s - 1 / (1 - s)) - 1) /
        (2 * (Real.pi : ℂ) * Gammaℝ (s + 2)) := by
  by_cases hs : s = 0
  · subst s
    rw [riemannZeta_zero]
    simp only [zero_add, zero_mul, zero_sub, gammaReal_two]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · have hd : 2 * (Real.pi : ℂ) * Gammaℝ (s + 2) = s * Gammaℝ s := by
      rw [Gammaℝ_add_two hs]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      <;> ring
    have hn : s * (completedRiemannZeta₀ s - 1 / (1 - s)) - 1 =
        s * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) := by
      simp only [mul_sub, mul_one_div_cancel hs]
      ring
    rw [riemannZeta_def_of_ne_zero hs, completedRiemannZeta_eq, hd, hn,
      mul_div_mul_left _ _ hs]

/-- The finite completed value is derived from its actual functional equation. -/
theorem completedRiemannZeta_zero_regular_value :
    completedRiemannZeta₀ 0 =
      ((Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * (Real.pi : ℂ))) / 2 + 1 := by
  calc
    completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
      simpa only [sub_zero] using (completedRiemannZeta₀_one_sub 0).symm
    _ = _ := completedRiemannZeta₀_one

end ArithCoh.Jorgenson.ForwardRiemannZetaScalar
