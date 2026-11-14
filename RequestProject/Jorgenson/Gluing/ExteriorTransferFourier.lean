module

public import RequestProject.Jorgenson.Gluing.NeckTraceFourier

/-!
# The exterior transfer, part 6: Fourier coefficients under the plumbing inversion (T5/T6)

Pure circle analysis. For the inversion `w ↦ t / w` (`|t| = r ρ`) carrying the circle
`|w| = r` to `|z| = ρ`, and a frame factor `c / w`:

  `circleCoeff r (w ↦ (c/w) F(t/w)) n = (c/r) e^{-i(n+1) arg t} · circleCoeff ρ F (−n−1)`

(`circleCoeff_inversion`): the NS mode reflection `n ↦ −n−1` with the phase of `t`.
-/

@[expose] public noncomputable section

open scoped Real
open Set MeasureTheory Function

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

open ArithCoh.Jorgenson.Gluing.NeckTrace

theorem two_pi_eq : (π - -π : ℝ) = 2 * π := by ring

theorem fchar_eq_exp (n : ℤ) (θ : ℝ) : fchar n θ = Complex.exp (-(n : ℂ) * θ * Complex.I) := by
  rw [fchar_eq]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem fchar_periodic (n : ℤ) : Periodic (fchar n) (π - -π) := fun θ => by
  rw [fchar, fchar, AddCircle.coe_add_period]

theorem cyl_periodic (s : ℝ) : Periodic (cyl s) (π - -π) := fun θ => by
  simp only [cyl, two_pi_eq]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, show (2 : ℂ) * π * Complex.I = 2 * π * Complex.I from rfl,
    Complex.exp_two_pi_mul_I, mul_one]

theorem exp_mul_exp_mul {a b c d : ℂ} (h : a + b = c + d) (x : ℂ) :
    Complex.exp a * (Complex.exp b * x) = Complex.exp c * (Complex.exp d * x) := by
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, h]

/-- **Fourier coefficients of a reflected, twisted periodic function.** -/
theorem fourierCoeffOn_reflect (k : ℝ → ℂ) (hk : Continuous k) (hper : Periodic k (π - -π))
    (α : ℝ) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => Complex.exp (-(θ : ℂ) * Complex.I) * k (α - θ)) n =
      Complex.exp (-((n : ℂ) + 1) * α * Complex.I) * fourierCoeffOn neg_pi_lt_pi k (-n - 1) := by
  rw [fourierCoeffOn_eq, fourierCoeffOn_eq]
  set H : ℝ → ℂ := fun φ => Complex.exp (-((n : ℂ) + 1) * α * Complex.I) * (fchar (-n - 1) φ * k φ)
    with hH
  have hpt : ∀ θ : ℝ, fchar n θ • (Complex.exp (-(θ : ℂ) * Complex.I) * k (α - θ)) =
      H (α - θ) := by
    intro θ
    simp only [hH, smul_eq_mul, fchar_eq_exp]
    apply exp_mul_exp_mul
    push_cast
    ring
  have hHp : Periodic H (π - -π) := by
    intro φ
    simp only [hH]
    rw [fchar_periodic (-n - 1) φ, hper φ]
  have hHc : Continuous H := continuous_const.mul ((continuous_fchar _).mul hk)
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_sub_left H α]
  have e1 : α - -π = (α - π) + (π - -π) := by ring
  have e2 : π = -π + (π - -π) := by ring
  have hshift := hHp.intervalIntegral_add_eq (α - π) (-π)
  rw [e1, hshift, ← e2]
  simp only [hH, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul]
  ring

/-- **The circle coefficients under the inversion `w ↦ t/w`.** -/
theorem circleCoeff_inversion (F : ℂ → ℂ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (c t : ℂ)
    (ht : ‖t‖ = r * ρ) (hF : Continuous fun φ : ℝ => F (cyl (Real.log ρ) φ)) (n : ℤ) :
    circleCoeff r (fun w => c / w * F (t / w)) n =
      c / r * (Complex.exp (-((n : ℂ) + 1) * Complex.arg t * Complex.I) *
        circleCoeff ρ F (-n - 1)) := by
  unfold circleCoeff
  have hfun : (fun θ : ℝ => c / cyl (Real.log r) θ * F (t / cyl (Real.log r) θ)) =
      fun θ : ℝ => c / r * (Complex.exp (-(θ : ℂ) * Complex.I) *
        F (cyl (Real.log ρ) ((Complex.arg t : ℝ) - θ))) := by
    funext θ
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hE : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hz : t / cyl (Real.log r) θ = cyl (Real.log ρ) ((Complex.arg t : ℝ) - θ) := by
      rw [cyl_log _ _ hr, cyl_log _ _ hρ]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I t, ht]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      field_simp
    rw [hz, cyl_log _ _ hr, neg_mul, Complex.exp_neg]
    field_simp
  rw [hfun, fourierCoeffOn.const_mul]
  congr 1
  exact fourierCoeffOn_reflect _ hF (fun φ => by rw [cyl_periodic]) _ n

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
