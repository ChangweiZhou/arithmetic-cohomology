module

public import RequestProject.Jorgenson.Degeneration.SpinFermiConnection
public import RequestProject.Archimedean.ChartWirtinger

/-! # Literal Dolbeault differentiation of spin modes

These are coefficient functions in the genuine logarithmic square-root frame.
Their anti-periodicity is the frame's spin deck law. The derivative below is
the existing actual local Wirtinger operator, not a newly assigned mode symbol.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder ArithCoh.Archimedean

/-- A separated spin coefficient on the logarithmic cover w=s+iφ. -/
def modeCoefficient (n : ℤ) (v : ℝ → ℝ) (w : ℂ) : ℂ :=
  (v w.re : ℂ) * angularMode n (1 / 2) (w.im / (2 * Real.pi))

theorem modeCoefficient_deck (n : ℤ) (v : ℝ → ℝ) (w : ℂ) :
    modeCoefficient n v (w + 2 * Real.pi * Complex.I) = -modeCoefficient n v w := by
  have hre : (w + 2 * Real.pi * Complex.I).re = w.re := by simp
  have him : (w + 2 * Real.pi * Complex.I).im = w.im + 2 * Real.pi := by simp
  have h : (w + 2 * Real.pi * Complex.I).im / (2 * Real.pi) =
      w.im / (2 * Real.pi) + 1 := by
    rw [him]
    field_simp
  simp only [modeCoefficient, hre, h, half_mode_antiperiodic, mul_neg]

/-- Actual anti-holomorphic differential of a separated coefficient. -/
theorem localDbar_modeCoefficient (n : ℤ) (v : ℝ → ℝ) (w : ℂ) (v' : ℝ)
    (hv : HasDerivAt v v' w.re) :
    localDbar (modeCoefficient n v) w =
      ((v' - ((n : ℝ) + 1 / 2) * v w.re : ℝ) : ℂ) / 2 *
        angularMode n (1 / 2) (w.im / (2 * Real.pi)) := by
  have hr := hv.ofReal_comp.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt
  have ht : HasFDerivAt (fun z : ℂ => z.im / (2 * Real.pi))
      ((2 * Real.pi)⁻¹ • Complex.imCLM) w := by
    convert Complex.imCLM.hasFDerivAt.const_smul ((2 * Real.pi)⁻¹) using 1
    funext z
    simp [div_eq_mul_inv, mul_comm]
  have hi := (angularMode_deriv n (1 / 2) (w.im / (2 * Real.pi))).hasFDerivAt.comp w
    ht
  have hd := (hr.mul hi).fderiv
  change fderiv ℝ (modeCoefficient n v) w = _ at hd
  rw [localDbar, hd, dbarCoefficient_apply]
  simp [frequency]
  push_cast
  field_simp
  ring_nf
  simp
  ring

/-- Exact norm density of the literal Dolbeault differential. -/
theorem localDbar_mode_norm (n : ℤ) (v : ℝ → ℝ) (w : ℂ) (v' : ℝ)
    (hv : HasDerivAt v v' w.re) :
    4 * ‖localDbar (modeCoefficient n v) w‖ ^ 2 =
      (v' - ((n : ℝ) + 1 / 2) * v w.re) ^ 2 := by
  rw [localDbar_modeCoefficient n v w v' hv, norm_mul, angularMode_norm, mul_one,
    norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  norm_num
  rw [div_pow, sq_abs]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
