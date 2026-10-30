module
public import RequestProject.Jorgenson.Degeneration.SpinComplexDolbeaultModes
public import RequestProject.Jorgenson.Degeneration.SpinLogFrame
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual single-valued annulus coefficients for the original anti-periodic
half-modes. Pullback uses the genuine logarithmic square-root frame multiplier,
so no angular branch or assumed coefficient identification is supplied. -/
@[expose] public noncomputable section
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def annulusModeCoefficient (n : ℤ) (v : ℝ → ℂ) (z : ℂ) : ℂ :=
  z ^ n * Complex.exp (-((n : ℂ) + 1 / 2) * (Real.log ‖z‖ : ℂ)) * v (Real.log ‖z‖)

theorem annulusModeCoefficient_logPullback (n : ℤ) (v : ℝ → ℂ) (w : ℂ) :
    logCoefficient (annulusModeCoefficient n v) w = complexModeCoefficient n v w := by
  have he : w / 2 + (n : ℂ) * w + (-((n : ℂ) + 1 / 2) * (w.re : ℂ)) =
      ((((n : ℝ) + 1 / 2) * w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  have hf : frequency n (1 / 2) * (w.im / (2 * Real.pi)) =
      ((n : ℝ) + 1 / 2) * w.im := by
    unfold frequency
    field_simp
  unfold logCoefficient logHalfFrame annulusModeCoefficient complexModeCoefficient angularMode
  rw [Complex.norm_exp,Real.log_exp,← Complex.exp_int_mul]
  calc
    _ = v w.re * Complex.exp (w / 2 + (n : ℂ) * w + (-((n : ℂ) + 1 / 2) * (w.re : ℂ))) := by
      rw [Complex.exp_add,Complex.exp_add]
      ring
    _ = _ := by rw [he,hf]

theorem annulusModeCoefficient_smooth (n : ℤ) (v : ℝ → ℂ)
    (hv : ContDiff ℝ ∞ v) :
    ContDiffOn ℝ ∞ (annulusModeCoefficient n v) {z : ℂ | z ≠ 0} := by
  intro z hz
  have hl : ContDiffAt ℝ ∞ (fun x : ℂ => Real.log ‖x‖) z :=
    (contDiffAt_norm ℂ hz).log (norm_ne_zero_iff.mpr hz)
  have hp : ContDiffAt ℝ ∞ (fun x : ℂ => x ^ n) z := by
    cases n with
    | ofNat k => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using (contDiffAt_id.pow k : ContDiffAt ℝ ∞ (fun x : ℂ => x ^ k) z)
    | negSucc k =>
      simpa only [zpow_negSucc] using
        ((contDiffAt_id.pow (k+1)).inv (pow_ne_zero (k+1) hz) :
          ContDiffAt ℝ ∞ (fun x : ℂ => (x ^ (k+1))⁻¹) z)
  have hc : ContDiffAt ℝ ∞ (fun x : ℂ => (Real.log ‖x‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hl
  have hExp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have he := hExp.contDiffAt.comp z
    (contDiffAt_const.mul hc : ContDiffAt ℝ ∞
      (fun x : ℂ => -((n : ℂ) + 1/2) * (Real.log ‖x‖ : ℂ)) z)
  exact ((hp.mul he).mul (hv.contDiffAt.comp z hl)).contDiffWithinAt

theorem annulusModeCoefficient_metric (τ : Plumbing.Parameter) (n : ℤ) (v : ℝ → ℂ) (w : ℂ) :
    neckFrameMetric τ (Complex.exp w) * ‖annulusModeCoefficient n v (Complex.exp w)‖ ^ 2 =
      logFrameMetric (Real.pi / τ.logLength) w.re * ‖complexModeCoefficient n v w‖ ^ 2 := by
  rw [← annulusModeCoefficient_logPullback n v w]
  exact (logCoefficient_metric τ (annulusModeCoefficient n v) w).symm

end ArithCoh.Jorgenson.Degeneration.Spin
