import RequestProject.Parshin.PicardXLF.Defect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLG

def sectionNorm (e P : ℝ) : ℝ :=
  (3:ℝ)^(-(18:ℝ))*PicardXLF.discriminantFactor e^2*P^(9/2:ℝ)

lemma section_norm_positive (e P : ℝ) (hQ : 0<PicardXLF.discriminantFactor e)
    (hP : 0<P) : 0<sectionNorm e P := by
  unfold sectionNorm
  positivity

theorem section_log_norm (e P : ℝ) (hQ : 0<PicardXLF.discriminantFactor e)
    (hP : 0<P) : Real.log (sectionNorm e P)=
      -18*Real.log 3+2*Real.log (PicardXLF.discriminantFactor e)+(9/2)*Real.log P := by
  unfold sectionNorm
  rw [Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (pow_ne_zero _ hQ.ne')) (Real.rpow_pos_of_pos hP _).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (pow_ne_zero _ hQ.ne'),
    Real.log_rpow (by norm_num),Real.log_pow,Real.log_rpow hP]
  norm_num

/-- The corrected section normalization reconciles exactly with XLF. -/
theorem primitive_section_defect (e P delta : ℝ)
    (hQ : 0<PicardXLF.discriminantFactor e) (hP : 0<P) :
    PicardXLF.normalizedDefect (24*Real.log 3+12*Real.log (2*Real.pi)) e P delta=
      12*Real.log (2*Real.pi)-(4/3)*Real.log (sectionNorm e P)-4*delta := by
  rw [section_log_norm e P hQ hP]
  unfold PicardXLF.normalizedDefect
  ring

/-- Genuine Hodge section degree and Noether identities are external geometric
premises; their arithmetic implication is exact and normalization-explicit. -/
theorem section_noether_defect (h W D delta logNorm : ℝ)
    (hS : 9*h=3*D-logNorm)
    (hN : 12*h=W+D+delta-12*Real.log (2*Real.pi)) :
    W-3*(D+delta)=12*Real.log (2*Real.pi)-(4/3)*logNorm-4*delta := by
  linear_combination -hN+(4/3)*hS

end ArithCoh.Parshin.PicardXLG
