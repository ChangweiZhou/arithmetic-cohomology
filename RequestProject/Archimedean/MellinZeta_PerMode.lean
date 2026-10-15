module

public import RequestProject.Archimedean.MellinZeta_Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Mellin/zeta — per-mode Mellin identity (PROVED)

For `λ > 0` and `Re s > 0`,
  `∫₀^∞ t^{s-1} e^{-λt} dt = λ^{-s} Γ(s)`,
from Mathlib's `integral_cpow_mul_exp_neg_mul_Ioi`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace ArithCoh.Archimedean

section PerMode

/-- Mellin transform of a single exponential mode (PROVED). -/
theorem mellin_exp_neg {s : ℂ} {lam : ℝ} (hs : 0 < s.re) (hlam : 0 < lam) :
    mellin (fun t : ℝ => Complex.exp (-(lam * t))) s
      = (lam : ℂ) ^ (-s) * Complex.Gamma s := by
  have hbase := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := lam) hs hlam
  have hpow : ((1 / (lam : ℂ)) ^ s) = (lam : ℂ) ^ (-s) := by
    have harg : Complex.arg (lam : ℂ) ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hlam.le]
      exact (ne_of_gt Real.pi_pos).symm
    have hne : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    rw [one_div, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg _ _]
  simp only [mellin, smul_eq_mul]
  rw [hbase, hpow]

end PerMode

end ArithCoh.Archimedean
