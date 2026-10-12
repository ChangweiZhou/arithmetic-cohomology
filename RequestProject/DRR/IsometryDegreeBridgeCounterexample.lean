import RequestProject.DRR.ArithmeticDRRIsometry_Lemma5
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The legacy universal IsometryDegreeBridge is impossible: on the same
unit-norm line with mu=2, it gives 0=-log 2. Actual arithmetic degree
is handled in the number-field Noether.Comparison module. -/
set_option autoImplicit false
noncomputable section
open ArithCoh.Archimedean
namespace ArithCoh.DRR.Isometry
theorem no_universal_isometryDegreeBridge (B : IsometryDegreeBridge) : False := by
  let L : M5MetrizedLine := ⟨1, by norm_num⟩
  have h := B.deg_defect L L (2 : ℂ) (by norm_num)
  have hdef : m5NormDefect L L (2 : ℂ) = -Real.log (2 : ℝ) := by
    norm_num [m5NormDefect, L]
  rw [hdef] at h
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  linarith
end ArithCoh.DRR.Isometry
