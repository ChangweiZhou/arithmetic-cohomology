import RequestProject.Faltings.Degenerating.MetricDefectBridge_Defs
import RequestProject.Faltings.OneLoopDelta
import Mathlib.Tactic

/-!
# Page-83 source-sign regression for Faltings (2021), Theorem 7

The rendered paper prints -6 log(det Y), and the one-loop example
specializes to -6 log(s_e) + (4g-1)/(3g) s_e.
The earlier bridge erroneously used +6 log(s_e).

This is an exact symbolic comparison when the model determinant
parameter is assigned the edge length; it does not assert the
analytic asymptotic det Y ~ constant*s_e.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.Bridge

/-- Connect the corrected nonseparating bridge with the previously
kernel-checked one-loop graph model, without claiming a geometric
period-matrix identification. -/
theorem loopNodePrincipal_agrees_oneLoopDeltaModel
    {g : ℕ} (N : LoopNodeData g) :
    loopNodePrincipal N =
      ArithCoh.Faltings.Degeneration.oneLoopDeltaModel
        (g : ℝ) N.se N.se := by
  have hg : (g : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lt_trans (by decide : 0 < 1) N.hg)
  unfold loopNodePrincipal
  rw [ArithCoh.Faltings.Degeneration.oneLoopDeltaModel_eq
    (g : ℝ) N.se N.se hg]
  ring

end ArithCoh.Faltings.Degenerating.Bridge
