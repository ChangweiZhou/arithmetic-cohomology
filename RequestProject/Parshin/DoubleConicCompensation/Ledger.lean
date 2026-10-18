import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.DoubleConicCompensation
/-- Correct reduction for the specified target INCLUDING delta_F. The
geometric/metric degree formula remains an explicit premise. -/
theorem target_defect (W H D₀ D₁ delta L c : ℝ)
    (h : W=4/3*H+D₀/3+3*D₁+delta/3-4/3*L+c) :
    W-3*(D₀+D₁+delta)=4/3*(H-2*D₀-2*delta-L)+c := by linarith
 theorem target_iff (W H D₀ D₁ delta L c C : ℝ)
    (h : W=4/3*H+D₀/3+3*D₁+delta/3-4/3*L+c) :
    W≤3*(D₀+D₁+delta)+C ↔ H-2*D₀-2*delta-L≤3/4*(C-c) := by
  have hh := target_defect W H D₀ D₁ delta L c h
  constructor <;> intro hb <;> linarith
/-- Nonnegative abstract ledgers do not produce a uniform bound. This is
an algebraic countermodel, not a geometric curve counterexample. -/
theorem ledger_no_uniform_bound :
    ¬∃ C : ℝ, ∀ W H : ℝ, 0≤H → W=4/3*H → W≤C := by
  rintro ⟨C,hC⟩
  let H := |C|+1
  have hh := hC (4/3*H) H (by dsimp [H]; positivity) rfl
  have hc := le_abs_self C
  dsimp [H] at hh
  linarith [abs_nonneg C]
end ArithCoh.Parshin.DoubleConicCompensation
