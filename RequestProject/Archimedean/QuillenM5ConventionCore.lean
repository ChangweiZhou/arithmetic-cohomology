module

public import RequestProject.Archimedean.M5NormDefectCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-! Exact declaration-body extraction from RequestProject/Archimedean/QuillenHeatZeta_Lemma7.lean.
The old module retains all prior public imports and re-exports this core.
No declaration name, statement or proof body is changed. -/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Archimedean

section DeligneConstantsM5

/-- The Faltings metric from the Quillen metric (PROVED construction):
scaled by `exp(a(g)/2)` — Jorgenson's precise Quillen–Faltings relation. -/
def faltingsOfQuillen (Q : M5MetrizedLine) (a_g : ℝ) : M5MetrizedLine where
  genNorm := Q.genNorm * Real.exp (a_g / 2)
  genNorm_pos := mul_pos Q.genNorm_pos (Real.exp_pos _)

theorem faltingsOfQuillen_genNorm (Q : M5MetrizedLine) (a_g : ℝ) :
    (faltingsOfQuillen Q a_g).genNorm = Q.genNorm * Real.exp (a_g / 2) := rfl

/-- The Quillen–Faltings log ratio (PROVED): exactly where `a(g)` enters. -/
theorem faltings_quillen_log_ratio (Q : M5MetrizedLine) (a_g : ℝ) :
    Real.log ((faltingsOfQuillen Q a_g).genNorm / Q.genNorm) = a_g / 2 := by
  have hne : Q.genNorm ≠ 0 := Q.genNorm_pos.ne'
  have hexp_ne : Real.exp (a_g / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [faltingsOfQuillen_genNorm, Real.log_div (mul_ne_zero hne hexp_ne) hne,
    Real.log_mul hne hexp_ne, Real.log_exp]
  ring

/-- Deligne-isomorphism defect input (named analytic input): Jorgenson's
evaluation — the norm defect of the Deligne isomorphism is `exp(a(g)/2)`
(the Deligne-constant stream's theorem). -/
structure DeligneIsomInput (a_g : ℝ) where
  src : M5MetrizedLine
  tgt : M5MetrizedLine
  mu : ℂ
  mu_ne : mu ≠ 0
  defect_eq : ‖mu‖ * tgt.genNorm / src.genNorm = Real.exp (a_g / 2)

/-- The Riemann–Roch-adjusted source line. -/
def rrAdjusted (src : M5MetrizedLine) (a_g : ℝ) : M5MetrizedLine where
  genNorm := src.genNorm * Real.exp (a_g / 2)
  genNorm_pos := mul_pos src.genNorm_pos (Real.exp_pos _)

theorem rrAdjusted_genNorm (src : M5MetrizedLine) (a_g : ℝ) :
    (rrAdjusted src a_g).genNorm = src.genNorm * Real.exp (a_g / 2) := rfl

/-- Exact isometry (PROVED): adjusting the source metric by the
Riemann–Roch factor `e^{a(g)/2}` kills the norm defect — the Deligne
isomorphism becomes an exact isometry, not one up to a multiplicative
constant (Jorgenson §9). Decision A is untouched: this is the Quillen
side, and `m5NormDefect` is M5's own defect. -/
theorem rr_metric_exact_isometry {a_g : ℝ} (D : DeligneIsomInput a_g) :
    m5NormDefect (rrAdjusted D.src a_g) D.tgt D.mu = 0 := by
  unfold m5NormDefect
  rw [rrAdjusted_genNorm]
  have harg : ‖D.mu‖ * D.tgt.genNorm / (D.src.genNorm * Real.exp (a_g / 2)) = 1 := by
    rw [div_mul_eq_div_div, D.defect_eq, div_self (Real.exp_pos _).ne']
  rw [harg, Real.log_one, neg_zero]


end DeligneConstantsM5

end ArithCoh.Archimedean