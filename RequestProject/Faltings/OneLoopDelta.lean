import RequestProject.Faltings.CycleProjection
import Mathlib.Tactic

/-!
# Faltings 2021, p.83: non-separating one-node regression

For a single vertex and one loop, the entire edge space is the cycle
space. The period quadratic form is one-dimensional, so its determinant
is proportional to the loop length s, and its logarithm carries the
log-log term when s=-log|t|.

This source proves the finite graph identities and the formal coefficient
of the non-separating asymptotic. The analytic estimate det(Y) ~ c*s and
bounded-error asymptotics of the actual delta invariant are NOT proved.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degeneration

/-- Single-loop cycle space: a flow has only one coordinate. -/
theorem singleton_cycleMean (s x : ℝ) (hs : s ≠ 0) :
    cycleMean (fun _ : Fin 1 => s) (fun _ : Fin 1 => x) = x := by
  unfold cycleMean
  simp
  exact mul_div_cancel_left₀ x hs

/-- The graph cycle weight is identically one on a one-loop graph,
when the positive edge length is nonzero. -/
theorem one_loop_weight (s : ℝ) (hs : s ≠ 0) :
    s * (1 / s) = 1 := by
  field_simp [hs]

/-- The graph/cycle part of Theorem 7 in the one-loop specialization,
with K-energy, c(Gamma) and period remainder all zero. -/
def oneLoopDeltaLinear (genus length : ℝ) : ℝ :=
  length + (genus - 1) / (3 * genus) * length

/-- The coefficient stated in the final paragraph of Faltings 2021,
p.83: (4g-1)/(3g) times the loop length. -/
theorem oneLoopDeltaLinear_eq (genus length : ℝ) (hg : genus ≠ 0) :
    oneLoopDeltaLinear genus length =
      (4 * genus - 1) / (3 * genus) * length := by
  unfold oneLoopDeltaLinear
  field_simp [hg]
  ring

/-- The exact graph-model expression, retaining the period determinant
as an independent datum rather than pretending it is an actual Jacobian. -/
def oneLoopDeltaModel (genus length detY : ℝ) : ℝ :=
  6 * Real.log detY + oneLoopDeltaLinear genus length

theorem oneLoopDeltaModel_eq (genus length detY : ℝ) (hg : genus ≠ 0) :
    oneLoopDeltaModel genus length detY =
      6 * Real.log detY + (4 * genus - 1) / (3 * genus) * length := by
  rw [oneLoopDeltaModel, oneLoopDeltaLinear_eq genus length hg]

end ArithCoh.Faltings.Degeneration
