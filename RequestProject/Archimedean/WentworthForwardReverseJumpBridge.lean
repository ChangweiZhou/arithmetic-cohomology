module

public import RequestProject.Archimedean.WentworthReverseProposition51
public import RequestProject.Archimedean.WentworthForwardJumpHalf

set_option autoImplicit false

/-!
# Wentworth W08: first FORWARD/REVERSE contact at Proposition 5.1

The forward route proves Corollary 3.6 in MULTIPLICATIVE form:
  det' N_t / length(gamma_t) -> 1/2.

The reverse route needs the LOGARITHMIC version:
  log(det' N_t / length(gamma_t)) -> -log 2.

These are NOT independent analytic hypotheses. The logarithmic limit
follows automatically by continuity of the real logarithm at 1/2.
This producer then feeds the resulting logarithmic statement into
the existing REVERSE Proposition 5.1 determinant degeneration.

This is a genuine common theorem interface rather than two unrelated
'jump' placeholders, while the actual geometric determinant limit
remains a clearly visible input to be produced by the forward DtN
trace-class/regularized-determinant work.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter
open ArithCoh.Archimedean.Wentworth

/-- The exact conversion of the forward multiplicative Corollary 3.6
into the reverse logarithmic limit with the correct sign. -/
theorem jump_ratio_half_implies_log_limit
    {α : Type*} (F : Filter α) (jumpRatio : α → ℝ)
    (hHalf : Tendsto jumpRatio F (nhds (1 / 2 : ℝ))) :
    Tendsto (fun t => Real.log (jumpRatio t)) F
      (nhds (-Real.log 2)) := by
  have hHalfNonzero : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hLog : Tendsto (fun t => Real.log (jumpRatio t)) F
      (nhds (Real.log (1 / 2 : ℝ))) :=
    (Real.continuousAt_log hHalfNonzero).tendsto.comp hHalf
  have hValue : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hValue] at hLog
  exact hLog

/-- One reusable, normalization-safe Wentworth integration seam:
BFK factorization, exact squared disk determinant, the *FORWARD*
multiplicative jump ratio limit 1/2, and the full anomaly imply
Proposition 5.1 with the exact -c0/6 constant.

The jump limit is no longer independently re-stated as an unrelated
logarithmic assumption. The D/J/A constant arithmetic was proved
in the reverse producer, and not reimplemented here. -/
theorem logQ_prop51_from_forward_jump_ratio
    {α : Type*} (F : Filter α)
    (ζd : ℝ) (logQPlus logQMinus A_Q : ℝ)
    (L logQT diskLogSq jumpRatio anomaly gluingDefect : α → ℝ)
    (hGluing : ∀ t,
      logQT t = logQPlus + logQMinus -
        diskLogSq t - Real.log (jumpRatio t) +
          anomaly t + gluingDefect t)
    (hGluingDefect : Tendsto gluingDefect F (nhds 0))
    (hDisk : Tendsto
      (fun t => diskLogSq t + (1 / 3 : ℝ) * L t) F
      (nhds (diskLogConstant ζd)))
    (hJumpRatio : Tendsto jumpRatio F (nhds (1 / 2 : ℝ)))
    (hAnomaly : Tendsto
      (fun t => anomaly t - (A_Q - (1 / 3 : ℝ)) * L t) F
      (nhds (-1))) :
    Tendsto (fun t => logQT t - A_Q * L t) F
      (nhds (logQPlus + logQMinus - wC0 ζd / 6)) := by
  exact logQ_prop51_from_disk_jump_anomaly F ζd
    logQPlus logQMinus A_Q L logQT diskLogSq
    (fun t => Real.log (jumpRatio t)) anomaly gluingDefect
    hGluing hGluingDefect hDisk
    (jump_ratio_half_implies_log_limit F jumpRatio hJumpRatio)
    hAnomaly

end ArithCoh.Archimedean.WentworthReverse
end
