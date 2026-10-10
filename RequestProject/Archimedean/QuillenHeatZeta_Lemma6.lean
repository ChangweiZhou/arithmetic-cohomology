module

public import RequestProject.Archimedean.M5DeltaDefect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 6: Quillen metric and anomaly formula
Quillen metric as L² scaled by torsion (PROVED); Bott–Chern anomaly
(named) with PROVED composition/reversal.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Archimedean

section QuillenMetric

/-- The Quillen metric (PROVED construction): the L² metrized line scaled
by the analytic torsion. -/
def quillenMetrizedLine (l2 : M5MetrizedLine) (logT : ℝ) : M5MetrizedLine where
  genNorm := l2.genNorm * Real.exp (-logT)
  genNorm_pos := mul_pos l2.genNorm_pos (Real.exp_pos _)

theorem quillenMetrizedLine_genNorm (l2 : M5MetrizedLine) (logT : ℝ) :
    (quillenMetrizedLine l2 logT).genNorm = l2.genNorm * Real.exp (-logT) := rfl

/-- Quillen scaling law (PROVED). -/
theorem quillen_log_ratio (l2 : M5MetrizedLine) (logT : ℝ) :
    Real.log ((quillenMetrizedLine l2 logT).genNorm / l2.genNorm) = -logT := by
  have hne : l2.genNorm ≠ 0 := l2.genNorm_pos.ne'
  have hexp_ne : Real.exp (-logT) ≠ 0 := (Real.exp_pos _).ne'
  rw [quillenMetrizedLine_genNorm, Real.log_div (mul_ne_zero hne hexp_ne) hne,
    Real.log_mul hne hexp_ne, Real.log_exp]
  ring

/-- Bott–Chern anomaly data (named analytic input): under a metric
variation the Quillen norm scales by `exp(−B̃/2)` where `B̃` is the
integrated Bott–Chern secondary term (Bismut–Gillet–Soulé). -/
structure MetricVariation (Q Q' : M5MetrizedLine) where
  bottChern : ℝ
  anomaly_eq : Q'.genNorm = Q.genNorm * Real.exp (-bottChern / 2)

/-- Anomaly composition (PROVED): successive variations add. -/
theorem MetricVariation.trans {Q Q' Q'' : M5MetrizedLine}
    (V : MetricVariation Q Q') (W : MetricVariation Q' Q'') :
    ∃ V' : MetricVariation Q Q'', V'.bottChern = V.bottChern + W.bottChern := by
  refine ⟨⟨V.bottChern + W.bottChern, ?_⟩, rfl⟩
  have hexp : (-V.bottChern / 2 + -W.bottChern / 2)
      = (-(V.bottChern + W.bottChern) / 2) := by ring
  rw [W.anomaly_eq, V.anomaly_eq, mul_assoc, ← Real.exp_add, hexp]

/-- Anomaly reversal (PROVED): reversing a variation negates the term. -/
theorem MetricVariation.symm {Q Q' : M5MetrizedLine} (V : MetricVariation Q Q') :
    ∃ V' : MetricVariation Q' Q, V'.bottChern = -V.bottChern := by
  refine ⟨⟨-V.bottChern, ?_⟩, rfl⟩
  have hbc : (- -V.bottChern / 2) = V.bottChern / 2 := by ring
  rw [hbc, V.anomaly_eq, mul_assoc, ← Real.exp_add]
  have hexp0 : (-V.bottChern / 2 + V.bottChern / 2) = 0 := by ring
  rw [hexp0, Real.exp_zero, mul_one]

end QuillenMetric

end ArithCoh.Archimedean