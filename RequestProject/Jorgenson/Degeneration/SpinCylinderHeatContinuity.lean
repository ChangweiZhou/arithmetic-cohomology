module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatSemigroup
public import RequestProject.Jorgenson.Degeneration.SpinHeatMultiplierJoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! # Operator-norm time continuity away from zero for the actual cylinder semigroup -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeatPositiveTime_continuousAt (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (cylinderHeatPositiveTime ℓ hℓ) t := by
  unfold cylinderHeatPositiveTime
  apply continuousAt_cfc_fun (p := IsSelfAdjoint)
    (heatResolventMultiplier_uniform_at ht _ (spectrum.isCompact (cylinderResolvent ℓ hℓ)))
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (heatResolventMultiplier_contDiff hs).continuous.continuousOn

end ArithCoh.Jorgenson.Degeneration.Spin
