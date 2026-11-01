module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderCutoffDuhamelDerivative
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffTimeContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual integrated cutoff Duhamel identity on every compact interior time interval. -/
@[expose] public noncomputable section
open Set MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_cutoff_duhamel_interior (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbt : b < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : CylinderL2) :
    (∫ s in a..b, cylinderHeatPositiveTime ℓ hℓ (t - s)
      (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)) =
      cylinderHeatPositiveTime ℓ hℓ (t - b)
        (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ) (cylinderHeatPositiveTime ℓ hℓ b u)) -
      cylinderHeatPositiveTime ℓ hℓ (t - a)
        (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ) (cylinderHeatPositiveTime ℓ hℓ a u)) := by
  let M := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
  let F := fun s => cylinderHeatPositiveTime ℓ hℓ (t - s) (M (cylinderHeatPositiveTime ℓ hℓ s u))
  let g := fun s => cylinderHeatPositiveTime ℓ hℓ (t - s) (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)
  have hback (s : ℝ) (hs : s ∈ Icc a b) : ContinuousAt (fun r => cylinderHeatPositiveTime ℓ hℓ (t - r)) s :=
    (cylinderHeatPositiveTime_continuousAt ℓ hℓ (by linarith [hs.2] : 0 < t - s)).comp
      (continuousAt_const.sub continuousAt_id)
  have hF : ContinuousOn F (Icc a b) := by
    intro s hs
    have hpos : 0 < s := ha.trans_le hs.1
    have hv := M.continuous.continuousAt.comp
      (cylinderHeatPositiveTime_apply_hasDerivAt ℓ hℓ hpos u).continuousAt
    exact ((hback s hs).clm_apply hv).continuousWithinAt
  have hg : ContinuousOn g (Icc a b) := by
    intro s hs
    have hpos : 0 < s := ha.trans_le hs.1
    have he : ContinuousAt (fun r => cylinderHeatCutoffErrorReal ℓ hℓ φ r u) s :=
      (cylinderHeatCutoffErrorReal_continuousAt ℓ hℓ φ hpos).clm_apply continuousAt_const
    exact ((hback s hs).clm_apply he).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF _ (hg.intervalIntegrable_of_Icc hab)
  intro s hs
  have hpos : 0 < s := ha.trans hs.1
  have hst : s < t := hs.2.trans hbt
  simpa only [F,g,M,cylinderHeatCutoffErrorReal_positive ℓ hℓ φ hpos] using
    cylinderHeat_cutoff_duhamel_hasDerivAt ℓ hℓ t s hpos hst φ hφ u

end ArithCoh.Jorgenson.Degeneration.Spin
