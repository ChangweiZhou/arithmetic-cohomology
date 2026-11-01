module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatDerivativeSemigroup
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffErrorSquare

/-! Positive-time operator continuity of the genuine radial heat derivative and cutoff error. -/
@[expose] public noncomputable section
open Set Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderRadialHeatDerivativeReal (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  if ht : 0 < t then cylinderRadialHeatDerivative ℓ hℓ ht else 0

theorem cylinderRadialHeatDerivativeReal_positive (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    cylinderRadialHeatDerivativeReal ℓ hℓ t = cylinderRadialHeatDerivative ℓ hℓ ht := by
  simp only [cylinderRadialHeatDerivativeReal,dif_pos ht]

theorem cylinderRadialHeatDerivativeReal_continuousAt (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (cylinderRadialHeatDerivativeReal ℓ hℓ) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := by dsimp [a]; linarith
  have hsub : ContinuousAt (fun s : ℝ => s - a) t := continuousAt_id.sub continuousAt_const
  have hh : ContinuousAt (fun s => cylinderHeatPositiveTime ℓ hℓ (s - a)) t :=
    ContinuousAt.comp (f := fun s : ℝ => s - a) (x := t)
      (cylinderHeatPositiveTime_continuousAt ℓ hℓ (t := t - a) (sub_pos.mpr hat)) hsub
  have hc : ContinuousAt (fun s => (cylinderRadialHeatDerivative ℓ hℓ ha).comp
      (cylinderHeatPositiveTime ℓ hℓ (s - a))) t := continuousAt_const.clm_comp hh
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with s hs
  have hsp : 0 < s := ha.trans hs
  rw [cylinderRadialHeatDerivativeReal_positive ℓ hℓ hsp]
  have he := cylinderRadialHeatDerivative_add ℓ hℓ ha (sub_pos.mpr hs)
  have hsum : a + (s - a) = s := by ring
  simpa only [hsum] using he

def cylinderHeatCutoffErrorReal (ℓ : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest) (t : ℝ) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  -((cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))).comp
      (cylinderRadialHeatDerivativeReal ℓ hℓ t) +
    (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))).comp
      (cylinderRadialHeatDerivativeReal ℓ hℓ t)) -
    (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))).comp
      (cylinderHeatPositiveTime ℓ hℓ t)

theorem cylinderHeatCutoffErrorReal_positive (ℓ : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
    {t : ℝ} (ht : 0 < t) : cylinderHeatCutoffErrorReal ℓ hℓ φ t = cylinderHeatCutoffError ℓ hℓ ht φ := by
  simp only [cylinderHeatCutoffErrorReal,cylinderHeatCutoffError,cylinderRadialHeatDerivativeReal_positive ℓ hℓ ht]

theorem cylinderHeatCutoffErrorReal_continuousAt (ℓ : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (cylinderHeatCutoffErrorReal ℓ hℓ φ) t := by
  have hd := cylinderRadialHeatDerivativeReal_continuousAt ℓ hℓ ht
  have hh := cylinderHeatPositiveTime_continuousAt ℓ hℓ ht
  exact (((continuousAt_const.clm_comp hd).add (continuousAt_const.clm_comp hd)).neg).sub
    (continuousAt_const.clm_comp hh)

end ArithCoh.Jorgenson.Degeneration.Spin
