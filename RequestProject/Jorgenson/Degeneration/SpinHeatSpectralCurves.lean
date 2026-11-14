module
public import RequestProject.Jorgenson.Degeneration.SpinHeatInverseMultiplierJoint
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Continuous spectral curves for the actual heat time equation -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (K : Set ℝ)

def heatSpectralCurve (t : ℝ) : C(K,ℝ) :=
  if ht : 0 < t then ⟨fun x => heatResolventMultiplier t x,
    (heatResolventMultiplier_contDiff ht).continuous.comp continuous_subtype_val⟩ else 0

def heatInverseSpectralCurve (t : ℝ) : C(K,ℝ) :=
  if ht : 0 < t then ⟨fun x => heatInverseResolventMultiplier t x,
    (heatInverseResolventMultiplier_contDiff ht).continuous.comp continuous_subtype_val⟩ else 0

theorem heatSpectralCurve_apply {t : ℝ} (ht : 0 < t) (x : K) :
    heatSpectralCurve K t x = heatResolventMultiplier t x := by simp [heatSpectralCurve, ht]

theorem heatInverseSpectralCurve_apply {t : ℝ} (ht : 0 < t) (x : K) :
    heatInverseSpectralCurve K t x = heatInverseResolventMultiplier t x := by
  simp [heatInverseSpectralCurve, ht]

variable [CompactSpace K]

theorem heatSpectralCurve_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (heatSpectralCurve K) t := by
  have hm : Continuous (fun p : (Ioi (0 : ℝ)) × K => ((p.1 : ℝ), (p.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hj : Continuous (fun p : (Ioi (0 : ℝ)) × K => heatResolventMultiplier p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p => by
      have hh : ContinuousAt (fun q : ℝ × ℝ => heatResolventMultiplier q.1 q.2)
          ((p.1 : ℝ), (p.2 : ℝ)) :=
        (heatResolventMultiplier_joint_contDiffAt (t := (p.1 : ℝ)) (x := (p.2 : ℝ)) p.1.property).continuousAt
      exact ContinuousAt.comp (f := fun q : (Ioi (0 : ℝ)) × K =>
        ((q.1 : ℝ), (q.2 : ℝ))) hh hm.continuousAt
  have hp : Continuous (fun s : Ioi (0 : ℝ) => heatSpectralCurve K s) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    convert hj using 1
    funext p
    exact heatSpectralCurve_apply K p.1.property p.2
  have ho : ContinuousOn (heatSpectralCurve K) (Ioi 0) :=
    continuousOn_iff_continuous_restrict.mpr hp
  exact ho.continuousAt (isOpen_Ioi.mem_nhds ht)

theorem heatInverseSpectralCurve_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (heatInverseSpectralCurve K) t := by
  have hm : Continuous (fun p : (Ioi (0 : ℝ)) × K => ((p.1 : ℝ), (p.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hj : Continuous (fun p : (Ioi (0 : ℝ)) × K => heatInverseResolventMultiplier p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p => by
      have hh : ContinuousAt (fun q : ℝ × ℝ => heatInverseResolventMultiplier q.1 q.2)
          ((p.1 : ℝ), (p.2 : ℝ)) :=
        (heatInverseResolventMultiplier_joint_contDiffAt (t := (p.1 : ℝ)) (x := (p.2 : ℝ)) p.1.property).continuousAt
      exact ContinuousAt.comp (f := fun q : (Ioi (0 : ℝ)) × K =>
        ((q.1 : ℝ), (q.2 : ℝ))) hh hm.continuousAt
  have hp : Continuous (fun s : Ioi (0 : ℝ) => heatInverseSpectralCurve K s) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    convert hj using 1
    funext p
    exact heatInverseSpectralCurve_apply K p.1.property p.2
  have ho : ContinuousOn (heatInverseSpectralCurve K) (Ioi 0) :=
    continuousOn_iff_continuous_restrict.mpr hp
  exact ho.continuousAt (isOpen_Ioi.mem_nhds ht)

end ArithCoh.Jorgenson.Degeneration.Spin
