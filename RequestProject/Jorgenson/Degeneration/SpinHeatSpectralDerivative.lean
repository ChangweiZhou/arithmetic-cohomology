module
public import RequestProject.Jorgenson.Degeneration.SpinHeatSpectralCurves
public import RequestProject.Jorgenson.Degeneration.SpinHeatTimeDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The heat time equation in the compact spectral Banach space -/
@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (K : Set ℝ) [CompactSpace K]

theorem heatSpectralCurve_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatSpectralCurve K)
      (heatSpectralCurve K t - heatInverseSpectralCurve K t) t := by
  let G : ℝ → C(K, ℝ) := fun s => heatSpectralCurve K s - heatInverseSpectralCurve K s
  have hc : ContinuousOn G (Ioi 0) := by
    intro s hs
    exact ((heatSpectralCurve_continuousAt K hs).sub
      (heatInverseSpectralCurve_continuousAt K hs)).continuousWithinAt
  have hd : HasDerivAt (fun u => heatSpectralCurve K t + ∫ s in t..u, G s) (G t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable G volume t t)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hc.continuousAt (isOpen_Ioi.mem_nhds ht))).const_add (heatSpectralCurve K t)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  have hseg : uIcc t u ⊆ Ioi (0 : ℝ) := by
    intro s hs
    have hh : min t u ≤ s := hs.1
    exact lt_of_lt_of_le (lt_min ht hu) hh
  have hi : IntervalIntegrable G volume t u := (hc.mono hseg).intervalIntegrable
  apply ContinuousMap.ext
  intro x
  have he := (ContinuousMap.evalCLM (R := ℝ) x).intervalIntegral_comp_comm hi
  change (∫ s in t..u, (G s) x) = (∫ s in t..u, G s) x at he
  have hx : (∫ s in t..u, (G s) x) =
      heatResolventMultiplier u x - heatResolventMultiplier t x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      have hp := hseg hs
      have h := heatResolventMultiplier_time_hasDerivAt s x
      simpa only [G, ContinuousMap.sub_apply, heatSpectralCurve_apply K hp,
        heatInverseSpectralCurve_apply K hp] using h
    · exact (((ContinuousMap.evalCLM (R := ℝ) x).continuous.comp_continuousOn hc).mono hseg).intervalIntegrable
  symm
  change heatSpectralCurve K t x + (∫ s in t..u, G s) x = heatSpectralCurve K u x
  rw [← he, hx, heatSpectralCurve_apply K ht, heatSpectralCurve_apply K hu]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
