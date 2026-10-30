module
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusExtension
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric
public import Mathlib.Analysis.Distribution.TestFunction

/-! Actual compact annulus test functions for EVERY spin half-mode, produced
from actual compact radial tests in the original plumbing logarithmic strip. -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing

theorem regularAnnulusMode_zero_not_tsupport (n : ℤ) (v : ℝ → ℂ) (hv : HasCompactSupport v) :
    (0 : ℂ) ∉ tsupport (regularAnnulusMode n v) := by
  obtain ⟨a,ha⟩ := compactProfile_lower_zero v hv
  exact notMem_tsupport_iff_eventuallyEq.mpr (regularAnnulusMode_eventually_zero n v a ha)

theorem regularAnnulusMode_tsupport_log (n : ℤ) (v : ℝ → ℂ) (hv : HasCompactSupport v)
    (z : ℂ) (hz : z ∈ tsupport (regularAnnulusMode n v)) :
    z ≠ 0 ∧ Real.log ‖z‖ ∈ tsupport v := by
  have h0 : z ≠ 0 := by intro h; subst z; exact regularAnnulusMode_zero_not_tsupport n v hv hz
  refine ⟨h0,?_⟩
  by_contra hp
  have hc : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr h0)
  have he : ∀ᶠ w in 𝓝 z, Real.log ‖w‖ ∉ tsupport v :=
    hc ((isClosed_tsupport v).isOpen_compl.mem_nhds hp)
  have hg : regularAnnulusMode n v =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [he] with w hw
    exact regularAnnulusMode_profile_zero n v w (image_eq_zero_of_notMem_tsupport hw)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hg) hz

theorem neck_mem_of_log_mem (τ : Parameter) {z : ℂ} (hz : z ≠ 0)
    (hs : Real.log ‖z‖ ∈ Ioo (-τ.logLength) 0) : z ∈ τ.neck := by
  change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
  refine ⟨?_,?_⟩
  · apply (Real.log_lt_log_iff (norm_pos_iff.mpr τ.nonzero) (norm_pos_iff.mpr hz)).mp
    simpa only [Parameter.logLength,neg_neg] using hs.1
  · apply (Real.log_lt_log_iff (norm_pos_iff.mpr hz) zero_lt_one).mp
    simpa only [Real.log_one] using hs.2

def annulusLogStrip (τ : Parameter) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-τ.logLength) 0,isOpen_Ioo⟩

def annulusModeTest (τ : Parameter) (n : ℤ) (v : 𝓓(annulusLogStrip τ,ℂ)) :
    𝓓(τ.neck,ℂ) where
  toFun := regularAnnulusMode n v
  contDiff' := regularAnnulusMode_smooth n v v.contDiff v.hasCompactSupport
  hasCompactSupport' := regularAnnulusMode_hasCompactSupport n v v.hasCompactSupport
  tsupport_subset' := by
    intro z hz
    obtain ⟨h0,hp⟩ := regularAnnulusMode_tsupport_log n v v.hasCompactSupport z hz
    exact neck_mem_of_log_mem τ h0 (v.tsupport_subset hp)

theorem annulusModeTest_logPullback (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) (w : ℂ) :
    logCoefficient (annulusModeTest τ n v) w = complexModeCoefficient n v w :=
  regularAnnulusMode_logPullback n v w

end ArithCoh.Jorgenson.Degeneration.Spin
