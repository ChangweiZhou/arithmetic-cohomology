module
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests

/-! Actual tests supported strictly inside the exact hyperbolic part of the
original grafted neck. No small-parameter nonemptiness is assumed here. -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing

def centralLogStrip (τ : Parameter) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-τ.logLength - Real.log (1/4 : ℝ)) (Real.log (1/4 : ℝ)),isOpen_Ioo⟩

theorem centralLogStrip_subset (τ : Parameter) :
    (centralLogStrip τ : Set ℝ) ⊆ annulusLogStrip τ := by
  have hc : Real.log (1/4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  intro s hs
  change -τ.logLength - Real.log (1/4 : ℝ) < s ∧ s < Real.log (1/4 : ℝ) at hs
  exact ⟨by linarith [hs.1],lt_trans hs.2 hc⟩

def centralProfile (τ : Parameter) (v : 𝓓(centralLogStrip τ,ℂ)) :
    𝓓(annulusLogStrip τ,ℂ) where
  toFun := v
  contDiff' := v.contDiff
  hasCompactSupport' := v.hasCompactSupport
  tsupport_subset' := fun _ hz => centralLogStrip_subset τ (v.tsupport_subset hz)

theorem central_log_bounds (τ : Parameter) {z : ℂ} (h0 : z ≠ 0)
    (hs : Real.log ‖z‖ ∈ centralLogStrip τ) :
    z ∈ τ.neck ∧ ‖z‖ < (1/4 : ℝ) ∧ ‖neckSwap τ z‖ < (1/4 : ℝ) := by
  have hz := neck_mem_of_log_mem τ h0 (centralLogStrip_subset τ hs)
  refine ⟨hz,?_,?_⟩
  · exact (Real.log_lt_log_iff (norm_pos_iff.mpr h0) (by norm_num)).mp hs.2
  · apply (Real.log_lt_log_iff (norm_pos_iff.mpr (div_ne_zero τ.nonzero h0)) (by norm_num)).mp
    change Real.log ‖neckSwap τ z‖ < _
    rw [neckSwap_log τ h0]
    have hh := hs.1
    change -τ.logLength - Real.log (1/4 : ℝ) < Real.log ‖z‖ at hh
    linarith

theorem centralAnnulusMode_support (τ : Parameter) (n : ℤ)
    (v : 𝓓(centralLogStrip τ,ℂ)) {z : ℂ}
    (hz : z ∈ tsupport (annulusModeTest τ n (centralProfile τ v))) :
    z ∈ τ.neck ∧ ‖z‖ < (1/4 : ℝ) ∧ ‖neckSwap τ z‖ < (1/4 : ℝ) := by
  obtain ⟨h0,hp⟩ := regularAnnulusMode_tsupport_log n (centralProfile τ v)
    (centralProfile τ v).hasCompactSupport z hz
  exact central_log_bounds τ h0 (v.tsupport_subset hp)

end ArithCoh.Jorgenson.Degeneration.Spin
