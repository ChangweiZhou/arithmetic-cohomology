module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGraphRepresentative
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-! # The bounded continuous graph representative is the actual L2 function -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- Almost-everywhere identification is derived from the SAME test graph:
strong graph convergence gives both uniform function convergence and an
almost-everywhere L2 subsequence. No representative compatibility is assumed. -/
theorem radialFreeGraphRepresentative_ae (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (u : factorClosedGraph ℓ 0 hℓ) :
    (radialFreeGraphRepresentative ℓ hℓ u : ℝ → ℂ) =ᵐ[volume]
      (u.val.1 : ℝ → ℂ) := by
  obtain ⟨s,hs,hsu⟩ := mem_closure_iff_seq_limit.mp (radialFreeTestGraph_denseRange ℓ hℓ u)
  choose f hf using hs
  have hseq : Tendsto (fun j => radialFreeTestGraph ℓ hℓ (f j)) atTop (𝓝 u) := by
    simpa only [hf] using hsu
  have hL2 : Tendsto (fun j => testL2 (f j)) atTop (𝓝 u.val.1) := by
    exact ((continuous_fst.comp continuous_subtype_val).tendsto u).comp hseq
  obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j : ℕ, testL2 (f j) x = f j x :=
    ae_all_iff.mpr (fun j => coeFn_testL2 (f j))
  filter_upwards [ha,hall] with x hx hax
  have hbc := (radialFreeGraphRepresentative ℓ hℓ).continuous.tendsto u |>.comp hseq
  have heval : Continuous (fun g : BoundedContinuousFunction ℝ ℂ => g x) := by fun_prop
  have hp := (heval.tendsto (radialFreeGraphRepresentative ℓ hℓ u)).comp hbc
  change Tendsto (fun j => radialFreeGraphRepresentative ℓ hℓ (radialFreeTestGraph ℓ hℓ (f j)) x)
    atTop (𝓝 (radialFreeGraphRepresentative ℓ hℓ u x)) at hp
  have hp' : Tendsto (fun j => f j x) atTop (𝓝 (radialFreeGraphRepresentative ℓ hℓ u x)) := by
    simpa only [Function.comp_apply,radialFreeGraphRepresentative_test] using hp
  have hsub := hp'.comp hns.tendsto_atTop
  have hx' : Tendsto (fun j => f (ns j) x) atTop (𝓝 (u.val.1 x)) := by
    simpa only [hax] using hx
  exact tendsto_nhds_unique hsub hx'

end ArithCoh.Jorgenson.Degeneration.Spin
