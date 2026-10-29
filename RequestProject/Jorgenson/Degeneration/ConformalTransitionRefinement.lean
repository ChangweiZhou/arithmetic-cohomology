module
public import RequestProject.Jorgenson.Degeneration.ConformalRestrictedCompatibility

/-! # Actual transition values and derivatives under original-chart refinement -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Conformal

theorem refined_transition_point
    {M : Type*} [TopologicalSpace M] (e f E F : OpenPartialHomeomorph M ℂ)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V)
    (he : e ≈ E.restr U) (hf : f ≈ F.restr V)
    {z : ℂ} (hz : z ∈ (e.symm.trans f).source) :
    z ∈ (E.symm.trans F).source ∧ e.symm.trans f z = E.symm.trans F z := by
  have hleft := E.restr_symm_trans (e' := F.restr V)
    (E.open_source.inter hU) (E.isOpen_image_source_inter hU) inter_subset_left
  rw [E.restr_source_inter U] at hleft
  have hright := F.symm_trans_restr E hV
  have hc := Setoid.trans (he.symm'.trans' hf)
    (Setoid.trans hleft (hright.restr (E '' (E.source ∩ U))))
  have hm := hz
  rw [hc.1] at hm
  simp only [OpenPartialHomeomorph.restr_source] at hm
  exact ⟨hm.1.1, hc.2 hz⟩

theorem refined_transition_deriv
    {M : Type*} [TopologicalSpace M] (e f E F : OpenPartialHomeomorph M ℂ)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V)
    (he : e ≈ E.restr U) (hf : f ≈ F.restr V)
    {z : ℂ} (hz : z ∈ (e.symm.trans f).source) :
    deriv (e.symm.trans f) z = deriv (E.symm.trans F) z := by
  have hg : (e.symm.trans f : ℂ → ℂ) =ᶠ[𝓝 z] (E.symm.trans F : ℂ → ℂ) := by
    filter_upwards [(e.symm.trans f).open_source.mem_nhds hz] with w hw
    exact (refined_transition_point e f E F U V hU hV he hf hw).2
  exact hg.deriv_eq

end ArithCoh.Jorgenson.Degeneration.Conformal
