module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspLiftedCharts

/-! # Compatibility of the actual restricted normalization charts -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing

theorem compatible_original_restrictions
    {M : Type*} [TopologicalSpace M] (E F : OpenPartialHomeomorph M ℂ)
    (hEF : E.symm.trans F ∈ complexGroupoid)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) :
    (E.restr U).symm.trans (F.restr V) ∈ complexGroupoid := by
  have hS := E.open_source.inter hU
  have hI := E.isOpen_image_source_inter hU
  have hleft := E.restr_symm_trans (e' := F.restr V) hS hI inter_subset_left
  rw [E.restr_source_inter U] at hleft
  have hright := F.symm_trans_restr E hV
  have hbase := closedUnderRestriction' hEF (E.isOpen_inter_preimage_symm hV)
  have hmember := closedUnderRestriction' hbase hI
  apply complexGroupoid.mem_of_eqOnSource hmember
  exact Setoid.trans hleft (hright.restr (E '' (E.source ∩ U)))

theorem compatible_lifted_original_charts
    {M : Type*} [TopologicalSpace M] (e f E F : OpenPartialHomeomorph M ℂ)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V)
    (he : e ≈ E.restr U) (hf : f ≈ F.restr V)
    (hEF : E.symm.trans F ∈ complexGroupoid) : e.symm.trans f ∈ complexGroupoid := by
  apply complexGroupoid.mem_of_eqOnSource (compatible_original_restrictions E F hEF U V hU hV)
  exact he.symm'.trans' hf

end ArithCoh.Jorgenson.Degeneration.Conformal
