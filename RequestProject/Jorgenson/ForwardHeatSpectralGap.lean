module

public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore

public import RequestProject.Jorgenson.ForwardHeatSpectralCounting
public import Mathlib.Data.Finset.Max

public import Mathlib.Tactic.Linarith

/-! A positive spectral gap and exponential heat decay, obtained from the
actual heat summability rather than imposed as additional spectral data. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}



theorem SpectralControl.exists_positive_heat_decay (S : SpectralControl eigenvalue) :
    ∃ gap > 0, ∀ t : ℝ, 1 ≤ t →
      (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) ≤
        Real.exp (-(t-1)*gap) *
          (∑' i : PositiveIndex eigenvalue, Real.exp (-eigenvalue i.val)) := by
  obtain ⟨gap,hgap,hbound⟩ := S.exists_positive_gap
  refine ⟨gap,hgap,fun t ht => ?_⟩
  simpa only [neg_mul,one_mul] using S.positive_heat_decay hbound (by norm_num : (0 : ℝ) < 1) ht

end ArithCoh.Jorgenson.ForwardHeatZeta
