module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAtlas
public import RequestProject.Jorgenson.Degeneration.SurfaceOpenDifferentials

/-! Restriction of actual holomorphic spin transition data to the SAME open surface atlas. -/
@[expose] public noncomputable section
open Set Topology Filter TopologicalSpace
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal Differentials
universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

private theorem openSpin_transition_eventually (U : Opens M) (hU : Nonempty U)
    (i j : S.ι) {z : ℂ} (hz : z ∈ (transition (openAtlas S U hU).chart i j).source) :
    (z ∈ (transition S.chart i j).source) ∧
      ((transition (openAtlas S U hU).chart i j : ℂ → ℂ) =ᶠ[𝓝 z] transition S.chart i j) := by
  let R := transition (openAtlas S U hU).chart i j
  let T := transition S.chart i j
  let V := (S.chart i).target ∩ (S.chart i).symm ⁻¹' (U : Set M)
  have heq : R ≈ T.restr V := (S.chart i).subtypeRestr_symm_trans_subtypeRestr hU (S.chart j)
  have hr : z ∈ (T.restr V).source := by rw [← heq.1]; exact hz
  have ho : z ∈ T.source := by
    rw [OpenPartialHomeomorph.restr_source] at hr
    exact hr.1
  refine ⟨ho,?_⟩
  filter_upwards [R.open_source.mem_nhds hz] with w hw
  exact heq.2 hw

namespace SpinAtlas
variable (P : SpinAtlas S)

def restrictOpen (U : Opens M) (hU : Nonempty U) : SpinAtlas (openAtlas S U hU) where
  change i j x := P.change i j (x : M)
  holomorphic := by
    intro i j z hz
    obtain ⟨ho,_⟩ := openSpin_transition_eventually U hU j i hz
    have ht : z ∈ ((S.chart j).subtypeRestr hU).target := hz.1
    have he : (fun w => P.change i j (((S.chart j).subtypeRestr hU).symm w : M)) =ᶠ[𝓝 z]
        (fun w => P.change i j ((S.chart j).symm w)) := by
      filter_upwards [((S.chart j).subtypeRestr hU).open_target.mem_nhds ht] with w hw
      exact congrArg (P.change i j) ((S.chart j).subtypeRestr_symm_apply hU hw)
    have hd := (P.holomorphic i j z ho).differentiableAt ((transition S.chart j i).open_source.mem_nhds ho)
    exact (hd.congr_of_eventuallyEq he).differentiableWithinAt
  self := by
    intro i x hx
    apply P.self
    simpa only [openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx
  comp := by
    intro i j k x hx
    apply P.comp
    simpa only [openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx
  square := by
    intro i j x hx
    have hz : ((openAtlas S U hU).chart j) x ∈
        (transition (openAtlas S U hU).chart j i).source := by
      refine ⟨((openAtlas S U hU).chart j).map_source hx.2,?_⟩
      change ((openAtlas S U hU).chart j).symm (((openAtlas S U hU).chart j) x) ∈
        ((openAtlas S U hU).chart i).source
      rw [((openAtlas S U hU).chart j).left_inv hx.2]
      exact hx.1
    obtain ⟨_,he⟩ := openSpin_transition_eventually U hU j i hz
    rw [he.deriv_eq]
    apply P.square
    simpa only [openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx

end SpinAtlas
end ArithCoh.Jorgenson.Degeneration.SpinGeometry
