module
public import RequestProject.DRR.Divisor.InsertionKernelRestrictionCore

/-! Genuine insertion-kernel frames from original local coefficient and unit-kernel
frames, using the canonical restriction comparisons instead of tensor sheafification. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- Restrict an actual coefficient frame to a smaller original open. -/
def insertionFrameOnSmallerOpen (N : X.Modules) (U : X.Opens)
    (e : N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (W : X.Opens) (h : W ≤ U) :
    N.restrict W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctorIsoPullback W.ι).app N ≪≫
    (Scheme.Modules.pullbackCongr (X.homOfLE_ι h).symm).app N ≪≫
    (Scheme.Modules.pullbackComp (X.homOfLE h) U.ι).symm.app N ≪≫
    (Scheme.Modules.pullback (X.homOfLE h)).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm ≪≫ e) ≪≫
    pullbackUnitIso (X.homOfLE h)

/-- Original coefficient frames and original unit-kernel frames give frames of
that same coefficient's actual adjunction kernel. No tensor comparison is assumed. -/
theorem locallyRankOne_twistDown_of_unitKernelFrames {D : Scheme.{0}} (ι : D ⟶ X)
    (N : X.Modules) (hN : LocallyRankOne N)
    (hI : LocallyRankOne (twistDown ι (SheafOfModules.unit X.ringCatSheaf))) :
    LocallyRankOne (twistDown ι N) := by
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ := hN x
  obtain ⟨V, hxV, ⟨f⟩⟩ := hI x
  refine ⟨U ⊓ V, ⟨hxU, hxV⟩, ⟨?_⟩⟩
  exact twistDownLocalUnitFrameIso ι N (U ⊓ V)
    (insertionFrameOnSmallerOpen N U e (U ⊓ V) inf_le_left) ≪≫
      insertionFrameOnSmallerOpen
        (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) V f (U ⊓ V) inf_le_right

end ArithCoh.DRR.Divisor
