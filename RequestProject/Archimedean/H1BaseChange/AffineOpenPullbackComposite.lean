import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComponents

/-! Small composition API for the named canonical affine pullback steps.
No component implementation is unfolded by the section-composition law. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
  (h : hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec)

def composite : source f N U hU hV ≅ target f N U hU hV :=
  restrictToPullback f N U hU hV ≪≫
    composePullback f N U hU hV ≪≫
    squarePullback f N U hU hV h ≪≫
    decomposePullback f N U hU hV ≪≫
    pullbackToRestrict f N U hU hV

theorem composite_hom_app (W : (Spec Γ(X, f ⁻¹ᵁ U)).Opens) :
    (composite f N U hU hV h).hom.app W =
      (restrictToPullback f N U hU hV).hom.app W ≫
        (composePullback f N U hU hV).hom.app W ≫
        (squarePullback f N U hU hV h).hom.app W ≫
        (decomposePullback f N U hU hV).hom.app W ≫
        (pullbackToRestrict f N U hU hV).hom.app W := by
  simp only [composite, Iso.trans_hom, Scheme.Modules.Hom.comp_app]

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
