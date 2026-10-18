import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComponents

/-! Explicit projection APIs for the named canonical components. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem composePullback_hom : (composePullback f N U hU hV).hom =
    (Scheme.Modules.pullbackComp hV.fromSpec f).hom.app N := rfl

theorem squarePullback_hom
    (h : hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec) :
    (squarePullback f N U hU hV h).hom =
      (Scheme.Modules.pullbackCongr h).hom.app N := rfl

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
