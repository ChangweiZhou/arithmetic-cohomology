import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComponents
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem decomposePullback_hom : (decomposePullback f N U hU hV).hom =
    (Scheme.Modules.pullbackComp (Spec.map (f.app U)) hU.fromSpec).inv.app N := rfl

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
