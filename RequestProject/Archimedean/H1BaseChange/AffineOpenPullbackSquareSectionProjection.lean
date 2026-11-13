import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComponentProjections

/-! Section evaluation of the named square component, independent of any unit section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem squarePullback_hom_app
    (h : hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec)
    (t : Γ(compositePullback f N U hU hV, ⊤)) :
    (squarePullback f N U hU hV h).hom.app ⊤ t =
      ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤ t :=
  congrArg
    (fun k : compositePullback f N U hU hV ⟶ affineCompositePullback f N U hU hV =>
      k.app ⊤ t)
    (squarePullback_hom f N U hU hV h)

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
