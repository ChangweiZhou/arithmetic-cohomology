import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSquareSectionProjection
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSquareUnitNormalization

/-! The named square component preserves the actual adjunction unit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem squarePullback_unit (s : Γ(N, U)) :
    (squarePullback f N U hU hV (affineOpenPullback_square f U hU hV)).hom.app ⊤
        (compositeUnit f N U hU hV s) =
      affineCompositeUnit f N U hU hV s :=
  (squarePullback_hom_app f N U hU hV
    (affineOpenPullback_square f U hU hV) (compositeUnit f N U hU hV s)).trans
      (squarePullback_unit_normalized f N U hU hV s)

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
