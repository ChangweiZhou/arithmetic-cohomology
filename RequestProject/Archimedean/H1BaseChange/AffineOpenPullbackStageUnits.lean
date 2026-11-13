import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitValues
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComponentProjections
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSquareUnit
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackDecomposeUnit
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackRestrictUnit

/-! Unit laws proved through individual component projection APIs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem composePullback_unit (s : Γ(N, U)) :
    (composePullback f N U hU hV).hom.app ⊤ (localUnit f N U hU hV s) =
      compositeUnit f N U hU hV s := by
  rw [composePullback_hom]
  simpa only [localUnit, compositeUnit] using fromSpec_unitTop_comp f N U hV s

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
