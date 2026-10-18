import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitValues

/-! Named composite unit equals the original unit for every valid top-open witness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem compositeUnit_eq_unitTop
    (h : ⊤ ≤ (hV.fromSpec ≫ f) ⁻¹ᵁ U) (s : Γ(N, U)) :
    compositeUnit f N U hU hV s = unitTop (hV.fromSpec ≫ f) N U h s := rfl

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
