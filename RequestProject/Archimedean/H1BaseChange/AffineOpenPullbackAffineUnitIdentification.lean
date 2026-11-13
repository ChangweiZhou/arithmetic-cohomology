import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitValues

/-! Explicit proof-witness independence for the named affine composite unit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem affineCompositeUnit_eq_unitTop
    (h : ⊤ ≤ (Spec.map (f.app U) ≫ hU.fromSpec) ⁻¹ᵁ U) (s : Γ(N, U)) :
    affineCompositeUnit f N U hU hV s =
      unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U h s := by
  apply congrArg
    (fun q : ⊤ ≤ (Spec.map (f.app U) ≫ hU.fromSpec) ⁻¹ᵁ U =>
      unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U q s)
  exact Subsingleton.elim _ _

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
