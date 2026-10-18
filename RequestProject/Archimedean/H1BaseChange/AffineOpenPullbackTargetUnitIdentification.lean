import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitValues
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem targetUnit_eq_unitTop
    (h : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) (s : Γ(N, U)) :
    targetUnit f N U hU hV s =
      unitTop (Spec.map (f.app U)) (N.restrict hU.fromSpec) ⊤ le_top
        (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N).app ⊤
          (unitTop hU.fromSpec N U h s)) := by
  apply congrArg
    (fun q : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U =>
      unitTop (Spec.map (f.app U)) (N.restrict hU.fromSpec) ⊤ le_top
        (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N).app ⊤
          (unitTop hU.fromSpec N U q s)))
  exact Subsingleton.elim _ _

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
