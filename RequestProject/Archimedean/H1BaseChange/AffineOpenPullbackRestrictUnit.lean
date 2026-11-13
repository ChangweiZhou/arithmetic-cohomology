import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackRestrictProjection
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackIteratedUnitIdentification
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackTargetUnitIdentification

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem pullbackToRestrict_unit (s : Γ(N, U)) :
    (pullbackToRestrict f N U hU hV).hom.app ⊤
      (affineIteratedUnit f N U hU hV s) = targetUnit f N U hU hV s := by
  rw [pullbackToRestrict_hom]
  calc
    _ = ((Scheme.Modules.pullback (Spec.map (f.app U))).map
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N)).app ⊤
      (unitTop (Spec.map (f.app U)) ((Scheme.Modules.pullback hU.fromSpec).obj N) ⊤ le_top
        (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s)) :=
      congrArg
        (fun t : Γ(affineIteratedPullback f N U hU hV, ⊤) =>
          ((Scheme.Modules.pullback (Spec.map (f.app U))).map
            ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N)).app ⊤ t)
        (affineIteratedUnit_eq_unitTop f N U hU hV
          (by rw [hU.fromSpec_preimage_self]) s)
    _ = unitTop (Spec.map (f.app U)) (N.restrict hU.fromSpec) ⊤ le_top
        (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N).app ⊤
          (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s)) :=
      unitTop_natural (Spec.map (f.app U))
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N) ⊤ le_top _
    _ = _ := (targetUnit_eq_unitTop f N U hU hV
      (by rw [hU.fromSpec_preimage_self]) s).symm

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
