import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackDecomposeProjection
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackAffineUnitIdentification
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackIteratedUnitIdentification

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem decomposePullback_unit (s : Γ(N, U)) :
    (decomposePullback f N U hU hV).hom.app ⊤
      (affineCompositeUnit f N U hU hV s) = affineIteratedUnit f N U hU hV s := by
  rw [decomposePullback_hom]
  calc
    _ = ((Scheme.Modules.pullbackComp (Spec.map (f.app U)) hU.fromSpec).inv.app N).app ⊤
        (unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U
          (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
            Scheme.Hom.preimage_top]) s) :=
      congrArg
        (fun t : Γ(affineCompositePullback f N U hU hV, ⊤) =>
          ((Scheme.Modules.pullbackComp (Spec.map (f.app U)) hU.fromSpec).inv.app N).app ⊤ t)
        (affineCompositeUnit_eq_unitTop f N U hU hV
          (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
            Scheme.Hom.preimage_top]) s)
    _ = unitTop (Spec.map (f.app U)) ((Scheme.Modules.pullback hU.fromSpec).obj N) ⊤ le_top
        (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s) :=
      fromSpec_unitTop_comp_full f N U hU s
    _ = _ := (affineIteratedUnit_eq_unitTop f N U hU hV
      (by rw [hU.fromSpec_preimage_self]) s).symm

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
