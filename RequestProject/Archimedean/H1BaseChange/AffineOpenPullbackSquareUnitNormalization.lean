import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackCompositeUnitIdentification
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackAffineUnitIdentification

/-! Square-unit normalization through separately checked unit-witness equalities. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

theorem squarePullback_unit_normalized (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackCongr
      (affineOpenPullback_square f U hU hV)).hom.app N).app ⊤
        (compositeUnit f N U hU hV s) =
      affineCompositeUnit f N U hU hV s := by
  calc
    _ = ((Scheme.Modules.pullbackCongr
        (affineOpenPullback_square f U hU hV)).hom.app N).app ⊤
        (unitTop (hV.fromSpec ≫ f) N U
          (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]) s) :=
      congrArg
        (fun t : Γ(compositePullback f N U hU hV, ⊤) =>
          ((Scheme.Modules.pullbackCongr
            (affineOpenPullback_square f U hU hV)).hom.app N).app ⊤ t)
        (compositeUnit_eq_unitTop f N U hU hV
          (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]) s)
    _ = unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U
        (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
          Scheme.Hom.preimage_top]) s := fromSpec_unitTop_square f N U hU hV s
    _ = _ := (affineCompositeUnit_eq_unitTop f N U hU hV
      (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
        Scheme.Hom.preimage_top]) s).symm

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
