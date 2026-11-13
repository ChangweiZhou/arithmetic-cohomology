import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSectionUnitValue
import RequestProject.Archimedean.H1BaseChange.ScalarExtensionUnitEvaluation
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u

/-- A one-tensor generator is exactly the original pullback-unit section. -/
theorem affineOpenPullbackSectionsIso_one_tmul {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    [(N.restrict hU.fromSpec).IsQuasicoherent] (s : Γ(N, U)) :
    (affineOpenPullbackSectionsIso f N U hU hV).hom
      ((1 : Γ(X, f ⁻¹ᵁ U)) ⊗ₜ[Γ(Y, U), (f.app U).hom] s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s := by
  have H := congrArg
    (fun k : ModuleCat.of Γ(Y, U) Γ(N, U) ⟶
      (ModuleCat.restrictScalars (f.app U).hom).obj
        (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U)) => k s)
    (affineOpenPullbackSectionsIso_unit_morphism f N U hU hV)
  have HE := H.trans (affineOpenPullbackSectionsUnit_value f N U hU hV s)
  have HX := scalarExtensionUnit_map_apply (f.app U)
    (ModuleCat.of Γ(Y, U) Γ(N, U))
    (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U))
    (affineOpenPullbackSectionsIso f N U hU hV).hom s
  exact HX.symm.trans HE

end ArithCoh.Archimedean.H1BaseChange
