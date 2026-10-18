import RequestProject.Archimedean.H1BaseChange.AffinePullbackSectionUnitPostcomposition
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSectionsProjection
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u

/-- The complete affine-open comparison preserves the scalar-extension unit as a morphism. -/
theorem affineOpenPullbackSectionsIso_unit_morphism {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    [(N.restrict hU.fromSpec).IsQuasicoherent] :
    (ModuleCat.extendRestrictScalarsAdj (f.app U).hom).unit.app
        (ModuleCat.of Γ(Y, U) Γ(N, U)) ≫
      (ModuleCat.restrictScalars (f.app U).hom).map
        (affineOpenPullbackSectionsIso f N U hU hV).hom =
    (affineOpenSectionsIso N U hU).inv ≫
      affinePullbackSectionsUnit (f.app U) (N.restrict hU.fromSpec) ≫
      (ModuleCat.restrictScalars (f.app U).hom).map
        ((moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).map
          (affineOpenPullbackRestrictionIso f N U hU hV).inv ≫
        (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).hom) := by
  have hp := congrArg
    (fun k : (ModuleCat.extendScalars (f.app U).hom).obj
        (ModuleCat.of Γ(Y, U) Γ(N, U)) ⟶
        ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U) =>
      (ModuleCat.extendRestrictScalarsAdj (f.app U).hom).unit.app
        (ModuleCat.of Γ(Y, U) Γ(N, U)) ≫
        (ModuleCat.restrictScalars (f.app U).hom).map k)
    (affineOpenPullbackSectionsIso_hom f N U hU hV)
  exact hp.trans (affinePullbackSectionsIso_map_unit_postcomp
    (f.app U) (N.restrict hU.fromSpec) (ModuleCat.of Γ(Y, U) Γ(N, U))
    (affineOpenSectionsIso N U hU).inv
    (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U))
    ((moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).map
      (affineOpenPullbackRestrictionIso f N U hU hV).inv ≫
      (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).hom))

end ArithCoh.Archimedean.H1BaseChange
