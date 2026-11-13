import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSectionUnitMorphism
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackRestrictionUnit
import RequestProject.Archimedean.H1BaseChange.AffineSectionIsoCancellation
import RequestProject.Archimedean.H1BaseChange.RestrictedModuleCompositionApply
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u
open AffineOpenPullbackStages

theorem affineOpenPullbackSectionsUnit_value {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    ((affineOpenSectionsIso N U hU).inv ≫
      affinePullbackSectionsUnit (f.app U) (N.restrict hU.fromSpec) ≫
      (ModuleCat.restrictScalars (f.app U).hom).map
        ((moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).map
          (affineOpenPullbackRestrictionIso f N U hU hV).inv ≫
        (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).hom)) s =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s := by
  have H := affineSectionIsoCancellation
    (R := Γ(X, f ⁻¹ᵁ U))
    (M := ((Scheme.Modules.pullback f).obj N).restrict hV.fromSpec)
    (N := (Scheme.Modules.pullback (Spec.map (f.app U))).obj (N.restrict hU.fromSpec))
    (affineOpenPullbackRestrictionIso f N U hU hV)
    (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U))
    (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)
    (affinePullbackSectionsUnit (f.app U) (N.restrict hU.fromSpec)
      ((affineOpenSectionsIso N U hU).inv s))
    (affineOpenPullbackRestrictionIso_unit f N U hU hV s)

  have HG := restrictedModuleComposition_apply (f.app U)
    (M₀ := ModuleCat.of Γ(Y, U) Γ(N, U))
    (M₁ := (moduleSpecΓFunctor (R := Γ(Y, U))).obj (N.restrict hU.fromSpec))
    (M₂ := (moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).obj
      ((Scheme.Modules.pullback (Spec.map (f.app U))).obj (N.restrict hU.fromSpec)))
    (M₃ := (moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).obj
      (((Scheme.Modules.pullback f).obj N).restrict hV.fromSpec))
    (M₄ := ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U))
    (affineOpenSectionsIso N U hU).inv
    (affinePullbackSectionsUnit (f.app U) (N.restrict hU.fromSpec))
    ((moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).map
      (affineOpenPullbackRestrictionIso f N U hU hV).inv)
    (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).hom s
  exact HG.trans H

end ArithCoh.Archimedean.H1BaseChange
