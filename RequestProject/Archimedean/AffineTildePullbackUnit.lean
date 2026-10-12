import RequestProject.RelativeCanonical.AffinePullback

/-! The existing canonical affine pullback comparison sends the actual
pullback unit to the literal scalar-extension tensor unit. This normalizes
the comparison used to identify the global conormal sequence on affine opens. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {R S : CommRingCat.{u}} (φ : R ⟶ S) (M : ModuleCat.{u} R)

private theorem tilde_adjunction_unit (N : ModuleCat.{u} S) :
    (tilde.adjunction (R := S)).unit.app N = (tilde.isoTop N).hom := rfl

theorem affineTildePullbackIso_adjunction :
    (tilde.adjunction (R := R)).homEquiv M _
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _
          ((affineTildePullbackIso φ).hom.app M)) ≫
      (affinePushforwardSectionsNatIso φ).hom.app
        (tilde ((ModuleCat.extendScalars φ.hom).obj M)) =
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map
        ((tilde.adjunction (R := S)).unit.app
          ((ModuleCat.extendScalars φ.hom).obj M)) := by
  let adj₁ := (((tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
      (affinePushforwardSectionsNatIso φ))
  let adj₂ := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp
    (tilde.adjunction (R := S))
  exact (Adjunction.homEquiv_leftAdjointUniq_hom_app adj₁ adj₂ M).trans
    (Adjunction.comp_unit_app _ _ M)

theorem affineTildePullbackIso_unit_tensor (m : M) :
    (affinePushforwardSectionsNatIso φ).hom.app
        (tilde ((ModuleCat.extendScalars φ.hom).obj M))
      (((tilde.adjunction (R := R)).homEquiv M _
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _
          ((affineTildePullbackIso φ).hom.app M))) m) =
    (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).hom
      ((1 : S) ⊗ₜ[R,φ.hom] m) := by
  have h := ConcreteCategory.congr_hom (affineTildePullbackIso_adjunction φ M) m
  simpa only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply, tilde_adjunction_unit] using h

end ArithCoh.Archimedean
