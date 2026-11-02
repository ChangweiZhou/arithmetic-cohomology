module

public import RequestProject.RelativeCanonical.AffinePullback

/-! The specific existing affine tilde/pullback comparison sends the actual
composite geometric unit to the actual tensor unit. This fixes its coefficient
map without introducing a new affine comparison or a coherence assumption. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A) (M : ModuleCat.{u} B)

/-- The actual geometric unit, after the existing pushforward-sections
identification. Its source and target are the two actual affine module models. -/
def affineTildeGeometricUnit :
    M ⟶ (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).obj
      ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) :=
  (tilde.adjunction (R := B)).unit.app M ≫
    (moduleSpecΓFunctor (R := B)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)) ≫
    (affinePushforwardSectionsNatIso φ).hom.app
      ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M))

/-- This is exactly the unit in the adjunction used to define the existing
actual affineTildePullbackIso. -/
theorem affineTildeGeometricUnit_eq :
    affineTildeGeometricUnit φ M =
      (((tilde.adjunction (R := B)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
          (affinePushforwardSectionsNatIso φ)).unit.app M := by
  simp [affineTildeGeometricUnit, Adjunction.ofNatIsoRight,
    Adjunction.mkOfHomEquiv, Adjunction.comp_unit_app, Adjunction.homEquiv,
    Adjunction.equivHomsetRightOfNatIso, Category.assoc]

/-- The existing affine comparison takes the actual geometric unit to the
actual tensor unit, after the canonical tilde-global-sections isomorphism. -/
theorem affineTildePullbackIso_unit :
    affineTildeGeometricUnit φ M ≫
        (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map
          ((affineTildePullbackIso φ).hom.app M) ≫
        (ModuleCat.restrictScalars φ.hom).map
          (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).inv =
      (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M := by
  rw [affineTildeGeometricUnit_eq, ← Category.assoc]
  rw [show affineTildePullbackIso φ =
    (((tilde.adjunction (R := B)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
          (affinePushforwardSectionsNatIso φ)).leftAdjointUniq
      ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := A))) from rfl]
  rw [Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.comp_unit_app]
  change ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map
        (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).hom) ≫
      (ModuleCat.restrictScalars φ.hom).map
        (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).inv = _
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

/-- In literal tensor coordinates the image of a section is 1 tensor that
section. The map is the existing affine comparison from adjunction uniqueness. -/
theorem affineTildePullbackIso_unit_apply (x : M) :
    ((ModuleCat.restrictScalars φ.hom).map
        (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).inv)
      (((moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map
          ((affineTildePullbackIso φ).hom.app M)) (affineTildeGeometricUnit φ M x)) =
      (1 : A) ⊗ₜ[B,φ.hom] x := by
  simpa only [ModuleCat.comp_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using
      (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (affineTildePullbackIso_unit φ M)) x)

end ArithCoh.SerreLambda
