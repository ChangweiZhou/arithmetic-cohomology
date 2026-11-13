import RequestProject.Archimedean.AffineTildePullbackUnitNormalization
import RequestProject.ClosedImmersion.AffineQuasicoherent

/-! Actual affine pullback on sections. The tensor comparison is built from
Mathlib's tilde counit and the existing affine pullback comparison. Its unit
square identifies it with the original pullback adjunction, rather than with
an independently supplied map. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
open ArithCoh.RelativeCanonical
universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A)

/-- Scalar extension identifies with sections of the actual pullback of a tilde module. -/
def affinePullbackTildeSectionsIso (M : ModuleCat.{u} B) :
    (ModuleCat.extendScalars φ.hom).obj M ≅
      (moduleSpecΓFunctor (R := A)).obj
        ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) :=
  tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M) ≪≫
    (moduleSpecΓFunctor (R := A)).mapIso ((affineTildePullbackIso φ).app M).symm

/-- The comparison is normalized by the actual scalar-extension unit. -/
theorem affinePullbackTildeSectionsIso_unit (M : ModuleCat.{u} B) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map (affinePullbackTildeSectionsIso φ M).hom =
      (affineTildePullbackSourceAdjunction φ).unit.app M := by
  change (affineTildePullbackTargetAdjunction φ).unit.app M ≫
    (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map
      ((affineTildePullbackIso φ).inv.app M) = _
  rw [← affineTildePullbackIso_unit]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id ((affineTildePullbackSourceAdjunction φ).unit.app M)

/-- The canonical tensor-to-sections isomorphism for an actual quasicoherent sheaf. -/
def affinePullbackSectionsIso (N : (Spec B).Modules) [N.IsQuasicoherent] :
    (ModuleCat.extendScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj N) ≅
      (moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj N) := by
  letI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  exact affinePullbackTildeSectionsIso φ ((moduleSpecΓFunctor (R := B)).obj N) ≪≫
    (moduleSpecΓFunctor (R := A)).mapIso
      ((Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso N.fromTildeΓ))

/-- The original pullback adjunction unit on actual affine global sections. -/
def affinePullbackSectionsUnit (N : (Spec B).Modules) :
    (moduleSpecΓFunctor (R := B)).obj N ⟶
      (ModuleCat.restrictScalars φ.hom).obj
        ((moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj N)) :=
  (moduleSpecΓFunctor (R := B)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app N) ≫
    (affinePushforwardSectionsNatIso φ).hom.app
      ((Scheme.Modules.pullback (Spec.map φ)).obj N)

private theorem ofNatIsoRight_unit_app
    {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G H : D ⥤ C} (a : F ⊣ G) (e : G ≅ H) (X : C) :
    (a.ofNatIsoRight e).unit.app X = a.unit.app X ≫ e.hom.app (F.obj X) := by
  simp only [Adjunction.ofNatIsoRight, Adjunction.mkOfHomEquiv_unit_app,
    Equiv.trans_apply, Adjunction.equivHomsetRightOfNatIso_apply,
    Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  change (a.unit.app X ≫ 𝟙 _) ≫ e.hom.app (F.obj X) = _
  rw [Category.comp_id]

/-- The actual tensor comparison sends the scalar-extension unit to the
original sheaf-pullback unit. No map-compatibility hypothesis is supplied. -/
theorem affinePullbackSectionsIso_unit (N : (Spec B).Modules) [N.IsQuasicoherent] :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app
        ((moduleSpecΓFunctor (R := B)).obj N) ≫
      (ModuleCat.restrictScalars φ.hom).map (affinePullbackSectionsIso φ N).hom =
      affinePullbackSectionsUnit φ N := by
  simp only [affinePullbackSectionsIso, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, ← Category.assoc]
  rw [affinePullbackTildeSectionsIso_unit]
  rw [affineTildePullbackSourceAdjunction, ofNatIsoRight_unit_app,
    Adjunction.comp_unit_app]
  simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, asIso_hom]
  have hn := (affinePushforwardSectionsNatIso φ).hom.naturality
    ((Scheme.Modules.pullback (Spec.map φ)).map N.fromTildeΓ)
  simp only [CategoryTheory.Functor.comp_map] at hn
  erw [← hn]
  rw [← Functor.map_comp_assoc]
  erw [← (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.naturality]
  simp only [Functor.map_comp, CategoryTheory.Functor.id_map, ← Category.assoc]
  erw [(tilde.adjunction (R := B)).right_triangle_components N]
  exact congrArg (fun k => k ≫ (affinePushforwardSectionsNatIso φ).hom.app
    ((Scheme.Modules.pullback (Spec.map φ)).obj N))
    (Category.id_comp ((moduleSpecΓFunctor (R := B)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app N)))

/-- Pure tensors with coefficient one retain the original pullback of sections. -/
theorem affinePullbackSectionsIso_one_tmul (N : (Spec B).Modules) [N.IsQuasicoherent]
    (s : (moduleSpecΓFunctor (R := B)).obj N) :
    (affinePullbackSectionsIso φ N).hom ((1 : A) ⊗ₜ[B,φ.hom] s) =
      affinePullbackSectionsUnit φ N s := by
  exact congrArg (fun k => k s) (affinePullbackSectionsIso_unit φ N)

end ArithCoh.Archimedean.H1BaseChange
