import RequestProject.RelativeCanonical.OriginalRestrictionFrameCoordinatePullback
import RequestProject.RelativeCanonical.OriginalPullbackTopSection
import RequestProject.RelativeCanonical.LocalLineFramesCore
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction

/-! SOURCE ONLY / UNCOMPILED. Rank-one specialization of the existing
original finite-free projection/unit theorem. No new point coordinate is
chosen; this is the actual restriction-frame coordinate already in use. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalLineFrame_projection {X : Scheme.{0}}
    {F : X.Modules} {U : X.Opens}
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (e ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm).hom ≫
      freeSheafProjection U.toScheme.ringCatSheaf 1 0 = e.hom := by
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
  have h : (freeOneIso U.toScheme.ringCatSheaf).inv ≫
      freeSheafProjection U.toScheme.ringCatSheaf 1 0 = 𝟙 _ := by
    simp [freeOneIso,freeSheafProjection,biproductIso]
    exact biproduct.ι_π_self _ _
  rw [h,Category.comp_id]

/-- The old line coordinate is precisely the original pulled-back frame
projection, with the original section-ring scalar map. -/
theorem originalLineFrame_pullback_unit
    {X Y : Scheme.{0}} {F : Y.Modules} {U : Y.Opens}
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (a : X ⟶ U.toScheme) (V : Y.Opens) (hV : V ≤ U)
    (s : Γ(F,V)) :
    (pullbackRestrictedProjection U a F e.hom).app ((a ≫ U.ι) ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ U.ι)).unit.app F).app V s) =
      (a ≫ U.ι).app V ((lineCoordinatesOfRestrictionIso e).e V hV s) := by
  have h := originalRestrictionPullbackFrame_coordinate_unit a
    (e ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm) V hV s (0 : Fin 1)
  rw [originalRestrictionPullbackFrame_projection,originalLineFrame_projection] at h
  exact h

/-- The SAME normalization after restricting the original unit pullback to
all of the point (or any source whose image lies in V). -/
theorem originalLineFrame_pullback_sectionTop
    {X Y : Scheme.{0}} {F : Y.Modules} {U : Y.Opens}
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (a : X ⟶ U.toScheme) (V : Y.Opens) (hV : V ≤ U)
    (hTop : ⊤ ≤ (a ≫ U.ι) ⁻¹ᵁ V) (s : Γ(F,V)) :
    (pullbackRestrictedProjection U a F e.hom).app ⊤
      (pullbackSectionTop (a ≫ U.ι) F V hTop s) =
      (a ≫ U.ι).appLE V ⊤ hTop
        ((lineCoordinatesOfRestrictionIso e).e V hV s) :=
  pullbackProjection_sectionTop_scalar (a ≫ U.ι) F
    (pullbackRestrictedProjection U a F e.hom) V hTop s
    ((lineCoordinatesOfRestrictionIso e).e V hV s)
    (originalLineFrame_pullback_unit e a V hV s)

end ArithCoh.Faltings.RiemannRochConstruction
