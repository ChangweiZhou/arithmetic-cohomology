import FaltingsRROriginalAffineUnitScalar
import RequestProject.Archimedean.OriginalConormalFrameRefinement
import RequestProject.Archimedean.AffineTildePullbackSectionNormalization

/-! SOURCE ONLY / UNCOMPILED. The actual original affine ideal is pulled
back along an arbitrary ring map, including a genuine stalk map. No
open-immersion instance is requested for that ring map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Archimedean ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {X Y : Scheme.{0}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]
  (U : Y.Opens) (hU : IsAffineOpen U) {B : CommRingCat.{0}}
  (δ : Γ(Y,U) ⟶ B)

/-- The original ideal affine comparison, with the prescribed scalar map. -/
def originalIdealAffinePullbackIso :
    (Scheme.Modules.pullback (Spec.map δ ≫ hU.fromSpec)).obj
      (immersionIdealSheaf i) ≅
    tilde ((ModuleCat.extendScalars δ.hom).obj
      (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom))) :=
  (Scheme.Modules.pullbackComp (Spec.map δ) hU.fromSpec).symm.app
      (immersionIdealSheaf i) ≪≫
    (Scheme.Modules.pullback (Spec.map δ)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app
        (immersionIdealSheaf i) ≪≫ originalIdealAffineTildeIso i U hU) ≪≫
    (affineTildePullbackIso δ).app
      (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom))

/-- The scalar coordinate of that actual module is its genuine ideal
inclusion followed by δ, not a chosen conormal coordinate. -/
def originalIdealAffinePullbackScalar :
    (ModuleCat.extendScalars δ.hom).obj
      (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom)) ⟶ ModuleCat.of B B :=
  (ModuleCat.extendScalars δ.hom).map
      (ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype) ≫
    (affineScalarTensorIso δ).hom

/-- The affine-pullback ideal scalar square is an equality of actual sheaf
maps. Hence it applies to sections on the original atlas/projective overlap. -/
theorem originalIdealAffinePullbackIso_scalar :
    (originalIdealAffinePullbackIso i U hU δ).hom ≫
      (tilde.functor B).map (originalIdealAffinePullbackScalar i U δ) ≫
      (tildeSelf (R := B)).hom =
    (Scheme.Modules.pullback (Spec.map δ ≫ hU.fromSpec)).map
      (immersionIdealInclusion i) ≫
      (pullbackUnitIso (Spec.map δ ≫ hU.fromSpec)).hom := by
  let I := immersionIdealSheaf i
  let O := SheafOfModules.unit Y.ringCatSheaf
  let e := (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app I ≪≫
    originalIdealAffineTildeIso i U hU
  have he : ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app
        (immersionIdealSheaf i) ≫ (originalIdealAffineTildeIso i U hU).hom) ≫
      (tilde.functor Γ(Y,U)).map
        (ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype) ≫
      (tildeSelf (R := Γ(Y,U))).hom =
      (Scheme.Modules.pullback hU.fromSpec).map (immersionIdealInclusion i) ≫
        (pullbackUnitIso hU.fromSpec).hom := by
    rw [← originalIdealAffineTildeIso_inclusion_scalar i U hU]
    simp only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Iso.hom_inv_id_assoc,Iso.inv_hom_id_app_assoc,Iso.app_hom,I]
  dsimp only [originalIdealAffinePullbackIso,originalIdealAffinePullbackScalar,
    Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Iso.app_hom]
  simp only [Category.assoc]
  rw [affineTildePullbackIso_scalarCoordinateHom]
  rw [← Functor.map_comp_assoc,he]
  simp only [Functor.map_comp,Category.assoc]
  rw [← originalPullbackUnitIso_comp (Spec.map δ) hU.fromSpec]
  have hn : (Scheme.Modules.pullback (Spec.map δ)).map
        ((Scheme.Modules.pullback hU.fromSpec).map (immersionIdealInclusion i)) ≫
        (Scheme.Modules.pullbackComp (Spec.map δ) hU.fromSpec).hom.app
          (SheafOfModules.unit Y.ringCatSheaf) =
      (Scheme.Modules.pullbackComp (Spec.map δ) hU.fromSpec).hom.app (immersionIdealSheaf i) ≫
        (Scheme.Modules.pullback (Spec.map δ ≫ hU.fromSpec)).map (immersionIdealInclusion i) :=
    (Scheme.Modules.pullbackComp (Spec.map δ) hU.fromSpec).hom.naturality
      (immersionIdealInclusion i)
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc]

/-- Actual section version, valid on any original open through which the
prescribed affine/stalk map factors. The target is its original appLE scalar. -/
theorem originalIdealAffinePullbackIso_section
    (V : Y.Opens) (hV : ⊤ ≤ (Spec.map δ ≫ hU.fromSpec) ⁻¹ᵁ V)
    (s : Γ(immersionIdealSheaf i,V)) :
    ((originalIdealAffinePullbackIso i U hU δ).hom ≫
      (tilde.functor B).map (originalIdealAffinePullbackScalar i U δ) ≫
      (tildeSelf (R := B)).hom).app ⊤
      (pullbackSectionTop (Spec.map δ ≫ hU.fromSpec)
        (immersionIdealSheaf i) V hV s) =
    (Spec.map δ ≫ hU.fromSpec).appLE V ⊤ hV
      ((immersionIdealInclusion i).app V s) := by
  rw [originalIdealAffinePullbackIso_scalar]
  apply pullbackProjection_sectionTop_scalar
  exact congrArg (fun q => q.app V s)
    (pullbackProjection_unit (Spec.map δ ≫ hU.fromSpec) (immersionIdealInclusion i))

end ArithCoh.Faltings.RiemannRochConstruction
