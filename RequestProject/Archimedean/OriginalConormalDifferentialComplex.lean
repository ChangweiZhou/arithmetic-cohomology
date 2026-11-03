import RequestProject.Archimedean.OriginalConormalDifferential
import RequestProject.Archimedean.ClosedImmersionKaehlerProjection

/-! The literal conormal differential and cotangent projection form a
complex. Vanishing is derived from the original ideal's kernel condition. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
  (gX : X ⟶ Spec (CommRingCat.of B)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))

theorem originalIdealDifferential_projection_zero :
    originalIdealDifferential gY i ≫
      (Scheme.Modules.pushforward i).map
        (Scheme.Hom.kaehlerPullbackMap gY gX i hi) = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change (Scheme.Hom.kaehlerPullbackMap gY gX i hi).app (i ⁻¹ᵁ U.unop)
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler).app U.unop
        (gY.kaehlerToSections U.unop
          (OmegaPull.dK gY U.unop (originalImmersionIdealValue i U.unop x)))) = 0
  rw [kaehlerPullbackMap_unit_d, originalImmersionIdealValue_image_zero]
  change gX.kaehlerToSections (i ⁻¹ᵁ U.unop)
    ((CommRingCat.KaehlerDifferential.D
      (gX.constToPresheaf.app (op (i ⁻¹ᵁ U.unop)))).d 0) = 0
  simp only [ModuleCat.Derivation.d, map_zero]
  exact map_zero (gX.kaehlerToSectionsₗ (i ⁻¹ᵁ U.unop))

theorem originalConormalDifferential_projection_zero :
    originalConormalDifferential gY i ≫
      Scheme.Hom.kaehlerPullbackMap gY gX i hi = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  rw [CategoryTheory.Adjunction.homEquiv_naturality_right,
    originalConormalDifferential_homEquiv,
    originalIdealDifferential_projection_zero]
  simp only [CategoryTheory.Adjunction.homEquiv_unit, Functor.map_zero,
    CategoryTheory.Limits.comp_zero]

end ArithCoh.Archimedean
