import RequestProject.Archimedean.CommRingKaehlerMapSurjective
import RequestProject.Reuse.AnthropicKaehlerPullback
import RequestProject.Reuse.AnthropicKaehlerAffineSections
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The genuine cotangent projection of a closed immersion is surjective
on the inverse images of affine ambient opens. Its formula retains the
original structural sections and the actual pullback adjunction unit. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
  (gX : X ⟶ Spec (CommRingCat.of B)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))

 theorem kaehlerPullbackMap_unit_d (U : Y.Opens) (a : Γ(Y, U)) :
    (Scheme.Hom.kaehlerPullbackMap gY gX i hi).app (i ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler).app U
        (gY.kaehlerToSections U (OmegaPull.dK gY U a))) =
      gX.kaehlerToSections (i ⁻¹ᵁ U) (OmegaPull.dK gX (i ⁻¹ᵁ U) (i.app U a)) := by
  rw [Scheme.Hom.kaehlerPullbackMap_unit_kaehlerToSections]
  exact congrArg (gX.kaehlerToSections (i ⁻¹ᵁ U))
    (CommRingCat.KaehlerDifferential.map_d (OmegaPull.fac gY gX i hi U) a)

 theorem closedImmersionKaehlerProjection_surjective [IsClosedImmersion i]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    Function.Surjective ((Scheme.Hom.kaehlerPullbackMap gY gX i hi).app (i ⁻¹ᵁ U)) := by
  intro s
  obtain ⟨x, rfl⟩ := (gX.kaehlerToSections_bijective_of_isAffineOpen
    (hU.preimage i)).surjective s
  obtain ⟨y, hy⟩ := commRingKaehlerMap_surjective (OmegaPull.fac gY gX i hi U)
    (i.app_surjective U hU) x
  refine ⟨((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler).app U
    (gY.kaehlerToSections U y), ?_⟩
  rw [Scheme.Hom.kaehlerPullbackMap_unit_kaehlerToSections]
  exact congrArg (gX.kaehlerToSections (i ⁻¹ᵁ U)) hy

end ArithCoh.Archimedean
