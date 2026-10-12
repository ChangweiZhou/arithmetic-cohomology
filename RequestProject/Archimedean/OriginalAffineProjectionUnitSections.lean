import RequestProject.Archimedean.OriginalAffinePullbackUnitSections
import RequestProject.Archimedean.ClosedImmersionKaehlerProjection

/-! The actual cotangent projection on the original affine source chart
sends the pulled-back differential of an original structural section to
the differential of its actual image. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
  (gX : X ⟶ Spec (CommRingCat.of B)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
  [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)

theorem originalAffineKaehlerProjection_unitSection (a : Γ(Y, U)) :
    ((Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
        (Scheme.Hom.kaehlerPullbackMap gY gX i hi)).app ⊤
      (originalAffinePullbackUnitSection i U hU gY.kaehler
        (gY.kaehlerToSections U (OmegaPull.dK gY U a))) =
    gX.kaehler.presheaf.map
      (homOfLE (show (hU.preimage i).fromSpec ''ᵁ ⊤ ≤ i ⁻¹ᵁ U by simp)).op
      (gX.kaehlerToSections (i ⁻¹ᵁ U)
        (OmegaPull.dK gX (i ⁻¹ᵁ U) (i.app U a))) := by
  let g := (hU.preimage i).fromSpec
  have hV : g ''ᵁ ⊤ ≤ i ⁻¹ᵁ U := by simp [g]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf
      (Scheme.Hom.kaehlerPullbackMap gY gX i hi)).naturality (homOfLE hV).op)
    (η.app U (gY.kaehlerToSections U (OmegaPull.dK gY U a)))
  exact hn.trans
    (congrArg (fun x => gX.kaehler.presheaf.map (homOfLE hV).op x)
      (kaehlerPullbackMap_unit_d gY gX i hi U a))

end ArithCoh.Archimedean
