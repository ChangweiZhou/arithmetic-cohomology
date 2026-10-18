import RequestProject.Archimedean.OriginalClosedAffineCotangentSpace
import RequestProject.Archimedean.OriginalAffineProjectionUnitSections

/-! The original cotangent projection, expressed in the actual affine
ambient and source Kähler carriers. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX) [IsClosedImmersion i]

include hi in
theorem originalSameBaseKaehlerProjection_square :
    i ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
  change i ≫ gY = gX ≫ Spec.map (𝟙 (CommRingCat.of k))
  rw [Spec.map_id, Category.comp_id]
  exact hi

def originalSameBaseKaehlerProjection :
    (Scheme.Modules.pullback i).obj gY.kaehler ⟶ gX.kaehler :=
  Scheme.Hom.kaehlerPullbackMap gY gX i
    (originalSameBaseKaehlerProjection_square gY gX i hi)

def originalAffineKaehlerProjectionModule (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    ModuleCat.of Γ(X, i ⁻¹ᵁ U)
        (originalClosedImmersionAffineExtension gY gX i hi U hU).CotangentSpace ⟶
      ModuleCat.of Γ(X, i ⁻¹ᵁ U) (KaehlerDifferential k Γ(X, i ⁻¹ᵁ U)) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  exact (tilde.functor Γ(X, i ⁻¹ᵁ U)).preimage
    ((originalClosedAffineCotangentSpaceIso gY gX i hi U hU).inv ≫
      (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
        (originalSameBaseKaehlerProjection gY gX i hi) ≫
      (affineOpenKaehlerTildeIso gX (hU.preimage i).fromSpec
        (originalAffineChart_over gX (i ⁻¹ᵁ U) (hU.preimage i))).inv)

theorem originalAffineKaehlerProjectionModule_map (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    (tilde.functor Γ(X, i ⁻¹ᵁ U)).map
        (originalAffineKaehlerProjectionModule gY gX i hi U hU) =
      (originalClosedAffineCotangentSpaceIso gY gX i hi U hU).inv ≫
        (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
          (originalSameBaseKaehlerProjection gY gX i hi) ≫
        (affineOpenKaehlerTildeIso gX (hU.preimage i).fromSpec
          (originalAffineChart_over gX (i ⁻¹ᵁ U) (hU.preimage i))).inv := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  exact (tilde.functor Γ(X, i ⁻¹ᵁ U)).map_preimage _

end ArithCoh.Archimedean
