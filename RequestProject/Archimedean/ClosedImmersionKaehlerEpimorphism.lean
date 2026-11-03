import RequestProject.Archimedean.ClosedImmersionKaehlerProjection
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Functor.EpiMono

/-! The affine surjectivity of the actual closed-immersion cotangent map
implies a global epimorphism. The required basis is the inverse image of
the original ambient affine basis under the genuine closed embedding. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Archimedean
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
  (gX : X ⟶ Spec (CommRingCat.of B)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
  [IsClosedImmersion i]

 theorem closedImmersionKaehlerProjection_locallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map
        (Scheme.Hom.kaehlerPullbackMap gY gX i hi)).val := by
  constructor
  intro W s x hx
  have hB := Y.isBasis_affineOpens.of_isInducing i.isClosedEmbedding.isInducing
  obtain ⟨V, ⟨Z, hZ, rfl⟩, hxV, hVW⟩ := Opens.isBasis_iff_nbhd.mp hB hx
  refine ⟨i ⁻¹ᵁ Z, homOfLE hVW, ?_, hxV⟩
  exact closedImmersionKaehlerProjection_surjective gY gX i hi Z hZ
    (gX.kaehler.presheaf.map (homOfLE hVW).op s)

 theorem closedImmersionKaehlerProjection_epi :
    Epi (Scheme.Hom.kaehlerPullbackMap gY gX i hi) := by
  letI := closedImmersionKaehlerProjection_locallySurjective gY gX i hi
  haveI : Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map
      (Scheme.Hom.kaehlerPullbackMap gY gX i hi)) := inferInstance
  exact (SheafOfModules.toSheaf X.ringCatSheaf).epi_of_epi_map inferInstance

end ArithCoh.Archimedean
