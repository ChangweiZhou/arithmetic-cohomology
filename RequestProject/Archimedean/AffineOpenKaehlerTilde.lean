import RequestProject.Archimedean.AffineOpenKaehlerSections
import RequestProject.Archimedean.KaehlerAffineTildeComparison

/-! The original Kähler sheaf on an actual affine chart is the tilde of the
literal coordinate-ring module of differentials. Both comparison maps are
constructed from the actual open immersion and the original base morphism. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}} [Algebra k R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]
  (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

 def affineOpenKaehlerTildeIso :
    tilde (ModuleCat.of R (KaehlerDifferential k R)) ≅ f.kaehler.restrict j :=
  (tilde.functor R).mapIso (affineOpenKaehlerSectionsEquiv f j hcomm).symm.toModuleIso ≪≫
    kaehlerRestrictedTildeIso f j

end ArithCoh.Archimedean
