import RequestProject.Archimedean.AffineOpenKaehlerTilde
import RequestProject.Archimedean.AffineOpenKaehlerSectionsD

/-! The original affine Kähler comparison has its canonical section
normalization: the tilde unit followed by the geometric comparison is exactly
the inverse of the actual affine section comparison. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}} [Algebra k R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]
  (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

def affineOpenKaehlerInverseCoordinates :
    ModuleCat.of R (KaehlerDifferential k R) ⟶
      (moduleSpecΓFunctor (R := R)).obj (f.kaehler.restrict j) :=
  (affineOpenKaehlerSectionsEquiv f j hcomm).symm.toModuleIso.hom

theorem affineOpenKaehlerTildeIso_unit :
    (tilde.isoTop (ModuleCat.of R (KaehlerDifferential k R))).hom ≫
      (moduleSpecΓFunctor (R := R)).map (affineOpenKaehlerTildeIso f j hcomm).hom =
      affineOpenKaehlerInverseCoordinates f j hcomm := by
  let M := f.kaehler.restrict j
  let G := moduleSpecΓFunctor (R := R)
  let e : ModuleCat.of R (KaehlerDifferential k R) ⟶ G.obj M :=
    affineOpenKaehlerInverseCoordinates f j hcomm
  let adj := tilde.adjunction (R := R)
  dsimp only [affineOpenKaehlerTildeIso, Iso.trans_hom, Functor.mapIso_hom,
    kaehlerRestrictedTildeIso, asIso_hom]
  have hn : adj.unit.app (ModuleCat.of R (KaehlerDifferential k R)) ≫
      G.map ((tilde.functor R).map e) = e ≫ adj.unit.app (G.obj M) :=
    (adj.unit.naturality e).symm
  change adj.unit.app _ ≫ G.map ((tilde.functor R).map e ≫ adj.counit.app M) = e
  rw [Functor.map_comp, ← Category.assoc, hn, Category.assoc,
    adj.right_triangle_components, Category.comp_id]

end ArithCoh.Archimedean
