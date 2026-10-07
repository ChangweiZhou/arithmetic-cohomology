module

public import RequestProject.SerreLambda.AffineResolutionExt
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.Opposite

/-! The actual omega-valued Hom-row map of a projective-resolution comparison.
Its component is literal precomposition. For a comparison over the identity,
the original projective-resolution homotopy uniqueness proves quasi-isomorphism;
no exactness of dualization on arbitrary modules is asserted. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex Opposite
namespace ArithCoh.SerreLambda
variable {B : Type} [CommRing B] {X Y : ModuleCat B}
  (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {g : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q g) (W : ModuleCat B)

/-- Contravariant Hom-row map, as the actual additive Yoneda functor followed
by the original opposite-complex equivalence. -/
def affineResolutionHomRowMap :
    Q.complex.linearYonedaObj B W ⟶ P.complex.linearYonedaObj B W :=
  (HomologicalComplex.unopFunctor (ModuleCat B) (ComplexShape.down ℕ)).map
    (((((linearYoneda B (ModuleCat B)).obj W).rightOp.mapHomologicalComplex
      (ComplexShape.down ℕ)).map φ.hom).op)

/-- Every component is the original resolution morphism precomposed with
the supplied omega-valued map, with no sign or unspecified coordinate unit. -/
theorem affineResolutionHomRowMap_f (q : ℕ) (y : Q.complex.X q ⟶ W) :
    (affineResolutionHomRowMap P Q φ W).f q y = φ.hom.f q ≫ y := rfl

/-- A genuine comparison over the identity induces a quasi-isomorphism on
the actual Hom rows. Projective-resolution uniqueness is used before duality. -/
theorem affineResolutionHomRowMap_quasiIso_over_id
    (Q : ProjectiveResolution X) (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    QuasiIso (affineResolutionHomRowMap P Q φ W) := by
  let E := ((linearYoneda B (ModuleCat B)).obj W).rightOp
  let e := E.mapHomotopyEquiv (ProjectiveResolution.homotopyEquiv P Q)
  let H := ProjectiveResolution.liftHomotopy (𝟙 X) φ.hom
    (ProjectiveResolution.homotopyEquiv P Q).hom φ.hom_comp_π
    (by simpa using ProjectiveResolution.homotopyEquiv_hom_π P Q)
  haveI : QuasiIso e.hom := e.quasiIso_hom
  haveI : QuasiIso ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom) := by
    rw [quasiIso_iff]
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap, (E.mapHomotopy H).homologyMap_eq]
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap e.hom q))
  exact inferInstanceAs (QuasiIso ((HomologicalComplex.unopFunctor _ _).map
    (((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom).op)))

end ArithCoh.SerreLambda
