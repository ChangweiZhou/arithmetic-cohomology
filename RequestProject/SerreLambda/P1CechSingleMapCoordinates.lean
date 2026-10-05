module

public import RequestProject.SerreLambda.P1CechSingleCoordinates

/-! The original row-zero Čech map of a map from a single sheaf complex.
The input is its genuine sheaf boundary equation, before any arithmetic
specialization or trace pairing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Projective ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- On the two P¹ Čech degrees, the original extension readback of the
row-zero map is the Čech map of its actual sheaf boundary. -/
theorem p1CechSingleMap_zero_coordinates
    (R : Type) [CommRing R] (H : (space R 1).Modules)
    (D : CochainComplex (space R 1).Modules ℕ)
    (f : serreCechSingleSheaf R 1 H 0 ⟶ D.extend ComplexShape.embeddingUpNat)
    (u : H ⟶ D.X 0)
    (hf : f.f 0 ≫ (D.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom ≫ u)
    (q : ℕ) (hq : q < 2)
    (x : serreCechComponent R 1 (serreCechSingleSheaf R 1 H 0) q ⟨q, hq⟩) :
    moduleCechLinearMap
      (D.extendXIso ComplexShape.embeddingUpNat (i := 0)
        (show (0 : ℤ) = (q : ℤ) - q by omega)).hom q
      ((serreCechComponentMap R 1 f q ⟨q, hq⟩).hom x) =
    moduleCechLinearMap u q
      (moduleCechLinearMap
        (((serreCechSingleSheaf R 1 H 0).XIsoOfEq
          (show (q : ℤ) - q = 0 by omega)).hom ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom) q x) := by
  have hmap (r : ℕ) :
      (moduleCechLinearMap
        (D.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom r).comp
          (moduleCechLinearMap (f.f 0) r) =
      (moduleCechLinearMap u r).comp
        (moduleCechLinearMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom r) := by
    exact (moduleCechLinearMap_comp (f.f 0)
      (D.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom r).trans
      ((congrArg (fun g => moduleCechLinearMap g r) hf).trans
        (moduleCechLinearMap_comp
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom u r).symm)
  rcases q with _ | _ | q
  · simpa only [serreCechComponentMap, serreSheafCechFunctor_map_f,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
      LinearMap.comp_apply] using congrArg (fun g => g x) (hmap 0)
  · simpa only [serreCechComponentMap, serreSheafCechFunctor_map_f,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
      LinearMap.comp_apply] using congrArg (fun g => g x) (hmap 1)
  · omega

/-- The same generic row equation in the named extended-sheaf coordinate
isomorphism used by the original all-column dual comparison. -/
theorem p1CechSingleMap_zero_coordinates_iso
    (R : Type) [CommRing R] (H : (space R 1).Modules)
    (D : CochainComplex (space R 1).Modules ℕ)
    (f : serreCechSingleSheaf R 1 H 0 ⟶ D.extend ComplexShape.embeddingUpNat)
    (u : H ⟶ D.X 0)
    (hf : f.f 0 ≫ (D.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom ≫ u)
    (q : ℕ) (hq : q < 2)
    (x : serreCechComponent R 1 (serreCechSingleSheaf R 1 H 0) q ⟨q, hq⟩) :
    (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R 1).mapIso
      (D.extendXIso ComplexShape.embeddingUpNat (i := 0)
        (show (0 : ℤ) = (q : ℤ) - q by omega))) q).toLinearEquiv
      ((serreCechComponentMap R 1 f q ⟨q, hq⟩).hom x) =
    moduleCechLinearMap u q
      (moduleCechLinearMap
        (((serreCechSingleSheaf R 1 H 0).XIsoOfEq
          (show (q : ℤ) - q = 0 by omega)).hom ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom) q x) := by
  exact p1CechSingleMap_zero_coordinates R H D f u hf q hq x

end ArithCoh.SerreLambda
