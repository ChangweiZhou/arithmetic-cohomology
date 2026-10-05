module

public import RequestProject.SerreLambda.S3BSerreCechSingle
public import RequestProject.SerreLambda.S3BSerreCechDifferential

/-! Naturality of the actual single-row Cech-total isomorphism.
The proof uses its original coproduct projection, extension coordinates,
and single-object identification; no naturality square is an input. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves

namespace ArithCoh.SerreLambda
namespace SerreCechSingleAux

variable {R : Type} [CommRing R]
  {K L : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  (φ : K ⟶ L)

/-- The degree-transport isomorphism commutes with the original component map. -/
theorem XXIsoOfEq_map (p i j : ℤ) (hij : i = j) :
    (φ.f p).f i ≫ (L.XXIsoOfEq _ _ _ (rfl : p = p) hij).hom =
      (K.XXIsoOfEq _ _ _ (rfl : p = p) hij).hom ≫ (φ.f p).f j := by
  subst j
  simp

/-- The genuine row projection is natural for a map of actual bicomplexes. -/
@[reassoc]
theorem rowXIso_naturality (c : ℤ)
    (hK : ∀ p m : ℤ, m ≠ c → IsZero ((K.X p).X m))
    (hL : ∀ p m : ℤ, m ≠ c → IsZero ((L.X p).X m)) (p : ℤ) :
    (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)).f (c + p) ≫
      (rowXIso L c hL p).hom =
      (rowXIso K c hK p).hom ≫ (φ.f p).f c := by
  simp only [rowXIso, Category.assoc]
  rw [← Category.assoc, SerreCechTotalCoordinates.totalMap_projection, Category.assoc]
  exact congrArg (fun g => SerreCechTotalCoordinates.projection K (c + p) p ≫ g)
    (XXIsoOfEq_map φ p ((c + p) - p) c (by omega))

end SerreCechSingleAux

variable (R : Type) [CommRing R] (N : ℕ)
  {H H' : (space R N).Modules} (g : H ⟶ H') (c : ℤ)

/-- Evaluation in the retained single degree sends the original single map
to the original sheaf map, through the prescribed single-object isomorphism. -/
theorem serreCechSingleCoefficient_naturality (q : ℕ) :
    (((serreSheafCechFunctor R N).map
      (((HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).map g).f c)).f q) ≫
        (((serreSheafCechFunctor R N).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H').hom).f q) =
      (((serreSheafCechFunctor R N).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H).hom).f q) ≫
          (((serreSheafCechFunctor R N).map g).f q) := by
  have h : ((HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).map g).f c ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H').hom =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H).hom ≫ g := by
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [Functor.map_comp, HomologicalComplex.comp_f] using
    congrArg (fun u => (((serreSheafCechFunctor R N).map u).f q)) h

/-- Naturality already holds for the actual restriction to degrees c+q. -/
theorem serreCechSingleRestrictionIso_naturality :
    HomologicalComplex.restrictionMap
      (serreCechTotalMap R N
        ((HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).map g))
      (ComplexShape.embeddingUpIntGE c) ≫ (serreCechSingleRestrictionIso R N H' c).hom =
      (serreCechSingleRestrictionIso R N H c).hom ≫ (serreSheafCechFunctor R N).map g := by
  apply HomologicalComplex.hom_ext
  intro q
  let J := serreCechSingleSheaf R N H c
  let J' := serreCechSingleSheaf R N H' c
  let ψ : J ⟶ J' := (HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).map g
  change (serreCechTotalMap R N ψ).f (c + (q : ℤ)) ≫
      (serreCechSingleRestrictionIso R N H' c).hom.f q =
    (serreCechSingleRestrictionIso R N H c).hom.f q ≫ ((serreSheafCechFunctor R N).map g).f q
  rw [serreCechSingleRestrictionIso_hom_f, serreCechSingleRestrictionIso_hom_f]
  simp only [Category.assoc]
  have hr := SerreCechSingleAux.rowXIso_naturality
    ((serreCechBicomplexFunctor R N).map ψ) c
    (serreCechSingle_bidegree_isZero R N H c)
    (serreCechSingle_bidegree_isZero R N H' c) (q : ℤ)
  change (serreCechTotalMap R N ψ).f (c + (q : ℤ)) ≫ _ = _ at hr
  rw [reassoc_of% hr]
  have he := SerreCechTotalCoordinates.extendMap_f_hom
    ((serreSheafCechFunctor R N).map (ψ.f c)) q
  change (SerreCechSingleAux.rowXIso ((serreCechBicomplexFunctor R N).obj J) c
      (serreCechSingle_bidegree_isZero R N H c) (q : ℤ)).hom ≫
      (HomologicalComplex.extendMap ((serreSheafCechFunctor R N).map (ψ.f c))
        ComplexShape.embeddingUpNat).f (q : ℤ) ≫
      (((serreSheafCechFunctor R N).obj (J'.X c)).extendXIso
        ComplexShape.embeddingUpNat rfl).hom ≫
      (((serreSheafCechFunctor R N).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H').hom).f q) = _
  rw [reassoc_of% he]
  rw [serreCechSingleCoefficient_naturality R N g c q]

/-- The exact existing single-total isomorphism intertwines the actual
single-sheaf total map and the literal translated Cech map, with no scalar. -/
theorem serreCechSingleIso_naturality :
    serreCechTotalMap R N
      ((HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).map g) ≫
        (serreCechSingleIso R N H' c).hom =
      (serreCechSingleIso R N H c).hom ≫
        HomologicalComplex.extendMap ((serreSheafCechFunctor R N).map g)
          (ComplexShape.embeddingUpIntGE c) := by
  apply ((ComplexShape.embeddingUpIntGE c).homEquiv _ _).injective
  apply Subtype.ext
  change (ComplexShape.embeddingUpIntGE c).homRestrict
      (serreCechTotalMap R N
        ((HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).map g) ≫
          (serreCechSingleIso R N H' c).hom) =
    (ComplexShape.embeddingUpIntGE c).homRestrict
      ((serreCechSingleIso R N H c).hom ≫
        HomologicalComplex.extendMap ((serreSheafCechFunctor R N).map g)
          (ComplexShape.embeddingUpIntGE c))
  rw [ComplexShape.Embedding.homRestrict_precomp,
    ComplexShape.Embedding.homRestrict_comp_extendMap]
  simp only [serreCechSingleIso, SerreCechSingleAux.restrictionIsoExtend, asIso_hom,
    SerreCechSingleAux.restrictionIsoLift, ComplexShape.Embedding.homRestrict_liftExtend]
  exact serreCechSingleRestrictionIso_naturality R N g c

end ArithCoh.SerreLambda
