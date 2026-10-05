module

public import RequestProject.SerreLambda.P1AugmentationRoofComparison
public import RequestProject.SerreLambda.CommonTwistTotalAugmentation

/-! Original single-row and actual target Čech readback coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent
  ArithCoh.TwistGeneration ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda
section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The original single-row comparison has the original extension
coordinate, with the unchanged single-object map and coefficient +1. -/
theorem p1CechSingleIso_zero_coordinates (R : Type) [CommRing R]
    (H : (space R 1).Modules) (q : ℕ) (hq : q < 2)
    (x : (serreCechTotal R 1 (serreCechSingleSheaf R 1 H 0)).X (q : ℤ)) :
    (((sheafCechComplex (baseAction (pnBase R 1) H) (pnSys R 1)).extendXIso
      (ComplexShape.embeddingUpIntGE 0) (i := q) (by simp)).hom).hom
      (((serreCechSingleIso R 1 H 0).hom.f q).hom x) =
    moduleCechLinearMap
      (((serreCechSingleSheaf R 1 H 0).XIsoOfEq (show (q : ℤ) - q = 0 by simp)).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 H).hom) q
      ((serreCechComponentProjection R 1 (serreCechSingleSheaf R 1 H 0)
        q ⟨q, hq⟩).hom x) := by
  have hq0 : (ComplexShape.embeddingUpIntGE 0).f q = (q : ℤ) := by
    change (0 : ℤ) + (q : ℤ) = (q : ℤ)
    exact zero_add _
  have hs : (serreCechSingleIso R 1 H 0).hom.f (q : ℤ) =
      ((serreCechTotal R 1 (serreCechSingleSheaf R 1 H 0)).restrictionXIso
        (ComplexShape.embeddingUpIntGE 0) hq0).inv ≫
      (serreCechSingleRestrictionIso R 1 H 0).hom.f q ≫
      ((sheafCechComplex (baseAction (pnBase R 1) H) (pnSys R 1)).extendXIso
        (ComplexShape.embeddingUpIntGE 0) hq0).inv := by
    unfold serreCechSingleIso
    exact (ComplexShape.embeddingUpIntGE 0).liftExtend_f
      (serreCechSingleRestrictionIso R 1 H 0).hom
      (SerreCechSingleAux.restrictionIso_hasLift 0
        (serreCechTotal R 1 (serreCechSingleSheaf R 1 H 0))
        (sheafCechComplex (baseAction (pnBase R 1) H) (pnSys R 1))
        (serreCechSingle_total_isZero_lt R 1 H 0)
        (serreCechSingleRestrictionIso R 1 H 0)) hq0
  change (((serreCechSingleIso R 1 H 0).hom.f q ≫
    ((sheafCechComplex (baseAction (pnBase R 1) H) (pnSys R 1)).extendXIso
      (ComplexShape.embeddingUpIntGE 0) (i := q) hq0).hom).hom x) = _
  rw [hs]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [serreCechSingleRestrictionIso_hom_f]
  have hr := commonTwistTotal_rowCoordinate R
    ((serreCechBicomplexFunctor R 1).obj (serreCechSingleSheaf R 1 H 0)) 0
    (serreCechSingle_bidegree_isZero R 1 H 0) q (q : ℤ) (zero_add _)
  change ((serreCechTotal R 1 (serreCechSingleSheaf R 1 H 0)).restrictionXIso
    (ComplexShape.embeddingUpIntGE 0) hq0).inv ≫
      (SerreCechSingleAux.rowXIso
        ((serreCechBicomplexFunctor R 1).obj (serreCechSingleSheaf R 1 H 0)) 0
        (serreCechSingle_bidegree_isZero R 1 H 0) (q : ℤ)).hom = _ at hr
  rw [reassoc_of% hr]
  rw [reassoc_of% commonTwistTotal_CechIndexTransport R 1
    (serreCechSingleSheaf R 1 H 0) q ((q : ℤ) - q) 0 (by simp)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, serreSheafCechFunctor_map_f]
  simpa only [serreCechComponentProjection, serreCechComponentIso,
    ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun t : actualModuleCochains
      ((serreCechSingleSheaf R 1 H 0).X ((q : ℤ) - q)) q →ₗ[R]
        actualModuleCochains H q => t
          ((serreCechComponentProjection R 1 (serreCechSingleSheaf R 1 H 0)
            q ⟨q, hq⟩).hom x))
      (moduleCechLinearMap_comp
        ((serreCechSingleSheaf R 1 H 0).XIsoOfEq (show (q : ℤ) - q = 0 by simp)).hom
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 H).hom q)

attribute [local irreducible] serreCechTotalFunctor serreCechSingleIso s3bSerreDualTotalIso

/-- Read the original target cochain from the actual inverse single-row
comparison and the original total projection. -/
def p1GeometricTargetActualCoordinates (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    actualModuleCochains
      ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)) q := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  exact moduleCechLinearMap
    (((s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL).XIsoOfEq
      (show (q : ℤ) - q = 0 by simp)).hom ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))).hom) q
    ((serreCechComponentProjection (𝓞 K) 1
      (s3bSerreSingleComplex (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      q ⟨q, hq⟩).hom
      (((serreCechSingleIso (𝓞 K) 1
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))
        0).inv.f q).hom z))

/-- The geometric target coordinates are the actual extension readback.
No new target comparison or normalization is introduced. -/
theorem p1GeometricTargetActualCoordinates_eq (q : ℕ) (hq : q < 2)
    (z : (arithmeticSerreTranslatedCech (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL).X (q : ℤ)) :
    letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
      (PNTwist (𝓞 K) 1 n) hL
    p1GeometricTargetActualCoordinates K n hL q hq z =
      (((sheafCechComplex (baseAction (pnBase (𝓞 K) 1)
        ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
          (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)))
        (pnSys (𝓞 K) 1)).extendXIso
          (ComplexShape.embeddingUpIntGE 0) (i := q) (by simp)).hom).hom z := by
  letI := s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL
  let H := (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
    (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
  have h := p1CechSingleIso_zero_coordinates (𝓞 K) H q hq
    (((serreCechSingleIso (𝓞 K) 1 H 0).inv.f q).hom z)
  have he : (((serreCechSingleIso (𝓞 K) 1 H 0).hom.f q).hom
      (((serreCechSingleIso (𝓞 K) 1 H 0).inv.f q).hom z)) = z := by
    exact congrArg (fun f => (f.f (q : ℤ)).hom z)
      (Iso.inv_hom_id (serreCechSingleIso (𝓞 K) 1 H 0))
  rw [he] at h
  exact h.symm

end Arithmetic

end ArithCoh.SerreLambda
