module

public import RequestProject.SerreLambda.S3BSerreCoefficientCech
public import RequestProject.SerreLambda.S3BSerreCodifferentComparison

/-!
The geometric codifferent comparison uses a common actual coefficient finite
model. Its two maps land in the actual coefficient sheaf's Čech complex and in
the original reversed codifferent complex. No geometric comparison is supplied
as an assumption, and the coefficient is the number-field codifferent.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField TensorProduct ArithCoh.Curves ArithCoh.PNSerre
open ArithCoh.RelativeCanonical ArithCoh.Projective
namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The coefficient-side map is a quasi-isomorphism to the independently
constructed geometric coefficient Čech complex. -/
theorem arithmeticSerreCoefficientModelToCech_quasiIso :
    QuasiIso (arithmeticSerreCoefficientModelToCech C L hL) := by
  let F := MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))
  letI : F.PreservesHomology := codifferentTensorLeft_preservesHomology (K := K)
  letI := arithmeticSerreTranslatedModelToCech_quasiIso C L hL
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (arithmeticSerreTranslatedModelToCech C L hL)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (arithmeticSerreTranslatedModelToCech C L hL) F
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- Actual all-degree comparison of the geometric coefficient cohomology with
full codifferent dual cohomology, using the two proved maps from one model. -/
def arithmeticSerreGeometricCodifferentHomologyIso (n : ℤ) :
    (arithmeticSerreCoefficientTranslatedCech C L hL).homology n ≅
      (arithmeticSerreCodifferentReversedComplex C L hL).homology n := by
  letI := arithmeticSerreCoefficientModelToCech_quasiIso C L hL
  letI := arithmeticS3BSerreCodifferentComparison_quasiIso C L hL
  letI : IsIso (homologyMap (arithmeticSerreCoefficientModelToCech C L hL) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  letI : IsIso (homologyMap (arithmeticS3BSerreCodifferentComparison C L hL) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  exact (asIso (homologyMap (arithmeticSerreCoefficientModelToCech C L hL) n)).symm ≪≫
    asIso (homologyMap (arithmeticS3BSerreCodifferentComparison C L hL) n)


/-- The induced geometric comparison commutes with the original finite-model
maps. This is a map identity, rather than an abstract existence of an isomorphism. -/
theorem arithmeticSerreGeometricCodifferentHomologyIso_comm (n : ℤ) :
    homologyMap (arithmeticSerreCoefficientModelToCech C L hL) n ≫
      (arithmeticSerreGeometricCodifferentHomologyIso C L hL n).hom =
    homologyMap (arithmeticS3BSerreCodifferentComparison C L hL) n := by
  letI := arithmeticSerreCoefficientModelToCech_quasiIso C L hL
  letI := arithmeticS3BSerreCodifferentComparison_quasiIso C L hL
  letI : IsIso (homologyMap (arithmeticSerreCoefficientModelToCech C L hL) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  letI : IsIso (homologyMap (arithmeticS3BSerreCodifferentComparison C L hL) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  simp only [arithmeticSerreGeometricCodifferentHomologyIso, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, asIso_inv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end ArithCoh.SerreLambda
