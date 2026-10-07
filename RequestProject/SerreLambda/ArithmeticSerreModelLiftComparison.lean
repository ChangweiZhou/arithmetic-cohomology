module

public import RequestProject.SerreLambda.ArithmeticSerreModelGeometry
public import RequestProject.SerreLambda.CommonCechModelHomotopy

/-! Compare independently constructed geometric lifts with the composites
through the chosen models. Both comparisons are proved over the original
Čech augmentations by K-projective lift uniqueness. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The new source lift and the old lift precomposed with the genuine S4
comparison are homotopic over the actual S3B augmentation. -/
theorem arithmeticS3BModelLift_comparison
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L)) :
    Nonempty (Homotopy (arithmeticS3BModelLift C L hL M)
      (finiteModelCochainMap M (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
        (projectiveModel_comparison M (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)) ≫
          arithmeticS3BComparison C.toProjectiveFlatRelativeCurve L hL
            (by have h := C.codimension_add_one; omega))) := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let a := finiteModelCochainMap M P (projectiveModel_comparison M P)
  letI : CochainComplex.IsKProjective
      ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat) :=
    finiteProjectiveModelComplex_isKProjective M
  apply serreKProjectiveLift_homotopy
    (P := (twoTermCochain M.d).extend ComplexShape.embeddingUpNat)
    (s3bAugmentation (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega))
    (s3bAugmentation_quasiIso (𝓞 K) C.dimension
      (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
      (by have h := C.codimension_add_one; omega))
    (commonCechModelToFullZ C.toProjectiveFlatRelativeCurve L M)
  · exact arithmeticS3BModelLift_homotopy C L hL M
  · have H := (arithmeticS3BComparison_homotopy C.toProjectiveFlatRelativeCurve L hL
      (by have h := C.codimension_add_one; omega)).compLeft a
    simpa only [Category.assoc, arithmeticCommonModelToCech] using
      H.trans (commonCechModelComparisonZ_homotopy C.toProjectiveFlatRelativeCurve L M P)

/-- The new target lift and the old lift precomposed with the translated
S4 comparison are homotopic over the original geometric-roof map. -/
theorem arithmeticSerreGeometricModelLift_comparison
    (N : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL))) :
    Nonempty (Homotopy (arithmeticSerreGeometricModelLift C L hL N)
      (HomologicalComplex.extendMap (twoTermCochainMap
          (projectiveModel_comparison N (arithmeticSerreTargetFiniteModel C L hL)))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) ≫ arithmeticSerreFiniteLift C L hL)) := by
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let b := HomologicalComplex.extendMap (twoTermCochainMap (projectiveModel_comparison N Q))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))
  letI := serreTranslatedFiniteModel_isKProjective N (C.codimension : ℤ)
  apply serreKProjectiveLift_homotopy
    (arithmeticSerreGeometricRoofRight C L hL) (arithmeticSerreGeometricRoofRight_quasiIso C L hL)
    (arithmeticSerreModelToTranslatedCech C L hL N)
  · exact arithmeticSerreGeometricModelLift_homotopy C L hL N
  · have H := (arithmeticSerreFiniteLift_homotopy C L hL).compLeft b
    simpa only [Category.assoc, arithmeticSerreTranslatedModelToCech,
      arithmeticSerreModelToTranslatedCech] using
      H.trans (commonCechModelComparisonTranslated_homotopy C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTarget C L hL) N Q (C.codimension : ℤ))

end ArithCoh.SerreLambda
