module

public import RequestProject.SerreLambda.ArithmeticSerreGeometricRoof
public import RequestProject.SerreLambda.S3BSerreTwoTermComparison

/-! A typed factorization of the original chosen trace, keeping primitive
geometric maps opaque while expanding only the assembly wrappers. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget
  s3bSerreFiniteLift s3bSerreGeometricRoofLeft s3bTotalTraceMap arithmeticS3BComparison
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- Exact original chosen trace in the explicit-hL geometric roof adapters. -/
theorem arithmeticS3BSerreTranslatedTwoTermMap_factorization :
    arithmeticS3BSerreTranslatedTwoTermMap C L hL =
      arithmeticSerreFiniteLift C L hL ≫ arithmeticSerreGeometricRoofLeft C L hL ≫
        s3bTotalTraceMap (𝓞 K) C.dimension
          (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
          (by have h := C.codimension_add_one; omega) ≫
        dualCxMap (arithmeticS3BComparison C.toProjectiveFlatRelativeCurve L hL
          (by have h := C.codimension_add_one; omega)) ≫
        (finiteModelShiftedDualTwoTermIsoAt
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
          C.dimension C.codimension (by have h := C.codimension_add_one; omega)).hom := by
  simp only [arithmeticS3BSerreTranslatedTwoTermMap, arithmeticS3BSerreFiniteComparison,
    s3bSerreFiniteComparison, arithmeticS3BFiniteTrace, arithmeticSerreFiniteLift,
    arithmeticSerreGeometricRoofLeft, Category.assoc]

end ArithCoh.SerreLambda
