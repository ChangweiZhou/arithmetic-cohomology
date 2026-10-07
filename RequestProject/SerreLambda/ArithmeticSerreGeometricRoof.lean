module

public import RequestProject.SerreLambda.S3BSerreFiniteModel

/-! Explicit line-frame arithmetic adapters for the original geometric roof.
Each declaration derives finite presentation inside its own term. This avoids
an uninferable section-instance proof parameter while retaining the exact
original objects, arrows and lift choices. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

abbrev arithmeticSerreTruncation : CochainComplex (ArithCoh.Projective.space (𝓞 K) C.dimension).Modules ℤ := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncation C L

def arithmeticSerreGeometricRoofLeft :
    serreCechTotal (𝓞 K) C.dimension (arithmeticSerreTruncation C L hL) ⟶
      s3bDualTotalCech (𝓞 K) C.dimension
        (arithmeticSerrePushforward C.toProjectiveFlatRelativeCurve L hL)
        (by have h := C.codimension_add_one; omega) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreGeometricRoofLeft C L

def arithmeticSerreGeometricRoofRight :
    serreCechTotal (𝓞 K) C.dimension (arithmeticSerreTruncation C L hL) ⟶
      arithmeticSerreTranslatedCech C L hL := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreGeometricRoofRight C L hL

theorem arithmeticSerreGeometricRoofLeft_quasiIso :
    QuasiIso (arithmeticSerreGeometricRoofLeft C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreGeometricRoofLeft_quasiIso C L hL

theorem arithmeticSerreGeometricRoofRight_quasiIso :
    QuasiIso (arithmeticSerreGeometricRoofRight C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreGeometricRoofRight_quasiIso C L hL

/-- Exactly the pre-existing chosen finite roof lift, with its finite
presentation evidence derived from the original line frames. -/
def arithmeticSerreFiniteLift :
    arithmeticSerreTranslatedModel C L hL ⟶
      serreCechTotal (𝓞 K) C.dimension (arithmeticSerreTruncation C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreFiniteLift C L hL

def arithmeticSerreFiniteLift_homotopy :
    Homotopy (arithmeticSerreFiniteLift C L hL ≫ arithmeticSerreGeometricRoofRight C L hL)
      (arithmeticSerreTranslatedModelToCech C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreFiniteLift_homotopy C L hL

end ArithCoh.SerreLambda
