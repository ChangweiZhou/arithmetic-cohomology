module

public import RequestProject.SerreLambda.TwoTermComparisonCore

public import RequestProject.SerreLambda.S3BSerreFiniteModel
public import RequestProject.SerreLambda.TwoTermCochainExtraction
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! The actual finite-model Serre map in the original two-term interface.
The coordinates retain the original negative transpose and full cokernel. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.PNSerre
open scoped ZeroObject

namespace ArithCoh.SerreLambda

section Arithmetic
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual Serre map in the same translation coordinates on both sides. -/
def arithmeticS3BSerreTranslatedTwoTermMap :
    serreTranslatedFiniteModel (arithmeticSerreTargetFiniteModel C L hL) (C.codimension : ℤ) ⟶
      (twoTermCochain (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d)).extend
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) :=
  arithmeticS3BSerreFiniteComparison C L hL ≫
    (finiteModelShiftedDualTwoTermIsoAt (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
      C.dimension C.codimension (by have h := C.codimension_add_one; omega)).hom

theorem arithmeticS3BSerreTranslatedTwoTermMap_quasiIso :
    QuasiIso (arithmeticS3BSerreTranslatedTwoTermMap C L hL) := by
  letI := arithmeticS3BSerreFiniteComparison_quasiIso C L hL
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- The original two-component map, suitable for integral determinant transport. -/
def arithmeticS3BSerreTwoTermComparison :
    TwoTermHom (arithmeticSerreTargetFiniteModel C L hL).d
      (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d) :=
  twoTermHomOfCochainMap (twoTermMapOfExtension (C.codimension : ℤ)
    (arithmeticS3BSerreTranslatedTwoTermMap C L hL))

/-- Bijectivity on the actual kernel and full cokernel, including torsion. -/
theorem arithmeticS3BSerreTwoTermComparison_isQuasiIso :
    IsQuasiIso (arithmeticS3BSerreTwoTermComparison C L hL) :=
  twoTermHomOfCochainMap_isQuasiIso _
    (twoTermMapOfExtension_quasiIso (C.codimension : ℤ)
      (arithmeticS3BSerreTranslatedTwoTermMap C L hL)
      (arithmeticS3BSerreTranslatedTwoTermMap_quasiIso C L hL))

end Arithmetic
end ArithCoh.SerreLambda

