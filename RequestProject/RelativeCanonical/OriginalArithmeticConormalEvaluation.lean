import RequestProject.RelativeCanonical.OriginalArithmeticConormalDeterminantLines
import RequestProject.RelativeCanonical.DeterminantDualityCore

/-! Actual determinant evaluation on the original arithmetic conormal frames. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
namespace ArithCoh.Mumford.OriginalConormal
variable {K : Type} [Field K] [NumberField K]

/-- Actual normalized chart multiplication evaluates the two conormal lines. -/
def arithmeticConormalDeterminantEvaluation (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor (arithmeticConormalDeterminant C) (arithmeticNormalDeterminant C) ≅
      SheafOfModules.unit C.X.ringCatSheaf :=
  determinantEvaluationIso (conormalCover C) (conormalCoordinates C) C.regularImmersion.cover

/-- The reversed order uses the same original inverse-transition normalization. -/
def arithmeticNormalConormalDeterminantEvaluation (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor (arithmeticNormalDeterminant C) (arithmeticConormalDeterminant C) ≅
      SheafOfModules.unit C.X.ringCatSheaf :=
  normalDeterminantEvaluationIso (conormalCover C) (conormalCoordinates C)
    C.regularImmersion.cover

end ArithCoh.Mumford.OriginalConormal
