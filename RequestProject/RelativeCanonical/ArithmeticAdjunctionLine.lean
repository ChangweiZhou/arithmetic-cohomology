module
public import RequestProject.RelativeCanonical.ArithmeticDeterminantLines
public import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
public import RequestProject.RelativeCanonical.TensorLocalFrames
public import RequestProject.RelativeCanonical.DeterminantDuality

/-! The actual global adjunction candidate is an invertible module sheaf.
Embedding independence is a separate required comparison. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

/-! The original local-rank-one theorem moves to the narrow core; this broad
compatibility facade and its remaining evaluation declaration are uncompiled. -/

def arithmeticConormalDeterminantEvaluation (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor (arithmeticConormalDeterminant C) (arithmeticNormalDeterminant C) ≅
      SheafOfModules.unit C.X.ringCatSheaf :=
  determinantEvaluationIso (conormalCover C) (conormalCoordinates C) C.regularImmersion.cover
end ArithCoh.RelativeCanonical
