module
public import RequestProject.RelativeCanonical.ArithmeticDeterminantLines
public import RequestProject.RelativeCanonical.TensorLocalFrames
public import RequestProject.RelativeCanonical.DeterminantDuality

/-! The actual global adjunction candidate is an invertible module sheaf.
Embedding independence is a separate required comparison. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

theorem omegaAdj_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyRankOne (omegaAdj C) :=
  sheafTensor_locallyRankOne _ _ (arithmeticNormalDeterminant_locallyRankOne C)
    (arithmeticAmbientCanonical_locallyRankOne C)

def arithmeticConormalDeterminantEvaluation (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor (arithmeticConormalDeterminant C) (arithmeticNormalDeterminant C) ≅
      SheafOfModules.unit C.X.ringCatSheaf :=
  determinantEvaluationIso (conormalCover C) (conormalCoordinates C) C.regularImmersion.cover
end ArithCoh.RelativeCanonical
