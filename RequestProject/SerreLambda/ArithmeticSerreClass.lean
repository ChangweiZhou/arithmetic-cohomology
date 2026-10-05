module
public import RequestProject.SerreLambda.S3BSerreTwoTermInverse
public import RequestProject.DRR.ProjectAdapter

/-! The Picard-class consequence of the actual geometric Serre map.
This is an unconditional geometric input to the existing class consumer;
it is not a replacement for the canonical integral determinant-line endpoint. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- Actual chosen-embedding Serre symmetry in the existing Picard-class API. -/
theorem arithmeticSerre_lambdaClass :
    DRR.lambdaClass K (arithmeticSerreTargetFiniteModel C L hL).d =
      DRR.lambdaClass K (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d :=
  DRR.lambdaClass_eq_of_duality_qiso
    (arithmeticS3BSerreTwoTermInverse C L hL)
    (arithmeticS3BSerreTwoTermInverse_isQuasiIso C L hL)

end ArithCoh.SerreLambda
