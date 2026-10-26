module

public import RequestProject.SerreLambda.IntegralDualDeterminant
public import RequestProject.SerreLambda.S3BSerreTwoTermInverse
public import RequestProject.SerreLambda.ArithmeticLambdaLineData

/-! Integral determinant transport of the actual chosen-embedding Serre map.
This file constructs the line map on the chosen finite arithmetic models.
Model-change coherence is a separate obligation, not an assumption here. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual Serre determinant isomorphism, using ordinary dual evaluation
and the cone determinant of the proved inverse of the geometric trace map. -/
def arithmeticSerreLambdaChosenModels
    (p0 : IntegralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (p1 : IntegralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
    (q0 : IntegralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P0)
    (q1 : IntegralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P1) :
    arithmeticModelLambdaLine C L hL p0 p1 ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice :=
  (integralDualDeterminant p0 p1
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d).trans
    (twoTermDetTransport p1.dual p0.dual q0 q1
      (arithmeticS3BSerreTwoTermInverse C L hL)
      (arithmeticS3BSerreTwoTermInverse_isQuasiIso C L hL))

/-- The actual integral Serre line isomorphism on the chosen models. The
separate coherence obligations are required before calling this canonical. -/
def SERRE_lambda_chosen :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
      arithmeticLambdaLine C (arithmeticSerreTarget C L hL)
        (arithmeticSerreTarget_locallyRankOne C L hL) :=
  arithmeticSerreLambdaChosenModels C L hL
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
    (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P0)
    (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P1)

end ArithCoh.SerreLambda
