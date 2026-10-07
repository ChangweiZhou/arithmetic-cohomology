module

public import RequestProject.SerreLambda.IntegralDualDeterminant
public import RequestProject.SerreLambda.S3BSerreTwoTermInverse

/-! Integral determinant transport of the actual chosen-embedding Serre map.
This file constructs the line map on the chosen finite arithmetic models.
Model-change coherence is a separate obligation, not an assumption here. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

/-- Choose only the generic-fibre coordinates for an actual determinant lattice.
No determinant-line comparison is supplied by the caller. -/
def integralDeterminantData (R K M : Type*) [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IntegralDeterminantData R K M := by
  classical
  exact IntegralDeterminantData.ofBasis R K M
    ((DRR.canBasis R K M).reindex (Fintype.equivFin _))

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual chosen integral determinant line of the arithmetic finite model. -/
abbrev arithmeticModelLambdaLine
    (p0 : IntegralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (p1 : IntegralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1) :=
  LambdaLine p0.lattice p1.lattice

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

/-- The tensor determinant line of the chosen actual arithmetic model. -/
abbrev arithmeticLambdaLine :=
  arithmeticModelLambdaLine C L hL
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)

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
