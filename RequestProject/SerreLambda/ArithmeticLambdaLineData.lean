module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import RequestProject.SerreLambda.CommonCechFiniteModel
public import RequestProject.RelativeCanonical.LCIAtlas

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

/-! Exact original arithmetic determinant-data owner.
The three declarations below are copied verbatim from ArithmeticSerreDeterminant.
The geometric Serre-map continuation imports this owner separately.
No Serre duality or map comparison is used to define these actual lattices. -/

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

/-- The tensor determinant line of the chosen actual arithmetic model. -/
abbrev arithmeticLambdaLine :=
  arithmeticModelLambdaLine C L hL
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)

end ArithCoh.SerreLambda
