module

public import RequestProject.DRR.Divisor.OriginalTotalSupportedH0ProjectiveCore
public import RequestProject.SerreLambda.IntegralDeterminantDataConstructorCore

/-! Exact existing constructor for the actual original total-supported H0 determinant lattice. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL total double-supported cohomology H0 determinant data
uses geometric H0 and the proven original finite-flat-supported
finiteness, not cohomology of an arbitrary affine restriction. -/
def originalDoubleSupportedH0DetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0) := by
  haveI := originalDoubleSupportedH0_finite C E F N hN
  exact integralDeterminantData (𝓞 K) K
    (HR (baseHom C.f)
      (originalDoubleSupportedQuotient C E F N) 0)

end ArithCoh.DRR.Divisor
