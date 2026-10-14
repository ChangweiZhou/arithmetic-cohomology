module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.DRR.Divisor.CartierLineH0FiniteCore
public import RequestProject.SerreLambda.IntegralDeterminantDataConstructorCore

/-! Existing native Cartier H0 determinant-coordinate recipe, using the checked
finite-flat support theorem. No ambient line-cohomology finiteness is assumed. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
open ArithCoh.SerreLambda

def acyclicDeterminantData {R : Type} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IntegralDeterminantData R K M :=
  IntegralDeterminantData.ofBasis R K M ((canBasis R K M).reindex (Fintype.equivFin _))

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

def curveAcyclicQuotientData : IntegralDeterminantData (𝓞 K) K
    (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := cartierLineH0_finite E ((Scheme.Modules.pullback E.ι).obj N)
    (pullback_locallyRankOne E.ι N hN)
  exact acyclicDeterminantData K _

end ArithCoh.DRR.Divisor
