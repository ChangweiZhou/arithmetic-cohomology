import RequestProject.DRR.Divisor.CurveInsertionGeometricSupport
import RequestProject.DRR.InsertionMaps.ExactRow

/-! Exact original determinant-data definitions only. No acyclic H¹ assumption,
class identity, alternate lattice, or new comparison is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda
section Data
variable {R : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Choose a generic basis of an actual finite cohomology module. The
invertible determinant lattice is proved by `ofBasis`; no comparison scalar
or integral generator is chosen. This is the same coordinate recipe as the
existing S6 constructor, without importing its unrelated Serre-map producer. -/
def acyclicDeterminantData (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IntegralDeterminantData R K M :=
  IntegralDeterminantData.ofBasis R K M ((canBasis R K M).reindex (Fintype.equivFin _))


end Data
section Curve
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual supported H⁰ determinant data, finite by geometric insertion. -/
def curveAcyclicQuotientData : IntegralDeterminantData (𝓞 K) K
    (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := curve_restrict_H0_finite C E N hN
  exact acyclicDeterminantData K _


end Curve
end ArithCoh.DRR.Divisor
