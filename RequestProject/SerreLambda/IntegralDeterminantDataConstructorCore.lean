module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore

/-! Existing arithmetic determinant-data constructor, isolated from the later Serre model consumer. -/
@[expose] public noncomputable section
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

end ArithCoh.SerreLambda
