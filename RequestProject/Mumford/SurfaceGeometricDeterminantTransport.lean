module

public import RequestProject.Mumford.SurfaceGeometricModelComparison
public import RequestProject.Mumford.SurfaceAcyclicConeDeterminant

/-! Actual integral determinant-line equivalences between finite models of the
same original full geometric complex. Coherent normalization is a separate proof. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace ArithCoh.Mumford.SurfaceGeometricDeterminantTransport
open SurfaceDeterminantInsertion SurfaceFiniteDeterminantModel
  SurfaceGeometricModelComparison SurfaceAcyclicConeDeterminant

variable {R K : Type} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (M N : IntegralSurfaceModel.{0,0,0} R K)
  (T : CochainComplex (ModuleCat R) ℕ)
  (u : integralSurfaceCochain M ⟶ T) (v : integralSurfaceCochain N ⟶ T)
  [QuasiIso u] [QuasiIso v]

/-- The original full geometric comparisons produce a genuine integral line
isomorphism internally through their actual acyclic cone. No determinant map is input. -/
def geometricDeterminantTransport : M.line ≃ₗ[R] N.line := by
  letI := N.finite1
  letI := M.finite2
  letI := N.projective1
  letI := M.projective2
  letI := N.projective2
  let f := Classical.choose (exists_geometricThreeTermComparison M N T u v)
  have hf := Classical.choose_spec (exists_geometricThreeTermComparison M N T u v)
  exact threeTermDeterminantTransport M.square_zero N.square_zero f hf.1 hf.2
    M.frame0 M.frame1 M.frame2 N.frame0 N.frame1 N.frame2

include T u v in
/-- Existence here uses actual original chain maps and actual integral model lattices. -/
theorem nonempty_geometricDeterminantTransport : Nonempty (M.line ≃ₗ[R] N.line) :=
  ⟨geometricDeterminantTransport M N T u v⟩

end ArithCoh.Mumford.SurfaceGeometricDeterminantTransport
