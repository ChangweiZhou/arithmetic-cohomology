module

public import RequestProject.Faltings.ActualArithmeticChiCanonicalSections
public import RequestProject.Faltings.ActualArithmeticChiGenericBoundary

/-!
# Actual generic cohomology determinant contraction

First apply the integral decomposition constructed from the two actual
cohomology rows. Then contract the boundary determinant by the computed
determinant of the literal generic boundary inclusion. The resulting map is
the cohomology-coordinate map of the original integral λ. The finite image
is deliberately retained; it is not replaced by the H⁰/H¹-free determinant
lattice, which would erase the differential torsion.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Faltings.ActualRR

open DRR SerreLambda

variable {R P0 P1 : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P1] [Module.Projective R P1] (d : P0 →ₗ[R] P1)
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (h0 : IntegralDeterminantData R K (LinearMap.ker d))
  (p0 : IntegralDeterminantData R K P0)
  (b : IntegralDeterminantData R K (LinearMap.range d))
  (s : IntegralDeterminantData R K (saturatedBoundaries d))
  (p1 : IntegralDeterminantData R K P1)
  (h1 : IntegralDeterminantData R K (integralH1Free d))

/-- The actual integral cohomology-row coordinates, before contracting B/Bsat. -/
def actualCohomologyRowCoordinates : LambdaLine p0.lattice p1.lattice ≃ₗ[R]
    (((h0.lattice * b.lattice) * (s.lattice * h1.lattice)⁻¹ :
      (Submodule R K)ˣ) : Submodule R K) :=
  (actualIntegralCohomologyDeterminantDecomposition d h0 p0 b s p1 h1).trans
    (lambdaLatticeEquiv (h0.lattice * b.lattice) (s.lattice * h1.lattice))

/-- Contract by the determinant of the actual differential on boundaries.
This map uses no chosen generic isomorphism and no supplied scalar. -/
def actualCohomologyDeterminantCoordinates : LambdaLine p0.lattice p1.lattice →ₗ[R] K :=
  LinearMap.mulLeft R (genericBoundaryDeterminantScalar d K b s) ∘ₗ
    ((((h0.lattice * b.lattice) * (s.lattice * h1.lattice)⁻¹ :
      (Submodule R K)ˣ) : Submodule R K).subtype ∘ₗ
        (actualCohomologyRowCoordinates d K h0 p0 b s p1 h1).toLinearMap)

theorem actualCohomologyDeterminantCoordinates_apply
    (x : LambdaLine p0.lattice p1.lattice) :
    actualCohomologyDeterminantCoordinates d K h0 p0 b s p1 h1 x =
      genericBoundaryDeterminantScalar d K b s *
        (actualCohomologyRowCoordinates d K h0 p0 b s p1 h1 x : K) := rfl

theorem actualCohomologyDeterminantCoordinates_injective :
    Function.Injective (actualCohomologyDeterminantCoordinates d K h0 p0 b s p1 h1) := by
  intro x y h
  apply (actualCohomologyRowCoordinates d K h0 p0 b s p1 h1).injective
  apply Subtype.ext
  apply mul_left_cancel₀ (genericBoundaryDeterminantScalar_ne_zero d K b s)
  exact h

/-- The retained finite cohomology-coordinate image is literally the image
of the original integral determinant, with its differential torsion factor. -/
def actualCohomologyDeterminantImage : Submodule R K :=
  LinearMap.range (actualCohomologyDeterminantCoordinates d K h0 p0 b s p1 h1)

/-- No abstract replacement lattice is chosen: the equivalence is the actual
injective cohomology determinant coordinate map with codomain its range. -/
def actualCohomologyDeterminantImageEquiv :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R]
      actualCohomologyDeterminantImage d K h0 p0 b s p1 h1 :=
  LinearEquiv.ofInjective (actualCohomologyDeterminantCoordinates d K h0 p0 b s p1 h1)
    (actualCohomologyDeterminantCoordinates_injective d K h0 p0 b s p1 h1)

end ArithCoh.Faltings.ActualRR
