module

public import RequestProject.Faltings.ActualArithmeticChiCohomologyRows
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Construct the integral cohomology-row sections, without supplying them

For the actual finite projective P¹ over a Dedekind domain, the boundary
module and H¹ modulo torsion are finite and torsion-free. Mathlib's flatness
and finite-presentation theorems make them projective and produce the two
sections used by the actual integral determinant decomposition. Its checked
section-independence theorem ensures these choices add no data to χ.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Faltings.ActualRR

open DRR.InsertionMaps SerreLambda

variable {R P0 P1 : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P1] [Module.Projective R P1] (d : P0 →ₗ[R] P1)

/-- Projectivity of the actual boundary module follows from the original
finite-projective P¹; no splitting is supplied by the caller. -/
def actualKernelRowSection : (cohomologyKernelRow d).Section := by
  letI : Module.IsTorsionFree R P1 :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot
  letI : Module.FinitePresentation R (LinearMap.range d) :=
    Module.finitePresentation_of_finite R (LinearMap.range d)
  letI : Module.Projective R (LinearMap.range d) :=
    Module.Flat.projective_of_finitePresentation
  exact (cohomologyKernelRow d).chooseSection

/-- The free-cohomology row is split using its actual torsion-free quotient. -/
def actualFreeRowSection : (cohomologyFreeRow d).Section := by
  letI : Module.FinitePresentation R (integralH1Free d) :=
    Module.finitePresentation_of_finite R (integralH1Free d)
  letI : Module.Projective R (integralH1Free d) :=
    Module.Flat.projective_of_finitePresentation
  exact (cohomologyFreeRow d).chooseSection

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]
  (h0 : IntegralDeterminantData R K (LinearMap.ker d))
  (p0 : IntegralDeterminantData R K P0)
  (b : IntegralDeterminantData R K (LinearMap.range d))
  (s : IntegralDeterminantData R K (saturatedBoundaries d))
  (p1 : IntegralDeterminantData R K P1)
  (h1 : IntegralDeterminantData R K (integralH1Free d))

/-- The actual integral determinant decomposition with both sections
constructed, not assumed. The remaining B/Bsat determinant is retained. -/
def actualIntegralCohomologyDeterminantDecomposition :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R]
      LambdaLine (h0.lattice * b.lattice) (s.lattice * h1.lattice) :=
  integralCohomologyDeterminantDecomposition d h0 p0 b s p1 h1
    (actualKernelRowSection d) (actualFreeRowSection d)

theorem actualIntegralCohomologyDeterminantDecomposition_eq
    (s0 : (cohomologyKernelRow d).Section) (s1 : (cohomologyFreeRow d).Section) :
    actualIntegralCohomologyDeterminantDecomposition d h0 p0 b s p1 h1 =
      integralCohomologyDeterminantDecomposition d h0 p0 b s p1 h1 s0 s1 :=
  integralCohomologyDeterminantDecomposition_sections d h0 p0 b s p1 h1 _ _ _ _

end ArithCoh.Faltings.ActualRR
