module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Module.FinitePresentation

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

@[expose] public section
namespace ArithCoh.DRR
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- A finitely generated torsion-free module over a Dedekind domain is projective. -/
theorem projective_of_finite_torsionFree (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] : Module.Projective R M := by
  haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact Module.Flat.projective_of_finitePresentation

end ArithCoh.DRR
