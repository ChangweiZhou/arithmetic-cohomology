module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Module.FinitePresentation
public import RequestProject.DRR.FiniteTorsionFreeProjectiveCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

@[expose] public section
namespace ArithCoh.DRR
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K]

end ArithCoh.DRR
