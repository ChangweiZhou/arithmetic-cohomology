module
public import RequestProject.TwistGeneration.FiniteTwistResolution
public import RequestProject.TwistGeneration.KernelLinearSequences

/-! Canonical base-linear Mathlib cohomology sequences of the constructed resolution rows. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry
open ArithCoh.Projective ArithCoh.Curves
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ)
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Each actual constructed presentation row has its canonical R-linear cohomology sequence. -/
def resolutionCohomologyLinearSequence (j q : ℕ) : ComposableArrows (ModuleCat R) 5 :=
  kernelCohomologyLinearSequence (baseHom (structureMap R N)) (resolutionπ R N F j) q

/-- Only forgetting scalars recovers the existing actual derived-functor sequence. -/
theorem resolutionCohomologyLinearSequence_forget (j q : ℕ) :
    resolutionCohomologyLinearSequence R N F j q ⋙ forget₂ (ModuleCat R) AddCommGrpCat =
      resolutionCohomologySequence R N F j q ⊤ :=
  kernelCohomologyLinearSequence_forget (baseHom (structureMap R N)) (resolutionπ R N F j) q

/-- Exactness is the actual Mathlib LES exactness, with canonical scalars retained. -/
theorem resolutionCohomologyLinearSequence_exact (j q : ℕ) :
    (resolutionCohomologyLinearSequence R N F j q).Exact :=
  kernelCohomologyLinearSequence_exact (baseHom (structureMap R N)) (resolutionπ R N F j) q

end ArithCoh.TwistGeneration
