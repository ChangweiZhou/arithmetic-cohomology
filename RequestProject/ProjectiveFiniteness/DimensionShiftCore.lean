module

public import RequestProject.TwistGeneration.KernelLinearSequencesCore
public import RequestProject.PNCohomology.LESFinitenessCore
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import RequestProject.PNCohomology.ModuleFiniteExactCore

/-! Finiteness descends one actual base-linear long exact sequence at a time. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.ProjectiveFiniteness

/-- The finiteness step uses only two adjacent terms of the actual R-linear LES.
It does not require a terminating resolution or finiteness in every degree. -/
theorem cohomology_finite_of_kernel_step {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))
    {E F : X.Modules} (f : E ⟶ F) [Epi f] (q : ℕ)
    [Module.Finite R (HR φ E q)]
    [Module.Finite R (HR φ (kernel f) (q + 1))] :
    Module.Finite R (HR φ F q) := by
  apply module_finite_of_exact (cohomologyLinearMap φ f q)
    (kernelConnectingLinearMap φ f q)
  have h := (kernelCohomologyLinearSequence_exact φ f q).exact 1 (by decide)
  exact h.moduleCat_range_eq_ker

end ArithCoh.ProjectiveFiniteness
