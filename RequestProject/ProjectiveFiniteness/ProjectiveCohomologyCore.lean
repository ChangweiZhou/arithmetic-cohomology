module

public import RequestProject.ProjectiveFiniteness.DimensionShiftCore
public import RequestProject.ProjectiveFiniteness.QuasicoherentDimensionCore
public import RequestProject.ProjectiveFiniteness.TwistCohomologyFiniteCore
public import RequestProject.TwistGeneration.FiniteTwistResolutionConstructionCore
public import Lean.Elab.Tactic.Omega

/-! All-degree projective finiteness from the constructed finite partial resolutions.
The resolution need not terminate: the terminal cohomology vanishes above N. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits AlgebraicGeometry
open ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.ProjectiveFiniteness
variable (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ)
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Each term is the actual finite sum supplied by S3B, so F2 applies termwise. -/
theorem resolutionTerm_cohomology_finite (j q : ℕ) :
    Module.Finite R (HR (baseHom (structureMap R N)) (resolutionTerm R N F j) q) := by
  exact twistSum_cohomology_finite R N _ q

/-- Walk backwards through d constructed short exact rows. -/
theorem resolutionKernel_cohomology_finite_of_terminal (d j q : ℕ)
    (hterminal : Module.Finite R
      (HR (baseHom (structureMap R N)) (resolutionKernel R N F (j + d)) (q + d))) :
    Module.Finite R (HR (baseHom (structureMap R N)) (resolutionKernel R N F j) q) := by
  induction d generalizing j q with
  | zero => simpa using hterminal
  | succ d ih =>
      have hnext : Module.Finite R
          (HR (baseHom (structureMap R N)) (resolutionKernel R N F (j + 1)) (q + 1)) :=
        ih (j + 1) (q + 1) (by
          have hj : j + 1 + d = j + (d + 1) := by omega
          have hq : q + 1 + d = q + (d + 1) := by omega
          rw [hj, hq]
          exact hterminal)
      haveI := resolutionTerm_cohomology_finite R N F j q
      rw [resolutionKernel_succ] at hnext
      haveI := hnext
      exact cohomology_finite_of_kernel_step (baseHom (structureMap R N))
        (resolutionπ R N F j) q

/-- C7.7: actual finitely presented projective sheaves have finite cohomology in
all degrees. No `TwistResolved` input or terminating resolution is used. -/
theorem projective_fp_sheaf_cohomology_finite (q : ℕ) :
    Module.Finite R (HR (baseHom (structureMap R N)) F q) := by
  by_cases hq : N < q
  · haveI := canonical_HR_subsingleton_gt_dim (R := R) (N := N) F hq
    exact ArithCoh.PNCoh.module_finite_of_subsingleton (R := R) _
  · let d := N - q + 1
    have hqd : N < q + d := by dsimp [d]; omega
    haveI := canonical_HR_subsingleton_gt_dim (R := R) (N := N) (resolutionKernel R N F d) hqd
    have hterminal : Module.Finite R
        (HR (baseHom (structureMap R N)) (resolutionKernel R N F (0 + d)) (q + d)) := by
      rw [Nat.zero_add]
      exact ArithCoh.PNCoh.module_finite_of_subsingleton (R := R) _
    simpa using resolutionKernel_cohomology_finite_of_terminal R N F d 0 q hterminal

end ArithCoh.ProjectiveFiniteness
