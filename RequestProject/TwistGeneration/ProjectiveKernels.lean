module

public import RequestProject.TwistGeneration.KernelClosure
public import RequestProject.TwistGeneration.FiniteTwistSums
public import RequestProject.ClosedImmersion.ProjectiveChartModules
public import RequestProject.TwistGeneration.ProjectiveKernelsCore
public import RequestProject.TwistGeneration.KernelFinitePresentationCore
public import RequestProject.ClosedImmersion.ProjectiveSpaceNoetherianCore

/-! TP5 for the actual finite sums of canonical twists on the canonical projective space. -/
@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ) {A : Type} [Finite A] (n : A → ℤ)
  {F : (space R N).Modules} [F.IsQuasicoherent]
  (f : twistSum R N n ⟶ F)

/-- The actual kernel of every finite-twist map is quasicoherent. -/
theorem twistSum_kernel_isQuasicoherent : (kernel f).IsQuasicoherent :=
  kernel_isQuasicoherent f

end ArithCoh.TwistGeneration
