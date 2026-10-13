module

public import RequestProject.TwistGeneration.AffineKernels
public import RequestProject.TwistGeneration.AffineKernelPresentationCore
public import RequestProject.TwistGeneration.FiniteAffineKernelPresentationCore

/-! Chosen actual presentations of affine kernels, finite over a Noetherian base. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace ArithCoh.TwistGeneration
variable {R : CommRingCat.{u}}
local instance : HasWeakSheafify (_root_.Opens.grothendieckTopology (Spec R))
    AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

/-! The finite affine kernel presentation is re-exported from the narrow core. -/

end ArithCoh.TwistGeneration
