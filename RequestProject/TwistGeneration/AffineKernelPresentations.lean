module

public import RequestProject.TwistGeneration.AffineKernels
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

/-- An actual affine kernel has a genuine global presentation obtained from its module kernel. -/
def affineKernelPresentation {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    SheafOfModules.Presentation.{u} (kernel f) :=
  SheafOfModules.Presentation.of_isIso.{u, u, u} (affineKernelIso f).hom
    (presentationTilde _ Set.univ (by simp) _ (Submodule.span_eq _))

/-! The finite affine kernel presentation is re-exported from the narrow core. -/

end ArithCoh.TwistGeneration
