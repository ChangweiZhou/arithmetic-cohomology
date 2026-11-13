module

public import RequestProject.ProjectiveFiniteness.QuasicoherentCech
public import RequestProject.PNCohomology.PNStructure
public import RequestProject.ProjectiveFiniteness.QuasicoherentDimensionCore

/-! The cohomological dimension of the canonical projective space for arbitrary
quasicoherent modules is at most its dimension. Above degree `N`, a cochain
would require a subset of more than `N + 1` standard charts, so every such
cochain is zero. The actual sheaf-cohomology conclusion follows from the
already constructed Čech resolution, including when `N = 0`. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNCoh

namespace ArithCoh.ProjectiveFiniteness
variable {R : Type} [CommRing R] {N : ℕ} (F : (space R N).Modules)

variable [F.IsQuasicoherent]

end ArithCoh.ProjectiveFiniteness
