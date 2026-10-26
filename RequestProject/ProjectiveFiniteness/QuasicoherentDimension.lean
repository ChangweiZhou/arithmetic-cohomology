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

/-- Actual higher cohomology of an arbitrary quasicoherent module on `ℙᴺ_R`
vanishes for `q > N`. -/
theorem projective_Hq_subsingleton_gt_dim {q : ℕ} (hq : N < q) :
    Subsingleton ((modAb F).H' q ⊤) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact projective_Hsucc_subsingleton_of_exactAt F m (projective_cech_exactAt_gt_dim F hq)

end ArithCoh.ProjectiveFiniteness
