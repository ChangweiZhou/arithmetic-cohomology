module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderCompleteness

/-! # The actual cylinder spin separation unitary -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderModeSynthesis_single (n : ℤ) (f : RadialL2) :
    cylinderModeSynthesis (lp.single 2 n f) = cylinderModeEmbedding n f :=
  cylinderModeFamily_orthogonal.linearIsometry_apply_single f

/-- Density is proved using the literal coefficient integrals on the cylinder. -/
theorem cylinderModeRange_total :
    (⨆ n : ℤ, LinearMap.range (cylinderModeEmbedding n).toLinearMap).topologicalClosure = ⊤ := by
  let K : Submodule ℂ CylinderL2 :=
    ⨆ n : ℤ, LinearMap.range (cylinderModeEmbedding n).toLinearMap
  have ho : Kᗮ = ⊥ := by
    apply le_antisymm
    · intro u hu
      change u = 0
      apply cylinder_eq_zero_of_mode_orthogonal u
      intro n f
      exact (K.mem_orthogonal u).mp hu _
        (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ f))
    · exact bot_le
  change K.topologicalClosure = ⊤
  rw [← K.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]

/-- The complete actual product Hilbert space is the sum of its spin mode subspaces. -/
def cylinderHilbertSum :
    IsHilbertSum ℂ (fun _ : ℤ => RadialL2) cylinderModeEmbedding :=
  IsHilbertSum.mk cylinderModeFamily_orthogonal (by rw [cylinderModeRange_total])

/-- Mode synthesis is a genuine unitary onto the original cylinder L² space. -/
def cylinderSeparationUnitary : lp (fun _ : ℤ => RadialL2) 2 ≃ₗᵢ[ℂ] CylinderL2 :=
  cylinderHilbertSum.linearIsometryEquiv.symm

end ArithCoh.Jorgenson.Degeneration.Spin
