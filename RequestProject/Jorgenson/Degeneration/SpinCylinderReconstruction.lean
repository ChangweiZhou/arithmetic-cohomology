module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparation

/-! # Literal Fourier reconstruction on the spin cylinder -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- The unitary inverse components are the actual angular integrals, not abstract labels. -/
theorem cylinderSeparationUnitary_symm_apply (u : CylinderL2) (n : ℤ) :
    cylinderSeparationUnitary.symm u n = cylinderCoefficientL2 n u := by
  apply ext_inner_left ℂ
  intro f
  calc
    _ = ⟪lp.single 2 n f, cylinderSeparationUnitary.symm u⟫_ℂ :=
      (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℤ => RadialL2) n f
        (cylinderSeparationUnitary.symm u)).symm
    _ = ⟪cylinderSeparationUnitary (lp.single 2 n f), u⟫_ℂ := by
      rw [← cylinderSeparationUnitary.inner_map_map]
      rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪cylinderModeEmbedding n f, u⟫_ℂ := by
      rw [cylinderSeparationUnitary,
        IsHilbertSum.linearIsometryEquiv_symm_apply_single]
    _ = _ := cylinderCoefficient_pairing n f u

/-- Convergence in the actual cylinder L² norm of the literal separated Fourier series. -/
theorem cylinder_fourier_hasSum (u : CylinderL2) :
    HasSum (fun n => cylinderModeEmbedding n (cylinderCoefficientL2 n u)) u := by
  have h := cylinderHilbertSum.hasSum_linearIsometryEquiv_symm
    (cylinderSeparationUnitary.symm u)
  change HasSum (fun n => cylinderModeEmbedding n (cylinderSeparationUnitary.symm u n))
    (cylinderSeparationUnitary (cylinderSeparationUnitary.symm u)) at h
  simpa only [cylinderSeparationUnitary_symm_apply,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- The literal coefficients reconstruct the original section in cylinder L². -/
theorem cylinder_fourier_reconstruction (u : CylinderL2) :
    (∑' n, cylinderModeEmbedding n (cylinderCoefficientL2 n u)) = u :=
  (cylinder_fourier_hasSum u).tsum_eq

end ArithCoh.Jorgenson.Degeneration.Spin
