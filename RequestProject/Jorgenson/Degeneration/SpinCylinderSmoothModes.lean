module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderOperatorIdentification
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianCore

/-! # The genuine cylinder operator on smooth separated spin sections -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

theorem cylinderSeparationUnitary_single (n : ℤ) (f : RadialL2) :
    cylinderSeparationUnitary (lp.single 2 n f) = cylinderModeEmbedding n f :=
  cylinderHilbertSum.linearIsometryEquiv_symm_apply_single f

theorem cylinderCoefficientL2_mode (m n : ℤ) (f : RadialL2) :
    cylinderCoefficientL2 m (cylinderModeEmbedding n f) = if m = n then f else 0 := by
  rw [← cylinderSeparationUnitary_symm_apply, ← cylinderSeparationUnitary_single,
    LinearIsometryEquiv.symm_apply_apply]
  by_cases h : m = n
  · subst m
    simp
  · simp [lp.single_apply, h]

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

/-- Every genuine radial operator graph inserts into the full cylinder graph. -/
theorem cylinder_mode_insert_graph (n : ℤ)
    (f : (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain) :
    (cylinderModeEmbedding n (f : RadialL2),
      cylinderModeEmbedding n (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ f)) ∈
      (closedCylinderLaplacian ℓ hℓ).graph := by
  apply cylinder_mode_graph_implies_graph
  intro m
  rw [cylinderCoefficientL2_mode, cylinderCoefficientL2_mode]
  split_ifs with h
  · subst m
    exact LinearPMap.mem_graph _ f
  · exact (closedRadialLaplacian ℓ (frequency m (1 / 2)) hℓ).graph.zero_mem

/-- Actual compact smooth separated spin coefficients belong to the cylinder domain. -/
theorem cylinder_smooth_mode_graph (n : ℤ) (f : RadialTest) :
    (cylinderModeEmbedding n (testL2 f),
      cylinderModeEmbedding n
        (testL2 (testAdjoint ℓ (frequency n (1 / 2)) hℓ
          (testFactor ℓ (frequency n (1 / 2)) hℓ f)))) ∈
      (closedCylinderLaplacian ℓ hℓ).graph := by
  have h := cylinder_mode_insert_graph ℓ hℓ n
    ⟨testL2 f, testL2_mem_laplacianDomain ℓ (frequency n (1 / 2)) hℓ f⟩
  rwa [closedRadialLaplacian_onTest] at h

end ArithCoh.Jorgenson.Degeneration.Spin
