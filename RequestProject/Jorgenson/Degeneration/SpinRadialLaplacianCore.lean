module

public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianIdentification

/-! # The self-adjoint radial spin Laplacian on its geometric smooth core

Original compact smooth functions belong to the actual self-adjoint domain.
Its action is the proved signed-potential differential expression, and its
Hermitian form is the actual first-order spin factor pairing.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "L" => closedRadialLaplacian ℓ k hℓ
local notation "T" => closedFactor ℓ k hℓ

theorem testL2_mem_laplacianDomain (f : RadialTest) : testL2 f ∈ (L).domain := by
  obtain ⟨hd, _⟩ := closedFactor_square_onTest ℓ k hℓ f
  exact (factor_composite_mem_laplacianDomain ℓ k hℓ
    ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩ hd).choose

/-- Exact action of the self-adjoint operator on the original smooth core. -/
theorem closedRadialLaplacian_onTest (f : RadialTest) :
    L ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩ =
      testL2 (testAdjoint ℓ k hℓ (testFactor ℓ k hℓ f)) := by
  obtain ⟨hd, he⟩ := closedFactor_square_onTest ℓ k hℓ f
  obtain ⟨hu, hval⟩ := factor_composite_mem_laplacianDomain ℓ k hℓ
    ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩ hd
  exact hval.trans he

/-- Hermitian energy form on original tests, with all actual domains proved. -/
theorem closedRadialLaplacian_core_pair (f g : RadialTest) :
    ⟪L ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩, testL2 g⟫_ℂ =
      ⟪testL2 (testFactor ℓ k hℓ f), testL2 (testFactor ℓ k hℓ g)⟫_ℂ := by
  obtain ⟨hu, hd, he⟩ := closedRadialLaplacian_factorization ℓ k hℓ
    ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩
  have ha := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ)
    ⟨T ⟨testL2 f, hu⟩, hd⟩ ⟨testL2 g, testL2_mem_closedFactorDomain ℓ k hℓ g⟩
  rw [he] at ha
  change ⟪L ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩, testL2 g⟫_ℂ =
    ⟪T ⟨testL2 f, hu⟩, T ⟨testL2 g, testL2_mem_closedFactorDomain ℓ k hℓ g⟩⟫_ℂ at ha
  rw [closedFactor_onTest, closedFactor_onTest] at ha
  exact ha

/-- The positive quadratic form agrees with the literal original spin factor norm. -/
theorem closedRadialLaplacian_core_energy (f : RadialTest) :
    (⟪L ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩, testL2 f⟫_ℂ).re =
      ‖testL2 (testFactor ℓ k hℓ f)‖ ^ 2 := by
  rw [closedRadialLaplacian_core_pair]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

end ArithCoh.Jorgenson.Degeneration.Spin
