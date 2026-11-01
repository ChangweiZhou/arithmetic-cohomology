module

public import RequestProject.Jorgenson.Degeneration.PlumbingNormalizedBackground

/-! # The original global grafted metric with constructed cusp-adapted background

This proves actual pointwise family identities and bounds, not full C∞ family convergence.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

local notation "Ac" => cuspAdaptedBackground B hfirst hsecond A

/-- Fixed coordinate points eventually belong to the actual varying neck, not just the density formula. -/
theorem fixed_point_eventually_neck {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) : ∀ᶠ t in F, z ∈ (τ t).neck := by
  filter_upwards [hτ.eventually_lt_const (norm_pos_iff.mpr hz)] with t ht
  exact ⟨ht, hz1⟩

/-- This is the neck chart coefficient of the actual global grafted metric. -/
theorem cuspAdaptedGraftedMetric_neck_tendsto {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Tendsto (fun t => (graftedMetric B (τ t) hfirst hsecond Ac).weight (Sum.inr ()) z)
      F (𝓝 (graftedCuspDensity ((Ac).weight ⟨B.first, hfirst⟩) z)) :=
  neckDensity_tendsto_graftedCusp τ hτ _ _ hz hz1

theorem cuspAdaptedGraftedMetric_limit_le_cusp {z : ℂ} (hz : z ≠ 0) (hzhalf : ‖z‖ ≤ 1 / 2) :
    graftedCuspDensity ((Ac).weight ⟨B.first, hfirst⟩) z ≤ cuspDensity z :=
  graftedCuspDensity_le_of_transition _
    (cuspAdaptedBackground_first_bound B hfirst hsecond A) hz hzhalf

/-- The one parameter-independent global rescaling preserves the exact pinching length. -/
theorem cuspAdaptedGraftedMetric_core_length (τ : Parameter) :
    graftedCoreLength B τ hfirst hsecond Ac = 2 * Real.pi * (Real.pi / τ.logLength) :=
  graftedCoreLength_exact B τ hfirst hsecond Ac

/-- The fixed exterior weights are literally independent of the varying plumbing parameter. -/
theorem cuspAdaptedGraftedMetric_exterior_fixed (τ₁ τ₂ : Parameter) (i : BaseMetricIndex X) (z : ℂ) :
    (graftedMetric B τ₁ hfirst hsecond Ac).weight (Sum.inl i) z =
      (graftedMetric B τ₂ hfirst hsecond Ac).weight (Sum.inl i) z := rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
