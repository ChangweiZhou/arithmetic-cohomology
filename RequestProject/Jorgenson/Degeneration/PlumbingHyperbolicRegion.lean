module
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic

/-! # Exact fixed hyperbolic and exterior cutoff regions of the actual family -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def hyperbolicNeckRegion (τ : Parameter) : Set ℂ :=
  {z | z ∈ τ.neck ∧ ‖z‖ ≤ 1 / 4 ∧ ‖neckSwap τ z‖ ≤ 1 / 4}

theorem neckDensity_hyperbolicRegion (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    {z : ℂ} (hz : z ∈ hyperbolicNeckRegion τ) :
    neckDensity τ A₁ A₂ z = neckModelDensity τ z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1.1)
  have hw := neckSwap_mem τ hz.1
  have hw0 : neckSwap τ z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hw.1)
  have h1 := endCutoff_log_zero (norm_pos_iff.mpr hz0) hz.2.1
  have h2 := endCutoff_log_zero (norm_pos_iff.mpr hw0) hz.2.2
  simp only [neckDensity, h1, h2, sub_zero, one_mul, zero_mul, add_zero]

theorem corePoint_mem_hyperbolicRegion (τ : Parameter) (t : ℝ) :
    corePoint τ t ∈ hyperbolicNeckRegion τ := by
  refine ⟨corePoint_mem τ t, ?_, ?_⟩
  · simpa only [corePoint_norm] using τ.coreRadius_lt_quarter.le
  · simpa only [corePoint_swap_norm] using τ.coreRadius_lt_quarter.le

end ArithCoh.Jorgenson.Degeneration.Plumbing
