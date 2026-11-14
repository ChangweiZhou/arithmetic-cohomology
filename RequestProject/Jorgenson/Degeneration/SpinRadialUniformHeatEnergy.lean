module
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformFormBound
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeHeatInvariance
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatSmoothing

/-! # Original spin heat radial derivative energy, uniform in length and mode -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialModeHeat_laplacian_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ‖closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
      ⟨radialModeHeat ℓ hℓ n t u,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩‖ ≤
      (Real.exp (-1) / t) * ‖u‖ := by
  have hh := cylinderHeat_laplacian_norm_le ℓ hℓ ht (cylinderModeEmbedding n u)
  have he : closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u),
        cylinderHeat_mem_laplacianDomain ℓ hℓ ht (cylinderModeEmbedding n u)⟩ =
      cylinderModeEmbedding n (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
        ⟨radialModeHeat ℓ hℓ n t u,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩) := by
    calc
      _ = closedCylinderLaplacian ℓ hℓ
        ⟨cylinderModeEmbedding n (radialModeHeat ℓ hℓ n t u),
          radialModeHeat_embedding_domain ℓ hℓ n ht u⟩ :=
        congrArg (closedCylinderLaplacian ℓ hℓ)
          (Subtype.ext (cylinderHeat_preserves_spin_mode ℓ hℓ n ht u))
      _ = _ := radialModeHeat_embedding_action ℓ hℓ n ht u
  rw [he,cylinderModeEmbedding_norm,cylinderModeEmbedding_norm] at hh
  exact hh

theorem radialModeHeat_energy_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    (⟪closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
      ⟨radialModeHeat ℓ hℓ n t u,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩,
      radialModeHeat ℓ hℓ n t u⟫_ℂ).re ≤ (Real.exp (-1) / t) * ‖u‖ ^ 2 := by
  let g := radialModeHeat ℓ hℓ n t u
  let Lg := closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
    ⟨g,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩
  have hh : (⟪Lg,g⟫_ℂ).re ≤ ‖Lg‖ * ‖g‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  calc
    _ ≤ ‖Lg‖ * ‖g‖ := hh
    _ ≤ ((Real.exp (-1) / t) * ‖u‖) * ‖u‖ :=
      mul_le_mul (radialModeHeat_laplacian_norm_le ℓ hℓ n ht u)
        (radialModeHeat_contracts ℓ hℓ n ht u) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Actual free first-factor domain and derivative energy, with a constant
independent of both angular half-mode n and shrinking cylinder length ℓ. -/
theorem radialModeHeat_free_derivative_energy (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ∃ hd : radialModeHeat ℓ hℓ n t u ∈ (closedFactor ℓ 0 hℓ).domain,
      ‖closedFactor ℓ 0 hℓ ⟨radialModeHeat ℓ hℓ n t u,hd⟩‖ ^ 2 ≤
        (Real.exp (-1) / t + (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  let g := radialModeHeat ℓ hℓ n t u
  have hg := radialModeHeat_mem_originalDomain ℓ hℓ n ht u
  let gf : (closedRadialLaplacian ℓ 0 hℓ).domain :=
    ⟨g,(spinLaplacian_domain_iff_free ℓ (frequency n (1 / 2)) hℓ _).mp hg⟩
  obtain ⟨hd,he⟩ := closedRadialLaplacian_energy ℓ 0 hℓ gf
  refine ⟨hd,?_⟩
  have hf := spinLaplacian_free_energy_le ℓ (frequency n (1 / 2)) hℓ ⟨g,hg⟩
  have hs := radialModeHeat_energy_le ℓ hℓ n ht u
  have hn := sq_le_sq₀ (norm_nonneg g) (norm_nonneg u) |>.mpr
    (radialModeHeat_contracts ℓ hℓ n ht u)
  change (⟪closedRadialLaplacian ℓ 0 hℓ gf,g⟫_ℂ).re = _ at he
  rw [← he]
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
