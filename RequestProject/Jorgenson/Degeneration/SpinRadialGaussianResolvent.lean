module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianHeatUniqueness

/-! # The actual Gaussian evolution commutes with the original free resolvent -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem weakResolvent_on_laplacian (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (v : (closedRadialLaplacian ℓ k hℓ).domain) :
    weakResolvent ℓ k hℓ (closedRadialLaplacian ℓ k hℓ v) =
      (v : RadialL2) - weakResolvent ℓ k hℓ (v : RadialL2) := by
  obtain ⟨f, hf, hLf⟩ := closedRadialLaplacian_forcing ℓ k hℓ v
  rw [hLf, map_sub, hf]

theorem radialGaussianEvolution_resolvent_commutes (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    weakResolvent ℓ 0 hℓ (radialGaussianEvolution t u) =
      radialGaussianEvolution t (weakResolvent ℓ 0 hℓ u) := by
  let R := weakResolvent ℓ 0 hℓ
  let v : ℝ → RadialL2 := fun s => R (radialGaussianEvolution s u)
  have hd (s : ℝ) (_hs : 0 < s) : v s ∈ (closedRadialLaplacian ℓ 0 hℓ).domain :=
    resolvent_mem_laplacianDomain ℓ 0 hℓ _
  have hpde (s : ℝ) (hs : 0 < s) :
      HasDerivAt v (-(closedRadialLaplacian ℓ 0 hℓ ⟨v s, hd s hs⟩)) s := by
    let A := R.restrictScalars ℝ
    have hh := A.hasFDerivAt.comp_hasDerivAt s (radialGaussianEvolution_original_heatEquation ℓ hℓ hs u)
    change HasDerivAt v
      (R (-(closedRadialLaplacian ℓ 0 hℓ
        ⟨radialGaussianEvolution s u, radialGaussianEvolution_mem_originalDomain ℓ hℓ hs u⟩))) s at hh
    rw [map_neg, weakResolvent_on_laplacian] at hh
    have he : closedRadialLaplacian ℓ 0 hℓ ⟨v s, hd s hs⟩ =
        radialGaussianEvolution s u - R (radialGaussianEvolution s u) :=
      closedRadialLaplacian_onResolvent ℓ 0 hℓ _
    rw [he]
    exact hh
  have hi : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (R u)) :=
    R.continuous.tendsto u |>.comp (radialGaussianEvolution_initial u)
  exact radialGaussianHeat_solution_unique ℓ hℓ (R u) v hd hpde hi t ht

/-- The actual Gaussian preserves and commutes with the SAME full original free
Laplacian domain, rather than merely agreeing on compact tests. -/
theorem radialGaussianEvolution_laplacian_commutes (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (v : (closedRadialLaplacian ℓ 0 hℓ).domain) :
    closedRadialLaplacian ℓ 0 hℓ
      ⟨radialGaussianEvolution t (v : RadialL2), radialGaussianEvolution_mem_originalDomain ℓ hℓ ht v⟩ =
      radialGaussianEvolution t (closedRadialLaplacian ℓ 0 hℓ v) := by
  obtain ⟨f, hf, hLf⟩ := closedRadialLaplacian_forcing ℓ 0 hℓ v
  have he : radialGaussianEvolution t (v : RadialL2) =
      weakResolvent ℓ 0 hℓ (radialGaussianEvolution t f) := by
    rw [← hf]
    exact (radialGaussianEvolution_resolvent_commutes ℓ hℓ ht f).symm
  have hL : closedRadialLaplacian ℓ 0 hℓ
      ⟨radialGaussianEvolution t (v : RadialL2), radialGaussianEvolution_mem_originalDomain ℓ hℓ ht v⟩ =
      radialGaussianEvolution t f - weakResolvent ℓ 0 hℓ (radialGaussianEvolution t f) := by
    convert closedRadialLaplacian_onResolvent ℓ 0 hℓ (radialGaussianEvolution t f) using 1
    exact congrArg (closedRadialLaplacian ℓ 0 hℓ) (Subtype.ext he)
  rw [hL, hLf, map_sub, radialGaussianEvolution_resolvent_commutes ℓ hℓ ht f]

end ArithCoh.Jorgenson.Degeneration.Spin
