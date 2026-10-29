module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatEquation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSmoothModes
public import RequestProject.Jorgenson.Degeneration.SpinRadialSpinHeatUniqueness

/-! # Actual radial spin-mode heat solutions from the original cylinder evolution -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialModeHeat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  (cylinderModeEmbedding n).toContinuousLinearMap.adjoint.comp
    ((cylinderHeatPositiveTime ℓ hℓ t).comp (cylinderModeEmbedding n).toContinuousLinearMap)

theorem radialModeHeat_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (t : ℝ) (u : RadialL2) :
    radialModeHeat ℓ hℓ n t u = cylinderCoefficientL2 n
      (cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u)) := by
  exact cylinderModeEmbedding_adjoint n _

theorem radialModeHeat_original_graph (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    (radialModeHeat ℓ hℓ n t u, cylinderCoefficientL2 n (closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u),
        cylinderHeat_mem_laplacianDomain ℓ hℓ ht (cylinderModeEmbedding n u)⟩)) ∈
      (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).graph := by
  rw [radialModeHeat_apply]
  exact closedCylinderLaplacian_mode_graph ℓ hℓ
    ⟨cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u),
      cylinderHeat_mem_laplacianDomain ℓ hℓ ht (cylinderModeEmbedding n u)⟩ n

theorem radialModeHeat_mem_originalDomain (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialModeHeat ℓ hℓ n t u ∈ (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain :=
  LinearPMap.mem_domain_of_mem_graph (radialModeHeat_original_graph ℓ hℓ n ht u)

theorem radialModeHeat_original_action (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
      ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩ =
      cylinderCoefficientL2 n (closedCylinderLaplacian ℓ hℓ
        ⟨cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u),
          cylinderHeat_mem_laplacianDomain ℓ hℓ ht (cylinderModeEmbedding n u)⟩) := by
  apply (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).mem_graph_snd_inj
    ((closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).mem_graph
      ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩)
    (radialModeHeat_original_graph ℓ hℓ n ht u)
  rfl

/-- Each actual half-mode is a strong heat solution for its SAME original
spin radial operator, with the domain witness produced from the cylinder graph. -/
theorem radialModeHeat_original_heatEquation (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    HasDerivAt (fun s => radialModeHeat ℓ hℓ n s u)
      (-(closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
        ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩)) t := by
  let A := ((cylinderModeEmbedding n).toContinuousLinearMap.adjoint).restrictScalars ℝ
  have hh := A.hasFDerivAt.comp_hasDerivAt t
    (cylinderHeat_original_heatEquation ℓ hℓ ht (cylinderModeEmbedding n u))
  rw [radialModeHeat_original_action ℓ hℓ n ht u]
  have heA (z : CylinderL2) : A z = cylinderCoefficientL2 n z := cylinderModeEmbedding_adjoint n z
  change HasDerivAt (fun s => radialModeHeat ℓ hℓ n s u)
    (A (-(closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u),
        cylinderHeat_mem_laplacianDomain ℓ hℓ ht (cylinderModeEmbedding n u)⟩))) t at hh
  rw [map_neg] at hh
  simpa only [heA] using hh

theorem radialModeHeat_initial (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (u : RadialL2) :
    Tendsto (fun t => radialModeHeat ℓ hℓ n t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have hh := ((cylinderModeEmbedding n).toContinuousLinearMap.adjoint).continuous.tendsto
    (cylinderModeEmbedding n u) |>.comp
      (cylinderHeat_tendsto_initial ℓ hℓ (cylinderModeEmbedding n u))
  simpa only [Function.comp_apply, cylinderModeEmbedding_adjoint, cylinderCoefficientL2_mode,
    if_pos rfl] using hh

theorem radialModeHeat_solution_unique (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (u : RadialL2)
    (v : ℝ → RadialL2)
    (hdom : ∀ t : ℝ, 0 < t → v t ∈ (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain)
    (hpde : ∀ (t : ℝ) (ht : 0 < t),
      HasDerivAt v (-(closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ ⟨v t, hdom t ht⟩)) t)
    (hinit : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u)) :
    ∀ t : ℝ, 0 < t → v t = radialModeHeat ℓ hℓ n t u := by
  let z : ℝ → RadialL2 := fun t => v t - radialModeHeat ℓ hℓ n t u
  have hzdom (t : ℝ) (ht : 0 < t) : z t ∈ (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain :=
    (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain.sub_mem (hdom t ht)
      (radialModeHeat_mem_originalDomain ℓ hℓ n ht u)
  have hzpde (t : ℝ) (ht : 0 < t) :
      HasDerivAt z (-(closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ ⟨z t, hzdom t ht⟩)) t := by
    have he : closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ ⟨z t, hzdom t ht⟩ =
        closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ ⟨v t, hdom t ht⟩ -
        closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
          ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩ :=
      by
        change closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
          ((⟨v t, hdom t ht⟩ : (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain) -
            ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩) = _
        exact (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).map_sub _ _
    rw [he]
    convert (hpde t ht).sub (radialModeHeat_original_heatEquation ℓ hℓ n ht u) using 1; abel
  have hzinit : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using hinit.sub (radialModeHeat_initial ℓ hℓ n u)
  intro t ht
  exact sub_eq_zero.mp (radialSpinHeat_zero_solution ℓ (frequency n (1 / 2)) hℓ z hzdom hzpde hzinit t ht)

end ArithCoh.Jorgenson.Degeneration.Spin
