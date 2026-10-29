module
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeHeat
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatUniqueness

/-! # The original cylinder heat evolution preserves each actual spin half-mode -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialModeHeat_embedding_domain (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    cylinderModeEmbedding n (radialModeHeat ℓ hℓ n t u) ∈ (closedCylinderLaplacian ℓ hℓ).domain :=
  LinearPMap.mem_domain_of_mem_graph (cylinder_mode_insert_graph ℓ hℓ n
    ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩)

theorem radialModeHeat_embedding_action (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    closedCylinderLaplacian ℓ hℓ
      ⟨cylinderModeEmbedding n (radialModeHeat ℓ hℓ n t u), radialModeHeat_embedding_domain ℓ hℓ n ht u⟩ =
      cylinderModeEmbedding n (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
        ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩) := by
  apply (closedCylinderLaplacian ℓ hℓ).mem_graph_snd_inj
    ((closedCylinderLaplacian ℓ hℓ).mem_graph
      ⟨cylinderModeEmbedding n (radialModeHeat ℓ hℓ n t u), radialModeHeat_embedding_domain ℓ hℓ n ht u⟩)
    (cylinder_mode_insert_graph ℓ hℓ n
      ⟨radialModeHeat ℓ hℓ n t u, radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩)
  rfl

theorem cylinderHeat_preserves_spin_mode (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n u) =
      cylinderModeEmbedding n (radialModeHeat ℓ hℓ n t u) := by
  let v : ℝ → CylinderL2 := fun s => cylinderModeEmbedding n (radialModeHeat ℓ hℓ n s u)
  have hpde (s : ℝ) (hs : 0 < s) :
      HasDerivAt v (-(closedCylinderLaplacian ℓ hℓ
        ⟨v s, radialModeHeat_embedding_domain ℓ hℓ n hs u⟩)) s := by
    rw [radialModeHeat_embedding_action ℓ hℓ n hs u]
    let B := (cylinderModeEmbedding n).toContinuousLinearMap.restrictScalars ℝ
    have hh := B.hasFDerivAt.comp_hasDerivAt s (radialModeHeat_original_heatEquation ℓ hℓ n hs u)
    change HasDerivAt v (B (-(closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ
      ⟨radialModeHeat ℓ hℓ n s u, radialModeHeat_mem_originalDomain ℓ hℓ n hs u⟩))) s at hh
    rw [map_neg] at hh
    exact hh
  have hi : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (cylinderModeEmbedding n u)) :=
    (cylinderModeEmbedding n).continuous.tendsto u |>.comp (radialModeHeat_initial ℓ hℓ n u)
  exact (cylinderHeat_solution_unique ℓ hℓ (cylinderModeEmbedding n u) v
    (fun s hs => radialModeHeat_embedding_domain ℓ hℓ n hs u) hpde hi t ht).symm

theorem radialModeHeat_add (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (u : RadialL2) :
    radialModeHeat ℓ hℓ n (s + t) u = radialModeHeat ℓ hℓ n s (radialModeHeat ℓ hℓ n t u) := by
  rw [radialModeHeat_apply, cylinderHeatPositiveTime_add ℓ hℓ hs ht,
    ContinuousLinearMap.mul_apply, cylinderHeat_preserves_spin_mode ℓ hℓ n ht u]
  exact (radialModeHeat_apply ℓ hℓ n s _).symm

theorem radialModeHeat_contracts (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ}
    (ht : 0 < t) (u : RadialL2) : ‖radialModeHeat ℓ hℓ n t u‖ ≤ ‖u‖ := by
  rw [← cylinderModeEmbedding_norm n, ← cylinderHeat_preserves_spin_mode ℓ hℓ n ht u]
  calc
    _ ≤ ‖cylinderHeatPositiveTime ℓ hℓ t‖ * ‖cylinderModeEmbedding n u‖ :=
      (cylinderHeatPositiveTime ℓ hℓ t).le_opNorm _
    _ ≤ ‖u‖ := by
      rw [cylinderModeEmbedding_norm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (cylinderHeatPositiveTime_norm_le ℓ hℓ ht.le) (norm_nonneg u)

end ArithCoh.Jorgenson.Degeneration.Spin
