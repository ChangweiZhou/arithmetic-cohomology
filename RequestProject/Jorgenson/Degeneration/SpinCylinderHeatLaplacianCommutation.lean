module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatEquation

/-! The SAME original cylinder heat commutes with the full native unbounded Laplacian. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_resolvent_commutes (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (u : CylinderL2) :
    cylinderResolvent ℓ hℓ (cylinderHeatPositiveTime ℓ hℓ t u) =
      cylinderHeatPositiveTime ℓ hℓ t (cylinderResolvent ℓ hℓ u) := by
  have h := cfc_commute_cfc (p := IsSelfAdjoint) (fun x : ℝ => x)
    (heatResolventMultiplier t) (cylinderResolvent ℓ hℓ)
  rw [cfc_id' ℝ (cylinderResolvent ℓ hℓ) (cylinderResolvent_isSelfAdjoint ℓ hℓ)] at h
  exact congrArg (fun T : CylinderL2 →L[ℂ] CylinderL2 => T u) h.eq

theorem cylinderHeat_laplacian_commutes (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (v : (closedCylinderLaplacian ℓ hℓ).domain) :
    closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t (v : CylinderL2),cylinderHeat_mem_laplacianDomain ℓ hℓ ht v⟩ =
      cylinderHeatPositiveTime ℓ hℓ t (closedCylinderLaplacian ℓ hℓ v) := by
  obtain ⟨f,hf,hLf⟩ := closedCylinderLaplacian_forcing ℓ hℓ v
  have he : cylinderHeatPositiveTime ℓ hℓ t (v : CylinderL2) =
      cylinderResolvent ℓ hℓ (cylinderHeatPositiveTime ℓ hℓ t f) := by
    rw [← hf]
    exact (cylinderHeat_resolvent_commutes ℓ hℓ t f).symm
  have hL : closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t (v : CylinderL2),cylinderHeat_mem_laplacianDomain ℓ hℓ ht v⟩ =
      cylinderHeatPositiveTime ℓ hℓ t f - cylinderResolvent ℓ hℓ (cylinderHeatPositiveTime ℓ hℓ t f) := by
    convert closedCylinderLaplacian_onResolvent ℓ hℓ (cylinderHeatPositiveTime ℓ hℓ t f) using 1
    exact congrArg (closedCylinderLaplacian ℓ hℓ) (Subtype.ext he)
  rw [hL,hLf,map_sub,cylinderHeat_resolvent_commutes]

end ArithCoh.Jorgenson.Degeneration.Spin
