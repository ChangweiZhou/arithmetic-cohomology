module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatEquation

/-! Joint strong initial limit for the SAME original contractive cylinder heat. -/
@[expose] public noncomputable section
open Filter Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_apply_initial_tendsto (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (v : ι → CylinderL2) (u : CylinderL2)
    (ha : Tendsto a l (𝓝[>] (0 : ℝ))) (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun i => cylinderHeatPositiveTime ℓ hℓ (a i) (v i)) l (𝓝 u) := by
  have hfix := (cylinderHeat_tendsto_initial ℓ hℓ u).comp ha
  have hr : Tendsto (fun i => ‖v i - u‖ + ‖cylinderHeatPositiveTime ℓ hℓ (a i) u - u‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_add] using ((hv.sub_const u).norm).add ((hfix.sub_const u).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hr
  filter_upwards [ha.eventually eventually_mem_nhdsWithin] with i hi
  have hp : 0 < a i := hi
  calc
    _ ≤ ‖cylinderHeatPositiveTime ℓ hℓ (a i) (v i) - cylinderHeatPositiveTime ℓ hℓ (a i) u‖ +
        ‖cylinderHeatPositiveTime ℓ hℓ (a i) u - u‖ := by
      simpa only [dist_eq_norm] using dist_triangle (cylinderHeatPositiveTime ℓ hℓ (a i) (v i))
        (cylinderHeatPositiveTime ℓ hℓ (a i) u) u
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      rw [← map_sub]
      exact ((cylinderHeatPositiveTime ℓ hℓ (a i)).le_opNorm _).trans
        (by
          have hbn := mul_le_mul_of_nonneg_right (cylinderHeatPositiveTime_norm_le ℓ hℓ hp.le)
            (norm_nonneg (v i - u))
          simpa only [one_mul] using hbn)

end ArithCoh.Jorgenson.Degeneration.Spin
