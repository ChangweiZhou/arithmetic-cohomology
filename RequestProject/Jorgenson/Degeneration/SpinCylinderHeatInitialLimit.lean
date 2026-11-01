module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatInitialBound

/-! # Strong initial-value convergence on the actual cylinder Hilbert space -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_tendsto_initial (ℓ : ℝ) (hℓ : ℓ ≠ 0) (u : CylinderL2) :
    Tendsto (fun t => cylinderHeatPositiveTime ℓ hℓ t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv⟩ := (cylinderResolvent_denseRange ℓ hℓ).exists_dist_lt u
    (show 0 < ε / 4 by positivity)
  rw [dist_eq_norm] at hv
  let δ := ε / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < δ :=
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with t ht htd
  have ht0 : 0 < t := ht
  have hterr : t * ‖v‖ < ε / 2 := by
    change t < ε / (2 * (‖v‖ + 1)) at htd
    have hm := (lt_div_iff₀ (show 0 < 2 * (‖v‖ + 1) by positivity)).mp htd
    nlinarith [norm_nonneg v]
  let H := cylinderHeatPositiveTime ℓ hℓ t
  let R := cylinderResolvent ℓ hℓ
  have hn : ‖H (u - R v)‖ ≤ ‖u - R v‖ := by
    exact (H.le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (cylinderHeatPositiveTime_norm_le ℓ hℓ ht0.le) (norm_nonneg (u - R v)))
  have hdiff : ‖H u - H (R v)‖ ≤ ‖u - R v‖ := by rwa [map_sub] at hn
  have herr := cylinderHeat_resolvent_error ℓ hℓ ht0 v
  have h1 := dist_triangle (H u) (H (R v)) u
  have h2 := dist_triangle (H (R v)) (R v) u
  simp only [dist_eq_norm] at h1 h2
  have he : ‖R v - u‖ = ‖u - R v‖ := norm_sub_rev _ _
  rw [he] at h2
  rw [dist_eq_norm]
  change ‖H u - u‖ < ε
  change ‖H (R v) - R v‖ ≤ t * ‖v‖ at herr
  change ‖u - R v‖ < ε / 4 at hv
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
