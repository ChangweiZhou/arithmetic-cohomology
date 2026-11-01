module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEvolution

/-! # Actual Gaussian integral operators have the full L² initial value -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianEvolution_test_initial (f : RadialTest) :
    Tendsto (fun t => radialGaussianEvolution t (testL2 f)) (𝓝[>] (0 : ℝ)) (𝓝 (testL2 f)) := by
  let u := testL2 f
  have hp := Complex.continuous_re.tendsto _ |>.comp (radialGaussianEvolution_test_pair_initial f)
  have hself : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  change Tendsto (fun t => (⟪u, radialGaussianEvolution t u⟫_ℂ).re)
    (𝓝[>] (0 : ℝ)) (𝓝 (⟪u, u⟫_ℂ).re) at hp
  rw [hself] at hp
  have hr : Tendsto (fun t => 2 * ‖u‖ ^ 2 - 2 * (⟪u, radialGaussianEvolution t u⟫_ℂ).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => 2 * ‖u‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (2 * ‖u‖ ^ 2)) :=
      tendsto_const_nhds
    simpa only [sub_self] using hc.sub (hp.const_mul 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      2 * ‖u‖ ^ 2 - 2 * (⟪u, radialGaussianEvolution t u⟫_ℂ).re < ε ^ 2 :=
    hr.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [he] with t ht
  have hc := radialGaussianEvolution_contracts t u
  have hc2 := mul_self_le_mul_self (norm_nonneg (radialGaussianEvolution t u)) hc
  have hn := norm_sub_sq (𝕜 := ℂ) u (radialGaussianEvolution t u)
  rw [RCLike.re_eq_complex_re] at hn
  rw [dist_eq_norm, norm_sub_rev]
  change ‖u - radialGaussianEvolution t u‖ < ε
  nlinarith [norm_nonneg (u - radialGaussianEvolution t u)]

/-- Strong initial convergence on the actual complete radial L² space. -/
theorem radialGaussianEvolution_initial (u : RadialL2) :
    Tendsto (fun t => radialGaussianEvolution t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf⟩ := denseRange_testL2.exists_dist_lt u (show 0 < ε / 4 by positivity)
  rw [dist_eq_norm] at hf
  have ht := (Metric.tendsto_nhds.mp (radialGaussianEvolution_test_initial f))
    (ε / 2) (by positivity)
  filter_upwards [ht] with t ht
  let H := radialGaussianEvolution t
  have hc : ‖H u - H (testL2 f)‖ ≤ ‖u - testL2 f‖ := by
    rw [← map_sub]
    exact radialGaussianEvolution_contracts t _
  have h1 := dist_triangle (H u) (H (testL2 f)) u
  have h2 := dist_triangle (H (testL2 f)) (testL2 f) u
  simp only [dist_eq_norm] at h1 h2 ht
  have he : ‖testL2 f - u‖ = ‖u - testL2 f‖ := norm_sub_rev _ _
  rw [he] at h2
  rw [dist_eq_norm]
  change ‖H u - u‖ < ε
  change ‖H (testL2 f) - testL2 f‖ < ε / 2 at ht
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
