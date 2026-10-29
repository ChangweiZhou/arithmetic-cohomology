module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianOperatorSemigroup

/-! # Strong continuity of the actual Gaussian integral semigroup -/
@[expose] public noncomputable section
open MeasureTheory Filter Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianEvolution_zero (u : RadialL2) : radialGaussianEvolution 0 u = u := by
  simp [radialGaussianEvolution]

theorem radialGaussianEvolution_initial_all (u : RadialL2) :
    Tendsto (fun t => radialGaussianEvolution t u) (𝓝 (0 : ℝ)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (Metric.tendsto_nhds.mp (radialGaussianEvolution_initial u)) ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hh
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  by_cases hp : 0 < t
  · exact hd ⟨ht, hp⟩
  · simp only [radialGaussianEvolution, dif_neg hp, ContinuousLinearMap.one_apply, dist_self]
    exact hε

theorem radialGaussianOperator_time_difference_le {t s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (u : RadialL2) :
    ‖radialGaussianOperator t (hs.trans_le hst) u - radialGaussianOperator s hs u‖ ≤
      ‖radialGaussianEvolution (t - s) u - u‖ := by
  by_cases he : t = s
  · subst t
    rw [sub_self, sub_self, radialGaussianEvolution_zero, sub_self]
  have hp : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst (Ne.symm he))
  have hc := radialGaussianOperator_comp hs hp u
  have hc' : radialGaussianOperator s hs (radialGaussianOperator (t - s) hp u) =
      radialGaussianOperator t (hs.trans_le hst) u := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hc
  rw [← hc', radialGaussianEvolution_positive hp, ← map_sub]
  exact ((radialGaussianOperator s hs).le_opNorm _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (radialGaussianOperator_norm_le s hs) (norm_nonneg _))

theorem radialGaussianEvolution_time_difference_le {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (u : RadialL2) :
    ‖radialGaussianEvolution t u - radialGaussianEvolution s u‖ ≤
      ‖radialGaussianEvolution |t - s| u - u‖ := by
  rw [radialGaussianEvolution_positive ht, radialGaussianEvolution_positive hs]
  by_cases hst : s ≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact radialGaussianOperator_time_difference_le hs hst u
  · rw [norm_sub_rev, abs_of_neg (sub_neg.mpr (lt_of_not_ge hst)), neg_sub]
    exact radialGaussianOperator_time_difference_le ht (le_of_not_ge hst) u

theorem radialGaussianEvolution_continuousAt {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ContinuousAt (fun s => radialGaussianEvolution s u) t := by
  have hh : Tendsto (fun s => radialGaussianEvolution |s - t| u - u) (𝓝 t) (𝓝 0) := by
    have ha : Tendsto (fun s : ℝ => |s - t|) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (show Continuous (fun s : ℝ => |s - t|) by fun_prop).tendsto t
    simpa only [sub_self] using ((radialGaussianEvolution_initial_all u).comp ha).sub_const u
  change Tendsto (fun s => radialGaussianEvolution s u) (𝓝 t) (𝓝 (radialGaussianEvolution t u))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hh.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε)),
    lt_mem_nhds ht] with s hs hp
  rw [dist_eq_norm]
  exact (radialGaussianEvolution_time_difference_le hp ht u).trans_lt hs

end ArithCoh.Jorgenson.Degeneration.Spin
