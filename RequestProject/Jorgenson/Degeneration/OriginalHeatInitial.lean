module
public import RequestProject.Jorgenson.Degeneration.OriginalResolventHeat
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration
open Spin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (R : E →L[ℂ] E) (hsa : IsSelfAdjoint R) (hpos : R.IsPositive)
  (hbound : ‖R‖ ≤ 1) (hdense : DenseRange R)
include hsa hpos hbound
theorem originalHeat_resolvent_error_norm 
    {t : ℝ} (ht : 0 < t) :
    ‖(originalResolventHeat R t - 1) * R‖ ≤ t := by
  have hf := (heatResolventMultiplier_contDiff ht).continuous
  have he : cfc (p := IsSelfAdjoint)
      (fun x => (heatResolventMultiplier t x - 1) * x) R =
        (originalResolventHeat R t - 1) * R := by
    rw [cfc_mul (p := IsSelfAdjoint) (fun x : ℝ => heatResolventMultiplier t x - 1)
      (fun x : ℝ => x) R (hf.sub continuous_const).continuousOn continuous_id.continuousOn,
      cfc_sub (p := IsSelfAdjoint) (heatResolventMultiplier t) (fun _ : ℝ => 1) R
        hf.continuousOn continuous_const.continuousOn,
      cfc_const_one (p := IsSelfAdjoint) ℝ R hsa, cfc_id' ℝ R hsa]
    rfl
  rw [← he]
  apply norm_cfc_le ht.le
  intro x hx
  have hb := originalResolvent_spectrum_bounds R hpos hbound hx
  have hf1 := heatResolventMultiplier_bounds ht.le hb.1 hb.2
  have hw := heatResolventMultiplier_weighted_error ht.le hb.1 hb.2
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hf1.2) hb.1)]
  nlinarith [hw.2]

theorem originalHeat_resolvent_error 
    {t : ℝ} (ht : 0 < t) (u : E) :
    ‖originalResolventHeat R t (R u) - R u‖ ≤
      t * ‖u‖ := by
  change ‖((originalResolventHeat R t - 1) * R) u‖ ≤ t * ‖u‖
  exact ((originalResolventHeat R t - 1) * R).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right (originalHeat_resolvent_error_norm R hsa hpos hbound ht) (norm_nonneg u))

include hdense in
theorem originalHeat_tendsto_initial (u : E) :
    Tendsto (fun t => originalResolventHeat R t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv⟩ := (hdense).exists_dist_lt u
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
  let H := originalResolventHeat R t
  have hn : ‖H (u - R v)‖ ≤ ‖u - R v‖ := by
    exact (H.le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (originalResolventHeat_norm_le R hpos hbound ht0.le) (norm_nonneg (u - R v)))
  have hdiff : ‖H u - H (R v)‖ ≤ ‖u - R v‖ := by rwa [map_sub] at hn
  have herr := originalHeat_resolvent_error R hsa hpos hbound ht0 v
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

end ArithCoh.Jorgenson.Degeneration
