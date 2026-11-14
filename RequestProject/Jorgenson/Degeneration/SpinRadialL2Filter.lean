module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Filter dominated convergence in the actual radial L² norm -/
@[expose] public noncomputable section
open MeasureTheory Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- A literal dominated squared-error integral gives convergence of the actual
L² classes. This will control smooth compact cutoffs and their derivatives. -/
theorem radialL2_filter_tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ n, MemLp (f n) 2 (volume : Measure ℝ)) (hg : MemLp g 2 volume)
    (B : ℝ → ℝ) (hB : Integrable B volume)
    (hbound : ∀ᶠ n in l, ∀ᵐ r ∂volume, ‖f n r - g r‖ ^ 2 ≤ B r)
    (hlim : ∀ᵐ r ∂volume, Tendsto (fun n => f n r) l (𝓝 (g r))) :
    Tendsto (fun n => (hf n).toLp (f n)) l (𝓝 (hg.toLp g)) := by
  have hi : Tendsto (fun n => ∫ r : ℝ, ‖f n r - g r‖ ^ 2) l (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ)) B
      (F := fun n r => ‖f n r - g r‖ ^ 2) (f := fun _ : ℝ => (0 : ℝ))
      (Eventually.of_forall fun n => ((hf n).1.sub hg.1).norm.pow 2)
      (hbound.mono fun n hn => hn.mono fun r hr => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f n r - g r‖)] using hr) hB
      (hlim.mono fun r hr => by simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using (hr.sub_const (g r)).norm.pow 2)
    simpa only [integral_zero] using hh
  have hn (n : ι) : ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 = ∫ r : ℝ, ‖f n r - g r‖ ^ 2 := by
    have he : ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 =
        ∫ r : ℝ, ‖((hf n).toLp (f n) - hg.toLp g) r‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [he]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g),
      (hf n).coeFn_toLp, hg.coeFn_toLp] with r h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := hi.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hh] with n hnε
  rw [dist_eq_norm]
  rw [← hn n] at hnε
  nlinarith [norm_nonneg ((hf n).toLp (f n) - hg.toLp g)]

end ArithCoh.Jorgenson.Degeneration.Spin
