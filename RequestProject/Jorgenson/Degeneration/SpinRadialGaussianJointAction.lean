module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianTimeContinuity

/-! # Joint strong continuity of the actual contractive Gaussian action -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianEvolution_continuousAt_nonneg {t : ℝ} (ht : 0 ≤ t) (u : RadialL2) :
    ContinuousAt (fun s => radialGaussianEvolution s u) t := by
  rcases eq_or_lt_of_le ht with he | hp
  · subst t
    change Tendsto (fun s => radialGaussianEvolution s u) (𝓝 0) (𝓝 (radialGaussianEvolution 0 u))
    rw [radialGaussianEvolution_zero]
    exact radialGaussianEvolution_initial_all u
  · exact radialGaussianEvolution_continuousAt hp u

theorem radialGaussianEvolution_apply_tendsto {ι : Type*} {l : Filter ι}
    (a : ι → ℝ) (v : ι → RadialL2) (t : ℝ) (u : RadialL2) (ht : 0 ≤ t)
    (ha : Tendsto a l (𝓝 t)) (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun i => radialGaussianEvolution (a i) (v i)) l (𝓝 (radialGaussianEvolution t u)) := by
  have hfix := (radialGaussianEvolution_continuousAt_nonneg ht u).tendsto.comp ha
  have hr : Tendsto (fun i => ‖v i - u‖ + ‖radialGaussianEvolution (a i) u - radialGaussianEvolution t u‖)
      l (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_add] using ((hv.sub_const u).norm).add
      ((hfix.sub_const (radialGaussianEvolution t u)).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hr
  intro i
  calc
    _ ≤ ‖radialGaussianEvolution (a i) (v i) - radialGaussianEvolution (a i) u‖ +
        ‖radialGaussianEvolution (a i) u - radialGaussianEvolution t u‖ := by
      simpa only [dist_eq_norm] using dist_triangle (radialGaussianEvolution (a i) (v i))
        (radialGaussianEvolution (a i) u) (radialGaussianEvolution t u)
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      rw [← map_sub]
      exact radialGaussianEvolution_contracts _ _

end ArithCoh.Jorgenson.Degeneration.Spin
