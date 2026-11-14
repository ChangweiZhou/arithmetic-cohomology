module

public import RequestProject.Jorgenson.Degeneration.ComplexAnnulusNeighborhood
public import RequestProject.Jorgenson.Degeneration.AnnularSewingDecomposition

/-! # Regular sewing parts holomorphic through the unit circles

Open-neighborhood holomorphy of the closed neck gives slightly wider contour
radii. The actual contour decomposition there has both regular parts
holomorphic on the closed unit disks, as needed for bounded Cauchy sequences.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.ComplexAnnulus

theorem closedUnitBall_subset_ball {R : ℝ} (hR : 1 < R) :
    Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R := by
  intro z hz
  have hn : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  simpa only [Metric.mem_ball, dist_zero_right] using hn.trans_lt hR

theorem exists_closed_disk_decomposition {τ : ℂ} (hτ : τ ≠ 0) (hsmall : ‖τ‖ < 1)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedAnnulus ‖τ‖ 1 ⊆ U) (hf : DifferentiableOn ℂ f U) :
    ∃ (a b : ℂ → ℂ) (c : ℂ),
      DifferentiableOn ℂ a (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ b (Metric.closedBall 0 1) ∧
      ∀ z ∈ openAnnulus ‖τ‖ 1, f z = c / z + a z - τ / z ^ 2 * b (τ / z) := by
  obtain ⟨ε, hε, hεr, hinc⟩ := exists_expandedAnnulus (norm_pos_iff.mpr hτ) hsmall.le hU hsub
  have hr : 0 < ‖τ‖ - ε := sub_pos.mpr hεr
  have hR : ‖τ‖ - ε < 1 + ε := by linarith
  obtain ⟨a, b, c, ha, hb, heq⟩ := exists_regular_decomposition hr hR (hf.mono hinc) hτ
  have ha' : DifferentiableOn ℂ a (Metric.closedBall 0 1) :=
    ha.mono (closedUnitBall_subset_ball (by linarith))
  have hb' : DifferentiableOn ℂ b (Metric.closedBall 0 1) :=
    hb.mono (closedUnitBall_subset_ball ((one_lt_div hr).mpr (by linarith)))
  refine ⟨a, b, c, ha', hb', ?_⟩
  intro z hz
  obtain ⟨hzlo, hzhi⟩ := mem_openAnnulus.mp hz
  exact heq z (mem_openAnnulus.mpr ⟨by linarith, by linarith⟩)

end ArithCoh.Jorgenson.Degeneration.ComplexAnnulus
