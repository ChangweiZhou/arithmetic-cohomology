module

public import RequestProject.Jorgenson.Degeneration.ComplexAnnulusGeometry
public import Mathlib.Topology.MetricSpace.Thickening

/-! # An open neighborhood of a closed annulus contains a larger annulus

This gives contour radii strictly beyond both neck boundary circles. The
regular disk functions extracted there are consequently holomorphic on
neighborhoods of the closed unit disks.
-/

@[expose] public noncomputable section

open Set Topology Metric

namespace ArithCoh.Jorgenson.Degeneration.ComplexAnnulus

def radialPoint (ρ : ℝ) (z : ℂ) : ℂ := (ρ / ‖z‖) • z

theorem radialPoint_norm {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ≠ 0) :
    ‖radialPoint ρ z‖ = ρ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  simp only [radialPoint, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hρ hp.le)]
  exact div_mul_cancel₀ ρ hp.ne'

theorem radialPoint_dist (ρ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    dist z (radialPoint ρ z) = |ρ - ‖z‖| := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hquot : ρ / ‖z‖ - 1 = (ρ - ‖z‖) / ‖z‖ := by field_simp
  rw [dist_comm, dist_eq_norm]
  change ‖(ρ / ‖z‖) • z - z‖ = _
  calc
    ‖(ρ / ‖z‖) • z - z‖ = ‖(ρ / ‖z‖ - 1) • z‖ := by rw [sub_smul, one_smul]
    _ = |ρ - ‖z‖| := by
      rw [norm_smul, Real.norm_eq_abs, hquot, abs_div, abs_of_pos hp,
        div_mul_cancel₀ _ hp.ne']

theorem closedAnnulus_isCompact (r R : ℝ) : IsCompact (closedAnnulus r R) :=
  (isCompact_closedBall (0 : ℂ) R).diff isOpen_ball

theorem expandedAnnulus_subset_cthickening {r R ε : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (_hε : 0 ≤ ε) (hεr : ε < r) :
    closedAnnulus (r - ε) (R + ε) ⊆ cthickening ε (closedAnnulus r R) := by
  intro z hz
  obtain ⟨hlo, hhi⟩ := mem_closedAnnulus.mp hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hεr) hlo))
  by_cases hlow : ‖z‖ < r
  · apply mem_cthickening_of_dist_le z (radialPoint r z) ε (closedAnnulus r R)
    · exact mem_closedAnnulus.mpr ⟨by rw [radialPoint_norm hr.le hz0],
        by rw [radialPoint_norm hr.le hz0]; exact hrR⟩
    · rw [radialPoint_dist r hz0, abs_of_nonneg (sub_nonneg.mpr hlow.le)]
      linarith
  · by_cases hhigh : R < ‖z‖
    · apply mem_cthickening_of_dist_le z (radialPoint R z) ε (closedAnnulus r R)
      · exact mem_closedAnnulus.mpr ⟨by rw [radialPoint_norm (hr.le.trans hrR) hz0]; exact hrR,
          by rw [radialPoint_norm (hr.le.trans hrR) hz0]⟩
      · rw [radialPoint_dist R hz0, abs_of_nonpos (sub_nonpos.mpr hhigh.le)]
        linarith
    · apply self_subset_cthickening (δ := ε) (closedAnnulus r R)
      exact mem_closedAnnulus.mpr ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩

theorem exists_expandedAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {U : Set ℂ} (hU : IsOpen U) (hsub : closedAnnulus r R ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ closedAnnulus (r - ε) (R + ε) ⊆ U := by
  obtain ⟨δ, hδ, hthick⟩ := (closedAnnulus_isCompact r R).exists_cthickening_subset_open hU hsub
  let ε := min (r / 2) (δ / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos hδ)
  have hεr : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨ε, hε, hεr, ?_⟩
  apply (expandedAnnulus_subset_cthickening hr hrR hε.le hεr).trans
  exact (cthickening_mono (le_trans (min_le_right _ _) (half_le_self hδ.le)) _).trans hthick

end ArithCoh.Jorgenson.Degeneration.ComplexAnnulus
