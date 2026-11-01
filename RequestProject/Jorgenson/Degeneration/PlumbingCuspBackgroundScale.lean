module

public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedCuspLimit

/-! # A genuine background metric can be scaled below the cusp on the fixed graft annulus -/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

theorem cuspDensity_continuousOn {K : Set ℂ}
    (hK : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) : ContinuousOn cuspDensity K := by
  have hn : ContinuousOn (fun z : ℂ => ‖z‖) K := continuous_norm.continuousOn
  have hl := hn.log (fun z hz => norm_ne_zero_iff.mpr (hK z hz).1)
  exact continuousOn_const.div ((hn.pow 2).mul (hl.pow 2)) (fun z hz =>
    mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (hK z hz).1))
      (pow_ne_zero _ (Real.log_neg (norm_pos_iff.mpr (hK z hz).1) (hK z hz).2).ne))

/-- Compactness constructs the scale; the cusp domination is not supplied as a premise. -/
theorem exists_background_scale_on_compact (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (A : ℂ → ℝ) (hA : ContinuousOn A K) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c * A z ≤ cuspDensity z := by
  have hC := cuspDensity_continuousOn hinside
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hA.div hC (fun z hz =>
    (cuspDensity_pos (hinside z hz).1 (hinside z hz).2).ne'))
  have hD : 0 < max M 0 + 1 := by positivity
  refine ⟨1 / (max M 0 + 1), one_div_pos.mpr hD, ?_⟩
  intro z hz
  have hp := cuspDensity_pos (hinside z hz).1 (hinside z hz).2
  have ha : A z ≤ M * cuspDensity z := (div_le_iff₀ hp).mp (hM ⟨z, hz, rfl⟩)
  have hMd : M ≤ max M 0 + 1 := by linarith [le_max_left M 0]
  calc
    _ = A z / (max M 0 + 1) := by ring
    _ ≤ cuspDensity z := (div_le_iff₀ hD).mpr (by
      simpa only [mul_comm] using ha.trans (mul_le_mul_of_nonneg_right hMd hp.le))

def graftTransitionAnnulus : Set ℂ := {z | (1 / 4 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 2}

theorem graftTransitionAnnulus_isCompact : IsCompact graftTransitionAnnulus := by
  apply (isCompact_closedBall (0 : ℂ) (1 / 2 : ℝ)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2

/-- A single positive rescaling of any actual continuous background coefficient suffices. -/
theorem exists_background_scale_transition (A : ℂ → ℝ)
    (hA : ContinuousOn A (Metric.ball 0 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ graftTransitionAnnulus, c * A z ≤ cuspDensity z := by
  have hi : ∀ z ∈ graftTransitionAnnulus, z ≠ 0 ∧ ‖z‖ < 1 := by
    intro z hz
    constructor
    · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1)
    · linarith [hz.2]
  exact exists_background_scale_on_compact _ graftTransitionAnnulus_isCompact hi A
    (hA.mono (fun z hz => by simpa only [Metric.mem_ball, dist_zero_right] using (hi z hz).2))

theorem graftedCuspDensity_le_of_transition (A : ℂ → ℝ)
    (hA : ∀ z ∈ graftTransitionAnnulus, A z ≤ cuspDensity z)
    {z : ℂ} (hz : z ≠ 0) (hzhalf : ‖z‖ ≤ 1 / 2) :
    graftedCuspDensity A z ≤ cuspDensity z := by
  by_cases hquarter : (1 / 4 : ℝ) ≤ ‖z‖
  · exact graftedCuspDensity_le_cusp A (hA z ⟨hquarter, hzhalf⟩)
  · have hlog := Real.log_le_log (norm_pos_iff.mpr hz) (le_of_lt (lt_of_not_ge hquarter))
    have hq : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
        Real.log_inv, Real.log_pow]
      ring
    rw [hq] at hlog
    simp only [graftedCuspDensity, endCutoff_zero hlog, sub_zero, one_mul, zero_mul, add_zero]
    exact le_rfl

/-- A single global rescaling can satisfy both fixed branch transition bounds. -/
theorem exists_background_scale_pair (A₁ A₂ : ℂ → ℝ)
    (hA₁ : ContinuousOn A₁ (Metric.ball 0 1))
    (hA₂ : ContinuousOn A₂ (Metric.ball 0 1))
    (hp₁ : ∀ z ∈ graftTransitionAnnulus, 0 ≤ A₁ z)
    (hp₂ : ∀ z ∈ graftTransitionAnnulus, 0 ≤ A₂ z) :
    ∃ c : ℝ, 0 < c ∧
      (∀ z ∈ graftTransitionAnnulus, c * A₁ z ≤ cuspDensity z) ∧
      (∀ z ∈ graftTransitionAnnulus, c * A₂ z ≤ cuspDensity z) := by
  obtain ⟨c₁, hc₁, hb₁⟩ := exists_background_scale_transition A₁ hA₁
  obtain ⟨c₂, hc₂, hb₂⟩ := exists_background_scale_transition A₂ hA₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_, ?_⟩
  · intro z hz
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hp₁ z hz)).trans (hb₁ z hz)
  · intro z hz
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp₂ z hz)).trans (hb₂ z hz)

end ArithCoh.Jorgenson.Degeneration.Plumbing
