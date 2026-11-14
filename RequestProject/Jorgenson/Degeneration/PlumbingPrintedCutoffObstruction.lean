module
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric

/-! # A concrete obstruction to overlapping printed cutoff requirements

For the actual full plumbing Parameter family, the fixed coordinate z=1/16 lies
between epsilon/2 and epsilon for epsilon=1/12. The actual hyperbolic model at
that coordinate differs for two admitted parameters. Thus a coefficient cannot
be both parameter-independent and equal to this model throughout that overlap.
This is a concrete source-convention test, not a theorem about every restricted
tail or every possible radius convention.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def cutoffTestParameter₁ : Parameter := ⟨1 / 256, by norm_num, by norm_num⟩
def cutoffTestParameter₂ : Parameter := ⟨1 / 65536, by norm_num, by norm_num⟩

theorem cutoffTestParameter₁_length : cutoffTestParameter₁.logLength = 8 * Real.log 2 := by
  have hn : ‖cutoffTestParameter₁.value‖ = (1 / 256 : ℝ) := by norm_num [cutoffTestParameter₁]
  rw [Parameter.logLength, hn, show (1 / 256 : ℝ) = ((2 : ℝ) ^ 8)⁻¹ by norm_num,
    Real.log_inv, Real.log_pow]
  ring

theorem cutoffTestParameter₂_length : cutoffTestParameter₂.logLength = 16 * Real.log 2 := by
  have hn : ‖cutoffTestParameter₂.value‖ = (1 / 65536 : ℝ) := by norm_num [cutoffTestParameter₂]
  rw [Parameter.logLength, hn, show (1 / 65536 : ℝ) = ((2 : ℝ) ^ 16)⁻¹ by norm_num,
    Real.log_inv, Real.log_pow]
  ring

theorem cutoff_test_log_radius : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
  rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  ring

theorem cutoff_model_first : modelDensity cutoffTestParameter₁ (-4 * Real.log 2) =
    (Real.pi / (8 * Real.log 2)) ^ 2 := by
  unfold modelDensity Collar.lam
  rw [cutoffTestParameter₁_length]
  have ha : -(Real.pi / (8 * Real.log 2)) * (-4 * Real.log 2) = Real.pi / 2 := by
    field_simp [log_two_pos.ne']
    <;> ring
  rw [ha, Real.sin_pi_div_two, div_one]

theorem cutoff_model_second : modelDensity cutoffTestParameter₂ (-4 * Real.log 2) =
    (Real.pi / (8 * Real.log 2)) ^ 2 / 2 := by
  unfold modelDensity Collar.lam
  rw [cutoffTestParameter₂_length]
  have ha : -(Real.pi / (16 * Real.log 2)) * (-4 * Real.log 2) = Real.pi / 4 := by
    field_simp [log_two_pos.ne']
    <;> ring
  rw [ha, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [log_two_pos.ne']
  <;> ring

theorem cutoff_models_ne :
    neckModelDensity cutoffTestParameter₁ (1 / 16 : ℂ) ≠
      neckModelDensity cutoffTestParameter₂ (1 / 16 : ℂ) := by
  have hn : ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) := by norm_num
  unfold neckModelDensity
  rw [hn, cutoff_test_log_radius, cutoff_model_first, cutoff_model_second]
  have hp : 0 < (Real.pi / (8 * Real.log 2)) ^ 2 := sq_pos_of_pos (by positivity)
  intro he
  norm_num at he
  nlinarith

theorem printed_cutoff_overlap_point :
    (1 / 12 : ℝ) / 2 < ‖(1 / 16 : ℂ)‖ ∧ ‖(1 / 16 : ℂ)‖ < 1 / 12 ∧
      (1 / 16 : ℂ) ∈ cutoffTestParameter₁.neck ∧ (1 / 16 : ℂ) ∈ cutoffTestParameter₂.neck := by
  norm_num [Parameter.neck, cutoffTestParameter₁, cutoffTestParameter₂]

/-- The two literal overlap requirements cannot both hold on the actual full family. -/
theorem no_parameter_constant_model_on_printed_overlap :
    ¬ ∃ (density : Parameter → ℝ) (c : ℝ),
      (∀ τ, density τ = c) ∧
      (∀ τ, density τ = neckModelDensity τ (1 / 16 : ℂ)) := by
  rintro ⟨density, c, hfixed, hmodel⟩
  apply cutoff_models_ne
  rw [← hmodel, ← hmodel, hfixed, hfixed]

end ArithCoh.Jorgenson.Degeneration.Plumbing
