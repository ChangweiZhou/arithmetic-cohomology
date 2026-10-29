module
public import RequestProject.Jorgenson.Degeneration.SpinRadialBoundedMultiplier
public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum

/-! # Exact receiving-region localization for actual radial L2 multiplication -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (φ : BoundedContinuousFunction ℝ ℂ)

theorem radialBoundedMultiplier_norm_sq_integral (u : RadialL2) :
    ‖radialBoundedMultiplier φ u‖ ^ 2 = ∫ r, ‖φ r * u r‖ ^ 2 := by
  rw [ArithCoh.Archimedean.complexL2_norm_sq_integral]
  exact integral_congr_ae ((radialBoundedMultiplier_ae φ u).mono fun r hr => by dsimp only; rw [hr])

theorem radialBoundedMultiplier_norm_sq_on_support {D : Set ℝ} (hD : MeasurableSet D)
    (hφD : ∀ r ∉ D, φ r = 0) (u : RadialL2) :
    ‖radialBoundedMultiplier φ u‖ ^ 2 = ∫ r in D, ‖φ r * u r‖ ^ 2 := by
  rw [radialBoundedMultiplier_norm_sq_integral,← integral_indicator hD]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    by_cases hr : r ∈ D
    · rw [indicator_of_mem hr]
    · simp only [indicator_of_notMem hr,hφD r hr,zero_mul,norm_zero,
        zero_pow (by decide : 2 ≠ 0)]

theorem radialBoundedMultiplier_output_norm_sq_on_support {D : Set ℝ} (hD : MeasurableSet D)
    (hφD : ∀ r ∉ D, φ r = 0) (u : RadialL2) :
    ‖radialBoundedMultiplier φ u‖ ^ 2 =
      ∫ r in D, ‖radialBoundedMultiplier φ u r‖ ^ 2 := by
  rw [radialBoundedMultiplier_norm_sq_on_support φ hD hφD u]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (radialBoundedMultiplier_ae φ u)] with r hr
  rw [hr]

/-- A literal localized multiplier bound on the actual original input, with no
finite-volume assumption on the full source line or the receiving set. -/
theorem radialBoundedMultiplier_norm_sq_local_le {D : Set ℝ} (hD : MeasurableSet D)
    (hφD : ∀ r ∉ D, φ r = 0) {B : ℝ} (hB : 0 ≤ B)
    (hφB : ∀ r, ‖φ r‖ ≤ B) (u : RadialL2) :
    ‖radialBoundedMultiplier φ u‖ ^ 2 ≤ B ^ 2 * (∫ r in D, ‖u r‖ ^ 2) := by
  have hp : Integrable (fun r => ‖φ r * u r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm
      (φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))).mp
      (radialBounded_mul_memLp φ u)
  have hu : Integrable (fun r => ‖u r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [radialBoundedMultiplier_norm_sq_on_support φ hD hφD,← integral_const_mul]
  apply integral_mono hp.integrableOn (hu.const_mul (B ^ 2)).integrableOn
  intro r
  dsimp only
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hφB r)) (sq_nonneg _)

end ArithCoh.Jorgenson.Degeneration.Spin
