module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoff
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Produced cutoffs tend to one while their genuine derivatives tend to zero -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialScale_one_le (n : ℕ) : 1 ≤ radialScale n := by unfold radialScale; have hh := Nat.cast_nonneg (α := ℝ) n; linarith

theorem radialScale_inv_tendsto :
    Tendsto (fun n : ℕ => (radialScale n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [radialScale, Function.comp_def, Nat.cast_add, Nat.cast_one] using
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))

theorem radialScale_div_tendsto (r : ℝ) :
    Tendsto (fun n => r / radialScale n) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul radialScale_inv_tendsto

theorem radialCutoffAt_tendsto (r : ℝ) :
    Tendsto (fun n => radialCutoffAt n r) atTop (𝓝 1) := by
  simpa only [radialCutoffAt, radialCutoff_zero] using
    (radialCutoff_contDiff.continuous.tendsto 0).comp (radialScale_div_tendsto r)

theorem radialCutoffAt_bounds (n : ℕ) (r : ℝ) :
    0 ≤ radialCutoffAt n r ∧ radialCutoffAt n r ≤ 1 := radialCutoff_bounds _

theorem radialCutoffAt_error_bound (n : ℕ) (r : ℝ) : |radialCutoffAt n r - 1| ≤ 1 := by
  have hh := radialCutoffAt_bounds n r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radialCutoffAt_deriv_bound (n : ℕ) (r : ℝ) :
    |deriv (radialCutoffAt n) r| ≤ radialCutoffDerivativeBound := by
  rw [(radialCutoffAt_hasDerivAt n r).deriv, abs_div, abs_of_pos (radialScale_pos n)]
  apply (div_le_iff₀ (radialScale_pos n)).mpr
  exact (radialCutoff_deriv_bound _).trans
    (by nlinarith [radialScale_one_le n, radialCutoffDerivativeBound_nonneg])

theorem radialCutoffAt_deriv_tendsto (r : ℝ) :
    Tendsto (fun n => deriv (radialCutoffAt n) r) atTop (𝓝 0) := by
  have hc : Continuous (deriv radialCutoff) :=
    (contDiff_infty_iff_deriv.mp radialCutoff_contDiff).2.continuous
  have hh := ((hc.tendsto 0).comp (radialScale_div_tendsto r)).mul radialScale_inv_tendsto
  have he : (fun n => deriv (radialCutoffAt n) r) =
      fun n => deriv radialCutoff (r / radialScale n) / radialScale n :=
    funext (fun n => (radialCutoffAt_hasDerivAt n r).deriv)
  rw [he]
  simpa only [div_eq_mul_inv, mul_zero] using hh

end ArithCoh.Jorgenson.Degeneration.Spin
