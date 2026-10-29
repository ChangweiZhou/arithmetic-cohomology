module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Produced compact smooth cutoffs for the actual radial graph domains -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialCutoff (r : ℝ) : ℝ := (default : ContDiffBump (0 : ℝ)) r

theorem radialCutoff_contDiff : ContDiff ℝ ∞ radialCutoff :=
  (default : ContDiffBump (0 : ℝ)).contDiff

theorem radialCutoff_compact : HasCompactSupport radialCutoff :=
  (default : ContDiffBump (0 : ℝ)).hasCompactSupport

theorem radialCutoff_bounds (r : ℝ) : 0 ≤ radialCutoff r ∧ radialCutoff r ≤ 1 :=
  ⟨(default : ContDiffBump (0 : ℝ)).nonneg, (default : ContDiffBump (0 : ℝ)).le_one⟩

theorem radialCutoff_zero : radialCutoff 0 = 1 := by
  apply (default : ContDiffBump (0 : ℝ)).one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, dist_self] using (default : ContDiffBump (0 : ℝ)).rIn_pos.le

theorem exists_radialCutoff_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |deriv radialCutoff r| ≤ C := by
  have hc : Continuous (deriv radialCutoff) :=
    (contDiff_infty_iff_deriv.mp radialCutoff_contDiff).2.continuous
  obtain ⟨C, hC⟩ := (radialCutoff_compact.deriv.isCompact_range hc).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun r => ?_⟩
  simpa only [Real.norm_eq_abs] using (hC _ ⟨r, rfl⟩).trans (le_max_left C 0)

def radialCutoffDerivativeBound : ℝ := exists_radialCutoff_deriv_bound.choose

theorem radialCutoffDerivativeBound_nonneg : 0 ≤ radialCutoffDerivativeBound :=
  exists_radialCutoff_deriv_bound.choose_spec.1

theorem radialCutoff_deriv_bound (r : ℝ) : |deriv radialCutoff r| ≤ radialCutoffDerivativeBound :=
  exists_radialCutoff_deriv_bound.choose_spec.2 r

def radialScale (n : ℕ) : ℝ := (n : ℝ) + 1

theorem radialScale_pos (n : ℕ) : 0 < radialScale n := by unfold radialScale; positivity

def radialCutoffAt (n : ℕ) (r : ℝ) : ℝ := radialCutoff (r / radialScale n)

theorem radialCutoffAt_contDiff (n : ℕ) : ContDiff ℝ ∞ (radialCutoffAt n) :=
  radialCutoff_contDiff.comp (contDiff_id.div_const _)

theorem radialCutoffAt_compact (n : ℕ) : HasCompactSupport (radialCutoffAt n) := by
  have hh := radialCutoff_compact.comp_homeomorph
    (Homeomorph.mulRight₀ (radialScale n)⁻¹ (inv_ne_zero (radialScale_pos n).ne'))
  change HasCompactSupport (fun r => radialCutoff (r * (radialScale n)⁻¹)) at hh
  simpa only [radialCutoffAt, div_eq_mul_inv] using hh

theorem radialCutoffAt_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (radialCutoffAt n) (deriv radialCutoff (r / radialScale n) / radialScale n) r := by
  have hd := (contDiff_infty_iff_deriv.mp radialCutoff_contDiff).1 (r / radialScale n)
  convert hd.hasDerivAt.comp r ((hasDerivAt_id r).div_const (radialScale n)) using 1
  simp only [div_eq_mul_inv, one_mul]

end ArithCoh.Jorgenson.Degeneration.Spin
