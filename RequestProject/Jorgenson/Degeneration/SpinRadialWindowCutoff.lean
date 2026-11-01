module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffTest
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffPointSuppression

/-! # Concrete original radial window cutoffs with produced plateau/support bounds -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialWindowCutoff (m : ℕ) : RadialTest := radialCutoffTest (fun _ => 1) contDiff_const m

@[simp] theorem radialWindowCutoff_apply (m : ℕ) (r : ℝ) :
    radialWindowCutoff m r = (radialCutoffAt m r : ℂ) := by
  simp only [radialWindowCutoff,radialCutoffTest_apply,mul_one]

theorem radialWindowCutoff_real (m : ℕ) :
    star (radialTestBoundedContinuous (radialWindowCutoff m)) =
      radialTestBoundedContinuous (radialWindowCutoff m) := by
  ext r
  change star (radialWindowCutoff m r) = radialWindowCutoff m r
  rw [radialWindowCutoff_apply]
  exact Complex.conj_ofReal _

theorem radialWindowCutoff_norm (m : ℕ) :
    ‖radialTestBoundedContinuous (radialWindowCutoff m)‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro r
  change ‖radialWindowCutoff m r‖ ≤ 1
  rw [radialWindowCutoff_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (radialCutoffAt_bounds m r).1]
  exact (radialCutoffAt_bounds m r).2

theorem radialWindowCutoff_one (m : ℕ) {r : ℝ} (hr : |r| ≤ radialScale m) :
    radialWindowCutoff m r = 1 := by
  have hd : |r / radialScale m| ≤ 1 := by
    rw [abs_div,abs_of_pos (radialScale_pos m)]
    exact (div_le_one (radialScale_pos m)).mpr hr
  have hh : (default : ContDiffBump (0 : ℝ)) (r / radialScale m) = 1 :=
    (default : ContDiffBump (0 : ℝ)).one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hd)
  rw [radialWindowCutoff_apply]
  change radialCutoff (r / radialScale m) = 1 at hh
  change (radialCutoff (r / radialScale m) : ℂ) = 1
  rw [hh]
  rfl

theorem radialWindowCutoff_zero (m : ℕ) {r : ℝ}
    (hr : r ∉ Icc (-(2 * radialScale m)) (2 * radialScale m)) : radialWindowCutoff m r = 0 := by
  have hab : 2 * radialScale m < |r| := by
    apply lt_of_not_ge
    intro h
    exact hr (abs_le.mp h)
  have hd : 2 ≤ |r / radialScale m| := by
    rw [abs_div,abs_of_pos (radialScale_pos m)]
    exact (le_div_iff₀ (radialScale_pos m)).mpr hab.le
  have hh : (default : ContDiffBump (0 : ℝ)) (r / radialScale m) = 0 :=
    (default : ContDiffBump (0 : ℝ)).zero_of_le_dist
      (by simpa only [dist_zero_right,Real.norm_eq_abs] using hd)
  rw [radialWindowCutoff_apply]
  change radialCutoff (r / radialScale m) = 0 at hh
  change (radialCutoff (r / radialScale m) : ℂ) = 0
  rw [hh]
  rfl

theorem radialWindowCutoff_deriv_bound (m : ℕ) :
    ‖radialTestBoundedContinuous (testDeriv (radialWindowCutoff m))‖ ≤ radialCutoffDerivativeBound := by
  apply (BoundedContinuousFunction.norm_le radialCutoffDerivativeBound_nonneg).mpr
  intro r
  have hd : HasDerivAt (radialWindowCutoff m)
      ((deriv (radialCutoffAt m) r : ℝ) : ℂ) r := by
    have hh := (((contDiff_infty_iff_deriv.mp (radialCutoffAt_contDiff m)).1 r).hasDerivAt).ofReal_comp
    change HasDerivAt (fun y => radialWindowCutoff m y)
      ((deriv (radialCutoffAt m) r : ℝ) : ℂ) r
    simpa only [radialWindowCutoff_apply] using hh
  change ‖deriv (radialWindowCutoff m) r‖ ≤ _
  rw [hd.deriv,Complex.norm_real,Real.norm_eq_abs]
  exact radialCutoffAt_deriv_bound m r

/-- Actual native point decay with a CONSTRUCTED real cutoff; only the scalar
high-mode inequality remains, to be discharged outside a finite explicit set. -/
theorem radialModeHeat_window_point_decay (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (m : ℕ)
    (hmode : 1 ≤ frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2))
    (u : RadialL2) {r : ℝ} (hr : |r| ≤ radialScale m) :
    ‖radialModeHeatBounded ℓ hℓ n ht u r‖ ^ 2 ≤
      (radialCutoffPointConstant (radialWindowCutoff m) t * ‖u‖ ^ 2) /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2)) :=
  radialModeHeat_cutoff_point_strong ℓ hℓ n ht (radialWindowCutoff m)
    (radialWindowCutoff_real m) (radialWindowCutoff_norm m) (2 * radialScale m)
    (fun _ hr => radialWindowCutoff_zero m hr) hmode u r (radialWindowCutoff_one m hr)

end ArithCoh.Jorgenson.Degeneration.Spin
