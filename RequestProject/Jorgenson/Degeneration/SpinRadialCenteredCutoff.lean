module
public import RequestProject.Jorgenson.Degeneration.SpinRadialWindowCutoff

/-! Concrete translated fixed-size cutoffs for native spin estimates at collar
points whose radial coordinate moves as the neck pinches. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialCenteredCutoff (a : ℝ) : RadialTest :=
  ⟨fun r => radialWindowCutoff 0 (r - a),
    (radialWindowCutoff 0).contDiff.comp (contDiff_id.sub contDiff_const),
    (radialWindowCutoff 0).hasCompactSupport.comp_homeomorph (Homeomorph.subRight a),subset_univ _⟩

theorem radialCenteredCutoff_real (a : ℝ) :
    star (radialTestBoundedContinuous (radialCenteredCutoff a)) =
      radialTestBoundedContinuous (radialCenteredCutoff a) := by
  ext r
  change star (radialWindowCutoff 0 (r - a)) = radialWindowCutoff 0 (r - a)
  rw [radialWindowCutoff_apply]
  exact Complex.conj_ofReal _

theorem radialCenteredCutoff_norm (a : ℝ) :
    ‖radialTestBoundedContinuous (radialCenteredCutoff a)‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro r
  change ‖radialWindowCutoff 0 (r - a)‖ ≤ 1
  exact ((radialTestBoundedContinuous (radialWindowCutoff 0)).norm_coe_le_norm (r - a)).trans
    (radialWindowCutoff_norm 0)

theorem radialCenteredCutoff_one (a : ℝ) {r : ℝ} (hr : |r - a| ≤ 1) :
    radialCenteredCutoff a r = 1 :=
  radialWindowCutoff_one 0 (by simpa only [radialScale,Nat.cast_zero,zero_add] using hr)

theorem radialCenteredCutoff_center (a : ℝ) : radialCenteredCutoff a a = 1 :=
  radialCenteredCutoff_one a (by simp)

theorem radialCenteredCutoff_support (a : ℝ) {r : ℝ}
    (hr : r ∉ Icc (-(|a| + 2)) (|a| + 2)) : radialCenteredCutoff a r = 0 := by
  apply radialWindowCutoff_zero 0
  intro h
  apply hr
  have hsmall : |r - a| ≤ 2 := by
    simpa only [radialScale,Nat.cast_zero,zero_add,mul_one] using abs_le.mpr h
  have htri : |r| ≤ |r - a| + |a| := by
    simpa only [sub_add_cancel] using abs_add_le (r - a) a
  exact abs_le.mp (by linarith)

theorem radialCenteredCutoff_deriv (a r : ℝ) :
    testDeriv (radialCenteredCutoff a) r = testDeriv (radialWindowCutoff 0) (r - a) := by
  have hh := ((contDiff_infty_iff_deriv.mp (radialWindowCutoff 0).contDiff).1 (r - a)).hasDerivAt
  have hi : HasDerivAt (fun z : ℝ => z - a) (1 : ℝ) r := by
    simpa only [id_eq] using ((hasDerivAt_id r).sub_const a)
  have hc := hh.scomp r hi
  simpa only [testDeriv_apply,one_smul] using hc.deriv

theorem radialCenteredCutoff_deriv_bound (a : ℝ) :
    ‖radialTestBoundedContinuous (testDeriv (radialCenteredCutoff a))‖ ≤ radialCutoffDerivativeBound := by
  apply (BoundedContinuousFunction.norm_le radialCutoffDerivativeBound_nonneg).mpr
  intro r
  change ‖testDeriv (radialCenteredCutoff a) r‖ ≤ _
  rw [radialCenteredCutoff_deriv]
  exact ((radialTestBoundedContinuous (testDeriv (radialWindowCutoff 0))).norm_coe_le_norm (r - a)).trans
    (radialWindowCutoff_deriv_bound 0)

theorem radialModeHeat_centered_point_decay (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (a : ℝ)
    (hmode : 1 ≤ Cylinder.frequency n (1 / 2) ^ 2 / (2 * Cylinder.warp ℓ (|a| + 2) ^ 2)) (u : RadialL2) :
    ‖radialModeHeatBounded ℓ hℓ n ht u a‖ ^ 2 ≤
      (radialCutoffPointConstant (radialCenteredCutoff a) t * ‖u‖ ^ 2) /
        (Cylinder.frequency n (1 / 2) ^ 2 / (2 * Cylinder.warp ℓ (|a| + 2) ^ 2)) :=
  radialModeHeat_cutoff_point_strong ℓ hℓ n ht (radialCenteredCutoff a)
    (radialCenteredCutoff_real a) (radialCenteredCutoff_norm a) (|a| + 2)
    (fun _ hr => radialCenteredCutoff_support a hr) hmode u a (radialCenteredCutoff_center a)

end ArithCoh.Jorgenson.Degeneration.Spin
