module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffLimits

/-! # Actual compact smooth cutoff tests and their literal derivatives -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (f : ℝ → ℂ) (hc : ContDiff ℝ ∞ f)

def radialCutoffTest (n : ℕ) : RadialTest :=
  ⟨fun r => (radialCutoffAt n r : ℂ) * f r,
    (Complex.ofRealCLM.contDiff.comp (radialCutoffAt_contDiff n)).mul hc,
    by simpa only [Pi.smul_apply, Complex.real_smul] using
      (radialCutoffAt_compact n).smul_right (f' := f), subset_univ _⟩

@[simp] theorem radialCutoffTest_apply (n : ℕ) (r : ℝ) :
    radialCutoffTest f hc n r = (radialCutoffAt n r : ℂ) * f r := rfl

theorem radialCutoffTest_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (radialCutoffTest f hc n)
      (((deriv (radialCutoffAt n) r : ℝ) : ℂ) * f r + (radialCutoffAt n r : ℂ) * deriv f r) r :=
  (((contDiff_infty_iff_deriv.mp (radialCutoffAt_contDiff n)).1 r).hasDerivAt.ofReal_comp).mul
    (((contDiff_infty_iff_deriv.mp hc).1 r).hasDerivAt)

theorem radialCutoffTest_tendsto (r : ℝ) :
    Tendsto (fun n => radialCutoffTest f hc n r) atTop (𝓝 (f r)) := by
  have hh := ((Complex.continuous_ofReal.tendsto 1).comp (radialCutoffAt_tendsto r)).mul_const (f r)
  simpa only [radialCutoffTest_apply, Complex.ofReal_one, one_mul] using hh

theorem radialCutoffTest_deriv_tendsto (r : ℝ) :
    Tendsto (fun n => testDeriv (radialCutoffTest f hc n) r) atTop (𝓝 (deriv f r)) := by
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp (radialCutoffAt_deriv_tendsto r)
  have h2 := (Complex.continuous_ofReal.tendsto 1).comp (radialCutoffAt_tendsto r)
  have hh := (h1.mul_const (f r)).add (h2.mul_const (deriv f r))
  have he : (fun n => testDeriv (radialCutoffTest f hc n) r) =
      fun n => ((deriv (radialCutoffAt n) r : ℝ) : ℂ) * f r + (radialCutoffAt n r : ℂ) * deriv f r := by
    funext n
    rw [testDeriv_apply, (radialCutoffTest_hasDerivAt f hc n r).deriv]
  rw [he]
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add] using hh

theorem radialCutoffTest_error_bound (n : ℕ) (r : ℝ) :
    ‖radialCutoffTest f hc n r - f r‖ ≤ ‖f r‖ := by
  have he : radialCutoffTest f hc n r - f r = ((radialCutoffAt n r - 1 : ℝ) : ℂ) * f r := by
    rw [radialCutoffTest_apply]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (radialCutoffAt_error_bound n r) (norm_nonneg (f r))

theorem radialCutoffTest_deriv_error_bound (n : ℕ) (r : ℝ) :
    ‖testDeriv (radialCutoffTest f hc n) r - deriv f r‖ ≤
      radialCutoffDerivativeBound * ‖f r‖ + ‖deriv f r‖ := by
  rw [testDeriv_apply, (radialCutoffTest_hasDerivAt f hc n r).deriv]
  have he : ((deriv (radialCutoffAt n) r : ℝ) : ℂ) * f r + (radialCutoffAt n r : ℂ) * deriv f r - deriv f r =
      ((deriv (radialCutoffAt n) r : ℝ) : ℂ) * f r + ((radialCutoffAt n r - 1 : ℝ) : ℂ) * deriv f r := by
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (radialCutoffAt_deriv_bound n r) (norm_nonneg (f r))
  have h2 := mul_le_mul_of_nonneg_right (radialCutoffAt_error_bound n r) (norm_nonneg (deriv f r))
  simpa only [one_mul] using add_le_add h1 h2

end ArithCoh.Jorgenson.Degeneration.Spin
