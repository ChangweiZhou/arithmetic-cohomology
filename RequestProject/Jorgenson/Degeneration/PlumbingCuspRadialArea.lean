module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspAreaMeasure
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The radial cusp area integral in the original radius coordinate -/

@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The radial density after the ordinary polar-coordinate Jacobian. -/
def cuspRadialAreaDensity (r : ℝ) : ℝ := 1 / (r * (Real.log r) ^ 2)

theorem exp_neg_image_Ioi (T : ℝ) :
    (fun t : ℝ => Real.exp (-t)) '' Ioi T = Ioo 0 (Real.exp (-T)) := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg ht)⟩
  · rintro ⟨hr, hrT⟩
    refine ⟨-Real.log r, ?_, ?_⟩
    · change T < -Real.log r
      have h := Real.log_lt_log hr hrT
      rw [Real.log_exp] at h
      linarith
    · simp [Real.exp_log hr]

/-- The actual radius substitution is injective and uses its proved derivative. -/
theorem cuspRadialArea_lintegral_substitution (T : ℝ) :
    (∫⁻ r in Ioo 0 (Real.exp (-T)), ENNReal.ofReal (cuspRadialAreaDensity r)) =
      ∫⁻ t in Ioi T, ENNReal.ofReal (1 / t ^ 2) := by
  rw [← exp_neg_image_Ioi T]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun x _ y _ h => neg_injective (Real.exp_injective h))]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_neg, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  unfold cuspRadialAreaDensity
  rw [Real.log_exp]
  field_simp

/-- Exact finite mass of the radial cusp density, computed by the genuine radius substitution. -/
theorem cuspRadialArea_lintegral {T : ℝ} (hT : 0 < T) :
    (∫⁻ r in Ioo 0 (Real.exp (-T)), ENNReal.ofReal (cuspRadialAreaDensity r)) =
      ENNReal.ofReal (1 / T) := by
  rw [cuspRadialArea_lintegral_substitution]
  have hi : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi T) := by
    simpa [Real.rpow_neg, Real.rpow_two, one_div] using
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT)
  have he : (∫ t in Ioi T, 1 / t ^ 2) = 1 / T := by
    have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT
    norm_num [Real.rpow_neg, Real.rpow_two] at h
    simpa [one_div, Real.rpow_neg, Real.rpow_two, Real.rpow_neg_one] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun t => one_div_nonneg.mpr (sq_nonneg t))), he]

end ArithCoh.Jorgenson.Degeneration.Plumbing
