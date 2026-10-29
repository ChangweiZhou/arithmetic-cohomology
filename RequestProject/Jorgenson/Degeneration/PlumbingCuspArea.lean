module

public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedCuspLimit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The actual logarithmic cusp area and its quantitative tail

The density is the conformal cusp coefficient times the angular period.
The resulting finite tail is the model side of the paper's condition (2.4).
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The cusp area density in t=-log|z| and angular period one. -/
def cuspLogAreaDensity (t : ℝ) : ℝ := 2 * Real.pi / t ^ 2

/-- Its actual punctured-disk density transforms by the exponential coordinate Jacobian. -/
theorem cuspDensity_log_pullback (t θ : ℝ) :
    cuspDensity (Complex.exp ((-t : ℂ) + (2 * Real.pi * θ : ℂ) * Complex.I)) *
      (2 * Real.pi * ‖Complex.exp ((-t : ℂ) + (2 * Real.pi * θ : ℂ) * Complex.I)‖ ^ 2) =
        cuspLogAreaDensity t := by
  have he : ‖Complex.exp ((-t : ℂ) + (2 * Real.pi * θ : ℂ) * Complex.I)‖ = Real.exp (-t) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  rw [cuspDensity, he, Real.log_exp]
  unfold cuspLogAreaDensity
  field_simp

/-- The infinite cusp has a genuinely integrable area density beyond each positive height. -/
theorem cuspLogAreaDensity_integrable {T : ℝ} (hT : 0 < T) :
    IntegrableOn cuspLogAreaDensity (Ioi T) := by
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul
    (2 * Real.pi)
  simpa [cuspLogAreaDensity, Real.rpow_neg, Real.rpow_two, div_eq_mul_inv] using h

/-- Exact finite volume of the model cusp tail. -/
theorem cuspLogAreaDensity_integral {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioi T, cuspLogAreaDensity t) = 2 * Real.pi / T := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT
  norm_num [Real.rpow_neg, Real.rpow_two] at h
  simp only [cuspLogAreaDensity, div_eq_mul_inv]
  rw [integral_const_mul]
  simpa [Real.rpow_neg, Real.rpow_two, Real.rpow_neg_one] using congrArg (fun x => (2 * Real.pi) * x) h

/-- The model side of a cusp-area domination yields the precise quantitative bound. -/
theorem area_le_cusp_tail {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioi T))
    (hle : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t ≤ cuspLogAreaDensity t) :
    (∫ t in Ioi T, f t) ≤ 2 * Real.pi / T := by
  rw [← cuspLogAreaDensity_integral hT]
  exact integral_mono_ae hf (cuspLogAreaDensity_integrable hT) hle

end ArithCoh.Jorgenson.Degeneration.Plumbing
