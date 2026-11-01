module

public import RequestProject.Jorgenson.Degeneration.PlumbingCorePeriods
public import Mathlib.Analysis.Convex.Basic

/-! # An actual path crossing the plumbing neck

A straight path in logarithmic coordinates connects z=r to z=τ/r. It stays
in the existing neck and has logarithmic integral log τ - 2 log r, with the
principal branch of log τ fixing the homotopy class of the crossing path.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def crossingLog (τ : Parameter) (r : ℝ) : ℂ := Complex.log τ.value - 2 * (Real.log r : ℂ)

def crossingExponent (τ : Parameter) (r t : ℝ) : ℂ :=
  (Real.log r : ℂ) + (t : ℂ) * crossingLog τ r

def neckCrossing (τ : Parameter) (r t : ℝ) : ℂ := Complex.exp (crossingExponent τ r t)

theorem neckCrossing_ne_zero (τ : Parameter) (r t : ℝ) : neckCrossing τ r t ≠ 0 :=
  Complex.exp_ne_zero _

theorem neckCrossing_zero (τ : Parameter) (r : ℝ) (hr : 0 < r) : neckCrossing τ r 0 = r := by
  simp only [neckCrossing, crossingExponent, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_exp, Real.exp_log hr]

theorem neckCrossing_one (τ : Parameter) (r : ℝ) (hr : 0 < r) :
    neckCrossing τ r 1 = τ.value / r := by
  have he : crossingExponent τ r 1 = Complex.log τ.value - (Real.log r : ℂ) := by
    simp only [crossingExponent, crossingLog, Complex.ofReal_one, one_mul]
    ring
  rw [neckCrossing, he, Complex.exp_sub, Complex.exp_log τ.nonzero,
    ← Complex.ofReal_exp, Real.exp_log hr]

theorem neckCrossing_smooth (τ : Parameter) (r : ℝ) : ContDiff ℝ 1 (neckCrossing τ r) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.add (hc.mul contDiff_const)).cexp

theorem neckCrossing_hasDerivAt (τ : Parameter) (r t : ℝ) :
    HasDerivAt (neckCrossing τ r) (neckCrossing τ r t * crossingLog τ r) t := by
  simpa only [neckCrossing, crossingExponent, Complex.ofRealCLM_apply,
    Complex.ofReal_one, Pi.add_apply, zero_add, one_mul] using
    ((hasDerivAt_const t (Real.log r : ℂ)).add
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (crossingLog τ r))).cexp

theorem neckCrossing_norm (τ : Parameter) (r t : ℝ) :
    ‖neckCrossing τ r t‖ = Real.exp ((1 - t) * Real.log r + t * (Real.log ‖τ.value‖ - Real.log r)) := by
  rw [neckCrossing, Complex.norm_exp]
  congr 1
  simp only [crossingExponent, crossingLog, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, zero_mul, mul_zero, sub_zero]
  norm_num
  ring

theorem neckCrossing_mem (τ : Parameter) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hτ : ‖τ.value‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : neckCrossing τ r t ∈ τ.neck := by
  have hlog : Real.log ‖τ.value‖ < Real.log r :=
    Real.log_lt_log (norm_pos_iff.mpr τ.nonzero) hτ
  have hlr : Real.log r < 0 := Real.log_neg hr hr1
  have hA : Real.log r ∈ Ioo (Real.log ‖τ.value‖) 0 := ⟨hlog, hlr⟩
  have hB : Real.log ‖τ.value‖ - Real.log r ∈ Ioo (Real.log ‖τ.value‖) 0 := by
    constructor <;> linarith
  have hm := (convex_Ioo (𝕜 := ℝ) (Real.log ‖τ.value‖) 0) hA hB
    (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring : 1 - t + t = 1)
  change ‖τ.value‖ < ‖neckCrossing τ r t‖ ∧ ‖neckCrossing τ r t‖ < 1
  rw [neckCrossing_norm]
  constructor
  · have h := Real.exp_lt_exp.mpr hm.1
    simpa only [smul_eq_mul, Real.exp_log (norm_pos_iff.mpr τ.nonzero)] using h
  · have h := Real.exp_lt_exp.mpr hm.2
    simpa only [smul_eq_mul, Real.exp_zero] using h

theorem neckCrossing_swap (τ : Parameter) (r t : ℝ) :
    neckSwap τ (neckCrossing τ r t) = neckCrossing τ r (1 - t) := by
  have he : crossingExponent τ r (1 - t) = Complex.log τ.value - crossingExponent τ r t := by
    simp only [crossingExponent, crossingLog, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  unfold neckCrossing
  rw [he, Complex.exp_sub, Complex.exp_log τ.nonzero]
  rfl

theorem neckCrossing_logarithmic_period (τ : Parameter) (r : ℝ) (residue : ℂ) :
    (∫ t in (0 : ℝ)..1, (residue / neckCrossing τ r t) * deriv (neckCrossing τ r) t) =
      residue * crossingLog τ r := by
  have he (t : ℝ) : (residue / neckCrossing τ r t) * deriv (neckCrossing τ r) t =
      residue * crossingLog τ r := by
    rw [(neckCrossing_hasDerivAt τ r t).deriv]
    field_simp [neckCrossing_ne_zero τ r t]
  simp_rw [he]
  simp

end ArithCoh.Jorgenson.Degeneration.Plumbing
