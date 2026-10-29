module
public import RequestProject.Jorgenson.Degeneration.SpinRadialWindowKernelBound
public import Mathlib.Analysis.PSeries

/-! # Absolutely convergent actual spin cylinder angular kernel series

Every coefficient is the canonical original native radial heat kernel.
Identification of the full series with the original cylinder heat operator
is a subsequent step, not a premise or a consequence claimed here.
-/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem summable_half_frequency_inv_sq :
    Summable (fun n : ℤ => 1 / frequency n (1 / 2) ^ 2) := by
  have hs : Summable (fun n : ℤ => 1 / ((n : ℝ) + 1 / 2) ^ 2) := by
    simpa only [Real.rpow_two,sq_abs] using
      (Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num)
  have hh := hs.mul_left (1 / (2 * Real.pi) ^ 2)
  apply hh.congr
  intro n
  simp only [frequency,mul_pow,← one_div_mul_one_div,mul_assoc]

def cylinderHeatKernelMode (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)
    (p q : CylinderCoordinates) : ℂ :=
  cylinderModeWeight n p * spinRadialCanonicalKernel ℓ hℓ n ht p.1 q.1 * star (cylinderModeWeight n q)

theorem cylinderHeatKernelMode_norm (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)
    (p q : CylinderCoordinates) :
    ‖cylinderHeatKernelMode ℓ hℓ n ht p q‖ = ‖spinRadialCanonicalKernel ℓ hℓ n ht p.1 q.1‖ := by
  simp only [cylinderHeatKernelMode,norm_mul,norm_star,cylinderModeWeight_norm,one_mul,mul_one]

theorem cylinderHeatKernelMode_summable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (p q : CylinderCoordinates) : Summable (fun n : ℤ => cylinderHeatKernelMode ℓ hℓ n ht p q) := by
  let m := Nat.ceil (max |p.1| |q.1|)
  have hm : max |p.1| |q.1| ≤ (m : ℝ) := Nat.le_ceil _
  have hr : |p.1| ≤ radialScale m := by
    have hh := (le_max_left |p.1| |q.1|).trans hm
    dsimp only [radialScale]
    linarith
  have hs : |q.1| ≤ radialScale m := by
    have hh := (le_max_right |p.1| |q.1|).trans hm
    dsimp only [radialScale]
    linarith
  have hsum := summable_half_frequency_inv_sq.mul_left (radialWindowKernelCoefficient ℓ m t)
  apply hsum.of_norm_bounded
  intro n
  rw [cylinderHeatKernelMode_norm]
  simpa only [div_eq_mul_inv,one_mul] using
    spinRadialCanonicalKernel_window_bound ℓ hℓ n ht m hr hs

/-- Literal absolutely convergent candidate for the original spin cylinder
coefficient heat kernel; full operator identification is proved separately. -/
def cylinderHeatKernelSeries (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (p q : CylinderCoordinates) : ℂ :=
  ∑' n : ℤ, cylinderHeatKernelMode ℓ hℓ n ht p q

theorem cylinderHeatKernelSeries_hasSum (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (p q : CylinderCoordinates) :
    HasSum (fun n : ℤ => cylinderHeatKernelMode ℓ hℓ n ht p q) (cylinderHeatKernelSeries ℓ hℓ ht p q) :=
  (cylinderHeatKernelMode_summable ℓ hℓ ht p q).hasSum

theorem cylinderHeatKernelMode_measurable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry (cylinderHeatKernelMode ℓ hℓ n ht)) := by
  have hp : Measurable (fun z : CylinderCoordinates × CylinderCoordinates => cylinderModeWeight n z.1) :=
    (cylinderModeWeight_continuous n).measurable.comp measurable_fst
  have hq : Measurable (fun z : CylinderCoordinates × CylinderCoordinates => cylinderModeWeight n z.2) :=
    (cylinderModeWeight_continuous n).measurable.comp measurable_snd
  have hk := (spinRadialCanonicalKernel_measurable ℓ hℓ n ht).comp
    (show Measurable (fun z : CylinderCoordinates × CylinderCoordinates => (z.1.1,z.2.1)) from by fun_prop)
  have hqs := (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hq
  exact (hp.mul hk).mul hqs

end ArithCoh.Jorgenson.Degeneration.Spin
