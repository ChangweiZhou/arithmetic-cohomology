module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonBound
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! A genuinely convergent positive Gaussian perturbation series. Identification
with the original spin heat evolution is a separate obligation. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPositiveDysonKernel (ℓ k t x y : ℝ) : ℝ :=
  Real.exp (-(radialPotentialBound ℓ k) * t) * ∑' n : ℕ, radialPositiveDysonTerm ℓ k n t x y

theorem radialPositiveDysonMajorant_hasSum (ℓ k t x y : ℝ) :
    HasSum (fun n : ℕ => radialPositiveWeightBound ℓ k ^ n * t ^ n / n.factorial * radialGaussianKernel t x y)
      (Real.exp (radialPositiveWeightBound ℓ k * t) * radialGaussianKernel t x y) := by
  simpa only [mul_pow,← Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp (radialPositiveWeightBound ℓ k * t)).mul_right (radialGaussianKernel t x y)

theorem radialPositiveDysonTerm_summable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (x y : ℝ) : Summable (fun n : ℕ => radialPositiveDysonTerm ℓ k n t x y) := by
  apply Summable.of_nonneg_of_le (fun n => radialPositiveDysonTerm_nonneg ℓ k hℓ n ht x y)
    (fun n => radialPositiveDysonTerm_gaussian_bound ℓ k hℓ n ht x y)
    (radialPositiveDysonMajorant_hasSum ℓ k t x y).summable

theorem radialPositiveDysonKernel_nonneg (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (x y : ℝ) : 0 ≤ radialPositiveDysonKernel ℓ k t x y :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun n => radialPositiveDysonTerm_nonneg ℓ k hℓ n ht x y))

theorem radialPositiveDysonKernel_uniform_gaussian (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (x y : ℝ) :
    radialPositiveDysonKernel ℓ k t x y ≤ Real.exp (t / 2) * radialGaussianKernel t x y := by
  have hh := (radialPositiveDysonTerm_summable ℓ k hℓ ht x y).tsum_le_tsum
    (fun n => radialPositiveDysonTerm_gaussian_bound ℓ k hℓ n ht x y)
    (radialPositiveDysonMajorant_hasSum ℓ k t x y).summable
  rw [(radialPositiveDysonMajorant_hasSum ℓ k t x y).tsum_eq] at hh
  calc
    _ ≤ Real.exp (-(radialPotentialBound ℓ k) * t) *
        (Real.exp (radialPositiveWeightBound ℓ k * t) * radialGaussianKernel t x y) :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,radialPositiveWeight_exp_cancellation]

end ArithCoh.Jorgenson.Degeneration.Spin
