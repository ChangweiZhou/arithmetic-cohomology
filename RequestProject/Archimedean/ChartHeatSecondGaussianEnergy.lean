module

public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability
public import Mathlib.Data.Real.Sqrt

/-! A common three-Gaussian energy absorbs the actual two-residual spatial
polynomials while retaining the integrable inverse-square-root time factors. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

def chartHeatSecondGaussianEnergy (u v w : ℝ) (p q : ℂ) : ℝ :=
  ‖p‖ ^ 2 / u + ‖p - q‖ ^ 2 / v + ‖q‖ ^ 2 / w

theorem chartHeatSecondGaussianEnergy_components {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (p q : ℂ) :
    0 ≤ chartHeatSecondGaussianEnergy u v w p q ∧
      ‖p‖ ^ 2 / u ≤ chartHeatSecondGaussianEnergy u v w p q ∧
      ‖p - q‖ ^ 2 / v ≤ chartHeatSecondGaussianEnergy u v w p q ∧
      ‖q‖ ^ 2 / w ≤ chartHeatSecondGaussianEnergy u v w p q := by
  have h₁ : 0 ≤ ‖p‖ ^ 2 / u := by positivity
  have h₂ : 0 ≤ ‖p - q‖ ^ 2 / v := by positivity
  have h₃ : 0 ≤ ‖q‖ ^ 2 / w := by positivity
  unfold chartHeatSecondGaussianEnergy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem chartHeatSecondGaussianEnergy_norms {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hu1 : u ≤ 1) (hw1 : w ≤ 1)
    (p q : ℂ) :
    ‖p‖ ≤ Real.sqrt (chartHeatSecondGaussianEnergy u v w p q) ∧
      ‖q‖ ≤ Real.sqrt (chartHeatSecondGaussianEnergy u v w p q) ∧
      ‖p - q‖ / Real.sqrt v ≤ Real.sqrt (chartHeatSecondGaussianEnergy u v w p q) ∧
      ‖q‖ / Real.sqrt w ≤ Real.sqrt (chartHeatSecondGaussianEnergy u v w p q) := by
  obtain ⟨hE, hp, hd, hq⟩ := chartHeatSecondGaussianEnergy_components hu hv hw p q
  have hp' : ‖p‖ ^ 2 ≤ chartHeatSecondGaussianEnergy u v w p q := by
    calc
      _ ≤ ‖p‖ ^ 2 / u := (le_div_iff₀ hu).mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu1 (sq_nonneg ‖p‖))
      _ ≤ _ := hp
  have hq' : ‖q‖ ^ 2 ≤ chartHeatSecondGaussianEnergy u v w p q := by
    calc
      _ ≤ ‖q‖ ^ 2 / w := (le_div_iff₀ hw).mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw1 (sq_nonneg ‖q‖))
      _ ≤ _ := hq
  refine ⟨(Real.le_sqrt (norm_nonneg p) hE).mpr hp',
    (Real.le_sqrt (norm_nonneg q) hE).mpr hq', ?_, ?_⟩
  · apply (Real.le_sqrt (by positivity) hE).mpr
    simpa only [div_pow, Real.sq_sqrt hv.le] using hd
  · apply (Real.le_sqrt (by positivity) hE).mpr
    simpa only [div_pow, Real.sq_sqrt hw.le] using hq

theorem chartHeatSecondRadialAmplitude_le {ρ E v : ℝ}
    (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hv : 0 < v)
    (hρE : ρ / Real.sqrt v ≤ Real.sqrt E) :
    ρ / v + ρ ^ 3 / v ^ 2 ≤ 2 * (1 + Real.sqrt E) ^ 3 / Real.sqrt v := by
  let r := ρ / Real.sqrt v
  let P := 1 + Real.sqrt E
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hP : 1 ≤ P := by dsimp [P]; linarith [Real.sqrt_nonneg E]
  have hrP : r ≤ P := hρE.trans (by dsimp [P]; linarith)
  have hP3 : P ≤ P ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hP (show 1 ≤ (3 : ℕ) by decide)
  have hr3 : r ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hr hrP 3
  have hid : ρ / v + ρ ^ 3 / v ^ 2 = (r + r ^ 3) / Real.sqrt v := by
    calc
      _ = ρ / (Real.sqrt v) ^ 2 + ρ ^ 3 / ((Real.sqrt v) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hv.le]
      _ = _ := by dsimp only [r]; ring
  rw [hid]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg v)
  change r + r ^ 3 ≤ 2 * P ^ 3
  linarith [hrP.trans hP3]

theorem chartHeatSecondEnergy_polynomial_absorb {a E : ℝ}
    (ha : 0 < a) (hE : 0 ≤ E) (N : ℕ) :
    (1 + Real.sqrt E) ^ N * Real.exp (-a * E) ≤
      chartHeatGaussianPolynomialConstant a N * Real.exp (-(a / 2) * E) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg E),
    Real.sq_sqrt hE] using chartHeatGaussianPolynomial_absorb ha N (Real.sqrt E : ℂ)

/-- The two residual factors cost precisely `v⁻¹ᐟ² w⁻¹ᐟ²` after absorbing
all relative spatial powers. Any additional common-energy polynomial is allowed. -/
theorem chartHeatSecondEnergy_two_amplitudes_absorb {a u v w : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu1 : u ≤ 1) (hw1 : w ≤ 1) (p q : ℂ) (N : ℕ) :
    (1 + Real.sqrt (chartHeatSecondGaussianEnergy u v w p q)) ^ N *
        (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) *
        (‖q‖ / w + ‖q‖ ^ 3 / w ^ 2) *
        Real.exp (-a * chartHeatSecondGaussianEnergy u v w p q) ≤
      (4 * chartHeatGaussianPolynomialConstant a (N + 6)) /
        (Real.sqrt v * Real.sqrt w) *
          Real.exp (-(a / 2) * chartHeatSecondGaussianEnergy u v w p q) := by
  let E := chartHeatSecondGaussianEnergy u v w p q
  let P := 1 + Real.sqrt E
  have hE : 0 ≤ E := (chartHeatSecondGaussianEnergy_components hu hv hw p q).1
  obtain ⟨hp, hq, hd, hwq⟩ := chartHeatSecondGaussianEnergy_norms hu hv hw hu1 hw1 p q
  have h₁ := chartHeatSecondRadialAmplitude_le (norm_nonneg (p - q)) hE hv hd
  have h₂ := chartHeatSecondRadialAmplitude_le (norm_nonneg q) hE hw hwq
  have habsorb := chartHeatSecondEnergy_polynomial_absorb ha hE (N + 6)
  change P ^ N * _ * _ * Real.exp (-a * E) ≤ _
  calc
    _ ≤ P ^ N * (2 * P ^ 3 / Real.sqrt v) *
        (2 * P ^ 3 / Real.sqrt w) * Real.exp (-a * E) := by gcongr
    _ = (4 / (Real.sqrt v * Real.sqrt w)) *
        (P ^ (N + 6) * Real.exp (-a * E)) := by
      rw [pow_add]
      ring
    _ ≤ (4 / (Real.sqrt v * Real.sqrt w)) *
        (chartHeatGaussianPolynomialConstant a (N + 6) * Real.exp (-(a / 2) * E)) :=
      mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = _ := by ring

end ArithCoh.Archimedean
