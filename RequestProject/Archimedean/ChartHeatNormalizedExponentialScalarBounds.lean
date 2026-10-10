module

public import RequestProject.Archimedean.ChartHeatNormalizedDiagonalJets
public import RequestProject.Archimedean.ChartHeatScalarExponentialTaylor
public import Mathlib.Tactic.Positivity

/-! Common Gaussian bounds for the actual normalized exponential. These
scalar estimates will be specialized to values of the original metric A. -/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Archimedean

theorem chartHeatNormalizedDiagonalExponential_factor (a b v : ℝ) (r : ℂ) :
    chartHeatNormalizedDiagonalExponential a b v r =
      Real.exp (-(1 - v) * a * ‖r‖ ^ 2) * Real.exp (-(v * ‖r‖ ^ 2) * b) := by
  rw [← Real.exp_add]
  unfold chartHeatNormalizedDiagonalExponential
  congr 1
  ring

theorem chartHeatNormalizedDiagonalExponential_le {α a b v : ℝ}
    (ha : α ≤ a) (hb : α ≤ b) (hv : v ∈ Icc (0 : ℝ) 1) (r : ℂ) :
    chartHeatNormalizedDiagonalExponential a b v r ≤ Real.exp (-α * ‖r‖ ^ 2) := by
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hv.1) (sq_nonneg ‖r‖)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv.2)) (sq_nonneg ‖r‖)
  nlinarith

private theorem normalized_exponential_common_factor {α a v : ℝ}
    (ha : α ≤ a) (hv : v ∈ Icc (0 : ℝ) 1) (r : ℂ) :
    Real.exp (-(1 - v) * a * ‖r‖ ^ 2) *
        Real.exp (-(v * ‖r‖ ^ 2) * α) ≤ Real.exp (-α * ‖r‖ ^ 2) := by
  rw [← chartHeatNormalizedDiagonalExponential_factor]
  exact chartHeatNormalizedDiagonalExponential_le ha le_rfl hv r

theorem chartHeatNormalizedDiagonalExponential_sub_le {α a b v : ℝ}
    (ha : α ≤ a) (hb : α ≤ b) (hv : v ∈ Icc (0 : ℝ) 1) (r : ℂ) :
    |chartHeatNormalizedDiagonalExponential a b v r -
        chartHeatNormalizedDiagonalExponential a a v r| ≤
      ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * |b - a| := by
  let k := v * ‖r‖ ^ 2
  let W := Real.exp (-(1 - v) * a * ‖r‖ ^ 2)
  have hk : 0 ≤ k := mul_nonneg hv.1 (sq_nonneg _)
  have hkρ : k ≤ ‖r‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 (sq_nonneg ‖r‖)
  have hcommon : W * Real.exp (-k * α) ≤ Real.exp (-α * ‖r‖ ^ 2) :=
    normalized_exponential_common_factor ha hv r
  rw [chartHeatNormalizedDiagonalExponential_factor a b,
    chartHeatNormalizedDiagonalExponential_factor a a]
  change |W * Real.exp (-k * b) - W * Real.exp (-k * a)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ W * (k * Real.exp (-k * α) * |b - a|) :=
      mul_le_mul_of_nonneg_left (chartHeatScalarExponential_sub_le hk ha hb) (Real.exp_nonneg _)
    _ = (W * Real.exp (-k * α)) * (k * |b - a|) := by ring
    _ ≤ Real.exp (-α * ‖r‖ ^ 2) * (‖r‖ ^ 2 * |b - a|) :=
      mul_le_mul hcommon (mul_le_mul_of_nonneg_right hkρ (abs_nonneg _))
        (mul_nonneg hk (abs_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by ring

theorem chartHeatNormalizedDiagonalExponential_scalarTaylor_le {α a b v : ℝ}
    (ha : α ≤ a) (hb : α ≤ b) (hv : v ∈ Icc (0 : ℝ) 1) (r : ℂ) :
    |chartHeatNormalizedDiagonalExponential a b v r -
        chartHeatNormalizedDiagonalExponential a a v r -
        (-v * ‖r‖ ^ 2 * chartHeatNormalizedDiagonalExponential a a v r) * (b - a)| ≤
      ‖r‖ ^ 4 * Real.exp (-α * ‖r‖ ^ 2) * |b - a| ^ 2 := by
  let k := v * ‖r‖ ^ 2
  let W := Real.exp (-(1 - v) * a * ‖r‖ ^ 2)
  have hk : 0 ≤ k := mul_nonneg hv.1 (sq_nonneg _)
  have hkρ : k ≤ ‖r‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 (sq_nonneg ‖r‖)
  have hkρ2 : k ^ 2 ≤ ‖r‖ ^ 4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hk hkρ 2
  have hcommon : W * Real.exp (-k * α) ≤ Real.exp (-α * ‖r‖ ^ 2) :=
    normalized_exponential_common_factor ha hv r
  have hfactor :
      chartHeatNormalizedDiagonalExponential a b v r -
        chartHeatNormalizedDiagonalExponential a a v r -
        (-v * ‖r‖ ^ 2 * chartHeatNormalizedDiagonalExponential a a v r) * (b - a) =
      W * (Real.exp (-k * b) - Real.exp (-k * a) -
        (-k * Real.exp (-k * a)) * (b - a)) := by
    rw [chartHeatNormalizedDiagonalExponential_factor a b,
      chartHeatNormalizedDiagonalExponential_factor a a]
    dsimp [W, k]
    ring
  rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ W * (k ^ 2 * Real.exp (-k * α) * |b - a| ^ 2) :=
      mul_le_mul_of_nonneg_left (chartHeatScalarExponential_firstTaylor_le hk ha hb)
        (Real.exp_nonneg _)
    _ = (W * Real.exp (-k * α)) * (k ^ 2 * |b - a| ^ 2) := by ring
    _ ≤ Real.exp (-α * ‖r‖ ^ 2) * (‖r‖ ^ 4 * |b - a| ^ 2) :=
      mul_le_mul hcommon (mul_le_mul_of_nonneg_right hkρ2 (sq_nonneg _))
        (mul_nonneg (sq_nonneg k) (sq_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by ring

end ArithCoh.Archimedean
