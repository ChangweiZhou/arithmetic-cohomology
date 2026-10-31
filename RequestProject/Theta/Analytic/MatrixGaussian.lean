module

public import RequestProject.Theta.Analytic.Summable
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian integrals for a positive definite matrix (auxiliary for D02)

For `Y : Matrix ι ι ℝ` positive definite:

* `integrable_exp_neg_quad`: `u ↦ exp(-c uᵀYu)` is integrable on `ℝ^ι` (`c > 0`);
* `integral_exp_neg_two_pi_quad`: `∫_{ℝ^ι} exp(-2π uᵀYu) du = (√(1/2))^g / √det Y`
  (write `Y = BᵀB` and change variables `v = Bu`);
* `sqrt_half_pow`: `(√(1/2))^g = 2^{-g/2}`.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Real

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integrable_exp_neg_quad {Y : Matrix ι ι ℝ} (hY : Y.PosDef) {c : ℝ} (hc : 0 < c) :
    Integrable fun u : ι → ℝ => Real.exp (-c * (u ⬝ᵥ (Y *ᵥ u))) := by
  obtain ⟨lam, hlam, hb⟩ := exists_uniform_of_pos Y fun x hx => by
    rw [realQuad_eq_dotProduct]
    exact hY.dotProduct_mulVec_pos hx
  have hprod : Integrable (fun u : ι → ℝ => ∏ i, Real.exp (-(c * lam) * u i ^ 2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ x => Real.exp (-(c * lam) * x ^ 2))
      fun _ => integrable_exp_neg_mul_sq (mul_pos hc hlam)
  refine hprod.mono' ?_ (ae_of_all _ fun u => ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, Real.exp_le_exp]
    have h1 := hb u
    rw [realQuad_eq_dotProduct] at h1
    simp only [star_trivial] at h1
    have : ∑ i, -(c * lam) * u i ^ 2 = -c * (lam * ∑ i, u i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    nlinarith

/-- `∫_{ℝ^ι} exp(-2π Σ vᵢ²) dv = (√(1/2))^g`. -/
theorem integral_exp_neg_two_pi_sum_sq :
    ∫ v : ι → ℝ, Real.exp (-(2 * π) * ∑ i, v i ^ 2) = Real.sqrt (1 / 2) ^ Fintype.card ι := by
  have h : ∀ v : ι → ℝ, Real.exp (-(2 * π) * ∑ i, v i ^ 2) =
      ∏ i, Real.exp (-(2 * π) * v i ^ 2) := fun v => by
    rw [← Real.exp_sum, Finset.mul_sum]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (f := fun _ x => Real.exp (-(2 * π) * x ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ]
  congr 2
  field_simp

theorem quad_eq_sum_sq (B : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((Bᵀ * B) *ᵥ u) = ∑ i, (B *ᵥ u) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- **Matrix Gaussian integral**: `∫ exp(-2π uᵀYu) du = (√(1/2))^g / √det Y`. -/
theorem integral_exp_neg_two_pi_quad {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    ∫ u : ι → ℝ, Real.exp (-(2 * π) * (u ⬝ᵥ (Y *ᵥ u))) =
      Real.sqrt (1 / 2) ^ Fintype.card ι / Real.sqrt Y.det := by
  obtain ⟨B, hB, rfl⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.1 hY
  rw [conjTranspose_eq_transpose_of_trivial]
  have hdet : (Matrix.toLin' B).det ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact (Matrix.isUnit_iff_isUnit_det B).1 hB |>.ne_zero
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (ι → ℝ))) hdet
  have hL : Continuous (Matrix.toLin' B) := LinearMap.continuous_of_finiteDimensional _
  have key : ∫ u : ι → ℝ, Real.exp (-(2 * π) * ∑ i, (Matrix.toLin' B u) i ^ 2) =
      |(LinearMap.det (Matrix.toLin' B))⁻¹| *
        ∫ v : ι → ℝ, Real.exp (-(2 * π) * ∑ i, v i ^ 2) := by
    rw [← integral_map (f := fun v : ι → ℝ => Real.exp (-(2 * π) * ∑ i, v i ^ 2))
      hL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  simp only [Matrix.toLin'_apply] at key
  simp_rw [quad_eq_sum_sq]
  rw [key, integral_exp_neg_two_pi_sum_sq, LinearMap.det_toLin', det_mul, det_transpose,
    Real.sqrt_mul_self_eq_abs, abs_inv]
  ring

theorem sqrt_half_pow (n : ℕ) : Real.sqrt (1 / 2) ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

end ArithCoh.Theta
