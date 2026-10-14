module

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatSummabilityCore
public import RequestProject.Jorgenson.ForwardSquareZetaRegularizationCore
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! Original spectral Dirichlet consumer with its original statements. Its HasSum proof
reuses the accepted original lattice convergence and Mathlib Mellin interchange directly. -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian

theorem squarePositiveHeat_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction squareEigenvalue) s =
      (4 * (Real.pi : ℂ)) ^ (-s) * squareCompletedMellin s := by
  have he : positiveHeatFunction squareEigenvalue =
      (fun t => (fun u => squareThetaComplex u - 1) ((4 * Real.pi) * t)) :=
    funext squarePositiveHeat_eq_theta
  rw [he, mellin_comp_mul_left (fun u => squareThetaComplex u - 1) s
    (a := 4 * Real.pi) (mul_pos (by norm_num) Real.pi_pos),
    (squareCompletedMellin_hasMellin hs).2]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]

theorem squareRegularizedZeta_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : PositiveIndex squareEigenvalue => (squareEigenvalue k.val : ℂ) ^ (-s))
      (squareRegularizedZeta s) := by
  letI : Countable (PositiveIndex squareEigenvalue) :=
    inferInstanceAs (Countable {k : FlatTorusFrequency // squareEigenvalue k ≠ 0})
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hz : s ≠ 0 := by intro h; norm_num [h] at hs
  have hp (k : PositiveIndex squareEigenvalue) : 0 < squareEigenvalue k.val := by
    rw [ArithCoh.Jorgenson.ForwardSquareEpstein.squareEigenvalue_eq_originalQuadratic]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
      (ArithCoh.Jorgenson.ForwardSquareEpstein.squarePositiveIndex_quadratic_pos k)
  have hsum : Summable (fun k : PositiveIndex squareEigenvalue =>
      ‖(1 : ℂ)‖ / (squareEigenvalue k.val) ^ s.re) := by
    simpa only [norm_one] using squarePositiveIndex_inversePower_summable s.re hs
  have h := hasSum_mellin (a := fun _ : PositiveIndex squareEigenvalue => (1 : ℂ))
    (p := fun k => squareEigenvalue k.val) (fun k => Or.inr (hp k)) hs0
    (fun t ht => squarePositiveHeat_hasSum ht) hsum
  have hg : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have h' := h.mul_left (Complex.Gamma s)⁻¹
  have he : (fun k : PositiveIndex squareEigenvalue =>
      (Complex.Gamma s)⁻¹ * (Complex.Gamma s * (1 : ℂ) / (squareEigenvalue k.val : ℂ) ^ s)) =
      (fun k : PositiveIndex squareEigenvalue => (squareEigenvalue k.val : ℂ) ^ (-s)) := by
    funext k
    rw [mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hg, one_mul, Complex.cpow_neg]
  rw [he] at h'
  rw [squareRegularizedZeta_eq_completed hz, ← squarePositiveHeat_mellin hs]
  simpa only [div_eq_mul_inv, mul_comm] using h'

theorem squareRegularizedZeta_dirichlet {s : ℂ} (hs : 1 < s.re) :
    squareRegularizedZeta s =
      ∑' k : PositiveIndex squareEigenvalue, (squareEigenvalue k.val : ℂ) ^ (-s) :=
  (squareRegularizedZeta_hasSum hs).tsum_eq.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
