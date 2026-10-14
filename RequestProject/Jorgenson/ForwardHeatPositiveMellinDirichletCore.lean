module

public import RequestProject.Jorgenson.ForwardHeatPositiveDirichletSummabilityCore
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! The actual positive Dirichlet series is the Gamma-normalized Mellin
transform of the positive heat trace. Inverse-power summability is derived
from heat control in the imported producer, not supplied as a premise. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem SpectralControl.positiveIndex_countable (S : SpectralControl eigenvalue) :
    Countable (PositiveIndex eigenvalue) := by
  have h := (S.positive_heat_summable (by norm_num : (0 : ℝ) < 1)).countable_support
  have he : Function.support
      (fun i : PositiveIndex eigenvalue => Real.exp (-1 * eigenvalue i.val)) = Set.univ := by
    ext i
    simp only [Function.mem_support, Set.mem_univ]
    exact iff_true_intro (Real.exp_ne_zero _)
  rw [he] at h
  exact Set.countable_univ_iff.mp h

theorem SpectralControl.positive_dirichlet_hasSum
    (S : SpectralControl eigenvalue) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun i : PositiveIndex eigenvalue => (eigenvalue i.val : ℂ) ^ (-s))
      (mellin (positiveHeatFunction eigenvalue) s / Complex.Gamma s) := by
  letI : Countable (PositiveIndex eigenvalue) := S.positiveIndex_countable
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hF (t : ℝ) (ht : t ∈ Ioi 0) :
      HasSum (fun i : PositiveIndex eigenvalue =>
        (1 : ℂ) * Real.exp (-eigenvalue i.val * t)) (positiveHeatFunction eigenvalue t) := by
    rw [S.positiveHeatFunction_eq ht]
    simpa only [Complex.ofRealCLM_apply, one_mul, neg_mul, mul_neg, mul_comm] using
      Complex.ofRealCLM.hasSum (S.positive_heat_summable ht).hasSum
  have hsum : Summable (fun i : PositiveIndex eigenvalue =>
      ‖(1 : ℂ)‖ / eigenvalue i.val ^ s.re) := by
    simpa only [norm_one] using S.positive_inversePower_summable hs
  have h := hasSum_mellin (a := fun _ : PositiveIndex eigenvalue => (1 : ℂ))
    (p := fun i => eigenvalue i.val)
    (fun i => Or.inr (S.positive_eigenvalue i)) hs0 hF hsum
  have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have h' := h.mul_left (Complex.Gamma s)⁻¹
  have he : (fun i : PositiveIndex eigenvalue =>
      (Complex.Gamma s)⁻¹ * (Complex.Gamma s * (1 : ℂ) / (eigenvalue i.val : ℂ) ^ s)) =
      (fun i : PositiveIndex eigenvalue => (eigenvalue i.val : ℂ) ^ (-s)) := by
    funext i
    rw [mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hGamma, one_mul,
      Complex.cpow_neg]
  rw [he] at h'
  simpa only [div_eq_mul_inv, mul_comm] using h'

theorem SpectralControl.positive_complexPower_summable
    (S : SpectralControl eigenvalue) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : PositiveIndex eigenvalue => (eigenvalue i.val : ℂ) ^ (-s)) :=
  (S.positive_dirichlet_hasSum hs).summable

theorem SpectralControl.positive_dirichlet_tsum
    (S : SpectralControl eigenvalue) {s : ℂ} (hs : 1 < s.re) :
    (∑' i : PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s)) =
      mellin (positiveHeatFunction eigenvalue) s / Complex.Gamma s :=
  (S.positive_dirichlet_hasSum hs).tsum_eq

end ArithCoh.Jorgenson.ForwardHeatZeta
