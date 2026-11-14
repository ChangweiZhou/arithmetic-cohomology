module

public import RequestProject.Jorgenson.ForwardThetaSchur
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Jorgenson, forward Section 2: genuine infinite theta slices

Reuse the pinned Mathlib Jacobi theta series and Hurwitz Gaussian bounds,
rather than postulating summability of a new theta definition.

This file establishes actual Z-indexed summability and exact infinite-sum
identities. It does NOT assert the geometric Fay period expansion, and
it does NOT assert the uniform-in-normal-index Fourier--Jacobi estimate
for a higher-dimensional transverse block.
-/

@[expose] public noncomputable section

open Complex Real
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Genuine summability of a real, shifted Gaussian on all of Z. -/
theorem shiftedGaussian_summable (shift t : ℝ) (ht : 0 < t) :
    Summable (fun m : ℤ => Real.exp (-Real.pi * ((m : ℝ) + shift) ^ 2 * t)) := by
  have h := HurwitzKernelBounds.summable_f_int 0 shift ht
  have heq : (fun m : ℤ => Real.exp (-Real.pi * ((m : ℝ) + shift) ^ 2 * t)) =
      HurwitzKernelBounds.f_int 0 shift t := by
    funext m
    simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  rw [heq]
  exact h

/-- Uniform bound on the actual shifted lattice tsum. No restriction on shift. -/
theorem hurwitzGaussian_uniform (shift : UnitAddCircle) (t : ℝ) (ht : 0 < t) :
    HurwitzKernelBounds.F_int 0 shift t ≤
      2 / (1 - Real.exp (-Real.pi * t)) := by
  have hq : Real.exp (-Real.pi * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    simpa only [neg_mul] using (neg_lt_zero.mpr (mul_pos Real.pi_pos ht))
  have hden : 0 ≤ 1 - Real.exp (-Real.pi * t) :=
    (sub_pos.mpr hq).le
  have hbound (x : ℝ) (hx : 0 ≤ x) :
      HurwitzKernelBounds.F_nat 0 x t ≤
        1 / (1 - Real.exp (-Real.pi * t)) := by
    have hnorm := HurwitzKernelBounds.F_nat_zero_le hx ht
    have hpos : 0 ≤ Real.pi * x ^ 2 * t :=
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg x)) ht.le
    have hexp : Real.exp (-Real.pi * x ^ 2 * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simpa only [neg_mul] using (neg_nonpos.mpr hpos)
    calc
      HurwitzKernelBounds.F_nat 0 x t ≤
          ‖HurwitzKernelBounds.F_nat 0 x t‖ := by
            simpa only [Real.norm_eq_abs] using
              (le_abs_self (HurwitzKernelBounds.F_nat 0 x t))
      _ ≤ Real.exp (-Real.pi * x ^ 2 * t) /
          (1 - Real.exp (-Real.pi * t)) := hnorm
      _ ≤ 1 / (1 - Real.exp (-Real.pi * t)) :=
          div_le_div_of_nonneg_right hexp hden
  obtain ⟨x, hx, rfl⟩ := shift.eq_coe_Ico
  rw [HurwitzKernelBounds.F_int_eq_of_mem_Icc 0 (Set.Ico_subset_Icc_self hx) ht]
  calc
    HurwitzKernelBounds.F_nat 0 x t + HurwitzKernelBounds.F_nat 0 (1 - x) t ≤
        1 / (1 - Real.exp (-Real.pi * t)) +
        1 / (1 - Real.exp (-Real.pi * t)) :=
          add_le_add (hbound x hx.1) (hbound (1-x) (sub_nonneg.mpr hx.2.le))
    _ = 2 / (1 - Real.exp (-Real.pi * t)) := by ring

/-- The real-shift version is a genuine Z-indexed tsum, not a truncation. -/
theorem shiftedGaussian_tsum_uniform (shift t : ℝ) (ht : 0 < t) :
    (∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + shift) ^ 2 * t)) ≤
      2 / (1 - Real.exp (-Real.pi * t)) := by
  convert hurwitzGaussian_uniform (shift : UnitAddCircle) t ht using 1
  simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe,
    HurwitzKernelBounds.f_int, pow_zero, one_mul]

/-- Pinching Fourier--Jacobi term for a genus-two period block. -/
def pinchingTerm (B c w : ℂ) (m n : ℤ) : ℂ :=
  jacobiTheta₂_term m ((n : ℂ) * c) B * jacobiTheta₂_term n 0 w

/-- Algebraic identification with the ordinary genus-two theta summand. -/
theorem pinchingTerm_eq_exp (B c w : ℂ) (m n : ℤ) :
    pinchingTerm B c w m n =
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((m : ℂ) ^ 2 * B + 2 * (m : ℂ) * (n : ℂ) * c + (n : ℂ) ^ 2 * w)) := by
  unfold pinchingTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Genuine complex Fourier--Jacobi slice convergence for each normal index. -/
theorem pinchingTerm_summable (B c w : ℂ) (hB : 0 < B.im) (n : ℤ) :
    Summable (fun m : ℤ => pinchingTerm B c w m n) := by
  exact ((summable_jacobiTheta₂_term_iff ((n : ℂ) * c) B).2 hB).mul_right _

/-- Full infinite transverse sum at fixed pinching index. -/
def pinchingSlice (B c w : ℂ) (n : ℤ) : ℂ :=
  ∑' m : ℤ, pinchingTerm B c w m n

/-- Exact infinite-sum slice identity using existing Jacobi theta. -/
theorem pinchingSlice_eq_jacobiTheta₂ (B c w : ℂ) (n : ℤ) :
    pinchingSlice B c w n = jacobiTheta₂ ((n : ℂ) * c) B *
      jacobiTheta₂_term n 0 w := by
  unfold pinchingSlice pinchingTerm jacobiTheta₂
  rw [tsum_mul_right]

/-- The zero-normal-index slice is the theta series of the normalization. -/
theorem pinchingSlice_zero (B c w : ℂ) :
    pinchingSlice B c w 0 = jacobiTheta₂ 0 B := by
  rw [pinchingSlice_eq_jacobiTheta₂]
  simp [jacobiTheta₂_term]

/-- The separating genus-two theta series is absolutely summable. -/
theorem separatingGenusTwo_summable (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    Summable (fun p : ℤ × ℤ =>
      jacobiTheta₂_term p.1 0 B * jacobiTheta₂_term p.2 0 D) := by
  exact summable_mul_of_summable_norm
    (f := fun m : ℤ => jacobiTheta₂_term m 0 B)
    (g := fun n : ℤ => jacobiTheta₂_term n 0 D)
    (((summable_jacobiTheta₂_term_iff 0 B).2 hB).norm)
    (((summable_jacobiTheta₂_term_iff 0 D).2 hD).norm)

/-- Actual infinite separating block theta factorization. -/
theorem separatingGenusTwo_tsum (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    (∑' p : ℤ × ℤ,
      jacobiTheta₂_term p.1 0 B * jacobiTheta₂_term p.2 0 D) =
      jacobiTheta₂ 0 B * jacobiTheta₂ 0 D := by
  have h1 := (summable_jacobiTheta₂_term_iff 0 B).2 hB
  have h2 := (summable_jacobiTheta₂_term_iff 0 D).2 hD
  simpa only [jacobiTheta₂] using
    (tsum_mul_tsum_of_summable_norm
      (f := fun m : ℤ => jacobiTheta₂_term m 0 B)
      (g := fun n : ℤ => jacobiTheta₂_term n 0 D) h1.norm h2.norm).symm

end ArithCoh.Jorgenson.ForwardThetaGaussian
