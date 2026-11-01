module

public import RequestProject.Jorgenson.ForwardRealGaussianSeriesCore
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
