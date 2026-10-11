module

public import RequestProject.Jorgenson.ForwardJacobiSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Jorgenson forward iteration 4: the full genus-two Fourier--Jacobi double sum

Unlike the earlier finite lattice lemma, the declarations below address
actual integer-indexed infinite series. The crucial estimates are derived
from the Mathlib Hurwitz shifted Gaussian tsum, not postulated as fields.

The block is parametrized by the REAL imaginary entries:
  Im B = a, Im c = a*d, Im w = a*d^2 + kappa.
This is exactly the Schur complement parametrization; positivity amounts
here to a>0 and kappa>0. Real parts are arbitrary.

This source has not been Lean-compiled in the authoring runtime.
-/

@[expose] public noncomputable section

open Complex Real
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Absolute value of a normal Fourier--Jacobi term is an exact Gaussian
product, with the Schur complement, not the uncorrected lower diagonal. -/
theorem pinchingTerm_norm_schur (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ) (m n : ℤ) :
    ‖pinchingTerm B c w m n‖ =
      Real.exp (-Real.pi * a * ((m : ℝ) + (n : ℝ) * d) ^ 2) *
        Real.exp (-Real.pi * κ * (n : ℝ) ^ 2) := by
  have hnc : ((n : ℂ) * c).im = (n : ℝ) * c.im := by
    simpa only [Complex.ofReal_intCast] using
      (Complex.im_ofReal_mul (n : ℝ) c)
  unfold pinchingTerm
  rw [norm_mul, norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]
  simp only [hnc, Complex.zero_im, mul_zero, sub_zero]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [hB, hc, hw]
  ring

/-- Actual normally-indexed scalar Gaussian. -/
def normalGaussian (κ : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-Real.pi * κ * (n : ℝ) ^ 2)

/-- Summability of the normal Gaussian (reuse the existing shifted tsum). -/
theorem normalGaussian_summable (κ : ℝ) (hκ : 0 < κ) :
    Summable (normalGaussian κ) := by
  have h := shiftedGaussian_summable 0 κ hκ
  have heq :
      (fun n : ℤ => Real.exp (-Real.pi * ((n : ℝ) + 0) ^ 2 * κ)) =
        normalGaussian κ := by
    funext n
    unfold normalGaussian
    simp only [add_zero]
    congr 1
    ring
  rw [heq] at h
  exact h

/-- The full L1 norm of a transverse slice, a genuine integer tsum. -/
def pinchingNormSlice (B c w : ℂ) (n : ℤ) : ℝ :=
  ∑' m : ℤ, ‖pinchingTerm B c w m n‖

/-- Uniform bound of the actual transverse L1 slice, independent of n. -/
theorem pinchingNormSlice_le (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (n : ℤ) :
    pinchingNormSlice B c w n ≤
      (2 / (1 - Real.exp (-Real.pi * a))) * normalGaussian κ n := by
  have hu := shiftedGaussian_tsum_uniform ((n : ℝ) * d) a ha
  have hgaussian :
      (∑' m : ℤ,
        Real.exp (-Real.pi * a * ((m : ℝ) + (n : ℝ) * d) ^ 2)) ≤
        (2 / (1 - Real.exp (-Real.pi * a))) := by
    convert hu using 1
    · congr 1
      funext m
      congr 1
      ring
  calc
    pinchingNormSlice B c w n =
        (∑' m : ℤ,
          Real.exp (-Real.pi * a * ((m : ℝ) + (n : ℝ) * d) ^ 2)) *
          normalGaussian κ n := by
      unfold pinchingNormSlice
      simp_rw [pinchingTerm_norm_schur B c w a d κ hB hc hw]
      simp only [normalGaussian]
      rw [tsum_mul_right]
    _ ≤ (2 / (1 - Real.exp (-Real.pi * a))) * normalGaussian κ n :=
      mul_le_mul_of_nonneg_right hgaussian (Real.exp_pos _).le

/-- The actual theta slice inherits the same bound as its absolute series. -/
theorem pinchingSlice_norm_le (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (n : ℤ) :
    ‖pinchingSlice B c w n‖ ≤
      (2 / (1 - Real.exp (-Real.pi * a))) * normalGaussian κ n := by
  have hs : Summable (fun m : ℤ => ‖pinchingTerm B c w m n‖) :=
    (pinchingTerm_summable B c w (hB.symm ▸ ha) n).norm
  calc
    ‖pinchingSlice B c w n‖ ≤ pinchingNormSlice B c w n := by
      exact norm_tsum_le_tsum_norm hs
    _ ≤ _ := pinchingNormSlice_le B c w a d κ hB hc hw ha n

/-- The normal-index theta series exists. -/
theorem pinchingSlice_outer_summable (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) :
    Summable (fun n : ℤ => pinchingSlice B c w n) := by
  have hmajor : Summable (fun n : ℤ =>
      (2 / (1 - Real.exp (-Real.pi * a))) * normalGaussian κ n) :=
    (normalGaussian_summable κ hκ).mul_left _
  exact Summable.of_norm_bounded hmajor
    (fun n => pinchingSlice_norm_le B c w a d κ hB hc hw ha n)

/-- The entire Z x Z absolute norm series converges, not only its slices. -/
theorem pinchingDouble_norm_summable (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) :
    Summable (fun p : ℤ × ℤ => ‖pinchingTerm B c w p.2 p.1‖) := by
  have hmajor : Summable (fun n : ℤ =>
      (2 / (1 - Real.exp (-Real.pi * a))) * normalGaussian κ n) :=
    (normalGaussian_summable κ hκ).mul_left _
  apply (summable_prod_of_nonneg
    (fun p : ℤ × ℤ => norm_nonneg (pinchingTerm B c w p.2 p.1))).2
  constructor
  · intro n
    exact (pinchingTerm_summable B c w (hB.symm ▸ ha) n).norm
  · apply Summable.of_nonneg_of_le _ _ hmajor
    · intro n
      exact tsum_nonneg (fun m => norm_nonneg (pinchingTerm B c w m n))
    · intro n
      exact pinchingNormSlice_le B c w a d κ hB hc hw ha n

/-- Absolute summability of the original complex two-index theta series. -/
theorem pinchingDouble_summable (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) :
    Summable (fun p : ℤ × ℤ => pinchingTerm B c w p.2 p.1) :=
  (pinchingDouble_norm_summable B c w a d κ hB hc hw ha hκ).of_norm

/-- Fubini: the full genus-two theta sum is the sum of its actual
normal-index Fourier--Jacobi slices. -/
theorem pinchingDouble_eq_outer (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) :
    (∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1) =
      ∑' n : ℤ, pinchingSlice B c w n := by
  have hs := pinchingDouble_summable B c w a d κ hB hc hw ha hκ
  simpa only [pinchingSlice] using hs.tsum_prod

end ArithCoh.Jorgenson.ForwardThetaGaussian
