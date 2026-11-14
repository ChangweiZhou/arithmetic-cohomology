module

public import RequestProject.Jorgenson.ForwardNormalTail
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jorgenson forward Section 2: quantitative *complex* theta remainder

We apply the already-derived normal-mode L1 estimate and genuine
summability to both natural half-lines of the outer Fourier--Jacobi
series. This gives a Gaussian-order tail for the full complex series.
The separation into natural half-lines avoids a new Z-subtype integral.

Source-level proofs: Lean elaboration still requires a checkout with
Lean 4.28.0 / pinned Mathlib. Nothing in this file assumes the
unproved Fay plumbing expansion or spin characteristic comparison.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Actual positive-index tail after N. -/
def positivePinchingTail (B c w : ℂ) (N : ℕ) : ℂ :=
  ∑' j : ℕ, pinchingSlice B c w ((N + 1 + j : ℕ) : ℤ)

/-- Actual negative-index tail before -N. -/
def negativePinchingTail (B c w : ℂ) (N : ℕ) : ℂ :=
  ∑' j : ℕ, pinchingSlice B c w (-((N + 1 + j : ℕ) : ℤ))

/-- Real constant appearing in the uniform transverse Gaussian estimate. -/
def transverseGaussianConstant (a : ℝ) : ℝ :=
  2 / (1 - Real.exp (-Real.pi * a))

theorem transverseGaussianConstant_nonneg (a : ℝ) (ha : 0 < a) :
    0 ≤ transverseGaussianConstant a := by
  have hlt : Real.exp (-Real.pi * a) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos Real.pi_pos ha]
  unfold transverseGaussianConstant
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hlt.le)

/-- Generic one-sided tail; use a reindexing f of the positive integers,
provided only that its squared normal index equals (N+1+j)^2. -/
theorem pinchingOneSidedTail_norm_le
    (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ)
    (N : ℕ) (f : ℕ → ℤ)
    (hf : ∀ j, normalGaussian κ (f j) =
      normalGaussian κ ((N + 1 + j : ℕ) : ℤ)) :
    ‖∑' j : ℕ, pinchingSlice B c w (f j)‖ ≤
      transverseGaussianConstant a *
        (Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
          (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ)))) := by
  let E : ℝ := Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2))
  let q : ℝ := Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    have hN : (0 : ℝ) < ((2 * N + 3 : ℕ) : ℝ) := by positivity
    nlinarith [mul_pos (mul_pos Real.pi_pos hκ) hN]
  have hC : 0 ≤ transverseGaussianConstant a :=
    transverseGaussianConstant_nonneg a ha
  have hmajor : Summable (fun j : ℕ =>
      (transverseGaussianConstant a * E) * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left
      (transverseGaussianConstant a * E)
  have hterm (j : ℕ) :
      ‖pinchingSlice B c w (f j)‖ ≤
      (transverseGaussianConstant a * E) * q ^ j := by
    calc
      ‖pinchingSlice B c w (f j)‖ ≤
          transverseGaussianConstant a * normalGaussian κ (f j) := by
        simpa only [transverseGaussianConstant] using
          (pinchingSlice_norm_le B c w a d κ hB hc hw ha (f j))
      _ = transverseGaussianConstant a *
          normalGaussian κ ((N + 1 + j : ℕ) : ℤ) := by rw [hf j]
      _ ≤ transverseGaussianConstant a * (E * q ^ j) :=
        mul_le_mul_of_nonneg_left
          (normalGaussian_square_geometric κ hκ N j) hC
      _ = (transverseGaussianConstant a * E) * q ^ j := by ring
  calc
    ‖∑' j : ℕ, pinchingSlice B c w (f j)‖ ≤
        (∑' j : ℕ, (transverseGaussianConstant a * E) * q ^ j) :=
      tsum_of_norm_bounded hmajor.hasSum hterm
    _ = transverseGaussianConstant a * (E / (1 - q)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      ring

theorem positivePinchingTail_norm_le
    (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) (N : ℕ) :
    ‖positivePinchingTail B c w N‖ ≤
      transverseGaussianConstant a *
        (Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
          (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ)))) := by
  unfold positivePinchingTail
  exact pinchingOneSidedTail_norm_le B c w a d κ hB hc hw ha hκ N
    (fun j => ((N + 1 + j : ℕ) : ℤ)) (fun j => rfl)

theorem negativePinchingTail_norm_le
    (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) (N : ℕ) :
    ‖negativePinchingTail B c w N‖ ≤
      transverseGaussianConstant a *
        (Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
          (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ)))) := by
  unfold negativePinchingTail
  exact pinchingOneSidedTail_norm_le B c w a d κ hB hc hw ha hκ N
    (fun j => -((N + 1 + j : ℕ) : ℤ))
    (fun j => normalGaussian_neg κ _)

/-- Quantitative, two-sided Gaussian error for the complex theta series. -/
theorem twoSidedPinchingTail_norm_le
    (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) (N : ℕ) :
    ‖positivePinchingTail B c w N + negativePinchingTail B c w N‖ ≤
      2 * transverseGaussianConstant a *
        (Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
          (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ)))) := by
  let t : ℝ := transverseGaussianConstant a *
    (Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
      (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ))))
  have hp := positivePinchingTail_norm_le B c w a d κ hB hc hw ha hκ N
  have hn := negativePinchingTail_norm_le B c w a d κ hB hc hw ha hκ N
  calc
    ‖positivePinchingTail B c w N + negativePinchingTail B c w N‖ ≤
        ‖positivePinchingTail B c w N‖ +
          ‖negativePinchingTail B c w N‖ := norm_add_le _ _
    _ ≤ t + t := add_le_add hp hn
    _ = 2 * transverseGaussianConstant a *
          (Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
            (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ)))) := by
      dsimp [t]
      ring

end ArithCoh.Jorgenson.ForwardThetaGaussian
