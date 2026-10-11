module

public import RequestProject.Jorgenson.ForwardThetaTail

/-!
# Jorgenson forward: full theta minus the normalization theta

The full genus-two theta double sum is identified with its Fubini outer
sum by ForwardOuterSeries. We now split that Z-indexed outer sum into
its zero mode plus both natural half-lines (Mathlib NatInt), and bound
the actual difference by the two-sided *Gaussian* estimate.

No plumbing-period family, spin structure, or Fay theorem is asserted.
Compiler verification remains required before integration.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The full outer series is the zero slice plus its positive and negative
natural-index tails. No reordering without summability is performed. -/
theorem pinchingOuter_split_zero (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) :
    (∑' n : ℤ, pinchingSlice B c w n) =
      positivePinchingTail B c w 0 + pinchingSlice B c w 0 +
        negativePinchingTail B c w 0 := by
  have houter : Summable (fun n : ℤ => pinchingSlice B c w n) :=
    pinchingSlice_outer_summable B c w a d κ hB hc hw ha hκ
  have hp_inj : Function.Injective (fun j : ℕ => ((j + 1 : ℕ) : ℤ)) := by
    intro i j hij
    have hnat : i + 1 = j + 1 := by exact_mod_cast hij
    exact Nat.add_right_cancel hnat
  have hn_inj : Function.Injective (fun j : ℕ => -((j + 1 : ℕ) : ℤ)) := by
    intro i j hij
    apply hp_inj
    exact neg_inj.mp hij
  have hp : Summable (fun j : ℕ => pinchingSlice B c w ((j + 1 : ℕ) : ℤ)) :=
    houter.comp_injective hp_inj
  have hn : Summable (fun j : ℕ => pinchingSlice B c w (-((j + 1 : ℕ) : ℤ))) :=
    houter.comp_injective hn_inj
  have hp' : Summable (fun j : ℕ => pinchingSlice B c w ((j : ℤ) + 1)) := by
    simpa only [Int.natCast_add, Int.natCast_one] using hp
  have hn' : Summable (fun j : ℕ => pinchingSlice B c w (-((j : ℤ) + 1))) := by
    simpa only [Int.natCast_add, Int.natCast_one] using hn
  have hsplit := tsum_of_add_one_of_neg_add_one hp' hn'
  simpa [positivePinchingTail, negativePinchingTail,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsplit

/-- This is the actual complex genus-two theta minus the genus-one
zero mode, with a Gaussian-order quantitative error.

The constant is explicit; the stronger exponent N², not the earlier N,
is important when this is consumed by the degeneration estimate. -/
theorem pinchingTheta_sub_normalization_bound
    (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) :
    ‖(∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1) -
        jacobiTheta₂ 0 B‖ ≤
      2 * transverseGaussianConstant a *
        (Real.exp (-Real.pi * κ) /
          (1 - Real.exp (-Real.pi * κ * 3))) := by
  have hsplit := pinchingOuter_split_zero B c w a d κ hB hc hw ha hκ
  have hcore :
      ‖(∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1) - jacobiTheta₂ 0 B‖ =
        ‖positivePinchingTail B c w 0 + negativePinchingTail B c w 0‖ := by
    rw [pinchingDouble_eq_outer B c w a d κ hB hc hw ha hκ]
    rw [hsplit, ← pinchingSlice_zero B c w]
    congr 1
    abel
  rw [hcore]
  have htail := twoSidedPinchingTail_norm_le B c w a d κ hB hc hw ha hκ 0
  convert htail using 1 <;> norm_num <;> ring

end ArithCoh.Jorgenson.ForwardThetaGaussian
