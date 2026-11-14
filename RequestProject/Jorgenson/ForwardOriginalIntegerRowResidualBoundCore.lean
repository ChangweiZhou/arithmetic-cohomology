module

public import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowDefinitionCore
public import RequestProject.Jorgenson.ForwardOriginalFractionalRowResidualBoundCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Actual integer-period reindexing and attachment of arbitrary real shifts to the checked all-positive-scale fractional-row bound. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Integer-periodicity of the literal full Z row: this is a
reindexing via an actual equivalence, so no dubious conditional
rearrangement of a Fourier series is involved. -/
theorem originalRealIntegerShiftRow_add_integer
    (r p u : ℝ) (k : ℤ) :
    originalRealIntegerShiftRow r p (u + (k : ℝ)) =
      originalRealIntegerShiftRow r p u := by
  unfold originalRealIntegerShiftRow
  calc
    (∑' n : ℤ,
       actualRealRowKernel r p ((n : ℝ) + (u + (k : ℝ)))) =
      (∑' n : ℤ,
       actualRealRowKernel r p (((n+k : ℤ) : ℝ) + u)) := by
        apply tsum_congr
        intro n
        congr 1
        push_cast
        ring
    _ = ∑' n : ℤ, actualRealRowKernel r p ((n : ℝ) + u) := by
      simpa only [Equiv.coe_addRight] using
        (Equiv.addRight k).tsum_eq
          (fun n : ℤ => actualRealRowKernel r p ((n : ℝ) + u))

/-- The true original integer-frequency shifted row equals the
fractional representation at any positive transverse period.
This generalizes the previous b>=1 integer reindexing. -/
theorem originalRealIntegerShiftRow_eq_fract_pos
    (r p u : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    originalRealIntegerShiftRow r p u =
      actualFractionalShiftedRow r p (Int.fract u) := by
  let θ := Int.fract u
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ ≤ 1 := (Int.fract_lt_one _).le
  have hfirst := actualPositiveShiftedHalf_summable_pos
    r p θ hr hp hθ0
  have hsecond := actualPositiveShiftedHalf_summable_pos
    r p (1-θ) hr hp (by linarith)
  have hminus : Summable (fun n : ℕ =>
      actualRealRowKernel r p
        (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
    convert hsecond using 1
    ext n
    exact actualNegativeShiftedHalf_eq_complement r p θ n
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => actualRealRowKernel r p ((n : ℝ) + θ))
    hfirst hminus
  have hfrac :
      originalRealIntegerShiftRow r p θ =
        actualFractionalShiftedRow r p θ := by
    calc
      originalRealIntegerShiftRow r p θ =
          (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) +
          (∑' n : ℕ, actualRealRowKernel r p
            (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
              simpa only [originalRealIntegerShiftRow, Int.cast_natCast]
                using hsplit
      _ = actualFractionalShiftedRow r p θ := by
        unfold actualFractionalShiftedRow
        congr 1
        apply tsum_congr
        intro n
        exact actualNegativeShiftedHalf_eq_complement r p θ n
  calc
    originalRealIntegerShiftRow r p u =
        originalRealIntegerShiftRow r p (θ + ((⌊u⌋ : ℤ) : ℝ)) := by
          rw [Int.fract_add_floor]
    _ = originalRealIntegerShiftRow r p θ :=
      originalRealIntegerShiftRow_add_integer r p θ ⌊u⌋
    _ = actualFractionalShiftedRow r p (Int.fract u) := hfrac

/-- A truly general positive-scale estimate for ORIGINAL
Z-Fourier rows, now not restricted to a square or b>=1. -/
theorem originalRealIntegerShiftRow_bound_pos
    (r p u : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    |originalRealIntegerShiftRow r p u -
      2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)| ≤
      2 * (1 / r ^ 2) ^ p := by
  rw [originalRealIntegerShiftRow_eq_fract_pos r p u hr hp]
  exact actualFractionalShiftedRow_uniform_integral_bound_pos
    r p (Int.fract u) hr hp
    (Int.fract_nonneg _) (Int.fract_lt_one _).le
end ArithCoh.Jorgenson.ForwardElliptic
end
