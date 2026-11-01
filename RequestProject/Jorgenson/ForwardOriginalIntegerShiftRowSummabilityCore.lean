module

public import RequestProject.Jorgenson.ForwardOriginalAllScaleHalfRowsCore
public import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowDefinitionCore
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith

/-! Genuine two-sided integer row summability at arbitrary positive scale and arbitrary real horizontal shift, using floor/fract translation. No supplied eta value or convergence premise. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Summability of the ORIGINAL two-sided real integer row for
arbitrary u and r>0, derived from its actual half-lattice
summability plus integer translation by floor u. -/
theorem originalRealIntegerShiftRow_summable_pos
    (r p u : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    Summable (fun n : ℤ =>
      actualRealRowKernel r p ((n : ℝ) + u)) := by
  let θ := Int.fract u
  let k := ⌊u⌋
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one u
  have hpos := actualPositiveShiftedHalf_summable_pos
    r p θ hr hp hθ0
  have hneg0 := actualPositiveShiftedHalf_summable_pos
    r p (1-θ) hr hp (by linarith)
  have hneg : Summable (fun n : ℕ =>
      actualRealRowKernel r p
        (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
    convert hneg0 using 1
    ext n
    exact actualNegativeShiftedHalf_eq_complement r p θ n
  have hfrac : Summable (fun n : ℤ =>
      actualRealRowKernel r p ((n : ℝ) + θ)) :=
    Summable.of_nat_of_neg_add_one hpos hneg
  have hshift : Summable (fun n : ℤ =>
      actualRealRowKernel r p (((n+k : ℤ) : ℝ) + θ)) := by
    exact (Equiv.addRight k).summable_iff.mpr hfrac
  convert hshift using 1
  ext n
  congr 1
  have hfloor := Int.fract_add_floor u
  dsimp [k, θ]
  push_cast
  linarith

end ArithCoh.Jorgenson.ForwardElliptic
end
