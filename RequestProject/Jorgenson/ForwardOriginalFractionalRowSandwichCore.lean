module

public import RequestProject.Jorgenson.ForwardOriginalAllScaleHalfRowsCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Literal original fractional row and all-positive-scale half-lattice sandwich. No eta value or residual bound assumed. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- The TWO genuine positive half-lattices associated to a
fractional shift, with no factor 2 inserted into either half.
When theta=0 these give one origin term plus two positive tails. -/
def actualFractionalShiftedRow (r p θ : ℝ) : ℝ :=
  (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) +
  (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + (1 - θ)))

/-- TRUE all-scale fractional shifted Fourier lattice sandwich:
both tails are literal summable real reciprocal-quadratic rows. -/
theorem actualFractionalShiftedHalf_sandwich_pos
    (r p θ : ℝ) (hr : 0 < r) (hp : 1 / 2 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + 1)) ≤
      (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) ∧
    (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) ≤
      (∑' n : ℕ, actualRealRowKernel r p (n : ℝ)) := by
  let f := actualRealRowKernel r p
  have ha : AntitoneOn f (Ici 0) :=
    actualRealRowKernel_antitone r p hr (by linarith)
  have hf : Summable (fun n : ℕ => f (n : ℝ)) :=
    actualRealRowKernel_summable_pos r p hr hp
  have ht : Summable (fun n : ℕ => f ((n : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hf
  have hright (n : ℕ) :
      f ((n : ℝ) + θ) ≤ f (n : ℝ) :=
    ha (Set.mem_Ici.mpr (Nat.cast_nonneg n))
      (Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ0))
      (by linarith)
  have hleft (n : ℕ) :
      f ((n : ℝ) + 1) ≤ f ((n : ℝ) + θ) :=
    ha (Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ0))
      (Set.mem_Ici.mpr (by positivity))
      (by linarith)
  have hs : Summable (fun n : ℕ => f ((n : ℝ) + θ)) :=
    actualPositiveShiftedHalf_summable_pos r p θ hr hp hθ0
  exact ⟨Summable.tsum_le_tsum hleft ht hs,
    Summable.tsum_le_tsum hright hs hf⟩

end ArithCoh.Jorgenson.ForwardElliptic
end
