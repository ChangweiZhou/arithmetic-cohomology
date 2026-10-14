module

public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Actual original reciprocal-quadratic integrability and half-row summability for every positive scale, plus exact negative-half reflection. No eta or lattice convergence assumption. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

private theorem originalAllScaleMonotoneRow_tail_bounds (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0)) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) :
    Summable (fun n : ℕ => f (n + 1 : ℕ)) ∧
      (∑' n : ℕ, f (n + 1 : ℕ)) ≤ ∫ x : ℝ in Ioi 0, f x := by
  have hbound (N : ℕ) :
      (∑ n ∈ Finset.range N, f (n + 1 : ℕ)) ≤
        ∫ x : ℝ in Ioi 0, f x := by
    have hfinite : (∑ n ∈ Finset.range N, f (n + 1 : ℕ)) ≤
        ∫ x in (0 : ℝ)..(N : ℝ), f x := by
      simpa only [zero_add] using
        (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).sum_le_integral
    apply hfinite.trans
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set hi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hn x hx)
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  have hs := summable_of_sum_range_le
    (fun n : ℕ => hn (n + 1 : ℕ) (by
      change (0 : ℝ) < ((n + 1 : ℕ) : ℝ)
      positivity)) hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

/-- The ORIGINAL real reciprocal-quadratic row is integrable for
every positive scale r, not just r>=1. -/
theorem actualRealRowKernel_integrable_pos
    (r p : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    Integrable (actualRealRowKernel r p) := by
  have hunit : Integrable (actualRealRowKernel 1 p) :=
    actualRealRowKernel_integrable 1 p le_rfl hp
  have hscaled : Integrable (fun x : ℝ =>
      actualRealRowKernel 1 p (x / r)) :=
    hunit.comp_div hr.ne'
  have heq :
      actualRealRowKernel r p =
        (fun x : ℝ =>
          r ^ (-2 * p) * actualRealRowKernel 1 p (x / r)) := by
    funext x
    exact actualRealRowKernel_scaling r p x hr
  rw [heq]
  exact hscaled.const_mul _

/-- Genuine half-line summability at arbitrary positive r, obtained
from the monotone-integrable Mathlib comparison. -/
theorem actualRealRowKernel_summable_pos
    (r p : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    Summable (fun n : ℕ => actualRealRowKernel r p (n : ℝ)) := by
  have ha := actualRealRowKernel_antitone r p hr (by linarith : 0 ≤ p)
  exact (summable_nat_add_iff 1).mp (originalAllScaleMonotoneRow_tail_bounds
    (actualRealRowKernel r p) ha
    (actualRealRowKernel_integrable_pos r p hr hp).integrableOn
    (fun x hx => actualRealRowKernel_nonneg r p x)).1

/-- Any positive real shift of the original integer half-lattice
is summable at every r>0. -/
theorem actualPositiveShiftedHalf_summable_pos
    (r p θ : ℝ) (hr : 0 < r) (hp : 1 / 2 < p)
    (hθ : 0 ≤ θ) :
    Summable (fun n : ℕ =>
      actualRealRowKernel r p ((n : ℝ) + θ)) := by
  have hf := actualRealRowKernel_summable_pos r p hr hp
  have ha := actualRealRowKernel_antitone r p hr (by linarith : 0 ≤ p)
  apply Summable.of_nonneg_of_le
    (fun n : ℕ => actualRealRowKernel_nonneg r p ((n : ℝ) + θ))
    (fun n : ℕ => ha (Set.mem_Ici.mpr (Nat.cast_nonneg n))
      (Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ))
      (le_add_of_nonneg_right hθ))
    hf

/-- The true negative integer Fourier modes are the reflected
second positive half-lattice, by EVENNESS of the actual
reciprocal-quadratic kernel (not evenness of shifted f). -/
theorem actualNegativeShiftedHalf_eq_complement
    (r p θ : ℝ) (n : ℕ) :
    actualRealRowKernel r p
      (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ) =
    actualRealRowKernel r p ((n : ℝ) + (1 - θ)) := by
  have hx :
      (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ) =
        -((n : ℝ) + (1 - θ)) := by
    push_cast
    ring
  rw [hx]
  exact actualRealRowKernel_even r p _

end ArithCoh.Jorgenson.ForwardElliptic
end
