import Mathlib.Tactic

/-!
# Faltings 2021, Lemma 2: the rank-one (single-cycle) projection

On a cycle with consistently oriented edges the cycle space is the
constant edge-flows. For arbitrary positive degeneration lengths, the
weighted orthogonal projection is their weighted mean. Its sup-norm
bound is *independent* of the ratios of the lengths.

This is the full rank-one case of Lemma 2, not a proof of the general
higher-cycle-rank projection bound. No continuum or Jacobian input is
silently assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degeneration

variable {E : Type*} [Fintype E]

/-- Orthogonal projection onto the constant-flow line in a cycle graph. -/
def cycleMean (s y : E → ℝ) : ℝ :=
  (∑ e : E, s e * y e) / (∑ e : E, s e)

/-- The projected flow is a constant edge flow, hence a cycle. -/
def cycleProjection (s y : E → ℝ) : E → ℝ :=
  fun _ => cycleMean s y

/-- Orthogonality of the residual to the one-dimensional cycle space. -/
theorem cycleMean_orthogonal (s y : E → ℝ)
    (hTotal : (∑ e : E, s e) ≠ 0) :
    (∑ e : E, s e * (y e - cycleMean s y)) = 0 := by
  unfold cycleMean
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [hTotal] <;> ring

/-- The exact quadratic excess of a competing constant flow. This derives
minimum energy from orthogonality rather than assuming a projection. -/
theorem cycleMean_variance (s y : E → ℝ) (c : ℝ)
    (hTotal : (∑ e : E, s e) ≠ 0) :
    (∑ e : E, s e * (y e - c) ^ 2) =
      (∑ e : E, s e * (y e - cycleMean s y) ^ 2) +
        (∑ e : E, s e) * (c - cycleMean s y) ^ 2 := by
  let m := cycleMean s y
  have hOrth : (∑ e : E, s e * (y e - m)) = 0 :=
    cycleMean_orthogonal s y hTotal
  calc
    _ = ∑ e : E,
          (s e * (y e - m) ^ 2 +
           2 * (m - c) * (s e * (y e - m)) +
           s e * (m - c) ^ 2) := by
          apply Finset.sum_congr rfl
          intro e _
          ring
    _ = (∑ e : E, s e * (y e - m) ^ 2) +
          2 * (m - c) * (∑ e : E, s e * (y e - m)) +
          (∑ e : E, s e) * (m - c) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
          rw [hOrth]
          dsimp [m]
          ring

/-- The projection is the least-energy constant-flow approximation. -/
theorem cycleMean_minimal (s y : E → ℝ) (c : ℝ)
    (hs : ∀ e, 0 ≤ s e) (hTotal : 0 < ∑ e : E, s e) :
    (∑ e : E, s e * (y e - cycleMean s y) ^ 2) ≤
      ∑ e : E, s e * (y e - c) ^ 2 := by
  rw [cycleMean_variance s y c (ne_of_gt hTotal)]
  exact le_add_of_nonneg_right
    (mul_nonneg (le_of_lt hTotal) (sq_nonneg _))

/-- A minimizer among constant flows is unique for positive total length. -/
theorem cycleMean_unique (s y : E → ℝ) (c : ℝ)
    (hTotal : 0 < ∑ e : E, s e)
    (hEq : (∑ e : E, s e * (y e - c) ^ 2) =
      ∑ e : E, s e * (y e - cycleMean s y) ^ 2) :
    c = cycleMean s y := by
  rw [cycleMean_variance s y c (ne_of_gt hTotal)] at hEq
  have hz : (∑ e : E, s e) * (c - cycleMean s y) ^ 2 = 0 := by
    linarith
  have hsq : (c - cycleMean s y) ^ 2 = 0 :=
    (mul_eq_zero.mp hz).resolve_left (ne_of_gt hTotal)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Uniform estimate in the ordinary sup norm, independent of every
positive s_e. In particular, projection of a coordinate basis vector
cannot blow up as the degeneration lengths become very unequal. -/
theorem cycleMean_abs_le (s y : E → ℝ) (M : ℝ)
    (hs : ∀ e, 0 ≤ s e) (hTotal : 0 < ∑ e : E, s e)
    (hy : ∀ e, |y e| ≤ M) :
    |cycleMean s y| ≤ M := by
  have hLower : -M * (∑ e : E, s e) ≤ ∑ e : E, s e * y e := by
    calc
      _ = ∑ e : E, s e * (-M) := by rw [← Finset.sum_mul]; ring
      _ ≤ ∑ e : E, s e * y e := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (abs_le.mp (hy e)).1 (hs e)
  have hUpper : (∑ e : E, s e * y e) ≤ M * (∑ e : E, s e) := by
    calc
      _ ≤ ∑ e : E, s e * M := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (abs_le.mp (hy e)).2 (hs e)
      _ = M * (∑ e : E, s e) := by rw [← Finset.sum_mul]; ring
  unfold cycleMean
  apply abs_le.mpr
  constructor
  · exact (le_div_iff₀ hTotal).2 (by simpa [mul_comm] using hLower)
  · exact (div_le_iff₀ hTotal).2 (by simpa [mul_comm] using hUpper)

/-- The projection is unchanged if all degeneration lengths are rescaled. -/
theorem cycleMean_scale (s y : E → ℝ) (t : ℝ)
    (ht : t ≠ 0) (hTotal : (∑ e : E, s e) ≠ 0) :
    cycleMean (fun e => t * s e) y = cycleMean s y := by
  unfold cycleMean
  simp only [← Finset.mul_sum]
  have hnum : (∑ e : E, t * s e * y e) =
      t * (∑ e : E, s e * y e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hnum]
  field_simp [ht, hTotal] <;> ring

/-- Idempotence is proved for the actual constant projection, with no
unspecified abstract Hilbert-space projection theorem. -/
theorem cycleMean_idempotent (s y : E → ℝ)
    (hTotal : (∑ e : E, s e) ≠ 0) :
    cycleMean s (cycleProjection s y) = cycleMean s y := by
  unfold cycleMean cycleProjection
  rw [← Finset.sum_mul]
  field_simp [hTotal]
  unfold cycleMean
  field_simp [hTotal]

end ArithCoh.Faltings.Degeneration
