module

public import Mathlib.Tactic

/-!
# Wentworth Addendum, Proposition 3.3: forward insertion telescope

This file follows the direction of the actual source, Addendum p. 4:
  2π · pointNorm(k) · F(k) = F(k+1),
where F(k) is the normalized determinant/Gram ratio for
K(q−p₁−...−p_k). Therefore the final ratio F(g) is (2π)^g times
the product of inserted point norms times F(0), exactly as on p. 5.

This proves only finite-product algebra, not the analytic insertion theorem.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthInsertion

/-- Exact forward finite insertion identity. The recurrence direction is
the one appearing in Wentworth Addendum, §3, pp. 4–5. -/
theorem insertion_telescope (c : ℝ) (F sample : ℕ → ℝ)
    (hstep : ∀ k, F (k + 1) = c * sample k * F k) (n : ℕ) :
    F n = c ^ n * (∏ k ∈ Finset.range n, sample k) * F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        F (n + 1) = c * sample n * F n := hstep n
        _ = c * sample n *
              (c ^ n * (∏ k ∈ Finset.range n, sample k) * F 0) := by rw [ih]
        _ = c ^ (n + 1) *
              (∏ k ∈ Finset.range (n + 1), sample k) * F 0 := by
          rw [Finset.prod_range_succ, pow_succ]
          ring

/-- Specialization to the actual 2π normalization of the Addendum's
successive K(q−∑pᵢ) insertion identities. -/
theorem twoPi_insertion_telescope (F sample : ℕ → ℝ)
    (hstep : ∀ k, F (k + 1) = (2 * Real.pi) * sample k * F k)
    (g : ℕ) :
    F g = (2 * Real.pi) ^ g *
        (∏ k ∈ Finset.range g, sample k) * F 0 :=
  insertion_telescope (2 * Real.pi) F sample hstep g

/-- Positivity of the actual final ratio follows from positivity of the
initial ratio and all inserted point norms. -/
theorem twoPi_insertion_pos (F sample : ℕ → ℝ)
    (hstep : ∀ k, F (k + 1) = (2 * Real.pi) * sample k * F k)
    (g : ℕ) (hsample : ∀ k, 0 < sample k) (hinitial : 0 < F 0) :
    0 < F g := by
  rw [twoPi_insertion_telescope F sample hstep g]
  have hc : 0 < (2 * Real.pi) ^ g := by positivity
  have hp : 0 < (∏ k ∈ Finset.range g, sample k) := by
    apply Finset.prod_pos
    intro k hk
    exact hsample k
  exact mul_pos (mul_pos hc hp) hinitial

end ArithCoh.Archimedean.WentworthInsertion

end
