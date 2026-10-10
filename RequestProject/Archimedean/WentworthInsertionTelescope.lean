module

public import Mathlib.Tactic

/-!
# Wentworth Addendum: finite insertion telescope

The Addendum applies the Faltings insertion identity g times to the chain
K(q), K(q-p₁), ..., K(q-p₁-...-p_g). This file proves the finite-product
algebra, *not* the original analytic insertion theorem, its evaluation
norms, its K(q) limit, or the Faltings theta identity.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthInsertion

/-- A general telescoping identity for successive determinant/Gram ratios. -/
theorem insertion_telescope (c : ℝ) (F sample : ℕ → ℝ)
    (hstep : ∀ k, F k = c * sample k * F (k + 1)) (n : ℕ) :
    F 0 = c ^ n * (∏ k ∈ Finset.range n, sample k) * F n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        F 0 = c ^ n * (∏ k ∈ Finset.range n, sample k) * F n := ih
        _ = c ^ n * (∏ k ∈ Finset.range n, sample k) *
              (c * sample n * F (n + 1)) := by rw [hstep n]
        _ = c ^ (n + 1) * (∏ k ∈ Finset.range (n + 1), sample k) *
              F (n + 1) := by
          rw [Finset.prod_range_succ, pow_succ]
          ring

/-- The 2π-normalized finite insertion product; scalar premises remain explicit. -/
theorem twoPi_insertion_telescope (F sample : ℕ → ℝ)
    (hstep : ∀ k, F k = (2 * Real.pi) * sample k * F (k + 1))
    (g : ℕ) :
    F 0 = (2 * Real.pi) ^ g *
        (∏ k ∈ Finset.range g, sample k) * F g :=
  insertion_telescope (2 * Real.pi) F sample hstep g

/-- Positivity propagates through a finite chain of positive insertion data. -/
theorem twoPi_insertion_pos (F sample : ℕ → ℝ)
    (hstep : ∀ k, F k = (2 * Real.pi) * sample k * F (k + 1))
    (g : ℕ) (hsample : ∀ k, 0 < sample k) (hterminal : 0 < F g) :
    0 < F 0 := by
  rw [twoPi_insertion_telescope F sample hstep g]
  have hc : 0 < (2 * Real.pi) ^ g := by positivity
  have hp : 0 < (∏ k ∈ Finset.range g, sample k) := by
    apply Finset.prod_pos
    intro k hk
    exact hsample k
  exact mul_pos (mul_pos hc hp) hterminal

end ArithCoh.Archimedean.WentworthInsertion

end
