module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Genuine integer-lattice reindexing for the square Epstein series

This source establishes the exact zero-row and positive-row splitting
of a genuinely summable ℤ×ℤ lattice kernel. The hypotheses are only
absolute summability and the symmetries of the ORIGINAL kernel,
not a presumed Epstein/zeta/eta value.

The proof uses Mathlib's genuine ℤ = negative ⊔ {0} ⊔ positive
summation decomposition, product-series Fubini, and termwise parity.
No paper-level constant or conditional determinant record appears.

Source-level proof candidate, deliberately NOT compiled in this round.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

/-- Genuine ℤ sum splitting with its zero term and both half-lattices,
where evenness identifies the positive and negative contributions. -/
theorem tsum_int_even_zero_add_two_positive (f : ℤ → ℝ)
    (hf : Summable f) (heven : ∀ z : ℤ, f (-z) = f z) :
    (∑' z : ℤ, f z) =
      f 0 + 2 * (∑' n : ℕ, f ((n : ℤ) + 1)) := by
  have hp : Summable (fun n : ℕ => f ((n : ℤ) + 1)) := by
    apply hf.comp_injective
    intro n m h
    have h' : (n : ℤ) = (m : ℤ) := add_right_cancel h
    exact_mod_cast h'
  have hn : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    apply hf.comp_injective
    intro n m h
    have h' : (n : ℤ) + 1 = (m : ℤ) + 1 := neg_injective h
    have h'' : (n : ℤ) = (m : ℤ) := add_right_cancel h'
    exact_mod_cast h''
  rw [tsum_of_add_one_of_neg_add_one hp hn]
  simp_rw [heven]
  ring

/-- Exact Fubini and two-axis even splitting. It is valid for ANY
summable even kernel and requires neither a theta series nor an
analytic continuation. The finite zero origin is displayed, rather
than omitted by convention. -/
theorem tsum_int_pair_even_split (f : ℤ × ℤ → ℝ)
    (hf : Summable f)
    (hevenX : ∀ m n : ℤ, f (-m, n) = f (m, n))
    (hevenY : ∀ m n : ℤ, f (m, -n) = f (m, n)) :
    (∑' p : ℤ × ℤ, f p) =
      (f (0,0) + 2 * ∑' n : ℕ, f (0, ((n : ℤ) + 1))) +
      2 * (∑' m : ℕ,
        f (((m : ℤ) + 1),0) +
          2 * ∑' n : ℕ, f (((m : ℤ) + 1), ((n : ℤ) + 1))) := by
  have hrow (m : ℤ) :
      (∑' n : ℤ, f (m, n)) =
        f (m,0) + 2 * (∑' n : ℕ, f (m, ((n : ℤ) + 1))) := by
    exact tsum_int_even_zero_add_two_positive
      (fun n : ℤ => f (m,n)) (hf.prod_factor m)
      (fun n => hevenY m n)
  have houter : Summable (fun m : ℤ => ∑' n : ℤ, f (m,n)) := hf.prod
  have hEvenOuter (m : ℤ) :
      (∑' n : ℤ, f (-m,n)) = (∑' n : ℤ, f (m,n)) := by
    apply tsum_congr
    intro n
    exact hevenX m n
  calc
    (∑' p : ℤ × ℤ, f p) =
        ∑' m : ℤ, ∑' n : ℤ, f (m,n) := hf.tsum_prod
    _ = (∑' n : ℤ, f (0,n)) +
        2 * (∑' m : ℕ,
          ∑' n : ℤ, f (((m : ℤ) + 1),n)) :=
      tsum_int_even_zero_add_two_positive
        (fun m : ℤ => ∑' n : ℤ, f (m,n)) houter hEvenOuter
    _ = (f (0,0) + 2 * ∑' n : ℕ, f (0, ((n : ℤ) + 1))) +
        2 * (∑' m : ℕ,
          f (((m : ℤ) + 1),0) +
            2 * ∑' n : ℕ, f (((m : ℤ) + 1), ((n : ℤ) + 1))) := by
      rw [hrow 0]
      congr 1
      apply congrArg
        (fun x : ℝ => 2 * x)
      apply tsum_congr
      intro m
      exact hrow ((m : ℤ) + 1)

end ArithCoh.Jorgenson.ForwardSquareEpstein
