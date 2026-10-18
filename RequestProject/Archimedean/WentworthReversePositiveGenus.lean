module

public import RequestProject.Archimedean.WentworthReverseGenus

set_option autoImplicit false

/-!
# W08 Theorem 1.3 for positive genus only

W08 equation (1.1) defines c_g only for g >= 1. Thus no "actual
c_0" needs to be assumed or constructed to deduce the theorem:
formal c_0 enters solely as the constant in Proposition 5.1,
and the genus-one value is the independent elliptic anchor.

This removes the artificial genus-zero *surface* assumption in the
original reverse terminal file. The separating recurrence remains
an explicit geometric input, to be discharged by the reverse chain.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open ArithCoh.Archimedean.Wentworth

/-- The W08 genus computation requires only positive-genus constants,
the genus-one normalization, and splitting for positive component genera.
No value or existence of the genus-zero actual surface is required. -/
theorem coefficient_for_all_positive_genera
    (ζd : ℝ) (actualC : ℕ → ℝ)
    (hOne : actualC 1 = wC1)
    (hSplit : ∀ (gp gm : ℕ), 0 < gp → 0 < gm →
      actualC (gp + gm) = actualC gp + actualC gm - wC0 ζd)
    (g : ℕ) (hg : 0 < g) :
    actualC g = wCg ζd g := by
  have hSucc (n : ℕ) : actualC (n + 1) = wCg ζd (n + 1) := by
    induction n with
    | zero =>
        simpa [wCg] using hOne
    | succ n ih =>
        have hRec := hSplit (n + 1) 1 (by omega) (by omega)
        have hNext :
            actualC ((n + 1) + 1) = wCg ζd ((n + 1) + 1) := by
          calc
            actualC ((n + 1) + 1) =
                actualC (n + 1) + actualC 1 - wC0 ζd := hRec
            _ = wCg ζd (n + 1) + wC1 - wC0 ζd := by
              rw [ih, hOne]
            _ = wCg ζd ((n + 1) + 1) :=
              (reverse_wCg_succ ζd (n + 1)).symm
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hNext
  cases g with
  | zero => omega
  | succ n =>
      simpa only [Nat.succ_eq_add_one] using hSucc n

end ArithCoh.Archimedean.WentworthReverse
