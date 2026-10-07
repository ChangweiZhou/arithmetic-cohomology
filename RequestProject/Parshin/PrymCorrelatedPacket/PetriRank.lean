import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
The ordinary Petri determinant has a separate genus limitation from the
genus-independent corrected RR cancellation. Its source monomial indices
are the actual finite type Sym2(Fin g). Their cardinality agrees with the
standard bicanonical RR rank only in genera two and three (for g >= 2).

These are finite-cardinality and dimension calculations. The formula for
the geometric bicanonical rank, an identification of symmetric monomials
with a geometric source basis, and the multiplication map itself are not
constructed. Equal ranks do not imply that a Petri map is invertible.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymCorrelatedPacket

/-- Actual unordered quadratic monomials on g ordinary Hodge symbols. -/
abbrev OrdinarySymmetricMonomialIndices (g : ℕ) := Sym2 (Fin g)

/-- The standard target-rank expression; it is not an RR theorem. -/
def bicanonicalRRRank (g : ℕ) : ℕ := 3 * (g - 1)

theorem ordinary_symmetric_monomial_count (g : ℕ) :
    Fintype.card (OrdinarySymmetricMonomialIndices g) = g * (g + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

theorem ordinary_symmetric_monomial_count_real (g : ℕ) :
    (Fintype.card (OrdinarySymmetricMonomialIndices g) : ℝ) =
      (g : ℝ) * ((g : ℝ) + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.cast_choose_two]
  push_cast
  ring

/-- The rank excess factors into the two exceptional genera. -/
theorem ordinary_petri_rank_difference (g : ℕ) (hg : 1 ≤ g) :
    (Fintype.card (OrdinarySymmetricMonomialIndices g) : ℝ) -
      (bicanonicalRRRank g : ℝ) = ((g : ℝ) - 2) * ((g : ℝ) - 3) / 2 := by
  rw [ordinary_symmetric_monomial_count_real, bicanonicalRRRank, Nat.cast_mul,
    Nat.cast_sub hg]
  norm_num
  ring

/-- Equal source/target rank is special even though the corrected RR
coefficient calculation applies in every genus at least two. -/
theorem ordinary_petri_rank_match_iff (g : ℕ) (hg : 2 ≤ g) :
    Fintype.card (OrdinarySymmetricMonomialIndices g) = bicanonicalRRRank g ↔
      g = 2 ∨ g = 3 := by
  constructor
  · intro h
    have hc : (Fintype.card (OrdinarySymmetricMonomialIndices g) : ℝ) =
        (bicanonicalRRRank g : ℝ) := by exact_mod_cast h
    have hd := ordinary_petri_rank_difference g (by omega)
    have hp : ((g : ℝ) - 2) * ((g : ℝ) - 3) = 0 := by rw [hc] at hd; linarith
    rcases mul_eq_zero.mp hp with h2 | h3
    · left
      have hh : (g : ℝ) = 2 := by linarith
      exact_mod_cast hh
    · right
      have hh : (g : ℝ) = 3 := by linarith
      exact_mod_cast hh
  · rintro (rfl | rfl) <;> norm_num [ordinary_symmetric_monomial_count, bicanonicalRRRank]

/-- In higher genus the ordinary symmetric square has strictly more
monomials than the standard bicanonical target rank. -/
theorem ordinary_petri_rank_strict (g : ℕ) (hg : 4 ≤ g) :
    bicanonicalRRRank g < Fintype.card (OrdinarySymmetricMonomialIndices g) := by
  have hgr : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hp : (0 : ℝ) < ((g : ℝ) - 2) * ((g : ℝ) - 3) / 2 := by
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hd := ordinary_petri_rank_difference g (by omega)
  have hc : (bicanonicalRRRank g : ℝ) <
      (Fintype.card (OrdinarySymmetricMonomialIndices g) : ℝ) := by linarith
  exact_mod_cast hc

/-- Applying the calculation to a geometric target requires its standard
rank as an explicit input; no geometric multiplication map is asserted. -/
theorem ordinary_petri_rank_match_from_target (g targetRank : ℕ) (hg : 2 ≤ g)
    (hTarget : targetRank = 3 * (g - 1)) :
    Fintype.card (OrdinarySymmetricMonomialIndices g) = targetRank ↔ g = 2 ∨ g = 3 := by
  rw [hTarget]
  exact ordinary_petri_rank_match_iff g hg

end ArithCoh.Parshin.PrymCorrelatedPacket
