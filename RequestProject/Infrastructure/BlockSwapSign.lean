import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The sign of the block swap `Fin (n + m) ≃ Fin (n + m)`

General infrastructure: exchanging a block of size `n` with a block of size `m` has sign
`(−1)^{mn}` (`sign_blockSwap`). The computation is the one in Mathlib's proof of
`Polynomial.resultant_comm`.
-/

open Equiv

namespace ArithCoh.Infrastructure

/-- The permutation of `Fin (n + m)` exchanging the two blocks (read back through `m + n = n + m`). -/
def blockSwap (n m : ℕ) : Perm (Fin (n + m)) :=
  (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)).trans
    (finCongr (add_comm n m)).symm

theorem sign_blockSwap {R : Type*} [CommRing R] (n m : ℕ) :
    ((Perm.sign (blockSwap n m) : ℤ) : R) = (-1) ^ (m * n) := by
  classical
  rw [blockSwap, Equiv.Perm.sign_eq_prod_prod_Ioi]
  dsimp
  simp only [Fin.cast_lt_cast, Units.coe_prod, apply_ite, Units.val_one, Units.val_neg,
    Int.reduceNeg, Int.cast_prod, Int.cast_one, Int.cast_neg]
  simp_rw [← finSumFinEquiv.prod_comp, ← Finset.prod_map_equiv finSumFinEquiv.symm]
  simp only [Equiv.symm_apply_apply, ← Fin.val_fin_lt, Equiv.symm_symm, Function.comp_apply,
    ← Finset.prod_ite_mem_eq (Finset.map _ _), Finset.mem_map_equiv, Finset.mem_Ioi,
    Fintype.prod_sum_type, finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.swap_inl,
    finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.swap_inr, add_lt_add_iff_left,
    ← ite_not (α := R) (p := _ < _) (y := 1), ← ite_and, and_not_self]
  simp [(Fin.isLt _).trans_le, (Fin.isLt _).le.trans, pow_mul]

end ArithCoh.Infrastructure
