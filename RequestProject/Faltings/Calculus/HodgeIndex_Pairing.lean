module

/-
  HodgeIndex_Pairing.lean — abstract Arakelov intersection pairing.

  The symmetric bilinear intersection form on a real vector space of
  Arakelov divisors (Faltings §5). Deep geometry is a named interface.
-/

public import Mathlib

namespace FaltingsCalculus

/-- Abstract Arakelov intersection pairing on a real vector space. -/
public structure ArakelovPairing (V : Type*) [AddCommGroup V] [Module ℝ V] where
  pair : V → V → ℝ
  pair_symm : ∀ x y, pair x y = pair y x
  pair_add_left : ∀ x y z, pair (x + y) z = pair x z + pair y z
  pair_smul_left : ∀ (c : ℝ) x y, pair (c • x) y = c * pair x y

namespace ArakelovPairing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (P : ArakelovPairing V)

public theorem pair_add_right (x y z : V) :
    P.pair x (y + z) = P.pair x y + P.pair x z := by
  rw [P.pair_symm x (y + z), P.pair_add_left, P.pair_symm y x, P.pair_symm z x]

public theorem pair_smul_right (c : ℝ) (x y : V) :
    P.pair x (c • y) = c * P.pair x y := by
  rw [P.pair_symm x (c • y), P.pair_smul_left, P.pair_symm y x]

public theorem pair_zero_left (x : V) : P.pair 0 x = 0 := by
  have h := P.pair_add_left 0 0 x
  rw [add_zero] at h
  linarith

public theorem pair_neg_left (x y : V) : P.pair (-x) y = -P.pair x y := by
  have h := P.pair_add_left x (-x) y
  rw [add_neg_cancel, P.pair_zero_left] at h
  linarith

end ArakelovPairing

end FaltingsCalculus
