module

/-
  HodgeIndex_Defs.lean — fibre intersection data for Theorem 4a.

  From Faltings §5 (p.408): for F_v = Σ a_j C_j, the matrix
  M j k = (a_j C_j, a_k C_k) is symmetric, has zero row sums
  (from (C_j, F_v) = 0), non-negative off-diagonal, and F_v connected.
-/

public import Mathlib

namespace FaltingsCalculus

/-- Intersection matrix of a fibre's components. -/
public structure FibrePairing (r : ℕ) where
  M : Fin r → Fin r → ℝ
  symm : ∀ j k, M j k = M k j
  rowSum : ∀ j, ∑ k, M j k = 0
  offDiag_nonneg : ∀ j k, j ≠ k → 0 ≤ M j k

/-- Bilinear extension of the fibre pairing to coefficient vectors. -/
@[expose]
public def fibPair {r : ℕ} (M : Fin r → Fin r → ℝ) (b c : Fin r → ℝ) : ℝ :=
  ∑ j, ∑ k, b j * c k * M j k

/-- The quadratic form (self-pairing) on a fibre's component space. -/
@[expose]
public def quadForm {r : ℕ} (M : Fin r → Fin r → ℝ) (b : Fin r → ℝ) : ℝ :=
  fibPair M b b

public theorem fibPair_self {r : ℕ} (M : Fin r → Fin r → ℝ) (b : Fin r → ℝ) :
    fibPair M b b = quadForm M b := rfl

/-- Adjacency in the dual graph of the fibre. -/
@[expose]
public def FibreAdjacent {r : ℕ} (M : Fin r → Fin r → ℝ) (x y : Fin r) : Prop :=
  x ≠ y ∧ M x y ≠ 0

/-- The fibre F_v is connected ("zero only if all b_j are equal
since F_v is connected", p.408). -/
@[expose]
public def FibreConnected {r : ℕ} (M : Fin r → Fin r → ℝ) : Prop :=
  ∀ j k : Fin r, Relation.ReflTransGen (FibreAdjacent M) j k

end FaltingsCalculus
