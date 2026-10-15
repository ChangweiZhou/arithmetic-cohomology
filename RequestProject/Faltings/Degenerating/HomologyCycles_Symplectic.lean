module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Homology and cycles — symplectic linear algebra (§4, part 1)

Faltings, "Arakelov geometry on degenerating curves" (Crelle 771 (2021)),
§4, first paragraph: a symplectic basis `a_1, …, a_g, b_1, …, b_g` of
`H_1(C, ℤ)` with `⟨a_j, b_j⟩ = 1`, all other intersection numbers zero.
Plus the combinatorial shape of the degeneration (`nV` vertices of
genera `gv`, `nE` edges, `r` loops in the dual graph, `r + Σ_v g_v = g`).
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- A symplectic basis of `H_1` of a genus-`g` curve: intersection
pairing on the `2g` generators with the standard relations. -/
public structure SymplecticBasis (g : ℕ) where
  /-- The intersection pairing on the `2g` generators. -/
  ipair : (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ
  /-- Antisymmetry of the intersection pairing. -/
  anti : ∀ x y, ipair x y = -ipair y x
  /-- `a`-loops are mutually orthogonal. -/
  aa : ∀ i j, ipair (Sum.inl i) (Sum.inl j) = 0
  /-- `b`-loops are mutually orthogonal. -/
  bb : ∀ i j, ipair (Sum.inr i) (Sum.inr j) = 0
  /-- The standard symplectic relations. -/
  ab : ∀ i j, ipair (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0

/-- The combinatorial shape of the degeneration: `nV` vertices with
genera `gv`, `nE` edges (nodes), `r` loops in the dual graph. -/
public structure CycleShape where
  nV : ℕ
  gv : Fin nV → ℕ
  g : ℕ
  nE : ℕ
  r : ℕ
  rank_eq : r + ∑ v : Fin nV, gv v = g

/-- Full cycle index: vertex cycles `(a_{i,v}, b_{i,v})` plus graph
cycles `(a_k, b_k)`. -/
public def CycleShape.Idx (S : CycleShape) : Type :=
  (Σ v : Fin S.nV, (Fin (S.gv v) ⊕ Fin (S.gv v))) ⊕ (Fin S.r ⊕ Fin S.r)

/-- `a`-cycle index (also indexing the differential basis
`α_{i,v}, α_k`): vertex `a`-cycles plus graph `a`-cycles. The
`b`-cycles are in canonical bijection with these. -/
public def CycleShape.ABIdx (S : CycleShape) : Type :=
  (Σ v : Fin S.nV, Fin (S.gv v)) ⊕ Fin S.r

/-- Fintype instance for the `a`-cycle index. -/
public instance CycleShape.ABIdx.fintype (S : CycleShape) :
    Fintype (CycleShape.ABIdx S) := by
  unfold CycleShape.ABIdx
  infer_instance

end ArithCoh.Faltings.Degenerating.HomologyCycles
