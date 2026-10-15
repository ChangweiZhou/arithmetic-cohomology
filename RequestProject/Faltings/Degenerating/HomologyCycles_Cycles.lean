module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Symplectic

/-!
# Homology and cycles — the cycle system (§4, part 2)

The paper's cycle construction on the degenerating family: vertex loops
`a_{i,v}, b_{i,v}` realizing the standard intersection matrix on each
component; edge loops `a_e` and paths `b_e` adjusted to have intersection
`0` with all vertex cycles, the `b_e` mutually orthogonal; graph cycles
`a_k = a_{e_k}`, `b_k = Σ_e ρ_{k,e} b_e` completing a symplectic basis.
All intersection relations are recorded as fields.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- The complete cycle system with the paper's intersection relations. -/
public structure CycleData extends CycleShape where
  /-- Intersection pairing on all cycles. -/
  ipair : CycleShape.Idx toCycleShape → CycleShape.Idx toCycleShape → ℤ
  /-- Antisymmetry. -/
  ipair_anti : ∀ x y, ipair x y = -ipair y x
  /-- Vertex `a`-loops mutually orthogonal. -/
  vert_aa : ∀ (v : Fin toCycleShape.nV) (i j : Fin (toCycleShape.gv v)),
    ipair (Sum.inl ⟨v, Sum.inl i⟩) (Sum.inl ⟨v, Sum.inl j⟩) = 0
  /-- Vertex `b`-loops mutually orthogonal. -/
  vert_bb : ∀ (v : Fin toCycleShape.nV) (i j : Fin (toCycleShape.gv v)),
    ipair (Sum.inl ⟨v, Sum.inr i⟩) (Sum.inl ⟨v, Sum.inr j⟩) = 0
  /-- Standard symplectic relations within each vertex. -/
  vert_ab : ∀ (v : Fin toCycleShape.nV) (i j : Fin (toCycleShape.gv v)),
    ipair (Sum.inl ⟨v, Sum.inl i⟩) (Sum.inl ⟨v, Sum.inr j⟩) =
      if i = j then 1 else 0
  /-- Cycles on distinct vertices are orthogonal. -/
  vert_cross : ∀ (v w : Fin toCycleShape.nV)
    (x : Fin (toCycleShape.gv v) ⊕ Fin (toCycleShape.gv v))
    (y : Fin (toCycleShape.gv w) ⊕ Fin (toCycleShape.gv w)),
    v ≠ w → ipair (Sum.inl ⟨v, x⟩) (Sum.inl ⟨w, y⟩) = 0
  /-- Graph `a`-loops mutually orthogonal. -/
  graph_aa : ∀ k l : Fin toCycleShape.r,
    ipair (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l)) = 0
  /-- Graph `b`-loops mutually orthogonal. -/
  graph_bb : ∀ k l : Fin toCycleShape.r,
    ipair (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr l)) = 0
  /-- Standard symplectic relations on the graph cycles. -/
  graph_ab : ∀ k l : Fin toCycleShape.r,
    ipair (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr l)) =
      if k = l then 1 else 0
  /-- Vertex cycles orthogonal to graph cycles (the paper's adjustment). -/
  cross_zero : ∀ (v : Fin toCycleShape.nV)
    (x : Fin (toCycleShape.gv v) ⊕ Fin (toCycleShape.gv v))
    (z : Fin toCycleShape.r ⊕ Fin toCycleShape.r),
    ipair (Sum.inl ⟨v, x⟩) (Sum.inr z) = 0
  /-- The chosen edges `e_1, …, e_r`. -/
  chosenEdges : Fin toCycleShape.r → Fin toCycleShape.nE
  /-- They are distinct. -/
  chosenEdges_injective : Function.Injective chosenEdges

end ArithCoh.Faltings.Degenerating.HomologyCycles
