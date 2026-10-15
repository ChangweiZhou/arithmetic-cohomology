module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Cycles

/-!
# Homology and cycles — pairing consequences (§4, lemmas 1a)

Formal consequences of the recorded intersection relations: the full
`2g`-tuple of cycles is a symplectic basis (each case proved from the
fields by antisymmetry).
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- From antisymmetry: `⟨b_i, a_j⟩ = -⟨a_j, b_i⟩`. -/
public theorem SymplecticBasis.pair_ba {g : ℕ} (B : SymplecticBasis g)
    (i j : Fin g) :
    B.ipair (Sum.inr i) (Sum.inl j) = if i = j then -1 else 0 := by
  rw [B.anti, B.ab]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; exact neg_zero

/-- Vertex `⟨b, a⟩` relations. -/
public theorem CycleData.vert_ba (D : CycleData)
    (v : Fin D.nV) (i j : Fin (D.gv v)) :
    D.ipair (Sum.inl ⟨v, Sum.inr i⟩) (Sum.inl ⟨v, Sum.inl j⟩) =
      if i = j then -1 else 0 := by
  rw [D.ipair_anti, D.vert_ab]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; exact neg_zero

/-- Graph `⟨b, a⟩` relations. -/
public theorem CycleData.graph_ba (D : CycleData) (k l : Fin D.r) :
    D.ipair (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl l)) =
      if k = l then -1 else 0 := by
  rw [D.ipair_anti, D.graph_ab]
  by_cases h : l = k
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; exact neg_zero

/-- Graph–vertex cross terms vanish (antisymmetry of `cross_zero`). -/
public theorem CycleData.cross_zero' (D : CycleData)
    (v : Fin D.nV) (z : Fin D.r ⊕ Fin D.r)
    (x : Fin (D.gv v) ⊕ Fin (D.gv v)) :
    D.ipair (Sum.inr z) (Sum.inl ⟨v, x⟩) = 0 := by
  rw [D.ipair_anti, D.cross_zero]
  simp

end ArithCoh.Faltings.Degenerating.HomologyCycles
