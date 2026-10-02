module

public import Mathlib

/-!
# Round 4E: the topological Krull dimension of a space with an open cover

`topologicalKrullDim_le_iSup_of_open_cover`: if `X = ⋃ᵢ Uᵢ` with every `Uᵢ` open, then
`dim X ≤ ⨆ᵢ dim Uᵢ`.  (A chain of irreducible closed sets is restricted to one `Uᵢ` meeting its
smallest member; nonempty open subsets of irreducible sets are dense, so strictness is kept.)
-/

@[expose] public section

open Set Order Topology TopologicalSpace

namespace ArithCoh.Projective

variable {X : Type*} [TopologicalSpace X]

/-- Restriction of an irreducible closed set meeting the open set `U`. -/
def irreducibleClosedsRestrict {U : Set X} (hU : IsOpen U) (Z : IrreducibleCloseds X)
    (hZ : ((Z : Set X) ∩ U).Nonempty) : IrreducibleCloseds U where
  carrier := Subtype.val ⁻¹' (Z : Set X)
  isIrreducible' := by
    refine ⟨?_, Z.isIrreducible.2.preimage hU.isOpenEmbedding_subtypeVal⟩
    obtain ⟨x, hxZ, hxU⟩ := hZ
    exact ⟨⟨x, hxU⟩, hxZ⟩
  isClosed' := Z.isClosed.preimage continuous_subtype_val

lemma irreducibleClosedsRestrict_lt {U : Set X} (hU : IsOpen U) {Z Z' : IrreducibleCloseds X}
    (hZ : ((Z : Set X) ∩ U).Nonempty) (hZ' : ((Z' : Set X) ∩ U).Nonempty) (h : Z < Z') :
    irreducibleClosedsRestrict hU Z hZ < irreducibleClosedsRestrict hU Z' hZ' := by
  have hle : (Z : Set X) ⊆ Z' := h.le
  refine lt_of_le_of_ne (fun x hx => hle hx) ?_
  intro heq
  have hset : (Z : Set X) ∩ U = (Z' : Set X) ∩ U := by
    ext x
    constructor
    · rintro ⟨hx, hxU⟩; exact ⟨hle hx, hxU⟩
    · rintro ⟨hx, hxU⟩
      have : (⟨x, hxU⟩ : U) ∈ irreducibleClosedsRestrict hU Z' hZ' := hx
      rw [← heq] at this
      exact ⟨this, hxU⟩
  have h1 : (Z' : Set X) ⊆ closure ((Z' : Set X) ∩ U) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen Z'.isIrreducible.2 hU hZ'
  rw [← hset] at h1
  have h2 : closure ((Z : Set X) ∩ U) ⊆ Z :=
    closure_minimal inter_subset_left Z.isClosed
  exact h.ne (le_antisymm hle (h1.trans h2) |> fun e => IrreducibleCloseds.ext e)

/-- **Topological Krull dimension and open covers.** -/
theorem topologicalKrullDim_le_iSup_of_open_cover {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    topologicalKrullDim X ≤ ⨆ i, topologicalKrullDim (U i) := by
  rw [topologicalKrullDim, Order.krullDim, iSup_le_iff]
  intro p
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨i, hi⟩ := hcov x
  have hne : ∀ k, ((p k : Set X) ∩ U i).Nonempty := fun k =>
    ⟨x, (p.monotone (Fin.zero_le k)) hx, hi⟩
  let q : LTSeries (IrreducibleCloseds (U i)) :=
    { length := p.length
      toFun := fun k => irreducibleClosedsRestrict (hU i) (p k) (hne k)
      step := fun k => irreducibleClosedsRestrict_lt (hU i) _ _ (p.step k) }
  calc (p.length : WithBot ℕ∞) = q.length := rfl
    _ ≤ topologicalKrullDim (U i) := LTSeries.length_le_krullDim q
    _ ≤ ⨆ i, topologicalKrullDim (U i) := le_iSup (fun i => topologicalKrullDim (U i)) i

end ArithCoh.Projective
