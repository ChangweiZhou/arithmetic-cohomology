module

public import Mathlib.Topology.Connected.Basic

/-! # Removing an open attachment with connected overlap

If an open union is connected and the overlap of its two pieces is
preconnected, deleting one open attachment cannot disconnect the other
open piece. This is used to remove the coordinate disks from the fixed
normalization, rather than assuming connectedness of the exterior.
-/

@[expose] public section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X]

/-- Connected overlap prevents an open attachment from connecting two
otherwise separated parts of an open subspace. -/
theorem isPreconnected_of_open_attachment {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (hst : IsPreconnected (s ∩ t)) (hunion : IsPreconnected (s ∪ t)) : IsPreconnected s := by
  intro u v hu hv hcover hsu hsv
  by_contra hempty
  let a := s ∩ u
  let b := s ∩ v
  have ha : IsOpen a := hs.inter hu
  have hb : IsOpen b := hs.inter hv
  have hab : Disjoint a b := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    exact hempty ⟨x, hxa.1, hxa.2, hxb.2⟩
  have hscover : s ⊆ a ∪ b := by
    intro x hx
    rcases hcover hx with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hstcover : s ∩ t ⊆ a ∪ b := fun x hx => hscover hx.1
  have impossible {c d : Set X} (hc : IsOpen c) (hd : IsOpen d) (hcd : Disjoint c d)
      (hcs : c ⊆ s) (hds : d ⊆ s) (hcov : s ⊆ c ∪ d)
      (hneC : c.Nonempty) (hneD : d.Nonempty) (hside : s ∩ t ⊆ c) : False := by
    have hnewcov : s ∪ t ⊆ (c ∪ t) ∪ d := by
      intro x hx
      rcases hx with hx | hx
      · rcases hcov hx with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · exact Or.inl (Or.inr hx)
    obtain ⟨x, hx, hxc, hxd⟩ := hunion (c ∪ t) d (hc.union ht) hd hnewcov
      (hneC.mono fun x hx => ⟨Or.inl (hcs hx), Or.inl hx⟩)
      (hneD.mono fun x hx => ⟨Or.inl (hds hx), hx⟩)
    rcases hxc with hxc | hxt
    · exact Set.disjoint_left.mp hcd hxc hxd
    · exact Set.disjoint_left.mp hcd (hside ⟨hds hxd, hxt⟩) hxd
  rcases hst.subset_or_subset ha hb hab hstcover with h | h
  · exact impossible ha hb hab (fun x hx => hx.1) (fun x hx => hx.1) hscover hsu hsv h
  · exact impossible hb ha hab.symm (fun x hx => hx.1) (fun x hx => hx.1)
      (by simpa only [union_comm] using hscover) hsv hsu h

end ArithCoh.Jorgenson.Degeneration.Plumbing
