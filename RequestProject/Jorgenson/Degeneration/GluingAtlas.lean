module

public import RequestProject.Jorgenson.Degeneration.PlumbingGluing
public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Coordinate transitions on the actual open gluing

The cross-piece coordinate transition is the original gluing map read in
coordinates. This identifies the transition on the constructed quotient,
not on an independently assumed manifold.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.OpenGluing

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace H] [Nonempty H]

theorem cross_lift_transition (e : OpenPartialHomeomorph X Y)
    (f : OpenPartialHomeomorph X H) (g : OpenPartialHomeomorph Y H) :
    (f.lift_openEmbedding (left_openEmbedding e)).symm.trans
      (g.lift_openEmbedding (right_openEmbedding e)) ≈ f.symm.trans (e.trans g) := by
  have hs : ((f.lift_openEmbedding (left_openEmbedding e)).symm.trans
      (g.lift_openEmbedding (right_openEmbedding e))).source =
        (f.symm.trans (e.trans g)).source := by
    simp only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.lift_openEmbedding_symm,
      OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.symm_source]
    ext z
    constructor
    · rintro ⟨hz, y, hy, heq⟩
      have h := (left_eq_right e (f.symm z) y).mp heq.symm
      exact ⟨hz, h.1, by simpa only [Set.mem_preimage, h.2] using hy⟩
    · rintro ⟨hz, he, hg⟩
      refine ⟨hz, e (f.symm z), hg, ?_⟩
      exact ((left_eq_right e (f.symm z) (e (f.symm z))).mpr ⟨he, rfl⟩).symm
  refine ⟨hs, ?_⟩
  intro z hz
  rw [hs] at hz
  have he : f.symm z ∈ e.source := hz.2.1
  change (g.lift_openEmbedding (right_openEmbedding e)) (left e (f.symm z)) = g (e (f.symm z))
  rw [(left_eq_right e (f.symm z) (e (f.symm z))).mpr ⟨he, rfl⟩]
  exact g.lift_openEmbedding_apply (right_openEmbedding e)

omit [Nonempty H] in
/-- Restricting an already allowed transition to a smaller open source is
allowed. Pointwise agreement on that source is enough. -/
theorem groupoid_mem_of_source_subset (G : StructureGroupoid H) [ClosedUnderRestriction G]
    {e e' : OpenPartialHomeomorph H H} (he : e ∈ G)
    (hs : e'.source ⊆ e.source) (hf : EqOn e' e e'.source) : e' ∈ G := by
  apply G.mem_of_eqOnSource (closedUnderRestriction' he e'.open_source)
  constructor
  · simp only [OpenPartialHomeomorph.restr_source, e'.open_source.interior_eq]
    exact (Set.inter_eq_right.mpr hs).symm
  · intro x hx
    exact hf hx

omit [Nonempty H] in
/-- A branch transition controls the full transition where the gluing map
agrees with that branch. -/
theorem transition_branch_restr (G : StructureGroupoid H) [ClosedUnderRestriction G]
    (f : OpenPartialHomeomorph X H) (g : OpenPartialHomeomorph Y H)
    (e b : OpenPartialHomeomorph X Y)
    (hb : f.symm.trans (b.trans g) ∈ G) (heq : EqOn e b b.source) :
    (f.symm.trans (e.trans g)).restr (f.target ∩ f.symm ⁻¹' b.source) ∈ G := by
  have hs : IsOpen (f.target ∩ f.symm ⁻¹' b.source) :=
    f.symm.isOpen_inter_preimage b.open_source
  apply groupoid_mem_of_source_subset G hb
  · intro z hz
    rw [OpenPartialHomeomorph.restr_source' _ _ hs] at hz
    have hm : z ∈ f.target ∧ f.symm z ∈ e.source ∧ e (f.symm z) ∈ g.source := hz.1
    have hbranch : f.symm z ∈ b.source := hz.2.2
    change z ∈ f.target ∧ f.symm z ∈ b.source ∧ b (f.symm z) ∈ g.source
    exact ⟨hm.1, hbranch, by simpa only [heq hbranch] using hm.2.2⟩
  · intro z hz
    rw [OpenPartialHomeomorph.restr_source' _ _ hs] at hz
    change g (e (f.symm z)) = g (b (f.symm z))
    rw [heq hz.2.2]

omit [Nonempty H] in
/-- The disjoint union of two allowable branch transitions remains allowable.
This uses groupoid locality on the two open branch domains. -/
theorem transition_disjointUnion (G : StructureGroupoid H) [ClosedUnderRestriction G]
    (f : OpenPartialHomeomorph X H) (g : OpenPartialHomeomorph Y H)
    (a b : OpenPartialHomeomorph X Y)
    [∀ x, Decidable (x ∈ a.source)] [∀ y, Decidable (y ∈ a.target)]
    (hs : Disjoint a.source b.source)
    (ht : Disjoint a.target b.target)
    (ha : f.symm.trans (a.trans g) ∈ G) (hb : f.symm.trans (b.trans g) ∈ G) :
    f.symm.trans ((a.disjointUnion b hs ht).trans g) ∈ G := by
  classical
  let e := a.disjointUnion b hs ht
  have hea : EqOn e a a.source := by
    intro x hx
    change (if x ∈ a.source then a x else b x) = a x
    exact if_pos hx
  have heb : EqOn e b b.source := by
    intro x hx
    change (if x ∈ a.source then a x else b x) = b x
    exact if_neg (fun h => Set.disjoint_left.mp hs h hx)
  apply G.locality
  intro z hz
  have hmem : z ∈ f.target ∧ f.symm z ∈ e.source ∧ e (f.symm z) ∈ g.source := hz
  have hsource : f.symm z ∈ a.source ∪ b.source := hmem.2.1
  rcases hsource with h | h
  · exact ⟨f.target ∩ f.symm ⁻¹' a.source, f.symm.isOpen_inter_preimage a.open_source,
      ⟨hmem.1, h⟩, transition_branch_restr G f g e a ha hea⟩
  · exact ⟨f.target ∩ f.symm ⁻¹' b.source, f.symm.isOpen_inter_preimage b.open_source,
      ⟨hmem.1, h⟩, transition_branch_restr G f g e b hb heb⟩

end ArithCoh.Jorgenson.Degeneration.OpenGluing
