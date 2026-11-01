module

public import RequestProject.Jorgenson.Degeneration.GluingAtlas

/-! # Coordinate changes from a proved overlap relation

This version applies to a smaller open cover of an existing glued space.
No replacement of the original quotient carrier is necessary.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.OpenGluing

variable {X Y M H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace H] [Nonempty H]

theorem cross_lift_transition_of_relation (e : OpenPartialHomeomorph X Y)
    {l : X → M} {r : Y → M} (hl : IsOpenEmbedding l) (hr : IsOpenEmbedding r)
    (hrel : ∀ x y, l x = r y ↔ x ∈ e.source ∧ e x = y)
    (a : OpenPartialHomeomorph X H) (b : OpenPartialHomeomorph Y H) :
    (a.lift_openEmbedding hl).symm.trans (b.lift_openEmbedding hr) ≈ a.symm.trans (e.trans b) := by
  have hs : ((a.lift_openEmbedding hl).symm.trans (b.lift_openEmbedding hr)).source =
      (a.symm.trans (e.trans b)).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.lift_openEmbedding_symm,
      OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.symm_source]
    ext z
    constructor
    · rintro ⟨hz, y, hy, heq⟩
      have h := (hrel (a.symm z) y).mp heq.symm
      exact ⟨hz, h.1, by simpa only [Set.mem_preimage, h.2] using hy⟩
    · rintro ⟨hz, he, hb⟩
      exact ⟨hz, e (a.symm z), hb, ((hrel (a.symm z) (e (a.symm z))).mpr ⟨he,rfl⟩).symm⟩
  refine ⟨hs, ?_⟩
  intro z hz
  rw [hs] at hz
  have he : a.symm z ∈ e.source := hz.2.1
  change (b.lift_openEmbedding hr) (l (a.symm z)) = b (e (a.symm z))
  rw [(hrel (a.symm z) (e (a.symm z))).mpr ⟨he,rfl⟩]
  exact b.lift_openEmbedding_apply hr

end ArithCoh.Jorgenson.Degeneration.OpenGluing
