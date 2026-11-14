module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspExteriorMatch

/-! # Identifying actual lifted metric charts with original-chart restrictions -/

@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Conformal

/-- A chart lifted along an actual open embedding is the corresponding original chart restricted
    to that embedding's image, provided its coordinate and domain identities are proved. -/
theorem liftedChart_eq_original_restriction
    {U M : Type*} [TopologicalSpace U] [TopologicalSpace M] {f : U → M}
    (hf : IsOpenEmbedding f) (e : OpenPartialHomeomorph U ℂ)
    (E : OpenPartialHomeomorph M ℂ)
    (hs : ∀ x, x ∈ e.source ↔ f x ∈ E.source)
    (hv : ∀ x ∈ e.source, e x = E (f x)) :
    e.lift_openEmbedding hf ≈ E.restr (range f) := by
  constructor
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source,
      OpenPartialHomeomorph.restr_source' _ _ hf.isOpenMap.isOpen_range]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hs x).mp hx, ⟨x, rfl⟩⟩
    · rintro ⟨hp, x, rfl⟩
      exact ⟨x, (hs x).mpr hp, rfl⟩
  · intro p hp
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact hv x hx

end ArithCoh.Jorgenson.Degeneration.Conformal
