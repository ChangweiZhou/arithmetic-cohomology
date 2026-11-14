module

public import RequestProject.Jorgenson.Degeneration.GluingAtlas

/-! # Restricting a lifted chart to a smaller open piece

The smaller exterior's lifted charts are restrictions of the already checked
fiber charts. This preserves membership in the maximal holomorphic atlas
without changing the fiber or postulating a new complex structure.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.OpenGluing

variable {X M H : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace H] [Nonempty H]

theorem inclusion_comp_openEmbedding {U V : Opens X} (hUV : U ≤ V) {f : V → M}
    (hf : IsOpenEmbedding f) : IsOpenEmbedding (f ∘ Set.inclusion hUV) :=
  hf.comp (.inclusion hUV (U.isOpen.preimage continuous_subtype_val))

theorem lifted_subtype_restriction {U V : Opens X} (hUV : U ≤ V)
    (hU : Nonempty U) (hV : Nonempty V) {f : V → M} (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph X H) :
    (e.subtypeRestr hU).lift_openEmbedding (inclusion_comp_openEmbedding hUV hf) ≈
      ((e.subtypeRestr hV).lift_openEmbedding hf).restr (Set.range (f ∘ Set.inclusion hUV)) := by
  have hopen := (inclusion_comp_openEmbedding hUV hf).isOpenMap.isOpen_range
  constructor
  · rw [OpenPartialHomeomorph.restr_source' _ _ hopen]
    simp only [OpenPartialHomeomorph.lift_openEmbedding_source]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨Set.inclusion hUV x, hx, rfl⟩, ⟨x,rfl⟩⟩
    · rintro ⟨⟨y, hy, hey⟩, ⟨x, hex⟩⟩
      have h : y = Set.inclusion hUV x := hf.injective (hey.trans hex.symm)
      subst y
      exact ⟨x, hy, hex⟩
  · intro p hp
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    change (e.subtypeRestr hU).lift_openEmbedding (inclusion_comp_openEmbedding hUV hf)
        ((f ∘ Set.inclusion hUV) x) =
      (e.subtypeRestr hV).lift_openEmbedding hf (f (Set.inclusion hUV x))
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl

theorem lifted_subtype_mem_maximalAtlas [ChartedSpace H M]
    (G : StructureGroupoid H) [ClosedUnderRestriction G] {U V : Opens X} (hUV : U ≤ V)
    (hU : Nonempty U) (hV : Nonempty V) {f : V → M} (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph X H)
    (he : (e.subtypeRestr hV).lift_openEmbedding hf ∈ G.maximalAtlas M) :
    (e.subtypeRestr hU).lift_openEmbedding (inclusion_comp_openEmbedding hUV hf) ∈ G.maximalAtlas M :=
  G.mem_maximalAtlas_of_eqOnSource (lifted_subtype_restriction hUV hU hV hf e)
    (restr_mem_maximalAtlas G he (inclusion_comp_openEmbedding hUV hf).isOpenMap.isOpen_range)

end ArithCoh.Jorgenson.Degeneration.OpenGluing
