module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Unitary comparison of actual partial-operator graphs

Adjoint graphs are compared through Mathlib's graph-adjoint theorem. Partial
composition is constructed from the two literal graphs, retaining both domain
conditions. No operator is defined by conjugation.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

section Adjoint

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- Inner-product preservation and an actual graph comparison imply the
corresponding comparison of the actual unbounded adjoints. -/
theorem linearPMapAdjoint_graph_unitary_iff
    (T : E →ₗ.[ℂ] F) (T' : E' →ₗ.[ℂ] F')
    (U : E ≃ₗᵢ[ℂ] E') (V : F ≃ₗᵢ[ℂ] F')
    (hT : Dense (T.domain : Set E)) (hT' : Dense (T'.domain : Set E'))
    (hgraph : ∀ x y, (x, y) ∈ T.graph ↔ (U x, V y) ∈ T'.graph)
    (y : F) (x : E) :
    (y, x) ∈ T.adjoint.graph ↔ (V y, U x) ∈ T'.adjoint.graph := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT,
    LinearPMap.adjoint_graph_eq_graph_adjoint hT',
    Submodule.mem_adjoint_iff, Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    obtain ⟨a, rfl⟩ := U.surjective a
    obtain ⟨b, rfl⟩ := V.surjective b
    simpa only [LinearIsometryEquiv.inner_map_map] using h a b ((hgraph a b).mpr hab)
  · intro h a b hab
    have he := h (U a) (V b) ((hgraph a b).mp hab)
    simpa only [LinearIsometryEquiv.inner_map_map] using he

theorem linearPMapAdjoint_domain_unitary_iff
    (T : E →ₗ.[ℂ] F) (T' : E' →ₗ.[ℂ] F')
    (U : E ≃ₗᵢ[ℂ] E') (V : F ≃ₗᵢ[ℂ] F')
    (hT : Dense (T.domain : Set E)) (hT' : Dense (T'.domain : Set E'))
    (hgraph : ∀ x y, (x, y) ∈ T.graph ↔ (U x, V y) ∈ T'.graph)
    (y : F) : y ∈ T.adjoint.domain ↔ V y ∈ T'.adjoint.domain := by
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨U x, (linearPMapAdjoint_graph_unitary_iff T T' U V hT hT' hgraph y x).mp hx⟩
  · rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := U.surjective x'
    exact ⟨x, (linearPMapAdjoint_graph_unitary_iff T T' U V hT hT' hgraph y x).mpr hx'⟩

end Adjoint

section Composition

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

/-- Literal composition relation of two partial operators; the middle
coordinate witnesses both actual domain conditions. -/
def linearPMapCompositionGraph (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] G) :
    Submodule ℂ (E × G) where
  carrier := {p | ∃ y : F, (p.1, y) ∈ T.graph ∧ (y, p.2) ∈ S.graph}
  zero_mem' := ⟨0, T.graph.zero_mem, S.graph.zero_mem⟩
  add_mem' := by
    rintro p q ⟨y, hTy, hSy⟩ ⟨z, hTz, hSz⟩
    exact ⟨y + z, T.graph.add_mem hTy hTz, S.graph.add_mem hSy hSz⟩
  smul_mem' := by
    rintro a p ⟨y, hTy, hSy⟩
    exact ⟨a • y, T.graph.smul_mem a hTy, S.graph.smul_mem a hSy⟩

theorem linearPMapCompositionGraph_mem
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] G) (x : E) (z : G) :
    (x, z) ∈ linearPMapCompositionGraph T S ↔
      ∃ y : F, (x, y) ∈ T.graph ∧ (y, z) ∈ S.graph := Iff.rfl

/-- Actual partial composition, defined from its literal graph relation. -/
def linearPMapActualComposition (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] G) : E →ₗ.[ℂ] G :=
  (linearPMapCompositionGraph T S).toLinearPMap

theorem linearPMapActualComposition_graph
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] G) :
    (linearPMapActualComposition T S).graph = linearPMapCompositionGraph T S := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x, z⟩ ⟨y, hTy, hSz⟩ hx
  have hy : y = 0 := T.graph_fst_eq_zero_snd hTy hx
  exact S.graph_fst_eq_zero_snd hSz hy

theorem linearPMapActualComposition_domain
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] G) (x : E) :
    x ∈ (linearPMapActualComposition T S).domain ↔
      ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ S.domain := by
  rw [LinearPMap.mem_domain_iff, linearPMapActualComposition_graph]
  constructor
  · rintro ⟨z, y, hTy, hSz⟩
    have hx := LinearPMap.mem_domain_of_mem_graph hTy
    have hy : T ⟨x, hx⟩ = y := T.mem_graph_snd_inj (T.mem_graph ⟨x, hx⟩) hTy rfl
    exact ⟨hx, hy.symm ▸ LinearPMap.mem_domain_of_mem_graph hSz⟩
  · rintro ⟨hx, hy⟩
    exact ⟨S ⟨T ⟨x, hx⟩, hy⟩, T ⟨x, hx⟩,
      T.mem_graph ⟨x, hx⟩, S.mem_graph ⟨T ⟨x, hx⟩, hy⟩⟩

theorem linearPMapCompositionGraph_unitary_iff
    {E' F' G' : Type*} [AddCommGroup E'] [Module ℂ E']
    [AddCommGroup F'] [Module ℂ F'] [AddCommGroup G'] [Module ℂ G']
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] G)
    (T' : E' →ₗ.[ℂ] F') (S' : F' →ₗ.[ℂ] G')
    (U : E ≃ₗ[ℂ] E') (V : F ≃ₗ[ℂ] F') (W : G ≃ₗ[ℂ] G')
    (hT : ∀ x y, (x, y) ∈ T.graph ↔ (U x, V y) ∈ T'.graph)
    (hS : ∀ y z, (y, z) ∈ S.graph ↔ (V y, W z) ∈ S'.graph)
    (x : E) (z : G) :
    (x, z) ∈ linearPMapCompositionGraph T S ↔
      (U x, W z) ∈ linearPMapCompositionGraph T' S' := by
  constructor
  · rintro ⟨y, hTy, hSy⟩
    exact ⟨V y, (hT x y).mp hTy, (hS y z).mp hSy⟩
  · rintro ⟨y', hTy', hSy'⟩
    obtain ⟨y, rfl⟩ := V.surjective y'
    exact ⟨y, (hT x y).mpr hTy', (hS y z).mpr hSy'⟩

end Composition

section Positive

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The literal adjoint-composition graph has its actual differential energy. -/
theorem linearPMapAdjointCompositionGraph_energy
    (T : E →ₗ.[ℂ] F) (hT : Dense (T.domain : Set E))
    {x z : E} {y : F}
    (hcomp : (x, z) ∈ linearPMapCompositionGraph T T.adjoint)
    (hxy : (x, y) ∈ T.graph) : ⟪x, z⟫_ℂ = ⟪y, y⟫_ℂ := by
  obtain ⟨w, hxw, hwz⟩ := hcomp
  have hwy : w = y := T.mem_graph_snd_inj hxw hxy rfl
  subst w
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT,
    Submodule.mem_adjoint_iff] at hwz
  exact (sub_eq_zero.mp (hwz x y hxy)).symm

end Positive

end ArithCoh.Archimedean
