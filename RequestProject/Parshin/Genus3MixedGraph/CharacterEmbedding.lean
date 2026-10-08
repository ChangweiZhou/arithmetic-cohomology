import RequestProject.Parshin.Genus3MixedGraph.CharacterDimension

/-! Embed each coefficient kernel injectively into actual edge flows. Its
image consists of cycles and has the computed finrank. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

private theorem mode_origin : ∀ k : Label,
    bridgeMode k (Sum.inr (0,0,0))=1 ∧ loopMode k (Sum.inr (0,0,0))=0 ∧
    bridgeMode k (Sum.inl (0,0))=0 ∧
    loopMode k (Sum.inl (0,0))=(if loopSurvives k then 1 else 0) := by decide +kernel

def cycleEmbedding (k : Label) : cycleSpace k →ₗ[ℝ] (Edge → ℝ) where
  toFun z := modeChain k z.val
  map_add' := by intro z w; funext e; simp [modeChain]; ring
  map_smul' := by intro r z; funext e; simp [modeChain]; ring

theorem cycleEmbedding_injective (k : Label) : Function.Injective (cycleEmbedding k) := by
  intro z w he
  have h:=mode_origin k
  have hp:=congrFun he (Sum.inr (0,0,0))
  change modeChain k z.val _=modeChain k w.val _ at hp
  simp only [modeChain,h.1,h.2.1,Int.cast_one,Int.cast_zero,mul_one,mul_zero,add_zero] at hp
  apply Subtype.ext
  apply Prod.ext hp
  by_cases hl : loopSurvives k
  · have hq:=congrFun he (Sum.inl (0,0))
    change modeChain k z.val _=modeChain k w.val _ at hq
    simpa [modeChain,h.2.2.1,h.2.2.2,hl] using hq
  · have hz:=z.property.1 hl
    have hw:=w.property.1 hl
    exact hz.trans hw.symm

def actualSectorCycles (k : Label) : Submodule ℝ (Edge → ℝ) :=
  LinearMap.range (cycleEmbedding k)

theorem actualSectorCycles_finrank (k : Label) :
    Module.finrank ℝ (actualSectorCycles k)=sectorRank k := by
  rw [actualSectorCycles,LinearMap.finrank_range_of_inj (cycleEmbedding_injective k),cycleSpace_finrank]

theorem actualSectorCycles_are_cycles (k : Label) (f : Edge → ℝ)
    (hf : f∈actualSectorCycles k) (v : Vertex) : divergence src dst f v=0 := by
  obtain ⟨z,hz⟩:=hf
  rw [←hz]
  exact ((cycleConditions_iff_boundary k z.val).mp z.property).2 v

theorem actualSectorCensus_zero :
    (Finset.univ.filter fun k : Label => k≠0 ∧ Module.finrank ℝ (actualSectorCycles k)=0).card=9 := by
  simp_rw [actualSectorCycles_finrank]
  exact rankCensus_zero

theorem actualSectorCensus_one :
    (Finset.univ.filter fun k : Label => k≠0 ∧ Module.finrank ℝ (actualSectorCycles k)=1).card=36 := by
  simp_rw [actualSectorCycles_finrank]
  exact rankCensus_one

theorem actualSectorCensus_two :
    (Finset.univ.filter fun k : Label => k≠0 ∧ Module.finrank ℝ (actualSectorCycles k)=2).card=18 := by
  simp_rw [actualSectorCycles_finrank]
  exact rankCensus_two

end ArithCoh.Parshin.Genus3MixedGraph
