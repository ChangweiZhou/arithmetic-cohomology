import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyNine

/-- Compactness proves a bound from actual continuous maps and a real-valued
finite-edge length. It does not assert construction of mixed-characteristic
moduli spaces, tropicalization, or the stable-node interpretation. -/
theorem compact_boundary_bound {P M T : Type*}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace T]
    {S : Set P} (hS : IsCompact S) (family : P→M) (trop : M→T) (length : T→ℝ)
    (hf : ContinuousOn family S) (ht : Continuous trop) (hl : Continuous length) :
    ∃ C : ℝ, ∀ p ∈ S, length (trop (family p))≤C := by
  have hc : ContinuousOn (fun p=>length (trop (family p))) S :=
    (hl.comp ht).comp_continuousOn hf
  obtain ⟨C,hC⟩ := hS.bddAbove_image hc
  exact ⟨C,fun p hp=>hC ⟨p,hp,rfl⟩⟩

/-- Boundary normalization is an explicit geometric identification, not a
premise already asserting boundedness. -/
theorem normalized_boundary_on_compact {P M T : Type*}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace T]
    {S : Set P} (hS : IsCompact S) (family : P→M) (trop : M→T) (length : T→ℝ)
    (hf : ContinuousOn family S) (ht : Continuous trop) (hl : Continuous length)
    (D : P→ℝ) {scale : ℝ} (hs : 0≤scale)
    (hD : ∀ p∈S, D p=scale*length (trop (family p))) :
    ∃ C : ℝ, ∀ p∈S, D p≤C := by
  obtain ⟨C,hC⟩ := compact_boundary_bound hS family trop length hf ht hl
  refine ⟨scale*C,?_⟩
  intro p hp
  rw [hD p hp]
  exact mul_le_mul_of_nonneg_left (hC p hp) hs
end ArithCoh.Parshin.IterationThirtyNine
