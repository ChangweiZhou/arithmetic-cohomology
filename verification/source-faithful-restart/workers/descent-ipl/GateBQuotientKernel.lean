import GateBCoreLocalization

/-! A continuous map killing the ORIGINAL inertia generators kills their closed
normal kernel. This is the quotient step, not a geometric fixedness assumption. -/
noncomputable section
universe u v
namespace Iut.SourceFaithful.GateBQuotientKernel

/-- Continuous maps out of the actual prequotient descend once their values on
all original inertia generators are proved to be one. -/
theorem kernel_le_ker
    {P Ω : Type u} [Field P] [Field Ω] [Algebra P Ω] [IsGalois P Ω]
    (H : Subgroup (Ω ≃ₐ[P] Ω)) [CompactSpace H]
    (S : Set (Ω ≃ₐ[P] Ω)) (hSH : S ⊆ H)
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (f : H →* G) (hf : Continuous f)
    (hs : ∀ (s : H), s.val ∈ S → f s = 1) :
    GaloisPi1.kernel H S ≤ f.ker := by
  classical
  let K := f.ker.map H.subtype
  have hk : IsClosed (f.ker : Set H) := by
    change IsClosed (f ⁻¹' {1})
    exact isClosed_singleton.preimage hf
  have hK : IsClosed (K : Set (Ω ≃ₐ[P] Ω)) := by
    change IsClosed (H.subtype '' (f.ker : Set H))
    exact (hk.isCompact.image continuous_subtype_val).isClosed
  have hc : GaloisPi1.conjSet H S ⊆ K := by
    rintro _ ⟨h, hh, s, hss, rfl⟩
    let a : H := ⟨h, hh⟩
    let b : H := ⟨s, hSH hss⟩
    refine ⟨a * b * a⁻¹, ?_, rfl⟩
    change f (a * b * a⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs b hss, mul_one, mul_inv_cancel]
  have hcl : Subgroup.closure (GaloisPi1.conjSet H S) ≤ K :=
    by rw [Subgroup.closure_le]; exact hc
  have hn : GaloisPi1.ambientKernel H S ≤ K :=
    Subgroup.topologicalClosure_minimal _ hcl hK
  intro σ hσ
  change σ.val ∈ GaloisPi1.ambientKernel H S at hσ
  obtain ⟨τ, hτ, he⟩ := hn hσ
  have hτσ : τ = σ := Subtype.ext he
  rwa [← hτσ]

end Iut.SourceFaithful.GateBQuotientKernel
#print axioms Iut.SourceFaithful.GateBQuotientKernel.kernel_le_ker
