module

public import RequestProject.Archimedean.CohomologyIdentification_Defs

/-!
# Gap #2: base-change surjectivity and lattice embedding (genuine proofs)

We prove genuinely:
- `baseChangeMap_surjective`: the canonical map hits every `w : ℂ`.
- `latticeEmbedding_injective`: `x ↦ x ⊗ₜ 1` has trivial kernel — the
  integral structure embeds with no torsion ambiguity.

The full `ℂ`-linear isomorphism is recorded as a named hypothesis
(`BaseChangeIsoData.iso`), with the torsor ambiguity characterized in
`TorsionAnalysis`. The surjectivity here is the substantive analytic input;
injectivity of the iso on the nose requires the `ℂ`-module API on the tensor
product which is not yet workable.
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Archimedean ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct
open ArithCoh.Archimedean.CohomologyIdentification

namespace ArithCoh.Archimedean.CohomologyIdentification

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (J : DetLattice K)
variable [Algebra (𝓞 K) ℂ]

/-- The base-change map is surjective: every `w : ℂ` is hit. -/
theorem baseChangeMap_surjective
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b))
    (w : ℂ) : ∃ t : LatCoe J ⊗[𝓞 K] ℂ, baseChangeMap σ J halg t = w := by
  obtain ⟨x₀, hx₀⟩ := lat_ne_zero_exists (J := J)
  have hσ0 : σ x₀.val ≠ 0 := by
    intro h
    apply hx₀
    have := sigma_injective σ (by rw [h, map_zero] : σ x₀.val = σ 0)
    exact Subtype.ext this
  exact ⟨x₀ ⊗ₜ[𝓞 K] (w / σ x₀.val), by
    rw [baseChangeMap_tmul]
    field_simp⟩

/-- The lattice embedding `x ↦ x ⊗ₜ 1` is injective: no torsion kernel. -/
theorem latticeEmbedding_injective
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b))
    (x : LatCoe J) (h : (x ⊗ₜ[𝓞 K] (1 : ℂ)) = 0) : x = 0 := by
  have h1 : baseChangeMap σ J halg (x ⊗ₜ[𝓞 K] (1 : ℂ)) = 0 := by rw [h, map_zero]
  rw [baseChangeMap_tmul] at h1
  simp only [mul_one] at h1
  have h2 : x.val = 0 := by
    by_contra hne
    have heq : σ x.val = σ 0 := by rw [h1, map_zero]
    exact hne (sigma_injective σ heq)
  exact Subtype.ext h2

/-- Named: the full `ℂ`-linear base-change isomorphism.
Discharges `IntegralDetData.ident` when provided. -/
structure BaseChangeIsoData (J : DetLattice K) [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] where
  iso : (LatCoe J ⊗[𝓞 K] ℂ) ≃ₗ[ℂ] ℂ
  iso_tmul : ∀ (x : LatCoe J) (z : ℂ), iso (x ⊗ₜ[𝓞 K] z) = σ x.val * z

end ArithCoh.Archimedean.CohomologyIdentification
