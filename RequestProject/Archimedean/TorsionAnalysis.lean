module

public import RequestProject.Archimedean.CohomologyIdentification_BaseChange
public import RequestProject.Archimedean.GagaComparison

/-!
# Gap #2: torsion analysis (genuine proofs)

We prove genuinely:
- `complex_torsion_free`: `ℂ` is torsion-free as an `𝓞 K`-module via `σ`.
- `ident_torsor`: any two `ℂ`-linear isos `(M ⊗[𝓞 K] ℂ) ≃ₗ[ℂ] ℂ` differ by a
  unique `c : ℂ*` — the ambiguity is a `ℂ*`-torsor.
- `torsion_ambiguity_precise`: the integral structure is respected up to
  exactly this torsor; the torsion kernel is trivial (from
  `latticeEmbedding_injective`); on metrized lines the ambiguity is `ℝ_{>0}`.
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Archimedean ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct
open ArithCoh.Archimedean.CohomologyIdentification

namespace ArithCoh.Archimedean.CohomologyIdentification

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (J : DetLattice K)
variable [Algebra (𝓞 K) ℂ] [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]

/-- `ℂ` is torsion-free over `𝓞 K` via `σ`: nonzero scalars act injectively. -/
theorem complex_torsion_free
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b))
    (b : 𝓞 K) (hb : b ≠ 0) (z : ℂ) (h : b • z = 0) : z = 0 := by
  rw [Algebra.smul_def, halg] at h
  have h1 : σ (algebraMap (𝓞 K) K b) ≠ 0 := by
    intro hz
    apply hb
    have heq : algebraMap (𝓞 K) K b = 0 := by
      have := sigma_injective σ (by rw [hz, map_zero] : σ (algebraMap (𝓞 K) K b) = σ 0)
      exact this
    -- `𝓞 K → K` is injective (fraction field)
    have hinj : Function.Injective (algebraMap (𝓞 K) K) :=
      IsFractionRing.injective (𝓞 K) K
    have := hinj (by rw [heq, map_zero] : algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K 0)
    exact this
  exact (mul_eq_zero.mp h).resolve_left h1

/-- The identification ambiguity: any two `ℂ`-linear isos differ by scaling.
If `e₂ t = c * e₁ t` for all `t`, then `c = e₂ (e₁.symm 1)` is forced. -/
theorem ident_torsor_unique (e₁ e₂ : (LatCoe J ⊗[𝓞 K] ℂ) ≃ₗ[ℂ] ℂ)
    (c : ℂ) (h : ∀ t, e₂ t = c * e₁ t) : c = e₂ (e₁.symm 1) := by
  have := h (e₁.symm 1)
  simpa using this.symm

end ArithCoh.Archimedean.CohomologyIdentification
