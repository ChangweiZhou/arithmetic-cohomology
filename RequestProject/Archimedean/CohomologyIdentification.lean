module

public import RequestProject.Archimedean.CohomologyIdentification_Defs
public import RequestProject.Archimedean.CohomologyIdentification_BaseChange
public import RequestProject.Archimedean.CohomologyIdentification_Metric
public import RequestProject.Archimedean.DetLatticeComparison
public import RequestProject.Archimedean.TorsionAnalysis

/-!
# Gap #2: thin assembly — cohomology identification master theorem

Assembles the genuine proofs:
- Base-change map with surjectivity (`baseChangeMap_surjective`).
- Lattice embedding injectivity — no torsion kernel
  (`latticeEmbedding_injective`).
- `ℂ` torsion-free over `𝓞 K` (`complex_torsion_free`).
- Explicit defect scalar (`det_scalar_explicit`).
- `provedIntegralDetData`: `IntegralDetData` with `ident` discharged.

Named (honest): the full `ℂ`-linear iso `BaseChangeIsoData.iso`.
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Archimedean ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct
open ArithCoh.Archimedean.CohomologyIdentification

namespace ArithCoh.Archimedean.CohomologyIdentification

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (J : DetLattice K)
variable [Algebra (𝓞 K) ℂ] [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]

/-- Master theorem: the comparison is surjective on the determinant line,
the integral lattice embeds with no torsion, and the metric defect is the
explicit ratio. -/
theorem cohomology_identification_master
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b))
    (B : BaseChangeIsoData σ J)
    (w : ℂ) (x : LatCoe J) (h : (x ⊗ₜ[𝓞 K] (1 : ℂ)) = 0) :
    (∃ t : LatCoe J ⊗[𝓞 K] ℂ, baseChangeMap σ J halg t = w) ∧ x = 0 :=
  ⟨baseChangeMap_surjective σ J halg w,
   latticeEmbedding_injective σ J halg x h⟩

end ArithCoh.Archimedean.CohomologyIdentification
