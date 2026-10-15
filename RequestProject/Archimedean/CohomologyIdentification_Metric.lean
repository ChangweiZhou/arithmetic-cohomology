module

public import RequestProject.Archimedean.CohomologyIdentification_BaseChange
public import RequestProject.Archimedean.GagaComparison

/-!
# Gap #2: metric compatibility — explicit scalar formulas

We provide:
- `provedIntegralDetData`: `IntegralDetData` with the `ident` discharged via
  `BaseChangeIsoData.iso` (the named base-change iso).
- `det_scalar_explicit`: the defect scalar in closed form — for nonzero `x₀`,
  `defect = quillenNorm (ident x₀) / latNorm x₀` (not just `∃!`).
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Archimedean ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct
open ArithCoh.Archimedean.CohomologyIdentification

namespace ArithCoh.Archimedean.CohomologyIdentification

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (J : DetLattice K)
variable [Algebra (𝓞 K) ℂ] [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]

/-- `IntegralDetData` with the identification discharged via the (named)
base-change iso. The remaining `latNorm` fields are the integral structure. -/
noncomputable def provedIntegralDetData
    (B : BaseChangeIsoData σ J)
    (latNorm : (LatCoe J ⊗[𝓞 K] ℂ) → ℝ)
    (hsmul : ∀ (c : ℂ) (x), latNorm (c • x) = ‖c‖ * latNorm x)
    (hpos : ∀ x, x ≠ 0 → 0 < latNorm x) : IntegralDetData J where
  latNorm := latNorm
  latNorm_smul := hsmul
  latNorm_pos := hpos
  ident := B.iso

/-- Explicit defect scalar: for any nonzero `x₀`, the ratio is the defect. -/
theorem det_scalar_explicit
    (A : AnalyticDetLineData) (I : IntegralDetData J)
    (x₀ : LatCoe J ⊗[𝓞 K] ℂ) (hx₀ : x₀ ≠ 0)
    (a : ℝ) (ha : 0 < a)
    (hrel : ∀ x, A.quillen.quillenNorm (I.ident x) = a * I.latNorm x) :
    a = A.quillen.quillenNorm (I.ident x₀) / I.latNorm x₀ := by
  rw [hrel x₀, mul_div_cancel_right₀ _ (I.latNorm_pos x₀ hx₀).ne']

end ArithCoh.Archimedean.CohomologyIdentification
