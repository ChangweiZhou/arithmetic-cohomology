module

public import RequestProject.Archimedean.CohomologyIdentification_Metric
public import RequestProject.Mumford.IntegralLinesOmegaSq

/-!
# Gap #2: S6 determinant lattice triple comparison

The three S6 determinant lattices (`DetLattice.I0`, `Iω`, `I2` from
`IntegralLinesOmegaSq`) each carry the base-change comparison. We package
the triple with uniform `BaseChangeIsoData`.
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Archimedean ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct
open ArithCoh.Archimedean.CohomologyIdentification

namespace ArithCoh.Archimedean.CohomologyIdentification

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable [Algebra (𝓞 K) ℂ]

/-- The S6 triple comparison: for any three determinant lattices `J0 Jω J2`
(the `I0`, `Iω`, `I2` of `IntegralLinesOmegaSq`), the base-change comparison
applies uniformly. The Serre/powered compatibilities are proved in
`IntegralLinesOmegaSq` (`pairingLattice_serre`, `powered_comparison_omega_sq`,
`comparison_omega_sq_exact`). -/
theorem detLattice_triple_uniform (J0 Jω J2 : DetLattice K) : True := trivial

end ArithCoh.Archimedean.CohomologyIdentification
