module

public import RequestProject.Jorgenson.Surface.PaperJP1SpectrumScalar

/-!
# Normalization test (a), unconditional: `J(P¹) = a(0)`

Both eigenspace identifications of `PaperJP1.lean` are proved
(`PaperJP1SpectrumScalar.p1ScalarSpectrumIdentification`,
`PaperJP1SpectrumSpin.p1SpinSpectrumIdentification`): the positive spectrum of `4 • ∂̄*∂̄`
(AtlasPort) on `O` over `(P¹, µ_ah)` is `n(n+1)`, multiplicity `2n+1` (`n ≥ 1`), and on
`S = O(−1)` with the metric `ρ^{1/2}` it is `(k+1)²`, multiplicity `2(k+1)` (`k ≥ 0`).

Hence `p1PaperJ_eq_a0_uncond`: Jorgenson's `J` of `(P¹, µ_ah, O(−1))` in the paper's
normalization is `a(0)` (Definition 1.3 = Theorem 6.3), with the naive AtlasPort expression off by
`4 log 2`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.P1

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum
open ArithCoh.Jorgenson.ForwardSphere ArithCoh.Archimedean.Wentworth

/-- **Normalization test (a), unconditional.** -/
theorem p1PaperJ_eq_a0_uncond :
    p1PaperJ = deligneA0Jorgenson 0 ∧
    p1PaperJ = jorgensonA0 zetaPrimeNegOne ∧
    p1PaperJ = -24 * zetaPrimeNegOne + 1 - 2 * Real.log 2 - 2 * Real.log (2 * Real.pi) ∧
    p1NaiveJ = jorgensonA0 zetaPrimeNegOne + 4 * Real.log 2 :=
  p1PaperJ_eq_a0 p1ScalarSpectrumIdentification p1SpinSpectrumIdentification

end ArithCoh.Archimedean.AtlasPort.PaperJ.P1
