import FaltingsRRComplexFibreConnectedPole
import RequestProject.Archimedean.ComplexFibreMittagLeffler

/-! # Base-point-freeness of the canonical system on `X_σ` (MDol + connectedness)

Combines `complexFibreCanonicalBasePointFreeness_holds` (Mittag-Leffler, needs a preconnected
`X_σ`) with `complexRationalPoint_preconnected` (from geometric irreducibility). This discharges
the hypothesis `hbpf` of `complexFibreArakelovAreaDensity` whenever the genus is positive. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hGI : GeometricallyIrreducible (genericFibreMap C))

include hGI in
/-- **hbpf discharged**: for `g ≥ 1` and a geometrically irreducible generic fibre, the
holomorphic one-forms on `X_σ` have no common zero. -/
theorem complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) :
    ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth :=
  letI : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
  haveI := complexRationalPoint_preconnected C σ hSmooth hGI
  complexFibreCanonicalBasePointFreeness_holds C σ hSmooth hg

end ArithCoh.Faltings.RiemannRochConstruction
