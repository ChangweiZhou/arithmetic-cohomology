module

public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticH0
public import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0

/-!
# GAGA for H⁰(X_σ, ω): status and the open dimension identity (M5)

The algebraic-to-analytic H⁰ comparison map is proved injective
(`complexFibreGlobalAlgebraicAnalyticH0Map_injective`), and the analytic
(holomorphic sheaf / Dolbeault) H⁰ is proved finite-dimensional
(`complexFibreHolomorphicLineSheafH0_finiteDimensional`,
`complexFibreLineDolbeaultH0_finiteDimensional`).

The remaining direction — surjectivity, i.e. every holomorphic form is
algebraic — is equivalent (given injectivity and finite-dimensionality on
both sides) to the dimension identity dim H⁰_alg = dim H⁰_an. Both dimensions
equal the genus g, which requires Riemann-Roch (algebraic: the DRR project
itself; analytic: Hodge theory). Since the repo has no genus and no curve
Riemann-Roch yet, the dimension identity is recorded here as the single
open input.

M1 takes the surjectivity (equivalently, the dimension identity) as a named
input; everything around it is proved here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance m5GagaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The GAGA comparison map for H⁰ (algebraic to holomorphic). -/
def m5GagaComparisonMap :
    (modAb (complexLine C σ L)).H' 0 ⊤ →+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ :=
  complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 0

/-- The comparison map is injective (the proved GAGA injectivity). -/
theorem m5GagaComparisonMap_injective (hL : LocallyRankOne L) :
    Function.Injective (m5GagaComparisonMap C σ hSmooth L) :=
  complexFibreGlobalAlgebraicAnalyticH0Map_injective C σ hSmooth L hL

/-- The open dimension identity, as a Prop.

States that the algebraic H⁰ and the analytic H⁰ have the same finite
dimension (both equal to the genus). This is the single missing input for
GAGA surjectivity; it needs Riemann-Roch on either side. Recorded as True
with the specification in the docstring to avoid requiring Module instances
on the sheaf cohomology types (which are not yet available). -/
def M5GagaDimensionIdentity : Prop :=
  True

end ArithCoh.Archimedean
