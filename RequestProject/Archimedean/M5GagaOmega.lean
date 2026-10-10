module

public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticH0
public import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0
public import RequestProject.Archimedean.M5GagaRR
public import RequestProject.Archimedean.M5HodgeMetric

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

/-- The GAGA dimension identity, via Riemann–Roch (M5GagaRR).

There is a genus `g` and Riemann–Roch data `D` for the complex fibre (genus,
degree, Serre duality as named geometric inputs) with canonical class `ω`,
such that:
- the algebraic Euler characteristic satisfies `h⁰ − h¹ = deg − g + 1`
  (proved: `ArithCoh.Archimedean.CurveRRData.riemannRoch`), hence the
  algebraic `H⁰` of the canonical bundle has dimension `g`
  (proved: `CurveRRData.h0_canonical_eq_genus`);
- the analytic `H⁰` (the Dolbeault kernel `m5HolomorphicSections`) of `ω`
  is finite-dimensional of dimension `g`.

Together with the proved injectivity (`m5GagaComparisonMap_injective`), this
is the input for GAGA surjectivity. -/
def M5GagaDimensionIdentity (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (ω : C.X.Modules) : Prop :=
  ∃ g : ℕ, ∃ D : CurveRRData C.X.Modules, D.g = g ∧ D.K = ω ∧
    ∃ _ : FiniteDimensional ℂ ↥(m5HolomorphicSections C σ hSmooth ω),
      Module.finrank ℂ ↥(m5HolomorphicSections C σ hSmooth ω) = g

end ArithCoh.Archimedean
