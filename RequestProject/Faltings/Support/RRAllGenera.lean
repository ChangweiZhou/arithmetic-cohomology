module

public import RequestProject.Faltings.Support.RRGenusZero
public import RequestProject.Archimedean.ComplexFibreAnalyticRRGeneral

/-!
# Analytic Riemann–Roch on `X_σ` for every genus

`complexFibreAnalyticRiemannRoch_all`: on a compact connected `X_σ`,
`h⁰(D) − h⁰(K − D) = deg D − g + 1` for every divisor `D`, with no hypothesis on the genus.
It combines `complexFibreAnalyticRiemannRoch_of_genus_pos` (`g ≥ 1`) and
`complexFibreAnalyticRiemannRoch_of_genus_zero` (`g = 0`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance analyticRRAllGeneraPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- **Analytic Riemann–Roch on a connected `X_σ`, every genus.** -/
theorem complexFibreAnalyticRiemannRoch_all [ConnectedSpace (ComplexRationalPoint C σ)] :
    ComplexFibreAnalyticRiemannRoch C σ hSmooth := by
  rcases Nat.eq_zero_or_pos (complexFibreAnalyticGenus C σ hSmooth) with hg | hg
  · exact complexFibreAnalyticRiemannRoch_of_genus_zero C σ hSmooth hg
  · exact complexFibreAnalyticRiemannRoch_of_genus_pos C σ hSmooth hg

/-- **The descent step holds on a connected `X_σ` for every genus.** -/
theorem complexFibreAnalyticRRDescent_all [ConnectedSpace (ComplexRationalPoint C σ)] :
    ComplexFibreAnalyticRRDescent C σ hSmooth :=
  fun _ _ _ => complexFibreAnalyticRiemannRoch_all C σ hSmooth _

end ArithCoh.Archimedean
