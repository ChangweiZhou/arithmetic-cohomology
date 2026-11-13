module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelCommonSubdivision

/-!
# The actual dual-valued Abel integral on continuous paths

Every actual continuous path has an adapted finite subdivision. The constructed
sum is independent of all subdivision and disk choices, so it defines an element
of the complex dual of the actual holomorphic one-form space. On a single disk
it is the difference of the already constructed local Abel coordinates.

Homotopy invariance and a period lattice are subsequent obligations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance abelIntegralPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The Abel integral of an actual continuous path, valued in the actual
complex-linear dual. Existence and independence are proved geometrically. -/
def abelPathIntegral {p q : ComplexRationalPoint C σ} (γ : Path p q) :
    Forms →ₗ[ℂ] ℂ :=
  (Classical.choice (abelPathSubdivision_nonempty C σ hSmooth γ)).sum

/-- Every actual adapted subdivision computes the same Abel integral. -/
theorem abelPathIntegral_eq_sum {p q : ComplexRationalPoint C σ} (γ : Path p q)
    (S : AbelPathSubdivision C σ hSmooth γ) :
    abelPathIntegral C σ hSmooth γ = S.sum :=
  AbelPathSubdivision.sum_eq _ S

/-- On an actual chart disk the integral is the original local coordinate
increment, with no chosen subdivision or primitive comparison input. -/
theorem abelPathIntegral_eq_chartIncrement {p q : ComplexRationalPoint C σ}
    (γ : Path p q) (D : AbelChartDisk C σ hSmooth)
    (hγ : range γ ⊆ D.domain C σ hSmooth) :
    abelPathIntegral C σ hSmooth γ =
      localAbelChartIncrement C σ hSmooth D.chart D.positive D.subordinate
        (hγ γ.source_mem_range) (hγ γ.target_mem_range) :=
  (Classical.choice (abelPathSubdivision_nonempty C σ hSmooth γ)).sum_eq_chartIncrement
    C σ hSmooth D hγ

end ArithCoh.Archimedean.ThetaFamily
