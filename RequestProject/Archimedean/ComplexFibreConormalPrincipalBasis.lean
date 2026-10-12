import RequestProject.Archimedean.ComplexFibreConormalFiniteProjective
import RequestProject.Archimedean.FiniteProjectivePrincipalBasis

/-! The actual original complex embedding conormal has produced finite bases
on principal neighborhoods of every prime of every original curve chart.
No equation basis or local freeness assumption is supplied. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance conormalPrincipalSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 theorem complexFibreEmbeddingConormal_exists_principal_basis
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1))
    (p : PrimeSpectrum Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)) :
    ∃ (r : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)),
      r ∉ p.asIdeal ∧ ∃ n : ℕ,
      Nonempty (Module.Basis (Fin n) (Localization (Submonoid.powers r))
        (LocalizedModule (Submonoid.powers r)
          (complexFibreEmbeddingExtension C σ i).Cotangent)) := by
  letI := (complexFibreEmbeddingConormal_finite_projective C σ hSmooth i).1
  letI := (complexFibreEmbeddingConormal_finite_projective C σ hSmooth i).2
  exact finiteProjective_exists_principal_basis p.asIdeal

end ArithCoh.Archimedean
