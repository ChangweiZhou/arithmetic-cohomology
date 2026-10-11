import RequestProject.Archimedean.ComplexFibrePrincipalKaehlerComparison

/-! The actual local comparison sends the differential of an original affine
function to the differential of its literal twice-localized image. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance principalKaehlerComparisonDSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 theorem complexFibrePrincipalKaehlerComparison_D (i : Fin (C.dimension + 1))
    (a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
    (r : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a))
    (f : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)) :
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
    let T := Localization (Submonoid.powers r)
    letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
    letI : Algebra A S :=
      (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
    letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
    complexFibrePrincipalKaehlerComparison C σ i a r
      (1 ⊗ₜ[S] (1 ⊗ₜ[A] KaehlerDifferential.D ℂ A f)) =
      KaehlerDifferential.D ℂ T (algebraMap S T (algebraMap A S f)) := by
  simp only [complexFibrePrincipalKaehlerComparison, id_eq, iteratedEtaleKaehlerEquiv_D]

end ArithCoh.Archimedean
