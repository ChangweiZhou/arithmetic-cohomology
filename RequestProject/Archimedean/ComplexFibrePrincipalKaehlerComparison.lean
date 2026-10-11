import RequestProject.Archimedean.IteratedEtaleKaehler
import RequestProject.Archimedean.AffinePrincipalKaehlerTensorBasis
import RequestProject.Archimedean.ComplexFibreLocalAdjunctionExistence

/-! On the actual two-step principal neighborhood, the final Kähler module
is identified with the original iterated scalar extension. Both étale
hypotheses are proved from the literal localization maps. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance principalKaehlerComparisonSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 def complexFibrePrincipalKaehlerComparison (i : Fin (C.dimension + 1))
    (a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
    (r : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)) :
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
    let T := Localization (Submonoid.powers r)
    letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
    letI : Algebra A S :=
      (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
    letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
    (T ⊗[S] (S ⊗[A] KaehlerDifferential ℂ A)) ≃ₗ[T] KaehlerDifferential ℂ T := by
  dsimp only
  let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  let T := Localization (Submonoid.powers r)
  letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
  letI : Algebra A S :=
    (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
  letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
  letI : IsScalarTower ℂ A S :=
    IsScalarTower.of_algebraMap_eq fun t =>
      (congrArg (fun g => g.hom t)
        (affineSectionScalarMap_restrict (complexFibreMap C σ)
          ((complexFibre C σ).basicOpen_le a))).symm
  letI := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := S) (A := T) fun _ => rfl
  letI : IsLocalization.Away a S :=
    (complexFibreCurveChart_isAffineOpen C σ i).isLocalization_basicOpen a
  letI : Algebra.FormallyEtale A S :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  letI : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  exact iteratedEtaleKaehlerEquiv ℂ A S T

end ArithCoh.Archimedean
