import RequestProject.Archimedean.ComplexFibreConormalPolynomial
import RequestProject.Archimedean.ComplexFibreSmoothCotangentSplitting
import RequestProject.Archimedean.ComplexFibreCotangentJacobian
import Mathlib.Algebra.Module.FinitePresentation

/-! The actual conormal module is a finite projective module, obtained as a
summand of the original finite ambient differential module. Smoothness supplies
the splitting; neither a conormal basis nor projectivity is assumed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean

section SplitModule
variable {A M N Q : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup Q] [Module A Q]

 theorem projective_of_product_equiv [Module.Projective A M]
    (e : M ≃ₗ[A] N × Q) : Module.Projective A N := by
  apply Module.Projective.of_split
    (e.symm.toLinearMap.comp (LinearMap.inl A N Q))
    ((LinearMap.fst A N Q).comp e.toLinearMap)
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.inl_apply, LinearEquiv.apply_symm_apply, LinearMap.fst_apply,
    LinearMap.id_apply]

 theorem finite_of_product_equiv [Module.Finite A M]
    (e : M ≃ₗ[A] N × Q) : Module.Finite A N :=
  Module.Finite.of_surjective ((LinearMap.fst A N Q).comp e.toLinearMap)
    (Prod.fst_surjective.comp e.surjective)
end SplitModule

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance conormalFiniteSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 theorem complexFibreCoordinateConormal_finite_projective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) :
    Module.Finite Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (complexFibreCoordinatePolynomialExtension C σ i).Cotangent ∧
    Module.Projective Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (complexFibreCoordinatePolynomialExtension C σ i).Cotangent := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let b : Module.Basis (Fin C.dimension)
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) P.CotangentSpace :=
    complexFibreCotangentAmbientBasis C σ i
  letI : Module.Finite Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      P.CotangentSpace := Module.Finite.of_basis b
  letI : Module.Projective Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      P.CotangentSpace := Module.Projective.of_basis b
  let e := (complexFibreCoordinateCotangentSplitting C σ hSmooth i).val
  exact ⟨finite_of_product_equiv e, projective_of_product_equiv e⟩

 theorem complexFibreEmbeddingConormal_finite_projective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) :
    Module.Finite Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (complexFibreEmbeddingExtension C σ i).Cotangent ∧
    Module.Projective Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (complexFibreEmbeddingExtension C σ i).Cotangent := by
  letI := (complexFibreCoordinateConormal_finite_projective C σ hSmooth i).1
  letI := (complexFibreCoordinateConormal_finite_projective C σ hSmooth i).2
  exact ⟨Module.Finite.equiv (complexFibreConormalCoordinateEquiv C σ i),
    Module.Projective.of_equiv (complexFibreConormalCoordinateEquiv C σ i)⟩

 theorem complexFibreEmbeddingConormal_finitePresentation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) :
    Module.FinitePresentation Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (complexFibreEmbeddingExtension C σ i).Cotangent := by
  letI := (complexFibreEmbeddingConormal_finite_projective C σ hSmooth i).1
  letI := (complexFibreEmbeddingConormal_finite_projective C σ hSmooth i).2
  exact Module.finitePresentation_of_projective _ _

end ArithCoh.Archimedean
