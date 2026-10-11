import RequestProject.Archimedean.ComplexFibreSmoothCotangentSplitting
import RequestProject.Archimedean.SplitCotangentBaseChange

/-! The original smooth complex curve supplies the split cotangent sequence
on every original projective chart. Its scalar extension retains the literal
base-changed conormal and universal differential maps. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance baseChangedCotangentSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 def complexFibreCotangentBaseChange
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) (S : Type*) [CommRing S]
    [Algebra Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) S] :
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let P := complexFibreCoordinatePolynomialExtension C σ i
    { e : S ⊗[A] P.CotangentSpace ≃ₗ[S]
        (S ⊗[A] P.Cotangent) × (S ⊗[A] KaehlerDifferential ℂ A) //
      (∀ x, e (P.cotangentComplex.baseChange S x) = (x, 0)) ∧
      (∀ x, P.toKaehler.baseChange S x = (e x).2) } := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreCoordinateCotangentSplitting C σ hSmooth i
  have hf : ∀ x, E.val (P.cotangentComplex x) = (x, 0) := by
    intro x
    rw [LinearMap.congr_fun E.property.1 x]
    exact E.val.apply_symm_apply (x, 0)
  have he : ∀ x, P.toKaehler x = (E.val x).2 :=
    fun x => LinearMap.congr_fun E.property.2 x
  exact ⟨splitCotangentBaseChange E.val,
    splitCotangentBaseChange_injection P.cotangentComplex E.val hf,
    splitCotangentBaseChange_quotient P.toKaehler E.val he⟩

 theorem complexFibreCotangentBaseChange_exact
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) (S : Type*) [CommRing S]
    [Algebra Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) S] :
    let P := complexFibreCoordinatePolynomialExtension C σ i
    Function.Exact (P.cotangentComplex.baseChange S) (P.toKaehler.baseChange S) := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreCoordinateCotangentSplitting C σ hSmooth i
  have hf : ∀ x, E.val (P.cotangentComplex x) = (x, 0) := by
    intro x
    rw [LinearMap.congr_fun E.property.1 x]
    exact E.val.apply_symm_apply (x, 0)
  have he : ∀ x, P.toKaehler x = (E.val x).2 :=
    fun x => LinearMap.congr_fun E.property.2 x
  exact splitCotangentBaseChange_exact P.cotangentComplex P.toKaehler E.val hf he

 theorem complexFibreCotangentBaseChange_surjective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) (S : Type*) [CommRing S]
    [Algebra Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) S] :
    Function.Surjective ((complexFibreCoordinatePolynomialExtension C σ i).toKaehler.baseChange S) := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreCoordinateCotangentSplitting C σ hSmooth i
  exact splitCotangentBaseChange_surjective P.toKaehler E.val
    (fun x => LinearMap.congr_fun E.property.2 x)

end ArithCoh.Archimedean
