import RequestProject.Archimedean.ComplexFibreCoordinatePolynomialExtension
import RequestProject.Archimedean.SmoothPresentationCotangentSplitting
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The actual generic-fibre smoothness hypothesis supplies a split cotangent
sequence for each original complex-fibre coordinate chart. Both maps are those
of the actual complementary-coordinate polynomial presentation. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean

theorem affineSection_smooth {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
    [Smooth f] (U : X.Opens) (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra f U
    Algebra.Smooth ℂ Γ(X, U) := by
  letI := affineSectionAlgebra f U
  change RingHom.Smooth (affineSectionScalarMap f U).hom
  exact RingHom.Smooth.propertyIsLocal.respectsIso.right
    (f.appLE ⊤ U (by simp)).hom
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
    (f.smooth_appLE (isAffineOpen_top (Spec (CommRingCat.of ℂ))) hU (by simp))

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance smoothCotangentSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

theorem complexFibreChartSection_smooth
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) :
    Algebra.Smooth ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) := by
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : Smooth (complexFibreMap C σ) :=
    SmoothOfRelativeDimension.smooth 1 (complexFibreMap C σ)
  exact affineSection_smooth (complexFibreMap C σ) _
    (complexFibreCurveChart_isAffineOpen C σ i)

def complexFibreCoordinateCotangentSplitting
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) :
    let P := complexFibreCoordinatePolynomialExtension C σ i
    { e : P.CotangentSpace ≃ₗ[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        P.Cotangent × KaehlerDifferential ℂ
          Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) //
      P.cotangentComplex = e.symm.toLinearMap.comp (LinearMap.inl _ _ _) ∧
      P.toKaehler = (LinearMap.snd _ _ _).comp e.toLinearMap } := by
  letI := complexFibreChartSection_smooth C σ hSmooth i
  letI : Algebra.FormallySmooth ℂ (complexFibreCoordinatePolynomialExtension C σ i).Ring := by
    change Algebra.FormallySmooth ℂ (MvPolynomial (Fin C.dimension) ℂ)
    infer_instance
  exact smoothPresentationCotangentSplitting
    (complexFibreCoordinatePolynomialExtension C σ i)

end ArithCoh.Archimedean
