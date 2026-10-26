import RequestProject.Archimedean.RefinedOriginalAmbientFrame
import RequestProject.Archimedean.ComplexProjectiveAmbientDifferentialTransport
import RequestProject.Archimedean.ComplexFibreEmbeddingCoordinates
import RequestProject.Archimedean.AffineOpenSpecSections

/-!
# The actual original-to-refined ambient scalar map

The scalar map read from the constructed refined arithmetic-chart morphism is
the original projection-to-polynomial map, followed by the actual complex
curve quotient and the supplied affine refinement map. The equality holds on
all sections and is proved from the actual scheme morphisms. No commutation
premise, coordinate-frame compatibility, or choice of a new chart is supplied.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport

namespace ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)

local instance curveSectionsAlgebra :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

local instance ambientSectionsAlgebra_ComplexRefinedAmbientScalarMap :
    Algebra ℂ Γ(complexProjectiveAmbient C.toProjectiveFlatRelativeCurve σ,
      complexProjectiveAmbientChartOpen C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexProjectiveAmbientChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- The actual polynomial presentation followed by the actual affine
refinement. -/
def polynomialRefinementMap : polynomialChartRing C.toProjectiveFlatRelativeCurve ⟶ T :=
  CommRingCat.ofHom
      (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom ≫ f

/-- The original-to-curve section map factors through the actual ambient
polynomial map and the actual curve presentation, on every original section. -/
theorem originalToCurve_polynomial :
    originalToPolynomial C.toProjectiveFlatRelativeCurve σ i ≫
      CommRingCat.ofHom
        (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom =
      (complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding).app
        (standardOpen (𝓞 K) C.dimension i) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i
      (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i b) = _
  have hpoly := congrArg
    (fun h : MvPolynomial (Fin C.dimension) ℂ →ₐ[ℂ]
        chartRing C.toProjectiveFlatRelativeCurve σ i =>
      h ((complexProjectiveAmbientPolynomialAlgEquiv
        C.toProjectiveFlatRelativeCurve σ i).symm
        ((complexProjectiveAmbientProjection C.toProjectiveFlatRelativeCurve σ).app
          (standardOpen (𝓞 K) C.dimension i) b)))
    (complexFibreEmbeddingChartMap_polynomial C.toProjectiveFlatRelativeCurve σ i)
  change complexFibreEmbeddingChartMap C.toProjectiveFlatRelativeCurve σ i
      ((complexProjectiveAmbientPolynomialAlgEquiv C.toProjectiveFlatRelativeCurve σ i)
        ((complexProjectiveAmbientPolynomialAlgEquiv C.toProjectiveFlatRelativeCurve σ i).symm
          ((complexProjectiveAmbientProjection C.toProjectiveFlatRelativeCurve σ).app
            (standardOpen (𝓞 K) C.dimension i) b))) =
      complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i
        ((complexProjectiveAmbientPolynomialAlgEquiv C.toProjectiveFlatRelativeCurve σ i).symm
          ((complexProjectiveAmbientProjection C.toProjectiveFlatRelativeCurve σ).app
            (standardOpen (𝓞 K) C.dimension i) b)) at hpoly
  rw [AlgEquiv.apply_symm_apply] at hpoly
  rw [originalToPolynomial_apply, ← hpoly]
  change ((complexProjectiveAmbientProjection C.toProjectiveFlatRelativeCurve σ).app
      (standardOpen (𝓞 K) C.dimension i) ≫
    (complexFibreProjectiveEmbedding C.toProjectiveFlatRelativeCurve σ).appLE
      (complexProjectiveAmbientChartOpen C.toProjectiveFlatRelativeCurve σ i)
      (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
      (complexProjectiveAmbientChart_curve_preimage C.toProjectiveFlatRelativeCurve σ i).ge).hom b = _
  dsimp only [complexProjectiveAmbientChartOpen]
  rw [← Scheme.Hom.comp_appLE]
  simp only [complexFibreProjectiveEmbedding_projection]
  change ((complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding).appLE
    (standardOpen (𝓞 K) C.dimension i)
    ((complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding) ⁻¹ᵁ
      standardOpen (𝓞 K) C.dimension i) le_rfl).hom b = _
  rw [Scheme.Hom.appLE_eq_app]
  rfl

/-- The ring map obtained directly from the constructed refined arithmetic
chart morphism, with both canonical global-section identifications displayed. -/
def actualOriginalChartScalarMap :
    originalChartRing C.toProjectiveFlatRelativeCurve i ⟶ T :=
  (standardOpen (𝓞 K) C.dimension i).topIso.inv ≫
    (refinedOriginalAmbientChartMap C σ i f).appTop ≫ (Scheme.ΓSpecIso T).hom

/-- Read the scalar map of the actual refinement directly from its defining
scheme morphism. This is valid for every refinement ring map. -/
theorem actualOriginalChartScalarMap_eq_projection :
    actualOriginalChartScalarMap C σ i f =
      (complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding).app
        (standardOpen (𝓞 K) C.dimension i) ≫ f := by
  have hf :
      (Scheme.ΓSpecIso (chartRing C.toProjectiveFlatRelativeCurve σ i)).inv ≫
        (Spec.map f).appTop ≫ (Scheme.ΓSpecIso T).hom = f := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [actualOriginalChartScalarMap, refinedOriginalAmbientChartMap,
    Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop, Category.assoc]
  rw [hf]
  simpa only [Category.assoc] using
    congrArg (fun z => z ≫ f)
      (originalRestrict_appTop_topIso
        (complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding)
        (standardOpen (𝓞 K) C.dimension i))

/-- The literal scalar map from the actual refined arithmetic chart is the
actual projection-to-polynomial map followed by quotient and refinement. -/
theorem actualOriginalChartScalarMap_eq :
    actualOriginalChartScalarMap C σ i f =
      originalToPolynomial C.toProjectiveFlatRelativeCurve σ i ≫
        polynomialRefinementMap C σ i f := by
  rw [actualOriginalChartScalarMap_eq_projection, ← originalToCurve_polynomial]
  rfl

/-- The same equality in ring-homomorphism notation, suitable for the exact
extension-of-scalars functors used by the differential comparison. -/
theorem actualOriginalChartScalarMap_hom :
    (actualOriginalChartScalarMap C σ i f).hom =
      f.hom.comp
        ((complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom.comp
          (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom) := by
  rw [actualOriginalChartScalarMap_eq]
  rfl

/-- The actual polynomial refinement sends its literal variable to the
refined value of the original complementary coordinate. -/
theorem polynomialRefinementMap_variable (a : Fin C.dimension) :
    polynomialRefinementMap C σ i f (MvPolynomial.X a) =
      f (complexFibreCurveCoordinateSection C.toProjectiveFlatRelativeCurve σ i (i.succAbove a)) := by
  change f (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i
    (MvPolynomial.X a)) = _
  rw [complexFibreCoordinatePolynomialMap_variable]

/-- Literal coordinate normalization of the scalar map read from the actual
refined arithmetic-chart morphism. -/
theorem actualOriginalChartScalarMap_coordinate (a : Fin C.dimension) :
    actualOriginalChartScalarMap C σ i f
      (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)) =
      f (complexFibreCurveCoordinateSection C.toProjectiveFlatRelativeCurve σ i (i.succAbove a)) := by
  rw [actualOriginalChartScalarMap_eq]
  change polynomialRefinementMap C σ i f
    (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i
      (coordinateSection (𝓞 K) C.dimension i (i.succAbove a))) = _
  rw [originalToPolynomial_coordinate, polynomialRefinementMap_variable]

end ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
