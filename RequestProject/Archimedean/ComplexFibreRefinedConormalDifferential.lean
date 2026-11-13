import RequestProject.Archimedean.ComplexFibreConormalDifferentialSquare

/-!
# Fixed-presentation refinement of the actual conormal differential

Scalar extension preserves the actual square. Its composition law is the
naturality of the existing scalar-extension composition isomorphism. The
original-generator formula compares its full ambient output with the already
constructed actual arithmetic-to-complex differential comparison.

This is fixed-presentation compatibility. Compatibility of two different
projective presentations and of their assembled adjunction lines is separate.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreConormalChartComparison
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialNormalization
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialSquare
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexRefinedAmbientDifferentialComparison
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreRefinedConormalDifferential

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance actualCurveAlgebra_ComplexFibreRefinedConormalDifferential : Algebra ℂ (chartRing C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)
/-- Original ideal unit tensors generate the actual double-extension source.
Thus the geometric normalization determines a morphism on every element. -/
theorem originalConormalModule_hom_ext {N : ModuleCat (chartRing C σ i)}
    (u v : originalConormalModule C σ i ⟶ N)
    (h : ∀ z : ComplexFibreChartIdealBaseChange.originalIdeal C i,
      u ((1 : chartRing C σ i)
        ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C i, curveProjection C σ i]
          ((1 : ComplexFibreChartIdealBaseChange.Curve C i)
            ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i, originalQuotient C i] z)) =
      v ((1 : chartRing C σ i)
        ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C i, curveProjection C σ i]
          ((1 : ComplexFibreChartIdealBaseChange.Curve C i)
            ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i, originalQuotient C i] z))) :
    u = v := by
  apply (cancel_epi ((ModuleCat.extendScalarsComp (originalQuotient C i)
    (curveProjection C σ i)).hom.app (originalIdealModule C i))).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  change u (((ModuleCat.extendScalarsComp (originalQuotient C i)
    (curveProjection C σ i)).hom.app (originalIdealModule C i)) _) =
    v (((ModuleCat.extendScalarsComp (originalQuotient C i)
    (curveProjection C σ i)).hom.app (originalIdealModule C i)) _)
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
  exact h z

variable {T : CommRingCat} (f : chartRing C σ i ⟶ T)

/-- The actual original conormal comparison extended to the specified receiver. -/
def refinedOriginalConormalPolynomialIso :
    (ModuleCat.extendScalars f.hom).obj (originalConormalModule C σ i) ≅
      extendedConormalModule C σ i f :=
  (ModuleCat.extendScalars f.hom).mapIso (originalConormalPolynomialIso C σ i)

/-- The actual ambient injection at the same receiver. -/
def refinedPolynomialCotangentInjection :
    extendedConormalModule C σ i f ⟶ extendedAmbientModule C σ i f :=
  (ModuleCat.extendScalars f.hom).map
    (ModuleCat.ofHom (complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex)

/-- The all-elements differential square after actual scalar extension. -/
theorem refinedOriginalConormalPolynomialIso_differential :
    (refinedOriginalConormalPolynomialIso C σ i f).hom ≫
      refinedPolynomialCotangentInjection C σ i f =
    (ModuleCat.extendScalars f.hom).map
      (ModuleCat.ofHom (originalEmbeddingDifferential C σ i)) := by
  rw [refinedOriginalConormalPolynomialIso, refinedPolynomialCotangentInjection,
    Functor.mapIso_hom, ← Functor.map_comp]
  exact refinedConormalPolynomialIso_differential C σ i f

/-- Consecutive actual refinements use the same differential map after the
canonical scalar-extension composition comparison. -/
theorem refinedDifferential_composition {S : CommRingCat} (g : T ⟶ S) :
    (ModuleCat.extendScalarsComp f.hom g.hom).hom.app (originalConormalModule C σ i) ≫
      (ModuleCat.extendScalars g.hom).map
        ((ModuleCat.extendScalars f.hom).map
          (ModuleCat.ofHom (originalEmbeddingDifferential C σ i))) =
    (ModuleCat.extendScalars (g.hom.comp f.hom)).map
        (ModuleCat.ofHom (originalEmbeddingDifferential C σ i)) ≫
      (ModuleCat.extendScalarsComp f.hom g.hom).hom.app (polynomialAmbientModule C σ i) :=
  ((ModuleCat.extendScalarsComp f.hom g.hom).hom.naturality
    (ModuleCat.ofHom (originalEmbeddingDifferential C σ i))).symm

end ArithCoh.Archimedean.ComplexFibreRefinedConormalDifferential

namespace ArithCoh.Archimedean.ComplexFibreRefinedConormalDifferential

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
local instance originalAlgebra :
    Algebra (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
local instance lciActualCurveAlgebra :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- Every original ideal generator has the same full ambient differential
whether it follows the actual conormal square or the canonical differential
base-change comparison. No curve-quotient projection is used. -/
theorem refinedDifferential_original_generator
    (z : ComplexFibreChartIdealBaseChange.originalIdeal C.toProjectiveFlatRelativeCurve i) :
    (refinedPolynomialCotangentInjection C.toProjectiveFlatRelativeCurve σ i f)
      ((refinedOriginalConormalPolynomialIso C.toProjectiveFlatRelativeCurve σ i f).hom
        ((1 : T) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i, f.hom]
          ((1 : chartRing C.toProjectiveFlatRelativeCurve σ i)
            ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C.toProjectiveFlatRelativeCurve i,
              curveProjection C.toProjectiveFlatRelativeCurve σ i]
            ((1 : ComplexFibreChartIdealBaseChange.Curve C.toProjectiveFlatRelativeCurve i)
              ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C.toProjectiveFlatRelativeCurve i,
                originalQuotient C.toProjectiveFlatRelativeCurve i] z)))) =
    (actualDifferentialComparison C σ i f).hom
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        KaehlerDifferential.D (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) z.1) := by
  simp only [refinedPolynomialCotangentInjection, refinedOriginalConormalPolynomialIso,
    Functor.mapIso_hom, ModuleCat.ExtendScalars.map_tmul]
  change (1 : T) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i, f.hom]
    ((complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).cotangentComplex
      ((originalConormalPolynomialIso C.toProjectiveFlatRelativeCurve σ i).hom
        ((1 : chartRing C.toProjectiveFlatRelativeCurve σ i)
          ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C.toProjectiveFlatRelativeCurve i,
            curveProjection C.toProjectiveFlatRelativeCurve σ i]
          ((1 : ComplexFibreChartIdealBaseChange.Curve C.toProjectiveFlatRelativeCurve i)
            ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C.toProjectiveFlatRelativeCurve i,
              originalQuotient C.toProjectiveFlatRelativeCurve i] z)))) = _
  rw [originalConormalPolynomialIso_differential_one_tmul]
  exact (actualDifferentialComparison_one_tmul_D C σ i f z.1).symm

end ArithCoh.Archimedean.ComplexFibreRefinedConormalDifferential
