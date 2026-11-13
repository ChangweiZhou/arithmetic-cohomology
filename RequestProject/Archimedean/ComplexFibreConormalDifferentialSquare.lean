import RequestProject.Archimedean.ComplexFibreConormalDifferentialNormalization

/-!
# The original conormal sheaf and the full differential square

The affine source is identified with the exact source of the previously
constructed original sheaf comparison. The differential square is an equality
of linear maps on all elements; its refined generator formula uses the actual
ambient differential base-change comparison, before taking the curve quotient.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreConormalChartComparison
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialNormalization
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexRefinedAmbientDifferentialComparison
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreConormalDifferentialSquare

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance actualCurveAlgebra_ComplexFibreConormalDifferentialSquare : Algebra ℂ (chartRing C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)
local instance actualAmbientAlgebra_ComplexFibreConormalDifferentialSquare :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (CategoryTheory.Limits.pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)

/-- The original conormal's actual tensor model, before the ideal base-change
and coordinate comparison. This is the prefix of the existing sheaf map. -/
def originalStandardConormalTensorIso :
    (complexLine C σ (immersionConormalSheaf C.embedding)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      tilde (originalConormalModule C σ i) :=
  complexLineChartRestrictionIso C σ i (immersionConormalSheaf C.embedding) ≪≫
    (Scheme.Modules.pullback
      (Spec.map ((complexFibreι C σ).app (C.curveStandardOpen i)))).mapIso
        (originalConormalAffineIso C i) ≪≫
    (affineTildePullbackIso ((complexFibreι C σ).app (C.curveStandardOpen i))).app
      ((ModuleCat.extendScalars (originalQuotient C i)).obj (originalIdealModule C i))

/-- The module comparison is literally the one occurring in the original
sheaf restriction, not an independently supplied replacement. -/
theorem standardConormalIso_factor :
    standardConormalIso C σ i =
      originalStandardConormalTensorIso C σ i ≪≫
        (tilde.functor (chartRing C σ i)).mapIso (originalConormalPolynomialIso C σ i) := by
  apply Iso.ext
  simp only [standardConormalIso, complexConormalChartIso,
    complexFibreOriginalConormalPolynomialIso, actualConormalAffineIso,
    originalStandardConormalTensorIso, originalConormalPolynomialIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The ambient differential induced by the actual inverse polynomial
coordinate map, applied to the actual embedding conormal. -/
def originalEmbeddingDifferential :
    originalConormalModule C σ i →ₗ[chartRing C σ i]
      (complexFibreCoordinatePolynomialExtension C σ i).CotangentSpace :=
  (Algebra.Extension.CotangentSpace.map
    (extensionCoordinateInvHom (complexFibreCoordinatePolynomialExtension C σ i)
      (complexFibreEmbeddingExtension C σ i)
      (complexProjectiveAmbientPolynomialAlgEquiv C σ i)
      (fun p => congrArg (fun f => f p) (complexFibreEmbeddingChartMap_polynomial C σ i)))).comp
    ((complexFibreEmbeddingExtension C σ i).cotangentComplex.comp
      ((extensionScalarsCotangentIso (complexFibreEmbeddingExtension C σ i)).hom.hom.comp
        (conormalModuleIso C σ i).hom.hom))

/-- The full conormal differential square commutes on all elements of the
original tensor model, by cotangent-map naturality. -/
theorem originalConormalPolynomialIso_differential :
    (complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex.comp
      (originalConormalPolynomialIso C σ i).hom.hom =
        originalEmbeddingDifferential C σ i := by
  apply LinearMap.ext
  intro x
  exact (Algebra.Extension.CotangentSpace.map_cotangentComplex
    (extensionCoordinateInvHom (complexFibreCoordinatePolynomialExtension C σ i)
      (complexFibreEmbeddingExtension C σ i)
      (complexProjectiveAmbientPolynomialAlgEquiv C σ i)
      (fun p => congrArg (fun f => f p) (complexFibreEmbeddingChartMap_polynomial C σ i)))
    ((extensionScalarsCotangentIso (complexFibreEmbeddingExtension C σ i)).hom
      ((conormalModuleIso C σ i).hom x))).symm

variable {T : CommRingCat} (f : chartRing C σ i ⟶ T)

/-- Actual extension of the original module square to any affine refinement. -/
theorem refinedConormalPolynomialIso_differential :
    (ModuleCat.extendScalars f.hom).map
      ((originalConormalPolynomialIso C σ i).hom ≫
        ModuleCat.ofHom (complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex) =
    (ModuleCat.extendScalars f.hom).map
      (ModuleCat.ofHom (originalEmbeddingDifferential C σ i)) := by
  apply congrArg ((ModuleCat.extendScalars f.hom).map)
  apply ModuleCat.hom_ext
  exact originalConormalPolynomialIso_differential C σ i

end ArithCoh.Archimedean.ComplexFibreConormalDifferentialSquare
