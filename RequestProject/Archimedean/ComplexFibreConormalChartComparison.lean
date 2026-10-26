import RequestProject.Archimedean.ComplexFibreConormalChartRestriction
import RequestProject.Archimedean.ComplexFibreChartIdealExtension

/-!
# The actual local conormal comparison on the complex standard chart

The original conormal is first restricted along the actual complex-fibre
projection. Its affine tensor presentation is compared with the actual
complex embedding's presentation using the normalized ideal extension and
the original section square. No conormal isomorphism or frame is an input.

Compatibility with the conormal differential and restriction to overlaps
is a separate subsequent statement.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ComplexFibreConormalChartComparison

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance actualAmbientAlgebra_ComplexFibreConormalChartComparison :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
local instance actualCurveAlgebra_ComplexFibreConormalChartComparison :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

abbrev originalIdealModule :=
  ModuleCat.of (ComplexFibreChartIdealBaseChange.Ambient C i)
    (ComplexFibreChartIdealBaseChange.originalIdeal C i)

abbrev originalQuotient :
    ComplexFibreChartIdealBaseChange.Ambient C i →+*
      ComplexFibreChartIdealBaseChange.Curve C i :=
  (C.embedding.app (standardOpen (𝓞 K) C.dimension i)).hom

abbrev curveProjection :
    ComplexFibreChartIdealBaseChange.Curve C i →+*
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  ((complexFibreι C σ).app (C.curveStandardOpen i)).hom

abbrev actualQuotient :
    Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →+*
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  (ComplexFibreActualChartIdeal.actualQuotient C σ i).toRingHom

abbrev actualIdealModule :=
  ModuleCat.of
    Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
    (ComplexFibreActualChartIdeal.actualIdeal C σ i)

/-- Scalar-extension associativity and the actual quotient square reduce
the conormal comparison to the already constructed actual ideal extension. -/
def conormalModuleIso :
    (ModuleCat.extendScalars (curveProjection C σ i)).obj
        ((ModuleCat.extendScalars (originalQuotient C i)).obj
          (originalIdealModule C i)) ≅
      (ModuleCat.extendScalars (actualQuotient C σ i)).obj
        (actualIdealModule C σ i) :=
  (ModuleCat.extendScalarsComp (originalQuotient C i)
      (curveProjection C σ i)).symm.app (originalIdealModule C i) ≪≫
    eqToIso (congrArg
      (fun f => (ModuleCat.extendScalars f).obj (originalIdealModule C i))
      (complexFibreEmbeddingChartRingSquare C σ i)) ≪≫
    (ModuleCat.extendScalarsComp
      (ComplexFibreChartIdealExtension.ambientProjection C σ i)
      (actualQuotient C σ i)).app (originalIdealModule C i) ≪≫
    (ModuleCat.extendScalars (actualQuotient C σ i)).mapIso
      (ComplexFibreChartIdealExtension.idealExtensionIso C σ i)

/-- The original global conormal has its original actual affine tensor model. -/
def originalConormalAffineIso :
    (immersionConormalSheaf C.embedding).restrict
        (C.curveStandardOpen_isAffine i).fromSpec ≅
      tilde ((ModuleCat.extendScalars (originalQuotient C i)).obj
        (originalIdealModule C i)) := by
  haveI : IsClosedImmersion C.embedding := C.closed
  exact originalClosedConormalAffineTensorIso C.embedding
    (standardOpen (𝓞 K) C.dimension i)
    (standardOpen_isAffine (𝓞 K) C.dimension i)

/-- The complex embedding's global conormal has its own actual affine model. -/
def actualConormalAffineIso :
    (immersionConormalSheaf (complexFibreProjectiveEmbedding C σ)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      tilde ((ModuleCat.extendScalars (actualQuotient C σ i)).obj
        (actualIdealModule C σ i)) := by
  haveI : IsClosedImmersion (complexFibreProjectiveEmbedding C σ) :=
    complexFibreProjectiveEmbedding_isClosedImmersion C σ
  exact originalClosedConormalAffineTensorIsoLE
    (complexFibreProjectiveEmbedding C σ)
    (complexProjectiveAmbientChartOpen C σ i)
    (complexProjectiveAmbientChart_isAffine C σ i)
    (complexFibreCurveChartOpen C σ i)
    (complexFibreCurveChart_isAffineOpen C σ i)
    (complexProjectiveAmbientChart_curve_preimage C σ i).symm

/-- The actual original conormal, pulled back along the actual complex-fibre
projection, agrees locally with the actual complex-embedding conormal. -/
def complexConormalChartIso :
    (complexLine C σ (immersionConormalSheaf C.embedding)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      (immersionConormalSheaf (complexFibreProjectiveEmbedding C σ)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec := by
  let b := (complexFibreι C σ).app (C.curveStandardOpen i)
  exact complexLineChartRestrictionIso C σ i (immersionConormalSheaf C.embedding) ≪≫
    (Scheme.Modules.pullback (Spec.map b)).mapIso (originalConormalAffineIso C i) ≪≫
    (affineTildePullbackIso b).app
      ((ModuleCat.extendScalars (originalQuotient C i)).obj
        (originalIdealModule C i)) ≪≫
    (tilde.functor Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)).mapIso
      (conormalModuleIso C σ i) ≪≫
    (actualConormalAffineIso C σ i).symm

end ArithCoh.Archimedean.ComplexFibreConormalChartComparison
