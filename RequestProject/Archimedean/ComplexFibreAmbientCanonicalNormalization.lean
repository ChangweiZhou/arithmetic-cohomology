import RequestProject.Archimedean.ComplexFibreAmbientCanonicalFactor
import RequestProject.Archimedean.ComplexRefinedAmbientTopComparison
import RequestProject.Archimedean.ProjectiveCanonicalOriginalDifferentials

/-!
# Actual ambient canonical normalization by original universal differentials

The original arithmetic ambient canonical line, restricted to the actual
refined complex chart, is compared with the ordered ambient determinant.
The generator formula below identifies that constructed line isomorphism
with the actual-scalar extension of the signed original universal-differential
wedge. The top receiver is built from the actual chart scalar map and the
canonical differential base-change map. It is not an exterior power with
silently interchanged scalar extension.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexFibreAmbientCanonicalFactor
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreAmbientCanonicalNormalization

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
variable [IsOpenImmersion (Spec.map f)]

/-- The actual original ambient chart generator maps to the scalar-extended
original signed differential wedge under the canonical top-form receiver. -/
theorem ambientFactorIso_generator_originalDifferentials :
    (ambientFactorIso C σ i f).hom.app ⊤
      ((refinedOriginalAmbientFrame C σ i f).inv.app ⊤ (1 : Γ(Spec T, ⊤))) =
      tilde.toOpen (ambientTopDifferentialModule C σ i f) ⊤
        (actualTopDifferentialComparison C σ i f
          ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
            (actualOriginalChartScalarMap C σ i f).hom]
            ((-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val •
              exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
                C.dimension (originalCoordinateDifferentials C i)))) :=
  (ambientFactorIso_generator_top C σ i f).trans
    (congrArg (tilde.toOpen (ambientTopDifferentialModule C σ i f) ⊤)
      (actualTopDifferentialComparison_signed_coordinates C σ i f).symm)

end ArithCoh.Archimedean.ComplexFibreAmbientCanonicalNormalization
