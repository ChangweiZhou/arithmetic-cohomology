import FaltingsRRActualSupportedOriginalTensorMetric
import FaltingsRRActualNativeAdjunctionGreenMetric

/-! The ORIGINAL Green pole coefficient is exactly the inverse-factor
weight used by the SAME global-e tensor metric at the ACTUAL support.
Immediate consumer: canonical tensor core = native residue Gram/degree. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (D : AdjunctionChart C σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (x : C.X) (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hm : (actualHorizontalResidueSupportPoint C E σ i).val default ∈
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
  (hD : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ D.dom)
  (hct : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local notation "U" => (X).basicOpen g
local notation "q" => NativeGreenScalar.nativeSupportLift C E σ i U hm
local notation "r" => CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x (hV.trans inf_le_right)
local instance supportedCoefficientTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance supportedCoefficientAlgebra (W : (X).Opens) : Algebra ℂ Γ(X,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (he : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g =
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a)

/-- Literal original Green coefficient of the SAME canonical Cartier lift
is the weight in the actual inverse-factor metric. No coefficient equality,
weak Green equation,Jacobian or endpoint comparison is supplied. -/
theorem actualSupportedOriginalGreenCoefficient :
    let hca : U ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen :=
      by rw [he]; exact (X).basicOpen_le a
    complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
      U hca a he q (ambientToFibre C σ D.V ((X).basicOpen_le g) r) 0 =
      Real.exp (OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E σ hSmooth i P A hConnected) /
        ‖originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
          (((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth p).mono hct).e U le_rfl
            (originalDifferential C σ hSmooth D g hD r))‖ := by
  let hca : U ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen :=
    by rw [he]; exact (X).basicOpen_le a
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hz := complexFibrePrincipalChart_green_pole_mem_target C.toProjectiveFlatRelativeCurve σ hSmooth p
    U hca a he q hm
  change complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p U hca a he q).target at hz
  have hz0 : (0 : ℂ) ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p U hca a he q).target := by
    simpa only [hξ] using hz
  have hε : (complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p U hca a he q 0).toRingHom =
      originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q := by
    ext s
    have h := complexFibrePrincipalChartEvaluationAlgHom_green_pole C.toProjectiveFlatRelativeCurve σ hSmooth p
      U hca a he q hz hm s
    simpa only [← hξ] using h
  have h := actualOriginalGreenCoefficient_cotangent C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
    U hca a he q hct hz0 (ambientToFibre C σ D.V ((X).basicOpen_le g) r)
  change _ = Real.exp (OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E σ hSmooth i P A hConnected) / _ at h
  rw [show ∀ z, complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p U hca a he q 0 z =
    originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q z from fun z => RingHom.congr_fun hε z] at h
  exact h
end ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
