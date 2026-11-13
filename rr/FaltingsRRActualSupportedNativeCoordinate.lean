import FaltingsRRActualSupportedOriginalTensorMetric
import FaltingsRRActualResidueNativePointGram

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler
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
local notation "U" => (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g
local notation "q" => NativeGreenScalar.nativeSupportLift C E σ i U hm

/-- Literal WHOLE point-coordinate coupling to the previously checked
native supported-H0 Gram carrier. Both use the same original frame and
canonical point pullback;there is no basis/scalar comparison premise. -/
theorem actualSupportedOriginalCoordinate_native :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      NativeGreenScalar.nativeDivisorPoint_range C E σ i ⟨D.V,D.hV⟩ U hm
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ⟨default,rfl⟩⟩⟩
    NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate C E σ hSmooth D g q
      (actualHorizontalResidueDivisorPoint C E σ i) (NativeGreenScalar.nativeSupportSquare C E σ i U hm) x hV =
    actualHorizontalResiduePointFibreCoordinate C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV σ i := by
  rfl
/-- SAME actual support Jacobian evaluation is the original finite-order
point value used by the checked native Gram/degree theorem. -/
theorem actualSupportedOriginalJacobian_native
    (hD : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ D.dom) :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        NativeGreenScalar.nativeDivisorPoint_range C E σ i ⟨D.V,D.hV⟩ U hm
          ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ⟨default,rfl⟩⟩⟩
    ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
      (ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalJacobian
        C σ hSmooth D g hD (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV)) =
    actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V)
      (actualHorizontalResidueJacobian C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV D.hj D.ha) := by
  exact NativeGreenScalar.nativeAmbientEvaluation C E σ i U hm ⟨D.V,D.hV⟩
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
    (ResidueJacobianCoordinates.ambientJacobian C D.j D.a D.hj D.ha
      (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV))

end ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
