import FaltingsRRActualAdjunctionCotangentChart
import FaltingsRRActualNativeOriginalInverseGreenMetric
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite Filter
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local instance nativeAdjunctionMetricTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (k : actualResidueFrameIndex C)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  (hmV : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ fibreOpen C σ V.1)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local notation "f" => complexFibreMap C.toProjectiveFlatRelativeCurve σ


local instance nativeAdjunctionMetricSectionAlgebra (U : (X).Opens) : Algebra ℂ Γ(X,U) :=
  affineSectionAlgebra f U
variable (O : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
  (hmO : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ O)
include hj ha hmV hmO

theorem nativeArithmeticAdjunctionGreenChart_exists :
    ∃ (g : Γ(X,fibreOpen C σ V.1))
      (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm : (p).val default ∈ (X).basicOpen g)
      (he : (X).basicOpen g = (X).basicOpen a)
      (hc : (X).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen)
      (_hct : (X).basicOpen g ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (_hO : (X).basicOpen g ≤ O),
      RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p
        ((X).basicOpen g) hc a he (nativeSupportLift C E σ i ((X).basicOpen g) hm) 0).toRingHom =
      Ideal.span {ambientToFibre C σ V.1 ((X).basicOpen_le g)
        (actualResidueAmbientEquation C E k V hV)} := by
  obtain ⟨g,a,hm,he,hct,hO,hI⟩ := nativeArithmeticAdjunctionCotangentChart_exists C E σ hSmooth i V k hV hj ha hmV O hmO
  have hc : (X).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen := by
    rw [he];exact (X).basicOpen_le a
  let W := (X).basicOpen g
  let r := nativeSupportLift C E σ i W hm
  let hWa := (fibreOpen_isAffine C σ V.1 V.2).basicOpen g
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hz := complexFibrePrincipalChart_green_pole_mem_target C.toProjectiveFlatRelativeCurve σ hSmooth p W hc a he r hm
  have heval : (complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p
      W hc a he r 0).toRingHom = nativeEvaluation f W r := by
    ext s
    have h := complexFibrePrincipalChartEvaluationAlgHom_green_pole C.toProjectiveFlatRelativeCurve σ hSmooth p
      W hc a he r hz hm s
    simpa only [← hξ] using h
  have hr := congrArg Subtype.val (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ W p hm)
  change r.val ≫ W.ι = (p).val at hr
  have hke := affinePointEvaluation_ker_eq_sectionIdeal f (p).val ⟨W,hWa⟩ r hr
  have heAffine : (toAffineComplexPoint f hWa r).toAlgHom.toRingHom = nativeEvaluation f W r := by
    ext s;exact toAffineComplexPoint_apply f hWa r s
  rw [heAffine] at hke
  exact ⟨g,a,hm,he,hc,hct,hO,by rw [heval,hke];exact hI⟩


/-- The actual original inverse-Cartier point metric has the exact
cotangent differential coefficient required by SAME-global-e tensor
cancellation. Original regular part and ALL OTHER support Green factors
are literal; no rho, positive weight or metric comparison is supplied. -/
theorem originalInverseGreenPoint_adjunction_norm_exists :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
    ∃ (g : Γ(X,fibreOpen C σ V.1))
      (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm : (p).val default ∈ (X).basicOpen g)
      (he : (X).basicOpen g = (X).basicOpen a)
      (hc : (X).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen)
      (hct : (X).basicOpen g ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (_hO : (X).basicOpen g ≤ O),
      let U := (X).basicOpen g
      let r := nativeSupportLift C E σ i U hm
      let tA := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV)
      let H := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
        U hc a he r tA 0 * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
      let η := complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p U hc a he r 0
        ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth p).e U hct
          (coordinateDifferentialSectionsEquiv C.toProjectiveFlatRelativeCurve σ U
            ((fibreOpen_isAffine C σ V.1 V.2).basicOpen g)
            (KaehlerDifferential.D ℂ _ tA)))
      let Hcot := Real.exp (-((complexFibreLogRegularPart C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p).val p).re) /
        ‖η‖ * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
      ∃ hH : 0 < H, H = Hcot ∧
        ∀ v : GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
          (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι),
          letI := actualHorizontalCartierInverseDualPointCore C E σ i k V hV H hH
          letI : NormedAddCommGroup (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
            (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) :=
            InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
          ‖v‖ = ‖actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV v‖ * Hcot := by
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
  dsimp only
  obtain ⟨g,a,hm,he,hc,hct,hO,hker⟩ := nativeArithmeticAdjunctionGreenChart_exists C E σ hSmooth i V k hV hj ha hmV O hmO
  let U := (X).basicOpen g
  let r := nativeSupportLift C E σ i U hm
  let tA := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV)
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hz := complexFibrePrincipalChart_green_pole_mem_target C.toProjectiveFlatRelativeCurve σ hSmooth p U hc a he r hm
  change complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p U hc a he r).target at hz
  have hz0 : (0 : ℂ) ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p U hc a he r).target := by
    simpa only [hξ] using hz
  have hcoef := actualOriginalGreenCoefficient_cotangent C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p U hc a he r hct hz0 tA
  have hker' : RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p
      U hc a he r (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p)).toRingHom = Ideal.span {tA} := by
    simpa only [hξ] using hker
  have hpos := complexFibreCartierGreen_pole_coefficients_positive C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p U hc a he r tA hz hker'
  have hpos0 : 0 < complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p U hc a he r tA 0 := by
    simpa only [hξ] using hpos.1
  let G := actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
  have hH := mul_pos hpos0 (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i)
  refine ⟨g,a,hm,he,hc,hct,hO,hH,?_,?_⟩
  · exact congrArg (fun z : ℝ => z * G) hcoef
  · intro v
    rw [actualHorizontalCartierInverseDualPointCore_norm]
    rw [hcoef]
end ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
