import FaltingsRRActualNativeGreenScalar
import FaltingsRRActualInverseCartierPointCovariance
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight
import RequestProject.Archimedean.ComplexFibrePrincipalGreenChange
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local instance cartierCovTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance actualCoeffAlgebra (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
variable
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (j : C.regularImmersion.ι) (a : Fin (C.dimension+1)) (x y : C.X)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hVx : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
  (hVy : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,y))
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ V.1))
  (hm : (actualHorizontalResidueSupportPoint C E σ i).val default ∈
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
  (b : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (he : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g =
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen b)
  (hc : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth (actualHorizontalResidueSupportPoint C E σ i)).affineOpen)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local notation "U" => (X).basicOpen g
local notation "Uc" => C.embedding ⁻¹ᵁ V.1
local notation "q" => NativeGreenScalar.nativeSupportLift C E σ i U hm
local notation "ρ" => (resO ((X).basicOpen_le g)).comp ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app Uc).hom
local notation "u" => actualResidueCartierTransition C E x y Uc (hVx.trans inf_le_right) (hVy.trans inf_le_right)
local notation "tx" => ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E (j,a,x) V hVx)
local notation "ty" => ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E (j,a,y) V hVy)

/-- Actual Green coefficient has reciprocal covariance under the SAME
original Cartier-frame unit evaluated through the SAME arithmetic point.
No zero/derivative/unit/evaluation or metric-comparison premise is supplied. -/
theorem actualCartierGreenCoefficient_Cartier :
    complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
      U hc b he q ty 0 =
    complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
      U hc b he q tx 0 /
      ‖actualInverseCartierPointEvaluation C E σ i Uc
        (NativeGreenScalar.nativeCurvePoint_range C E σ i U hm Uc ((X).basicOpen_le g)) u‖ := by
  have htx : tx = ρ (actualResidueCartierEquation C E (j,a,x) Uc hVx) :=
    congrArg (fun s : Γ(C.X,Uc) => ρ s) (actualResidueAmbientEquation_lifts C E (j,a,x) V hVx)
  have hty : ty = ρ (actualResidueCartierEquation C E (j,a,y) Uc hVy) :=
    congrArg (fun s : Γ(C.X,Uc) => ρ s) (actualResidueAmbientEquation_lifts C E (j,a,y) V hVy)
  have hmul : ty = ρ u * tx := by
    rw [htx,hty,actualResidueCartierEquation_transition,map_mul]
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hz := complexFibrePrincipalChart_green_pole_mem_target C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q hm
  have heval (s : Γ(X,U)) :
      complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q 0 s =
      NativeGreenScalar.nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q s := by
    have h := complexFibrePrincipalChartEvaluationAlgHom_green_pole C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q hz hm s
    change complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q
      (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p) s = _ at h
    simpa only [hξ] using h
  have hz0 : (0 : ℂ) ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q).target := by
    change complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p ∈ _ at hz
    simpa only [hξ] using hz
  have hzero : complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q 0 tx = 0 := by
    rw [heval]
    exact NativeGreenScalar.nativeCartier_zero C E σ i U hm V ((X).basicOpen_le g) (j,a,x) hVx
  have hu := NativeGreenScalar.nativeCurveEvaluation C E σ i U hm Uc ((X).basicOpen_le g) u
  change NativeGreenScalar.nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q (ρ u) =
    actualInverseCartierPointEvaluation C E σ i Uc
      (NativeGreenScalar.nativeCurvePoint_range C E σ i U hm Uc ((X).basicOpen_le g)) u at hu
  have h := complexFibrePrincipalGreenNormCoefficient_change C.toProjectiveFlatRelativeCurve σ hSmooth p U hc b he q
    (complexFibreCartierGreenRegularPartInChart C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p)
    0 hz0 tx ty (ρ u) hmul hzero 0
  change chartCartierGreenNormCoefficient _ (dslope _ (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p)) 0 =
    chartCartierGreenNormCoefficient _ (dslope _ (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p)) 0 / _
  rw [hξ]
  rw [heval,hu] at h
  exact h

/-- The Cartier transition evaluated on the arithmetic ambient curve open
is SAME scalar as on the original common frame open. -/
theorem actualCartierPointTransition_scalar_restrict :
    let W := actualResidueFrameOpen C E (j,a,x) ⊓ actualResidueFrameOpen C E (j,a,y)
    let hW : Uc ≤ W := le_inf hVx hVy
    let hr := NativeGreenScalar.nativeCurvePoint_range C E σ i U hm Uc ((X).basicOpen_le g)
    actualInverseCartierPointEvaluation C E σ i Uc hr u =
    actualInverseCartierPointEvaluation C E σ i W (fun _ hx => hW (hr hx))
      (actualResidueCartierTransition C E x y W (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) := by
  let W := actualResidueFrameOpen C E (j,a,x) ⊓ actualResidueFrameOpen C E (j,a,y)
  let hW : Uc ≤ W := le_inf hVx hVy
  let hr := NativeGreenScalar.nativeCurvePoint_range C E σ i U hm Uc ((X).basicOpen_le g)
  let uW := actualResidueCartierTransition C E x y W (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have hres : resO hW uW = u :=
    lineTransition_res (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier x)
      (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier y)
      W Uc (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) hW
  rw [← hres]
  exact actualInverseCartierPointEvaluation_restrict C E σ i W Uc hW hr uW

/-- Nonzero actual arithmetic multiplier,produced from genuine frame maps. -/
theorem actualCartierPointTransition_scalar_ne_zero :
    actualInverseCartierPointEvaluation C E σ i Uc
      (NativeGreenScalar.nativeCurvePoint_range C E σ i U hm Uc ((X).basicOpen_le g)) u ≠ 0 := by
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      NativeGreenScalar.nativeDivisorPoint_range C E σ i V U hm ((X).basicOpen_le g) ⟨default,rfl⟩⟩⟩
  have hs := actualCartierPointTransition_scalar_restrict C E σ i j a x y V hVx hVy g hm
  dsimp only at hs
  have hn := actualInverseCartierPointTransition_ne_zero C E σ i (j,a,x) (j,a,y) V V hVx hVy
  intro hz
  apply hn
  exact hs.symm.trans hz
end ArithCoh.Faltings.RiemannRochConstruction
