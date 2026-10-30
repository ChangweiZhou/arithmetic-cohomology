import FaltingsRRActualCartierGreenMetricCovariance
import FaltingsRRActualNativeArithmeticGreenMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
private def inverseGreenNorm
    (H : InnerProductSpace.Core ℂ (GeometricComplexPointFibre
      (lineInverse (immersionIdealSheaf E.ι) E.cartier) (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)))
    (v : GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) : ℝ := by
  letI := H
  letI : NormedAddCommGroup (GeometricComplexPointFibre
    (lineInverse (immersionIdealSheaf E.ι) E.cartier) (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  exact ‖v‖
local instance inverseFrameMetricTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (j : C.regularImmersion.ι) (a : Fin (C.dimension+1)) (x y : C.X)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hVx : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,x))
  (hVy : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E (j,a,y))
  (hj : V.1 ≤ C.regularImmersion.U j)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a)
  (hmV : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ fibreOpen C σ V.1)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local notation "Iv" => lineInverse (immersionIdealSheaf E.ι) E.cartier
local notation "pe" => actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
include hj ha hmV
/-- Actual original inverse-Cartier Green point norm is independent of the
Cartier frame,on EVERY genuine vector. Both positive coefficients are
PRODUCED from original Green and all OTHER support values. The reciprocal
Green law cancels the TRUE phase-retaining original frame multiplier. -/
theorem actualInverseGreenMetric_CartierFrame_independent :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        NativeGreenScalar.nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
    ∃ (g' : Γ(X,fibreOpen C σ V.1))
      (b' : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm' : (p).val default ∈ (X).basicOpen g')
      (he' : (X).basicOpen g' = (X).basicOpen b')
      (hc' : (X).basicOpen g' ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen),
      let r := NativeGreenScalar.nativeSupportLift C E σ i ((X).basicOpen g') hm'
      let tx := ambientToFibre C σ V.1 ((X).basicOpen_le g') (actualResidueAmbientEquation C E (j,a,x) V hVx)
      let ty := ambientToFibre C σ V.1 ((X).basicOpen_le g') (actualResidueAmbientEquation C E (j,a,y) V hVy)
      let Hx := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
        ((X).basicOpen g') hc' b' he' r tx 0 * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
      let Hy := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
        ((X).basicOpen g') hc' b' he' r ty 0 * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
      ∃ (hHx : 0 < Hx) (hHy : 0 < Hy), ∀ v : GeometricComplexPointFibre Iv pe,
        inverseGreenNorm C E σ i (actualHorizontalCartierInverseDualPointCore C E σ i (j,a,x) V hVx Hx hHx) v =
        inverseGreenNorm C E σ i (actualHorizontalCartierInverseDualPointCore C E σ i (j,a,y) V hVy Hy hHy) v := by
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      NativeGreenScalar.nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
  dsimp only
  obtain ⟨g,b,hm,he,hc,hpos,_⟩ := NativeGreenScalar.nativeArithmeticGreenCoefficient_exists
    C E σ hSmooth P A hConnected i V (j,a,x) hVx hj ha hmV
  let U := (X).basicOpen g
  let Uc := C.embedding ⁻¹ᵁ V.1
  let r := NativeGreenScalar.nativeSupportLift C E σ i U hm
  let tx := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E (j,a,x) V hVx)
  let ty := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E (j,a,y) V hVy)
  let Hx := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p U hc b he r tx 0
  let Hy := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p U hc b he r ty 0
  let G := actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
  let hr := NativeGreenScalar.nativeCurvePoint_range C E σ i U hm Uc ((X).basicOpen_le g)
  let u := actualResidueCartierTransition C E x y Uc (hVx.trans inf_le_right) (hVy.trans inf_le_right)
  let α := actualInverseCartierPointEvaluation C E σ i Uc hr u
  have hcoef : Hy = Hx / ‖α‖ := actualCartierGreenCoefficient_Cartier
    C E σ hSmooth P A hConnected i j a x y V hVx hVy g hm b he hc
  have hα : α ≠ 0 := actualCartierPointTransition_scalar_ne_zero C E σ i j a x y V hVx hVy g hm
  have hG : 0 < G := actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i
  have hHx : 0 < Hx * G := mul_pos hpos hG
  have hHy : 0 < Hy * G := by rw [hcoef];exact mul_pos (div_pos hpos (norm_pos_iff.mpr hα)) hG
  let W := actualResidueFrameOpen C E (j,a,x) ⊓ actualResidueFrameOpen C E (j,a,y)
  let hW : Uc ≤ W := le_inf hVx hVy
  let uW := actualResidueCartierTransition C E x y W (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have hs : α = actualInverseCartierPointEvaluation C E σ i W (fun _ hx => hW (hr hx)) uW :=
    actualCartierPointTransition_scalar_restrict C E σ i j a x y V hVx hVy g hm
  let cx := actualHorizontalCartierInverseDualPointCoordinate C E σ i (j,a,x) V hVx
  let cy := actualHorizontalCartierInverseDualPointCoordinate C E σ i (j,a,y) V hVy
  refine ⟨g,b,hm,he,hc,hHx,hHy,?_⟩
  intro v
  have hphase : cy v = α * cx v := by
    have h := actualInverseDualPointCoordinate_Cartier C E σ i (j,a,x) (j,a,y) V V hVx hVy v
    change cy v = actualInverseCartierPointEvaluation C E σ i W (fun _ hx => hW (hr hx)) uW * cx v at h
    rw [← hs] at h
    exact h
  have hn₁ := actualHorizontalCartierInverseDualPointCore_norm C E σ i (j,a,x) V hVx (Hx*G) hHx v
  have hn₂ := actualHorizontalCartierInverseDualPointCore_norm C E σ i (j,a,y) V hVy (Hy*G) hHy v
  change inverseGreenNorm C E σ i (actualHorizontalCartierInverseDualPointCore C E σ i (j,a,x) V hVx (Hx*G) hHx) v = ‖cx v‖*(Hx*G) at hn₁
  change inverseGreenNorm C E σ i (actualHorizontalCartierInverseDualPointCore C E σ i (j,a,y) V hVy (Hy*G) hHy) v = ‖cy v‖*(Hy*G) at hn₂
  rw [hn₁,hn₂,hphase,norm_mul,hcoef]
  have hnorm : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
  field_simp [hnorm]
end ArithCoh.Faltings.RiemannRochConstruction
