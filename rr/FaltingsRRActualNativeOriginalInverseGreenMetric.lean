import FaltingsRRActualNativeArithmeticGreenMetric
import FaltingsRRActualDivisorGreenRatio
import FaltingsRRActualCartierDualPointMetric
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite Filter
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local instance originalInverseGreenTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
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
local notation "qE" => actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
local notation "Iinv" => ArithCoh.SerreLambda.lineInverse (immersionIdealSheaf E.ι) E.cartier

include hj ha

/-- The metric input on EVERY genuine original inverse-Cartier vector now
has the actual Green pole coefficient and ALL OTHER actual Green factors.
No positive weight or fibre-isometry premise is supplied. Principal/chart
independence and SAME-e tensor comparison are separate following consumers. -/
theorem originalInverseGreenPoint_norm_exists :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
    ∃ (g : Γ(X,fibreOpen C σ V.1))
      (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm : (p).val default ∈ (X).basicOpen g)
      (he : (X).basicOpen g = (X).basicOpen a)
      (hc : (X).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen),
      let r := nativeSupportLift C E σ i ((X).basicOpen g) hm
      let tA := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV)
      let H := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
        ((X).basicOpen g) hc a he r tA 0 * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
      ∃ hH : 0 < H, ∀ v : GeometricComplexPointFibre Iinv qE,
        letI := actualHorizontalCartierInverseDualPointCore C E σ i k V hV H hH
        letI : NormedAddCommGroup (GeometricComplexPointFibre Iinv qE) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        ‖v‖ = ‖actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV v‖ * H := by
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
  dsimp only
  obtain ⟨g,a,hm,he,hc,hpos,_⟩ := nativeArithmeticGreenCoefficient_exists C E σ hSmooth P A hConnected i V k hV hj ha hmV
  refine ⟨g,a,hm,he,hc,mul_pos hpos
    (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i),?_⟩
  intro v
  exact actualHorizontalCartierInverseDualPointCore_norm C E σ i k V hV _ _ v

/-- EVERY original inverse-Cartier vector has its norm characterized by
the full original divisor Green ratio in the SAME actual arithmetic frame.
No abstract/free weight or norm-comparison premise is supplied. -/
theorem originalInverseGreenPointNorm_is_divisorGreenLimit :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
    ∃ (g : Γ(X,fibreOpen C σ V.1))
      (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm : (p).val default ∈ (X).basicOpen g)
      (he : (X).basicOpen g = (X).basicOpen a)
      (hc : (X).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen),
      let r := nativeSupportLift C E σ i ((X).basicOpen g) hm
      let tA := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV)
      let H := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
        ((X).basicOpen g) hc a he r tA 0 * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
      ∃ hH : 0 < H, ∀ v : GeometricComplexPointFibre Iinv qE,
        letI := actualHorizontalCartierInverseDualPointCore C E σ i k V hV H hH
        letI : NormedAddCommGroup (GeometricComplexPointFibre Iinv qE) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        Tendsto (fun z => ‖actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV v‖ *
          (actualHorizontalDivisorGreen C E σ hSmooth P A hConnected
            (ComplexFibreAffinePoint.toComplexRationalPoint C.toProjectiveFlatRelativeCurve σ ((X).basicOpen g)
              ((complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p ((X).basicOpen g) hc a he r).symm z)) /
            ‖complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p
              ((X).basicOpen g) hc a he r z tA‖)) (𝓝[≠] (0 : ℂ)) (𝓝 ‖v‖) := by
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      nativeDivisorPoint_range C E σ i V (fibreOpen C σ V.1) hmV le_rfl ⟨default,rfl⟩⟩⟩
  dsimp only
  obtain ⟨g,a,hm,he,hc,hH,hlim⟩ := originalDivisorGreen_cartier_ratio_limit C E σ hSmooth P A hConnected i V k hV hj ha hmV
  refine ⟨g,a,hm,he,hc,hH,?_⟩
  intro v
  rw [actualHorizontalCartierInverseDualPointCore_norm C E σ i k V hV]
  exact tendsto_const_nhds.mul hlim
end ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
