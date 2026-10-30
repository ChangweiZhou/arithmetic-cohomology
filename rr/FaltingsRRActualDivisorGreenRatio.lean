import FaltingsRRActualDivisorGreenContinuity
import FaltingsRRActualNativeArithmeticGreenMetric
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite Filter Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local instance divisorRatioTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance divisorRatioField : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance divisorRatioFinite : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance divisorRatioFintype : Fintype (actualHorizontalResidueSupportIndex C E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : IsArtinianRing (ℂ ⊗[K] primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    IsArtinianRing.of_finite ℂ _
  exact Fintype.ofFinite _
local instance divisorRatioDecEq : DecidableEq (actualHorizontalResidueSupportIndex C E σ) := Classical.decEq _
variable
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- Original divisor Green function:ALL actual split support points. -/
def actualHorizontalDivisorGreen (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) : ℝ :=
  ∏ j,complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected
    (actualHorizontalResidueSupportPoint C E σ j) q

def actualHorizontalOtherDivisorGreen (i : actualHorizontalResidueSupportIndex C E σ)
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected
    (actualHorizontalResidueSupportPoint C E σ j) q

theorem actualHorizontalOtherDivisorGreen_support (i : actualHorizontalResidueSupportIndex C E σ) :
    actualHorizontalOtherDivisorGreen C E σ hSmooth P A hConnected i
      (actualHorizontalResidueSupportPoint C E σ i) =
    actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i := rfl

theorem actualHorizontalDivisorGreen_factor (i : actualHorizontalResidueSupportIndex C E σ)
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    actualHorizontalDivisorGreen C E σ hSmooth P A hConnected q =
      complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected
        (actualHorizontalResidueSupportPoint C E σ i) q *
      actualHorizontalOtherDivisorGreen C E σ hSmooth P A hConnected i q :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

theorem actualHorizontalOtherDivisorGreen_tendsto (i : actualHorizontalResidueSupportIndex C E σ) :
    Tendsto (actualHorizontalOtherDivisorGreen C E σ hSmooth P A hConnected i)
      (𝓝 (actualHorizontalResidueSupportPoint C E σ i))
      (𝓝 (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i)) := by
  rw [← actualHorizontalOtherDivisorGreen_support C E σ hSmooth P A hConnected i]
  apply tendsto_finset_prod
  intro j hj
  apply (originalMultiplicativeGreen_continuousAt_of_ne C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected
    (actualHorizontalResidueSupportPoint C E σ j) (actualHorizontalResidueSupportPoint C E σ i) ?_).tendsto
  intro h
  exact (Finset.ne_of_mem_erase hj) ((actualHorizontalResidueSupportPoint_injective C E σ h).symm)

variable (i : actualHorizontalResidueSupportIndex C E σ)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (k : actualResidueFrameIndex C)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  (hmV : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ fibreOpen C σ V.1)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
include hj ha hmV
/-- The full ORIGINAL divisor Green function divided by SAME arithmetic
Cartier equation has exactly the coefficient used by original inverse-point
norms. All other support factors are retained;no limit/weight premise. -/
theorem originalDivisorGreen_cartier_ratio_limit :
    ∃ (g : Γ(X,fibreOpen C σ V.1))
      (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
      (hm : (p).val default ∈ (X).basicOpen g)
      (he : (X).basicOpen g = (X).basicOpen a)
      (hc : (X).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen),
      let r := NativeGreenScalar.nativeSupportLift C E σ i ((X).basicOpen g) hm
      let tA := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV)
      let H := complexFibreCartierGreenNormCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected p
        ((X).basicOpen g) hc a he r tA 0
      0 < H * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i ∧
      Tendsto (fun z => actualHorizontalDivisorGreen C E σ hSmooth P A hConnected
        (ComplexFibreAffinePoint.toComplexRationalPoint C.toProjectiveFlatRelativeCurve σ ((X).basicOpen g)
          ((complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p ((X).basicOpen g) hc a he r).symm z)) /
        ‖complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p
          ((X).basicOpen g) hc a he r z tA‖) (𝓝[≠] (0 : ℂ))
        (𝓝 (H * actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i)) := by
  obtain ⟨g,a,hm,he,hc,_hpos,hsingle⟩ := NativeGreenScalar.nativeArithmeticGreenCoefficient_exists
    C E σ hSmooth P A hConnected i V k hV hj ha hmV
  let W := (X).basicOpen g
  let r := NativeGreenScalar.nativeSupportLift C E σ i W hm
  let tA := ambientToFibre C σ V.1 ((X).basicOpen_le g) (actualResidueAmbientEquation C E k V hV)
  let ψ := complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W hc a he r
  let φ := complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ p)
  let π : ℂ → ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ := fun z =>
    ComplexFibreAffinePoint.toComplexRationalPoint C.toProjectiveFlatRelativeCurve σ W (ψ.symm z)
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hz := complexFibrePrincipalChart_green_pole_mem_target C.toProjectiveFlatRelativeCurve σ hSmooth p W hc a he r hm
  change complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p ∈ ψ.target at hz
  rw [hξ] at hz
  have hzφ := complexFibreCutoffLogChartPole_mem C.toProjectiveFlatRelativeCurve σ hSmooth p
  rw [hξ] at hzφ
  have hπφ : π =ᶠ[𝓝 (0 : ℂ)] φ.symm := by
    filter_upwards [ψ.open_target.mem_nhds hz] with z hzt
    exact complexFibrePrincipalChart_symm_toGlobal_eq_green C.toProjectiveFlatRelativeCurve σ hSmooth p W hc a he r z hzt
  have hπ : ContinuousAt π 0 := (φ.continuousAt_symm hzφ).congr_of_eventuallyEq hπφ
  have hπ0 : π 0 = p := by
    have h := complexFibrePrincipalChart_symm_toGlobal_pole C.toProjectiveFlatRelativeCurve σ hSmooth p W hc a he r
      (show complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p ∈ ψ.target by rw [hξ];exact hz)
    change π (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth p) = p at h
    rw [hξ] at h
    exact h
  have hπt : Tendsto π (𝓝 (0 : ℂ)) (𝓝 p) := by simpa only [hπ0] using hπ.tendsto
  have hother := (actualHorizontalOtherDivisorGreen_tendsto C E σ hSmooth P A hConnected i).comp hπt
  have hprod := hsingle.mul (hother.mono_left nhdsWithin_le_nhds)
  refine ⟨g,a,hm,he,hc,mul_pos _hpos
    (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i),?_⟩
  convert hprod using 1
  funext z
  rw [actualHorizontalDivisorGreen_factor C E σ hSmooth P A hConnected i]
  dsimp only [complexFibreCartierGreenInPrincipalChart,Function.comp_apply,π,ψ,W,r]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
