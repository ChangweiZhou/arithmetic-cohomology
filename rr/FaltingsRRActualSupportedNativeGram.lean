import FaltingsRRActualSupportedNativeCoordinate
import FaltingsRRActualSupportedOriginalGreenCoefficient

/-! Whole original-support canonical tensor core equals the SAME native
residue core consumed by native Gram1798/degree7d6. Original Green weights
are fixed;the actual inverse Green coefficient is separately identified
in the direct predecessor. No metric comparison premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
local macro "factorWeightEq%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `rr.FaltingsRRActualGlobalCartierFactorTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorUnitWeight_eq)
private theorem weightedCore_congr {Y : Scheme.{0}} (F : Y.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (a b : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ)
    (H J : ℝ) (hH : 0 < H) (hJ : 0 < J) (hab : a = b) (hHJ : H = J) :
    geometricFibreWeightedHermitianCore F p a H hH =
      geometricFibreWeightedHermitianCore F p b J hJ := by
  subst b
  subst J
  rfl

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
  (hc : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
local notation "U" => (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g
local notation "q" => NativeGreenScalar.nativeSupportLift C E σ i U hm
local instance actualSupportedGramTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
attribute [local irreducible] omegaAdjKaehlerIso

/-- WHOLE actual core identity,including all phases and every genuine
native supported vector. This is the metric attachment to the previously
checked native Gram/arithmetic degree,not a scalar-model substitution. -/
theorem actualSupportedOriginalTensorCore_native :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        NativeGreenScalar.nativeDivisorPoint_range C E σ i ⟨D.V,D.hV⟩ U hm
          ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ⟨default,rfl⟩⟩⟩
    actualSupportedOriginalTensorCore C E σ hSmooth i D x hV g hm hD hc P A hConnected =
      actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected
        (D.j,D.a,x) ⟨D.V,D.hV⟩ hV D.hj D.ha i := by
  unfold actualSupportedOriginalTensorCore NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore
    actualHorizontalResiduePointGreenCore
  apply weightedCore_congr
  · exact (NativeOriginalFrameCoordinate.actualNativeOriginalPointCoordinate_eq C E σ hSmooth D g q
      (actualHorizontalResidueDivisorPoint C E σ i) (NativeGreenScalar.nativeSupportSquare C E σ i U hm) x hV).trans
        (actualSupportedOriginalCoordinate_native C E σ hSmooth i D x hV g hm)
  · rw [factorWeightEq%]
    rw [CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original]
    rw [actualSupportedOriginalJacobian_native]
    exact inv_div _ _

/-- Immediate actual metric-to-native1798 consumer on EVERY generic native
supported-term vector pair. The full curve H1/torsion is not replaced. -/
def actualSupportedOriginalTensorCore_native_inner
    (v w : K ⊗[𝓞 K] actualHorizontalResidueH0 C E) := by
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V) :=
    ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
      NativeGreenScalar.nativeDivisorPoint_range C E σ i ⟨D.V,D.hV⟩ U hm
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ⟨default,rfl⟩⟩⟩
  exact congrArg (fun c : InnerProductSpace.Core ℂ
    (actualHorizontalResiduePointFibre C E σ i) => c.inner
      (actualHorizontalResidueH0PointGenericVector C E σ (D.j,D.a,x) ⟨D.V,D.hV⟩ hV D.hj D.ha i v)
      (actualHorizontalResidueH0PointGenericVector C E σ (D.j,D.a,x) ⟨D.V,D.hV⟩ hV D.hj D.ha i w))
    (actualSupportedOriginalTensorCore_native C E σ hSmooth i D x hV g hm hD hc P A hConnected)

end ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
