import FaltingsRRActualGlobalNativeOriginalPointNorm
import FaltingsRRActualOriginalOmegaPointMetric
import FaltingsRRActualNativeGreenCotangentMetric
import FaltingsRRActualAdjunctionCotangentChart

/-! Actual horizontal-support instantiation of the SAME-global-e tensor
metric. The actual point square and Jacobian nonvanishing are produced;
the logarithmic regular part and ALL other-support Green factors are the
original ones. Immediate consumer: native Gram1798 and degree7d6. -/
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
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
variable (D : AdjunctionChart C σ hSmooth (actualHorizontalResidueSupportPoint C E σ i)) (x : C.X)
  (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hm : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
  (hD : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ D.dom)
local notation "U" => (X).basicOpen g
local notation "q" => NativeGreenScalar.nativeSupportLift C E σ i U hm

/-- SAME actual supported point,canonical Cartier lift and Jacobian;no
nonvanishing or point-factorization premise is supplied. -/
theorem actualSupportedCartierJacobian_ne_zero :
    originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
      (originalJacobian C σ hSmooth D g hD
        (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x
          (hV.trans inf_le_right))) ≠ 0 := by
  rw [CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original C E σ hSmooth D x hV g hD q]
  exact NativeGreenScalar.nativeJacobian_ne_zero C E σ i U hm ⟨D.V,D.hV⟩
    ((X).basicOpen_le g) (D.j,D.a,x) hV D.hj D.ha

local instance supportMetricTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (hc : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- The actual native supported tensor core uses the SAME global map and
canonical factor norms with the ORIGINAL Green data. There is no free rho,
OTHERG,metric comparison,point square or Jacobian hypothesis. -/
def actualSupportedOriginalTensorCore : InnerProductSpace.Core ℂ
    (GeometricComplexPointFibre (actualHorizontalResidueRestriction C E)
      (actualHorizontalResidueDivisorPoint C E σ i)) :=
  NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q
    (actualHorizontalResidueDivisorPoint C E σ i)
    (NativeGreenScalar.nativeSupportSquare C E σ i U hm) x (hV.trans inf_le_right)
    (actualSupportedCartierJacobian_ne_zero C E σ hSmooth i D x hV g hm hD)
    (OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E σ hSmooth i P A hConnected)
    (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i)
    (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i)

/-- EVERY genuine native vector pair has the original phase-retaining
residue Gram entry with ALL actual other-support Green values. -/
def actualSupportedOriginalTensorCore_inner
    (v w : GeometricComplexPointFibre (actualHorizontalResidueRestriction C E)
      (actualHorizontalResidueDivisorPoint C E σ i)) :=
  NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner C E σ hSmooth D g q
    (actualHorizontalResidueDivisorPoint C E σ i) (NativeGreenScalar.nativeSupportSquare C E σ i U hm) x hV hD hc
    (actualSupportedCartierJacobian_ne_zero C E σ hSmooth i D x hV g hm hD)
    (OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient C E σ hSmooth i P A hConnected)
    (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i)
    (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i) v w
end ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
