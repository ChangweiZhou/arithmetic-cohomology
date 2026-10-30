import FaltingsRRActualSupportedNativeGram

/-! Produce the SAME actual principal support chart needed by the native
metric/degree consumer. The norm/core equality is a proved conclusion;
no local comparison datum is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (D : AdjunctionChart C σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (x : C.X) (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i
local instance supportCommonChartTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- Actual original support produces a common principal chart inside BOTH
the SAME adjunction domain and the original cotangent domain,where the
WHOLE canonical metric is the already checked native residue metric. -/
theorem actualSupportedMetric_commonChart_exists :
    letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V) :=
      ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
        NativeGreenScalar.nativeDivisorPoint_range C E σ i ⟨D.V,D.hV⟩ D.dom D.mem_dom
          (D.dom_le.trans ((X).basicOpen_le D.g)) ⟨default,rfl⟩⟩⟩
    ∃ (g : Γ(X,fibreOpen C σ D.V)) (hm : (p).val default ∈ (X).basicOpen g)
      (hD : (X).basicOpen g ≤ D.dom)
      (hc : (X).basicOpen g ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p),
      actualSupportedOriginalTensorCore C E σ hSmooth i D x hV g hm hD hc P A hConnected =
        actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected
          (D.j,D.a,x) ⟨D.V,D.hV⟩ hV D.hj D.ha i := by
  have hmV : (p).val default ∈ fibreOpen C σ D.V :=
    ((X).basicOpen_le D.g) (D.dom_le D.mem_dom)
  obtain ⟨g,a,hm,he,hc,hD,hI⟩ := NativeGreenScalar.nativeArithmeticAdjunctionCotangentChart_exists
    C E σ hSmooth i ⟨D.V,D.hV⟩ (D.j,D.a,x) hV D.hj D.ha hmV D.dom D.mem_dom
  exact ⟨g,hm,hD,hc,actualSupportedOriginalTensorCore_native C E σ hSmooth i D x hV g hm hD hc P A hConnected⟩
end ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric
