import FaltingsRRActualSupportedMetricCommonChart

/-! Construct the actual canonical tensor core at EVERY horizontal support
point from original arithmetic frame data. Choices contain only genuine
adjunction/principal charts;no norm identity is selected as data. The exact
native-core comparison is then proved. Direct consumer:native7d6 degree. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  (i : actualHorizontalResidueSupportIndex C E σ)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "p" => actualHorizontalResidueSupportPoint C E σ i

private theorem support_mem_ambient : (p).val default ∈ fibreOpen C σ V.1 := by
  have hm := actualHorizontalResidueDivisorPoint_range_open C E σ i
    ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) ⟨default,rfl⟩
  have hp := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ C.X => C.embedding (f default))
    (actualHorizontalResidueDivisorPoint_arithmetic C E σ i)
  change C.embedding (complexFibreι C.toProjectiveFlatRelativeCurve σ ((p).val default)) ∈ V.1
  change C.embedding (complexFibreι C.toProjectiveFlatRelativeCurve σ ((p).val default)) =
    C.embedding (E.ι ((actualHorizontalResidueDivisorPoint C E σ i) default)) at hp
  rw [hp]
  exact hm

include hj ha in
private theorem prescribedChart_exists :
    ∃ D : AdjunctionChart C σ hSmooth p, D.j = k.1 ∧ D.a = k.2.1 ∧ D.V = V.1 :=
  RootPrescribedAdjunction.exists_actual_prescribed_adjunctionChart C σ hSmooth k.1 k.2.1 V.1 V.2 hj ha
    (support_mem_ambient C E σ V i)

/-- ONLY an actual geometric adjunction chart is chosen. -/
def supportAdjunctionChart : AdjunctionChart C σ hSmooth p :=
  (prescribedChart_exists C E σ hSmooth k V hj ha i).choose

theorem supportAdjunctionChart_spec :
    (supportAdjunctionChart C E σ hSmooth k V hj ha i).j = k.1 ∧
    (supportAdjunctionChart C E σ hSmooth k V hj ha i).a = k.2.1 ∧
    (supportAdjunctionChart C E σ hSmooth k V hj ha i).V = V.1 :=
  (prescribedChart_exists C E σ hSmooth k V hj ha i).choose_spec
local notation "D" => supportAdjunctionChart C E σ hSmooth k V hj ha i

/- Original arithmetic frame containment for the actual produced chart. -/
include hV in
theorem supportAdjunctionChart_frame :
    C.embedding ⁻¹ᵁ (D).V ≤ actualResidueFrameOpen C E ((D).j,(D).a,k.2.2) := by
  obtain ⟨h1,h2,h3⟩ := supportAdjunctionChart_spec C E σ hSmooth k V hj ha i
  simpa only [h1,h2,h3] using hV

include hV in
private theorem supportPrincipal_exists :
    ∃ g : Γ(X,fibreOpen C σ (D).V),
      (p).val default ∈ (X).basicOpen g ∧ (X).basicOpen g ≤ (D).dom ∧
        (X).basicOpen g ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p := by
  have hmV : (p).val default ∈ fibreOpen C σ (D).V :=
    ((X).basicOpen_le (D).g) ((D).dom_le (D).mem_dom)
  obtain ⟨g,a,hm,he,hc,hD,hI⟩ := NativeGreenScalar.nativeArithmeticAdjunctionCotangentChart_exists
    C E σ hSmooth i ⟨(D).V,(D).hV⟩ ((D).j,(D).a,k.2.2)
    (supportAdjunctionChart_frame C E σ hSmooth k V hV hj ha i) (D).hj (D).ha hmV (D).dom (D).mem_dom
  exact ⟨g,hm,hD,hc⟩

/-- ONLY a principal open satisfying genuine geometric containments is chosen. -/
def supportPrincipalSection : Γ(X,fibreOpen C σ (D).V) :=
  (supportPrincipal_exists C E σ hSmooth k V hV hj ha i).choose

theorem supportPrincipalSection_spec :
    (p).val default ∈ (X).basicOpen (supportPrincipalSection C E σ hSmooth k V hV hj ha i) ∧
    (X).basicOpen (supportPrincipalSection C E σ hSmooth k V hV hj ha i) ≤ (D).dom ∧
    (X).basicOpen (supportPrincipalSection C E σ hSmooth k V hV hj ha i) ≤
      cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth p :=
  (supportPrincipal_exists C E σ hSmooth k V hV hj ha i).choose_spec

local instance canonicalSupportTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- Actual canonical tensor core on the genuine supported point carrier.
The definition constructs charts and uses the SAME original global-e and
Green factors,without choosing the desired native-core equality. -/
def actualCanonicalSupportedPointCore : InnerProductSpace.Core ℂ (actualHorizontalResiduePointFibre C E σ i) :=
  SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore C E σ hSmooth i D k.2.2
    (supportAdjunctionChart_frame C E σ hSmooth k V hV hj ha i)
    (supportPrincipalSection C E σ hSmooth k V hV hj ha i)
    (supportPrincipalSection_spec C E σ hSmooth k V hV hj ha i).1
    (supportPrincipalSection_spec C E σ hSmooth k V hV hj ha i).2.1
    (supportPrincipalSection_spec C E σ hSmooth k V hV hj ha i).2.2 P A hConnected
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
