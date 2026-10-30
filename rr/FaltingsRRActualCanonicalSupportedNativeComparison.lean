import FaltingsRRActualCanonicalSupportedPointCore

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance canonicalComparisonTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
private theorem same_native_frame
    (k l : actualResidueFrameIndex C)
    (V W : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hk : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hl : C.embedding ⁻¹ᵁ W.1 ≤ actualResidueFrameOpen C E l)
    (hjk : V.1 ≤ C.regularImmersion.U k.1) (hjl : W.1 ≤ C.regularImmersion.U l.1)
    (hak : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    (hal : W.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension l.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ W.1)]
    (i : actualHorizontalResidueSupportIndex C E σ) (hkl : k = l) (hVW : V = W) :
    actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hk hjk hak i =
      actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected l W hl hjl hal i := by
  subst l
  subst W
  rfl

variable
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  (i : actualHorizontalResidueSupportIndex C E σ)

/-- Actual charts and point square are all PRODUCED. The WHOLE original
canonical tensor core is the SAME native core in the unchanged arithmetic
frame/reference used by the finite determinant and all-place degree. -/
theorem actualCanonicalSupportedPointCore_native :
    actualCanonicalSupportedPointCore C E σ hSmooth k V hV hj ha i P A hConnected =
      actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i := by
  let D := supportAdjunctionChart C E σ hSmooth k V hj ha i
  have hs := supportAdjunctionChart_spec C E σ hSmooth k V hj ha i
  have hDV : (⟨D.V,D.hV⟩ : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens) = V :=
    Subtype.ext hs.2.2
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V) := by
    change Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ (supportAdjunctionChart C E σ hSmooth k V hj ha i).V)
    rw [hs.2.2]
    infer_instance
  have h := SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_native C E σ hSmooth i D k.2.2
    (supportAdjunctionChart_frame C E σ hSmooth k V hV hj ha i)
    (supportPrincipalSection C E σ hSmooth k V hV hj ha i)
    (supportPrincipalSection_spec C E σ hSmooth k V hV hj ha i).1
    (supportPrincipalSection_spec C E σ hSmooth k V hV hj ha i).2.1
    (supportPrincipalSection_spec C E σ hSmooth k V hV hj ha i).2.2 P A hConnected
  exact h.trans (same_native_frame C E σ hSmooth P A hConnected (D.j,D.a,k.2.2) k ⟨D.V,D.hV⟩ V
    (supportAdjunctionChart_frame C E σ hSmooth k V hV hj ha i) hV D.hj hj D.ha ha i
    (Prod.ext hs.1 (Prod.ext hs.2.1 rfl)) hDV)
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
