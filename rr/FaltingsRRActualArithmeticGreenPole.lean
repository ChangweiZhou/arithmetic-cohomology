import FaltingsRRActualResiduePointGreenCore
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local instance arithmeticPoleTopology : TopologicalSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) σ) :=
  complexRationalPointTopology (C.toProjectiveFlatRelativeCurve) σ
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap (C.toProjectiveFlatRelativeCurve)))
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) σ))
  (i : actualHorizontalResidueSupportIndex C E σ)
variable (a : ComplexFibreChartSectionRing (C.toProjectiveFlatRelativeCurve) σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (hp : ((actualHorizontalResidueSupportPoint C E σ i)).val default ∈ (complexFibre (C.toProjectiveFlatRelativeCurve) σ).basicOpen a)
variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hWV : ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a) ≤ (complexFibreι (C.toProjectiveFlatRelativeCurve) σ) ⁻¹ᵁ (C.embedding ⁻¹ᵁ V.1))

/-- SAME original arithmetic Cartier ideal generator in the retained genuine
complex principal chart;not an unrelated local equation. -/
def actualHorizontalCartierPrincipalSection : ComplexFibreOpenSectionRing (C.toProjectiveFlatRelativeCurve) σ ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a) :=
  (complexFibre (C.toProjectiveFlatRelativeCurve) σ).presheaf.map (homOfLE hWV).op
    ((complexFibreι (C.toProjectiveFlatRelativeCurve) σ).app (C.embedding ⁻¹ᵁ V.1)
      (actualResidueCartierEquation C E k _ hV))

/-- Literal ORIGINAL Green pole coefficient for the actual arithmetic frame.
It has no freely supplied rho or OTHERG weight. -/
def actualHorizontalOriginalCartierPoleCoefficient : ℝ :=
  complexFibreCartierGreenNormCoefficient (C.toProjectiveFlatRelativeCurve) σ hSmooth P A hConnected (actualHorizontalResidueSupportPoint C E σ i) ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a)
    ((complexFibre (C.toProjectiveFlatRelativeCurve) σ).basicOpen_le a) a rfl (complexRationalPointLift C.toProjectiveFlatRelativeCurve σ ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a) (actualHorizontalResidueSupportPoint C E σ i) hp)
    (actualHorizontalCartierPrincipalSection C E σ hSmooth i a k V hV hWV) 0

/-- Existing actual Green pole theorem applied to SAME original arithmetic
Cartier section. This is the metric caller,not a Green reconstruction. -/
theorem actualHorizontalOriginalCartierPoleCoefficient_eq :
    actualHorizontalOriginalCartierPoleCoefficient C E σ hSmooth P A hConnected i a hp k V hV hWV =
      Real.exp (-((complexFibreLogRegularPart (C.toProjectiveFlatRelativeCurve) σ hSmooth P A hConnected (actualHorizontalResidueSupportPoint C E σ i)).val (actualHorizontalResidueSupportPoint C E σ i)).re) /
        ‖deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom (C.toProjectiveFlatRelativeCurve) σ hSmooth (actualHorizontalResidueSupportPoint C E σ i) ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a)
          ((complexFibre (C.toProjectiveFlatRelativeCurve) σ).basicOpen_le a) a rfl (complexRationalPointLift C.toProjectiveFlatRelativeCurve σ ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a) (actualHorizontalResidueSupportPoint C E σ i) hp) z
          (actualHorizontalCartierPrincipalSection C E σ hSmooth i a k V hV hWV)) 0‖ := by
  have h := complexFibreCartierGreenNormCoefficient_pole (C.toProjectiveFlatRelativeCurve) σ hSmooth P A hConnected (actualHorizontalResidueSupportPoint C E σ i) ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a)
    ((complexFibre (C.toProjectiveFlatRelativeCurve) σ).basicOpen_le a) a rfl (complexRationalPointLift C.toProjectiveFlatRelativeCurve σ ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a) (actualHorizontalResidueSupportPoint C E σ i) hp)
    (actualHorizontalCartierPrincipalSection C E σ hSmooth i a k V hV hWV)
  simpa only [actualHorizontalOriginalCartierPoleCoefficient,
    complexFibreCartierGreen_chartPole_eq_zero] using h

/-- All OTHER support factors are the constructed original Green values. -/
def actualHorizontalOriginalGreenProductPoleCoefficient : ℝ :=
  actualHorizontalOriginalCartierPoleCoefficient C E σ hSmooth P A hConnected i a hp k V hV hWV *
    actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i

end ArithCoh.Faltings.RiemannRochConstruction
