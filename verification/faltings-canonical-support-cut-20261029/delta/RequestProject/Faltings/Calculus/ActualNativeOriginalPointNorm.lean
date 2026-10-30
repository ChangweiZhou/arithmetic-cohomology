import RequestProject.Faltings.Calculus.ActualNativeOriginalFrameCoordinate
import RequestProject.Faltings.Calculus.ActualNativeResiduePointIsometry

/-! Canonical tensor metric on the TRUE native original residue fibre,
expressed in ORIGINAL point-frame/ORIGINAL Cartier-Jacobian coordinates.
Immediate consumers: published native Gram1798/arithmetic degree7d6,then
intrinsic arithmetic-surface horizontal adjunction/Haar chi and RR. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm
open NativeCanonicalTensorPoint NativeOriginalFrameCoordinate NativeResiduePointIsometry
local macro "pointNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.pointNorm)
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ArithCoh.Archimedean.ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (q : ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (pE : Spec (CommRingCat.of ℂ) ⟶ E.D)
  (hp : pE ≫ E.ι =
    (q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
      ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ)
  (x : C.X)
  (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))

variable
  (hD : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    ArithCoh.Jorgenson.DeligneDualLine.cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (hJ : originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
    (originalJacobian C σ hSmooth D g hD
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x (hV.trans inf_le_right))) ≠ 0)
  (rho otherG : ℝ) (hG : 0 < otherG)

/-- EVERY genuine native point vector has canonical tensor norm equal to
ORIGINAL residue coordinate divided by ORIGINAL chosen Cartier J,with ALL
OTHER-support Green factors retained. -/
theorem actualCanonicalNativePointCore_original_norm
    (v : GeometricComplexPointFibre (actualHorizontalResidueRestriction C E) pE) :
    pointNorm% (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x (hV.trans inf_le_right) hJ rho otherG hG) v =
      ‖actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV v / (originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV)))‖ * otherG := by
  have hv : FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x (hV.trans inf_le_right) (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v) = actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV v :=
    congrArg (fun e : GeometricComplexPointFibre (actualHorizontalResidueRestriction C E) pE ≃ₗ[ℂ] ℂ => e v)
      (actualNativeOriginalPointCoordinate_eq C E σ hSmooth D g q pE hp x hV)
  have h := actualSupportedCanonicalPointCore_norm C E σ hSmooth D g hD hc q pE hp x (hV.trans inf_le_right) hJ rho otherG hG v
  rw [hv,CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original C E σ hSmooth D x hV g hD q] at h
  exact h

/-- EVERY pair has the ORIGINAL phase-retaining residue Gram entry under
the actual canonical metric;not a generic scalar-model Gram. -/
theorem actualCanonicalNativePointCore_original_inner
    (v w : GeometricComplexPointFibre (actualHorizontalResidueRestriction C E) pE) :
    (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x (hV.trans inf_le_right) hJ rho otherG hG).inner v w =
      inner ℂ ((otherG : ℂ)*(actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV v / (originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV)))))
        ((otherG : ℂ)*(actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV w / (originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV))))) := by
  have hv : FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x (hV.trans inf_le_right) (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v) = actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV v :=
    congrArg (fun e : GeometricComplexPointFibre (actualHorizontalResidueRestriction C E) pE ≃ₗ[ℂ] ℂ => e v)
      (actualNativeOriginalPointCoordinate_eq C E σ hSmooth D g q pE hp x hV)
  have hw : FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x (hV.trans inf_le_right) (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp w) = actualOriginalSupportedPointCoordinate C E σ hSmooth D g q pE hp x hV w :=
    congrArg (fun e : GeometricComplexPointFibre (actualHorizontalResidueRestriction C E) pE ≃ₗ[ℂ] ℂ => e w)
      (actualNativeOriginalPointCoordinate_eq C E σ hSmooth D g q pE hp x hV)
  have h := actualNativeResiduePointCore_inner C E σ hSmooth D g hD hc q pE hp x (hV.trans inf_le_right) hJ rho otherG hG v w
  rw [hv,hw,CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original C E σ hSmooth D x hV g hD q] at h
  exact h
end ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm
