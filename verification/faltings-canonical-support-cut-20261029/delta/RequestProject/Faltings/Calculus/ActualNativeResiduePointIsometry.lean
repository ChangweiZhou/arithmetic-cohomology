import RequestProject.Faltings.Calculus.ActualNativeCartierTensorPointMetric

/-! SAME canonical native point metric to the geometric coefficient/J
coordinate,retaining the complex phase. Immediate consumer: actual native
point Gram matrix and arithmetic determinant degree;not generic curve H0/H1. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry
open NativeCanonicalTensorPoint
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
  (hD : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    ArithCoh.Jorgenson.DeligneDualLine.cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (q : ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (pE : Spec (CommRingCat.of ℂ) ⟶ E.D)
  (hp : pE ≫ E.ι =
    (q.val ≫ (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
      ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ)
  (x : C.X)
  (hCartier : C.embedding ⁻¹ᵁ D.V ≤ ArithCoh.SerreLambda.lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
  (hJ : originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
    (originalJacobian C σ hSmooth D g hD
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)) ≠ 0)
  (rho otherG : ℝ) (hG : 0 < otherG)


/-- Constructed linear ISOMETRY on true original native N|E point carrier.
The actual phase of J remains in the map;norm preservation is proved. -/
def actualNativeResiduePointIsometry :
    letI := actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG
    letI : NormedAddCommGroup (GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) ≃ₗᵢ[ℂ] ℂ := by
  letI := actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG
  letI : NormedAddCommGroup (GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let J := originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier))
  let a : ℂ := (otherG : ℂ)/J
  have hane : a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hG)) hJ
  let aN := (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp).trans (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier)
  let e := aN.trans (LinearEquiv.smulOfNeZero ℂ ℂ a hane)
  refine {toLinearEquiv := e,norm_map' := ?_}
  intro v
  change ‖a * aN v‖ = pointNorm% (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG) v
  rw [actualSupportedCanonicalPointCore_norm]
  dsimp only [a,aN,LinearEquiv.trans_apply]
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hG,norm_div]
  ring

/-- Whole actual coordinate map,including complex Jacobian phase. -/
theorem actualNativeResiduePointIsometry_apply (v : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :
    actualNativeResiduePointIsometry C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG v =
      (otherG : ℂ) * (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v) / (originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)))) := by
  change (_ : ℂ) * (_ : ℂ) = _
  simp only [Units.val_mk0]
  rw [LinearEquiv.coe_trans,LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe]
  ring

/-- EVERY pair of actual native point vectors has the standard complex
Gram entry on SAME geometric coefficient/J values times OTHER-support G. -/
theorem actualNativeResiduePointCore_inner (v w : GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :
    (actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG).inner v w =
      inner ℂ ((otherG : ℂ)*(FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp v)/(originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)))))
        ((otherG : ℂ)*(FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier (actualSupportedResiduePointIso C E σ hSmooth D g q pE hp w)/(originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier))))) := by
  let core := actualSupportedCanonicalPointCore C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG
  letI := core
  letI : NormedAddCommGroup (GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (GeometricComplexPointFibre ((Scheme.Modules.pullback E.ι).obj (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)) pE) := InnerProductSpace.ofCore core.toCore
  have h := (actualNativeResiduePointIsometry C E σ hSmooth D g hD hc q pE hp x hCartier hJ rho otherG hG).inner_map_map v w
  rw [actualNativeResiduePointIsometry_apply,actualNativeResiduePointIsometry_apply] at h
  exact h.symm
end ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry
