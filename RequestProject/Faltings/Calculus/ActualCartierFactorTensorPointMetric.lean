import RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm

/-! Canonical actual Omega and original inverse-Cartier point norms on the
SAME raw generator. Immediate consumer: native residue point Gram determinant.
No Green construction,chosen-point coordinate or metric equality is assumed. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.pointNorm)
local macro "omegaPointCore%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.omegaPointCore)
local macro "rawSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawSection)
elab "unfoldParentPoleAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.poleMetricStatement) id
open CanonicalTensorPoleMetric

private theorem weightedPointNorm {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (a : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ)
    (H : ℝ) (hH : 0 < H) (v : GeometricComplexPointFibre F p) :
    pointNorm% (geometricFibreWeightedHermitianCore F p a H hH) v = ‖a v‖ / H := by
  exact geometricFibreWeightedHermitianCore_norm F p a H hH v

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (x : C.X)
  (hCartier : C.embedding ⁻¹ᵁ D.V ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
  (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
    (originalJacobian C σ hSmooth D g hD
      (actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)) ≠ 0)
  (rho otherG : ℝ) (hG : 0 < otherG)
attribute [local irreducible] omegaAdjKaehlerIso

/-- Product of independently constructed TRUE factor norms. This definition
contains no desired residue/Jacobian value;its computation is a theorem. -/
private def actualFactorUnitWeight : ℝ :=
  let r := actualCartierFrameAmbientLift C E σ hSmooth D x hCartier
  let W := C.embedding ⁻¹ᵁ D.V
  let hW := le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha)
  let hU := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g
  let U := Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g
  let p := q.val ≫ U.ι
  let pa := p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ
  let hr : Set.range p ⊆ (U : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) :=
    by rintro _ ⟨y,rfl⟩; exact (q.val y).property
  let hra : Set.range pa ⊆ (W : Set C.X) :=
    by rintro _ ⟨y,rfl⟩; exact hU ((q.val y).property)
  let pW := IsOpenImmersion.lift W.ι pa (by simpa using hra)
  let hpW : pW ≫ W.ι = pa := IsOpenImmersion.lift_fac _ _ _
  let Q := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc
  let delta := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (Q.e U le_rfl (originalDifferential C σ hSmooth D g hD r))
  let J := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (originalJacobian C σ hSmooth D g hD r)
  let H := Real.exp rho / ‖delta‖ * otherG
  let hH : 0 < H := mul_pos
    (div_pos (Real.exp_pos rho) (norm_pos_iff.mpr
      (actualPoint_differential_ne_zero C σ hSmooth D g hD hc q r hJ))) hG
  let A := ((serreChartCoordinates
    (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) D.j).mono inf_le_left)
  let B := ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C D.a)).mono inf_le_right)
  let beta : Γ(omegaAdj C,W) := rawSection% A B W hW
  let v := geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    p U hr (pulledSection (complexFibreι C.toProjectiveFlatRelativeCurve σ) (omegaAdj C) W U hU beta)
  pointNorm% (omegaPointCore% p (omegaAdjKaehlerIso C σ hSmooth) U q.val rfl Q rho) v *
    pointNorm% (CanonicalCartierTensor.canonicalInversePointCore C E pa W pW hpW x hCartier H hH)
      (CanonicalCartierTensor.canonicalInversePointUnit C E pa W hra x hCartier)


private theorem actualFactorUnitWeight_eq :
    actualFactorUnitWeight C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG =
      otherG / ‖originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
        (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
        (originalJacobian C σ hSmooth D g hD
          (actualCartierFrameAmbientLift C E σ hSmooth D x hCartier))‖ := by
  have h := actualCartierOmegaCanonicalPointNorm C E σ hSmooth D g hD hc q
    rho otherG hG x hCartier hJ
  unfoldParentPoleAt h
  exact h

private theorem actualFactorUnitWeight_pos :
    0 < actualFactorUnitWeight C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG := by
  rw [actualFactorUnitWeight_eq]
  exact div_pos hG (norm_pos_iff.mpr hJ)

/-- Actual original N=omegaAdj(E) point coordinate from its TRUE tensor
frame. All maps remain original scheme pullback and moduleSpecGamma. -/
def actualTensorPointCoordinate :
    GeometricComplexPointFibre (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
      ((q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ) ≃ₗ[ℂ] ℂ := by
  let W := C.embedding ⁻¹ᵁ D.V
  let pa := (q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ
  have hr : Set.range pa ⊆ (W : Set C.X) := by
    rintro _ ⟨y,rfl⟩
    exact ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val y).property)
  let pW := IsOpenImmersion.lift W.ι pa (by simpa using hr)
  have hpW : pW ≫ W.ι = pa := IsOpenImmersion.lift_fac _ _ _
  let A := (omegaAdjFrame C D.j D.a).mono
    (le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha))
  let B := (CanonicalCartierTensor.inverseCoordinates C E x).mono hCartier
  let T := tensorFrame (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne (immersionIdealSheaf E.ι) E.cartier) A B
  exact pointCoordinates% (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
    pa W pW hpW T

/-- Tensor-frame Hermitian construction from TRUE independent factor unit
norms. Genuine tensor-section product and frame-invariance are the next
acceptance checks,before calling this the intrinsic canonical N metric. -/
def actualFactorTensorPointCore :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
        ((q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
          complexFibreι C.toProjectiveFlatRelativeCurve σ)) :=
  geometricFibreWeightedHermitianCore _ _
    (actualTensorPointCoordinate C E σ hSmooth D g q x hCartier)
    (actualFactorUnitWeight C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)⁻¹
    (inv_pos.mpr (actualFactorUnitWeight_pos C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG))

theorem actualFactorTensorPointCore_norm
    (v : GeometricComplexPointFibre (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
      ((q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ)) :
    pointNorm% (actualFactorTensorPointCore C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG) v =
      ‖actualTensorPointCoordinate C E σ hSmooth D g q x hCartier v /
        originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
          (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
          (originalJacobian C σ hSmooth D g hD
            (actualCartierFrameAmbientLift C E σ hSmooth D x hCartier))‖ * otherG := by
  have h := weightedPointNorm _ _ (actualTensorPointCoordinate C E σ hSmooth D g q x hCartier)
    (actualFactorUnitWeight C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)⁻¹
    (inv_pos.mpr (actualFactorUnitWeight_pos C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)) v
  change pointNorm% (actualFactorTensorPointCore C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG) v = _ at h
  rw [h,div_inv_eq_mul,actualFactorUnitWeight_eq,norm_div]
  ring
end ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric
