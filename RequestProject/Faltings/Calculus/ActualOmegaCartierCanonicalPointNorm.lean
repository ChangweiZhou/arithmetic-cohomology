import RequestProject.Faltings.Calculus.ActualCartierCanonicalTensorMetric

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
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointIsoMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointIsoMap)
local macro "rawSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawSection)
elab "unfoldRawTensorAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointTensorMetric
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawTensor.rawTensorStatement) id

/-- Literal norm of the actual Hermitian core,avoiding competing local
norm instances on the two genuine factor carriers. -/
private def pointNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (v : V) : ℝ := Real.sqrt (c.inner v v).re

private def omegaPointCore {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G)
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (Q : ModuleTrivialOn G U) (rho : ℝ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre F p) :=
  geometricFibreWeightedHermitianCore F p
    ((pointIsoMap% p e).trans (pointCoordinates% G p U pU hp Q))
    (Real.exp rho) (Real.exp_pos rho)

private theorem omegaPointCore_norm {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G)
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (Q : ModuleTrivialOn G U) (rho : ℝ)
    (v : GeometricComplexPointFibre F p) :
    pointNorm (omegaPointCore p e U pU hp Q rho) v =
      ‖pointCoordinates% G p U pU hp Q (pointIsoMap% p e v)‖ * Real.exp (-rho) := by
  have h := geometricFibreWeightedHermitianCore_norm F p
    ((pointIsoMap% p e).trans (pointCoordinates% G p U pU hp Q))
    (Real.exp rho) (Real.exp_pos rho) v
  simpa only [omegaPointCore,pointNorm,LinearEquiv.trans_apply,Real.exp_neg,div_eq_mul_inv] using h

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
  (r : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,D.V))
  (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
    (originalJacobian C σ hSmooth D g hD r) ≠ 0)
  (W : C.X.Opens)
  (hW : W ≤ conormalCover C D.j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension D.a)
  (hU : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ W)
  (x : C.X) (hCartier : W ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
  (rho otherG : ℝ) (hG : 0 < otherG)
attribute [local irreducible] omegaAdjKaehlerIso

/-- Literal actual two-factor Hermitian norm statement. The actual Green
specialization is rho=-Re(regular part),otherG=ALL other-support Green values.
Opaque ONLY to avoid expanding global sheaf constructors during elaboration. -/
@[irreducible] private def poleMetricStatement : Prop :=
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
  pointNorm (omegaPointCore p (omegaAdjKaehlerIso C σ hSmooth) U q.val rfl Q rho) v *
    pointNorm (CanonicalCartierTensor.canonicalInversePointCore C E pa W pW hpW x hCartier H hH)
      (CanonicalCartierTensor.canonicalInversePointUnit C E pa W hra x hCartier) = otherG / ‖J‖

/-- Both norms are TRUE original point-fibre Hermitian norms: first through
SAME global omegaAdj map,second through actual canonical Cartier dual.
No norm/isometry,frame or point comparison premise occurs. -/
private theorem rawOmegaCartierPointNorm :
    poleMetricStatement C E σ hSmooth D g hD hc q r hJ W hW hU x hCartier rho otherG hG := by
  have h := CanonicalRawTensor.actualOmegaCartierRawPointTensorNorm
    C σ hSmooth D g hD hc q r hJ W hW hU
  unfoldRawTensorAt h
  unfold poleMetricStatement
  dsimp only
  rw [omegaPointCore_norm]
  let pa := (q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ
  have hra : Set.range pa ⊆ (W : Set C.X) := by
    rintro _ ⟨y,rfl⟩
    exact hU ((q.val y).property)
  let pW := IsOpenImmersion.lift W.ι pa (by simpa using hra)
  have hpW : pW ≫ W.ι = pa := IsOpenImmersion.lift_fac _ _ _
  have hi := CanonicalCartierTensor.canonicalInversePointCore_unit_norm C E pa W pW hpW hra
    x hCartier
    (Real.exp rho / ‖originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc).e _ le_rfl
        (originalDifferential C σ hSmooth D g hD r))‖ * otherG)
    (mul_pos (div_pos (Real.exp_pos rho) (norm_pos_iff.mpr
      (actualPoint_differential_ne_zero C σ hSmooth D g hD hc q r hJ))) hG)
  change pointNorm _ _ = _ at hi
  rw [hi]
  exact h rho otherG

/-- The literal scalar of the actual Cartier ideal frame,under its actual
inclusion in the original structure sheaf. -/
def actualCartierFrameEquation (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (x : C.X) (W : C.X.Opens)
    (hCartier : W ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) : Γ(C.X,W) :=
  show Γ(C.X,W) from
    (immersionIdealInclusion E.ι).app W
      (CanonicalCartierTensor.cartierFrame C E x W hCartier)

local instance cartierAmbientClosed : IsClosedImmersion C.embedding := C.closed

/-- The ambient section is PRODUCED from the SAME original Cartier ideal
frame,not supplied independently of that frame. -/
def actualCartierFrameAmbientLift
    (x : C.X)
    (hCartier : C.embedding ⁻¹ᵁ D.V ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) :
    Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,D.V) :=
  (C.embedding.app_surjective D.V D.hV
    (actualCartierFrameEquation C E x (C.embedding ⁻¹ᵁ D.V) hCartier)).choose

theorem actualCartierFrameAmbientLift_lifts
    (x : C.X)
    (hCartier : C.embedding ⁻¹ᵁ D.V ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x) :
    C.embedding.app D.V (actualCartierFrameAmbientLift C E σ hSmooth D x hCartier) =
      actualCartierFrameEquation C E x (C.embedding ⁻¹ᵁ D.V) hCartier :=
  (C.embedding.app_surjective D.V D.hV _).choose_spec

/-- SAME produced Cartier equation in both the Omega differential factor and
the actual inverse-Cartier dual metric. This is the actual-unit tensor norm
consumed by native residue Gram/Haar chi,not a formula for an unrelated r. -/
def actualCartierOmegaCanonicalPointNorm
    (x : C.X)
    (hCartier : C.embedding ⁻¹ᵁ D.V ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
    (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)) ≠ 0) :=
  rawOmegaCartierPointNorm C E σ hSmooth D g hD hc q
    (actualCartierFrameAmbientLift C E σ hSmooth D x hCartier) hJ
    (C.embedding ⁻¹ᵁ D.V)
    (le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha))
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
    x hCartier rho otherG hG

end ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric
