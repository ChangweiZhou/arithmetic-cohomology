import RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization

/-! Actual raw arithmetic omegaAdj generator after genuine complex and point
pullback. Narrow consumer of root's checked raw-frame donor. No original
frame/point/evaluation normalization is supplied as a hypothesis. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawTensor
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointCoordinatesSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates_section)

local macro "rawSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawSection)
local macro "rawPoint%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawPointStatement)
elab "unfoldRawPointAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawPointStatement) id

local macro "tensorPoint%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric.tensorPointStatement)
local macro "pointIsoMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointIsoMap)
elab "unfoldTensorPointAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierPointMetric
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric.tensorPointStatement) id

@[irreducible] private def rawTensorStatement {X Y : Scheme.{0}} (f : X ⟶ Y)
    {F G : Y.Modules} {H : X.Modules} {Z : Y.Opens}
    (_T : ModuleTrivialOn (sheafTensor F G) Z) (A : ModuleTrivialOn F Z) (B : ModuleTrivialOn G Z)
    (W : Y.Opens) (hW : W ≤ Z) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) (_hU0 : U ≤ f ⁻¹ᵁ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (hr : Set.range p ⊆ (U : Set X))
    (e : (Scheme.Modules.pullback f).obj (sheafTensor F G) ≅ H)
    (Q : ModuleTrivialOn H U) (delta J : ℂ) : Prop :=
  ∀ rho otherG : ℝ,
    (‖pointCoordinates% H p U pU hp Q
      (pointIsoMap% p e
        (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor F G)) p U hr
          (pulledSection f (sheafTensor F G) W U hU (rawSection% A B W hW))))‖ * Real.exp (-rho)) *
      (Real.exp rho / ‖delta‖ * otherG) = otherG / ‖J‖

private theorem rawTensorStatement_of_point {X Y : Scheme.{0}} (f : X ⟶ Y)
    {F G : Y.Modules} {H : X.Modules} {Z : Y.Opens}
    (T : ModuleTrivialOn (sheafTensor F G) Z) (A : ModuleTrivialOn F Z) (B : ModuleTrivialOn G Z)
    (W : Y.Opens) (hW : W ≤ Z) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) (hU0 : U ≤ f ⁻¹ᵁ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (hr : Set.range p ⊆ (U : Set X))
    (e : (Scheme.Modules.pullback f).obj (sheafTensor F G) ≅ H)
    (Q : ModuleTrivialOn H U) (delta J : ℂ)
    (hraw : rawPoint% f T A B W hW U hU hU0 p pU hp hr)
    (hmetric : tensorPoint% p e U pU hp ((pullbackCoordinates f T).mono hU0) Q delta J) :
    rawTensorStatement f T A B W hW U hU hU0 p pU hp hr e Q delta J := by
  unfoldRawPointAt hraw
  unfoldTensorPointAt hmetric
  unfold rawTensorStatement
  intro rho otherG
  have h := hmetric rho otherG
    (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor F G)) p U hr
      (pulledSection f (sheafTensor F G) W U hU (rawSection% A B W hW)))
  rw [hraw,norm_div,norm_one] at h
  convert h using 1
  ring

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)


attribute [local irreducible] omegaAdjKaehlerIso

/-- On the SAME actual pulled raw normal/PN omegaAdj generator,the canonical
SAME-e differential metric factor times literal Cartier pole factor is
OTHER-support Green weight divided by the SAME original point Jacobian norm.
Every section/unit/map normalization is produced;no comparison is assumed. -/
def actualOmegaCartierRawPointTensorNorm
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
      complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ W) :=
  rawTensorStatement_of_point (complexFibreι C.toProjectiveFlatRelativeCurve σ)
    (omegaAdjFrame C D.j D.a)
    ((serreChartCoordinates (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) D.j).mono inf_le_left)
    ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C D.a)).mono inf_le_right)
    W hW (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) hU
    (hD.trans D.dom_le_omega)
    (q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) q.val rfl
    (by rintro _ ⟨x,rfl⟩; exact (q.val x).property)
    (omegaAdjKaehlerIso C σ hSmooth)
    ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc)
    (originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc).e _ le_rfl
        (originalDifferential C σ hSmooth D g hD r)))
    (originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD r))
    (CanonicalRawPoint.actualOmegaAdjRawPointCoordinate C σ hSmooth D g hD q W hW hU)
    (CanonicalTensorPointMetric.actualOmegaCartierPointTensorNorm C σ hSmooth D g hD hc q r hJ)
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawTensor
