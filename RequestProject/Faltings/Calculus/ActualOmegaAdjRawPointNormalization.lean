import RequestProject.Faltings.Calculus.ActualOmegaCartierPointMetric

/-! Actual raw arithmetic omegaAdj generator after genuine complex and point
pullback. Narrow consumer of root's checked raw-frame donor. No original
frame/point/evaluation normalization is supplied as a hypothesis. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Mumford.ExternalTensorSections
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointCoordinatesSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates_section)

private def rawSection {Y : Scheme.{0}} {F G : Y.Modules} {Z : Y.Opens}
    (A : ModuleTrivialOn F Z) (B : ModuleTrivialOn G Z) (W : Y.Opens) (hW : W ≤ Z) :
    Γ(sheafTensor F G,W) := sheafTensorSection F G W
      ((A.e W hW).symm 1 ⊗ₜ[Γ(Y,W)] (B.e W hW).symm 1)

/-- Literal coordinate of actual pulled raw section,opaque only to avoid
expanding the actual global sheaf constructors during elaboration. -/
@[irreducible] private def rawPointStatement {X Y : Scheme.{0}} (f : X ⟶ Y)
    {F G : Y.Modules} {Z : Y.Opens}
    (T : ModuleTrivialOn (sheafTensor F G) Z) (A : ModuleTrivialOn F Z) (B : ModuleTrivialOn G Z)
    (W : Y.Opens) (hW : W ≤ Z) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) (hU0 : U ≤ f ⁻¹ᵁ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (hr : Set.range p ⊆ (U : Set X)) : Prop :=
  pointCoordinates% ((Scheme.Modules.pullback f).obj (sheafTensor F G)) p U pU hp
    ((pullbackCoordinates f T).mono hU0)
    (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor F G)) p U hr
      (pulledSection f (sheafTensor F G) W U hU (rawSection A B W hW))) = 1

private theorem rawPointStatement_of_tensor {X Y : Scheme.{0}} (f : X ⟶ Y)
    {F G : Y.Modules} (hF : LocallyRankOne F) (hG : LocallyRankOne G) {Z : Y.Opens}
    (T : ModuleTrivialOn (sheafTensor F G) Z) (A : ModuleTrivialOn F Z) (B : ModuleTrivialOn G Z)
    (hT : T = tensorFrame hF hG A B)
    (W : Y.Opens) (hW : W ≤ Z) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) (hU0 : U ≤ f ⁻¹ᵁ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (hr : Set.range p ⊆ (U : Set X)) :
    rawPointStatement f T A B W hW U hU hU0 p pU hp hr := by
  have hb : T.e W hW (rawSection A B W hW) = 1 := by
    rw [hT]
    unfold rawSection
    rw [tensorFrame_tmul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,mul_one]
  have hc : (pullbackCoordinates f T).e U hU0
      (pulledSection f (sheafTensor F G) W U hU (rawSection A B W hW)) = 1 := by
    rw [pullbackCoordinates_pulled f T hW U hU hU0,hb,map_one]
  have hs := pointCoordinatesSection% ((Scheme.Modules.pullback f).obj (sheafTensor F G)) p U pU hp hr
    ((pullbackCoordinates f T).mono hU0)
    (pulledSection f (sheafTensor F G) W U hU (rawSection A B W hW))
  unfold rawPointStatement
  simpa only [ModuleTrivialOn.mono,hc,map_one] using hs

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)

/-- The literal original normal/PN raw generator has coordinate ONE after
actual arithmetic→complex→point adjunction units,in the SAME raw frame used
by global omegaAdjKaehlerIso. No frame/point compatibility premise is added. -/
def actualOmegaAdjRawPointCoordinate
    (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
    (W : C.X.Opens)
    (hW : W ≤ conormalCover C D.j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension D.a)
    (hU : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
      complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ W) :=
  rawPointStatement_of_tensor (complexFibreι C.toProjectiveFlatRelativeCurve σ)
    (arithmeticNormalDeterminant_locallyRankOne C) (arithmeticAmbientCanonical_locallyRankOne C)
    (omegaAdjFrame C D.j D.a)
    ((serreChartCoordinates (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) D.j).mono inf_le_left)
    ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C D.a)).mono inf_le_right)
    rfl W hW (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) hU
    (hD.trans D.dom_le_omega)
    (q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) q.val rfl
    (by rintro _ ⟨x,rfl⟩; exact (q.val x).property)
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint
