import RequestProject.Faltings.Calculus.ActualCartierDifferentialPointCoordinate
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Whole SAME-e metric cancellation on actual original point fibres.
The Green logarithmic regular part and OTHER-support product enter as values,
not as an isometry premise;the actual Green specialization remains explicit.
The original Cartier inverse-unit norm has separately been produced via SAME
canonical dual evaluation,so this is its immediate tensor norm receiver. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)

local macro "pointIsoMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointIsoMap)

local macro "pointWhole%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.wholePointStatement)

elab "unfoldPointWholeAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let fvarId ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.wholePointStatement) fvarId


private theorem scalarPoleCancel (x y delta J : ℂ) (rho otherG : ℝ)
    (h : ‖x/delta‖*otherG = ‖y/J‖*otherG) :
    (‖x‖ * Real.exp (-rho)) * (Real.exp rho / ‖delta‖ * otherG) = ‖y/J‖*otherG := by
  have he : Real.exp (-rho) * Real.exp rho = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = (‖x‖/‖delta‖)*(Real.exp (-rho)*Real.exp rho)*otherG := by ring
    _ = ‖x/delta‖*otherG := by rw [he,mul_one,norm_div]
    _ = _ := h

/-- Opaque only to elaboration:literal whole actual point-vector metric
formula,no supplied equality/interface. -/
@[irreducible] private def tensorPointStatement {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U) (delta J : ℂ) : Prop :=
  ∀ (rho otherG : ℝ) (v : GeometricComplexPointFibre F p),
    (‖pointCoordinates% G p U pU hp B (pointIsoMap% p e v)‖ * Real.exp (-rho)) *
      (Real.exp rho / ‖delta‖ * otherG) =
    ‖pointCoordinates% F p U pU hp A v / J‖ * otherG

private theorem tensorPointStatement_of_div {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U) (delta J : ℂ)
    (h : ∀ (weight : ℝ) (v : GeometricComplexPointFibre F p),
      ‖pointCoordinates% G p U pU hp B (pointIsoMap% p e v)/delta‖*weight =
      ‖pointCoordinates% F p U pU hp A v/J‖*weight) :
    tensorPointStatement p e U pU hp A B delta J := by
  unfold tensorPointStatement
  intro rho otherG v
  exact scalarPoleCancel _ _ delta J rho otherG (h otherG v)


private theorem tensorPointStatement_of_whole {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U) (delta J : ℂ)
    (h : pointWhole% p e U pU hp A B delta J) :
    tensorPointStatement p e U pU hp A B delta J := by
  unfoldPointWholeAt h
  exact tensorPointStatement_of_div p e U pU hp A B delta J h.2

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
attribute [local irreducible] omegaAdjKaehlerIso

/-- EVERY actual omegaAdj point vector:product of SAME-e differential norm
and literal inverse-Cartier pole coefficient equals original coefficient/J
norm times OTHER-support weight. No norm comparison or isometry is supplied.
Use rho=-Re(actual Green regular part);the same Cartier derivative is the
one identified by actualOriginalDifferential_point_deriv. -/
def actualOmegaCartierPointTensorNorm
    (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
    (r : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,D.V))
    (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD r) ≠ 0) := by
  let U := Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g
  let F := complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
  let G := (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler
  let p := q.val ≫ U.ι
  let A := (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).mono
    (hD.trans D.dom_le_omega)
  let B := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc
  let delta := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (B.e U le_rfl (originalDifferential C σ hSmooth D g hD r))
  let J := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (originalJacobian C σ hSmooth D g hD r)
  let e := omegaAdjKaehlerIso C σ hSmooth
  have h := CanonicalPointFibre.actualPoint_omegaAdjKaehler_pointFibre_div_jacobian
    C σ hSmooth D g hD hc q r hJ

  have result : tensorPointStatement p e U q.val rfl A B delta J :=
    tensorPointStatement_of_whole p e U q.val rfl A B delta J h
  exact result
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric
