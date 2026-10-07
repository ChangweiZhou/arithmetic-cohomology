module

public import RequestProject.SerreLambda.CurveCechAnchorSections
public import RequestProject.SerreLambda.CechAlternatingOrderedComparison

/-! The actual arithmetic common complex is compared to the original ordered
Čech complex on its geometric anchor cover. The two steps are literal
pushforward sections and the signed alternating/ordered convention map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.PNSerre ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

section Composition
variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 T0 T1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dT : T0 →ₗ[R] T1}

/-- Compose actual two-term equivalences before specializing to geometric
section types, avoiding expansion of their concrete homotopy proofs. -/
def twoTermHomotopyEquivTrans (e : TwoTermHomotopyEquiv dP dQ)
    (a : TwoTermHomotopyEquiv dQ dT) : TwoTermHomotopyEquiv dP dT where
  hom := a.hom.comp e.hom
  inv := e.inv.comp a.inv
  homInvId := ((a.homInvId.compRight (e := e.hom)).compLeft
    (e := e.inv)).trans e.homInvId
  invHomId := ((e.invHomId.compRight (e := a.inv)).compLeft
    (e := a.hom)).trans a.invHomId
end Composition

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)

/-- The fixed ambient pushforward complex and the genuine ordered complex on
the preimage affine cover are connected by an explicit chain equivalence. -/
def curveAnchorOrderedEquiv :
    TwoTermHomotopyEquiv (commonCechTruncation C L)
      (cechComplexR (baseHom C.f) L (curveAnchorAffineCover C)) :=
  twoTermHomotopyEquivTrans (curveAnchorTruncationEquiv C L)
    (alternatingOrderedHomotopyEquiv (baseAction (baseHom C.f) L) (curveAnchorOpenSys C))

theorem curveAnchorOrderedEquiv_isQuasiIso :
    IsQuasiIso (curveAnchorOrderedEquiv C L).hom :=
  (curveAnchorOrderedEquiv C L).isQuasiIso

/-- Retain the actual finite projective complex and its full differential,
changing only its geometric realization by the proved section-level map. -/
def curveAnchorOrderedModel
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L (curveAnchorAffineCover C)) where
  P0 := M.P0
  P1 := M.P1
  d := M.d
  toC := (curveAnchorOrderedEquiv C L).hom.comp M.toC
  quasiIso := (curveAnchorOrderedEquiv_isQuasiIso C L).comp M.quasiIso

@[simp] theorem curveAnchorOrderedModel_d
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    (curveAnchorOrderedModel C L M).d = M.d := rfl

end ArithCoh.SerreLambda
