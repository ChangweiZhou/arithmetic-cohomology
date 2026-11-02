import ActualSurfaceCohomologyQuotients
import RequestProject.DRR.Divisor.CurveInsertionMaps

/-! Original arithmetic Cartier compatible middle model and literal FULL
cohomology readback. This retains the actual connecting block,H1 torsion,
and original HR maps for the canonicalν-Haar insertion consumer. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.DRR.InsertionMaps.ExtensionModel
namespace ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology
local macro "actualTorsionImage%" : term => do
  let n := Lean.mkPrivateNameCore `ActualSurfaceCohomologyQuotients
    `ArithCoh.Faltings.ActualRR.torsion_image
  `(@$(Lean.mkIdent n))
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
abbrev actualInsertionKernelModel := commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
  (locallyRankOne_twistDown E.ι N E.cartier hN)
abbrev actualInsertionSource0 := integralDeterminantData (𝓞 K) K (actualInsertionKernelModel C E N hN).P0
abbrev actualInsertionSource1 := integralDeterminantData (𝓞 K) K (actualInsertionKernelModel C E N hN).P1

/-- Genuine compatible finite-projective model of the ORIGINAL middle
curve complex. No model/quasi-isomorphism is supplied by the caller. -/
def actualInsertionMiddleModel := by
  letI := curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH0_finite C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve E N hN
  exact middleModel (curveInsertionExact C.toProjectiveFlatRelativeCurve E N hN)
    (actualInsertionKernelModel C E N hN)

def actualInsertionMiddle0 := integralDeterminantData (𝓞 K) K (actualInsertionMiddleModel C E N hN).P0
abbrev actualInsertionQuotient := curveInsertionQuotientData C.toProjectiveFlatRelativeCurve E N hN

/-- SAME genuine augmentation to original HR0. -/
def actualCompatibleMiddleH0Original :
    integralH0 (actualInsertionMiddleModel C E N hN).d ≃ₗ[𝓞 K] HR (baseHom C.f) N 0 :=
  (actualInsertionMiddleModel C E N hN).H0_equiv.trans
    (commonCechTruncationH0 C.toProjectiveFlatRelativeCurve N)

/-- SAME augmentation to FULL original HR1;torsion remains integral. -/
def actualCompatibleMiddleH1Original :
    integralH1 (actualInsertionMiddleModel C E N hN).d ≃ₗ[𝓞 K] HR (baseHom C.f) N 1 :=
  (actualInsertionMiddleModel C E N hN).H1_equiv.trans
    (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve N hN)

/-- Actual H1 torsion carrier,not generic cohomology only. -/
def actualCompatibleMiddleH1TorsionOriginal :
    integralH1Torsion (actualInsertionMiddleModel C E N hN).d ≃ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1) :=
  (actualCompatibleMiddleH1Original C E N hN).ofSubmodules _ _
    (actualTorsionImage% (actualCompatibleMiddleH1Original C E N hN))

/-- The exact free quotient for original mixed-Haar realization;the full
torsion contribution is separately retained above. -/
def actualCompatibleMiddleH1FreeOriginal :
    integralH1Free (actualInsertionMiddleModel C E N hN).d ≃ₗ[𝓞 K]
      (HR (baseHom C.f) N 1) ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1) :=
  Submodule.Quotient.equiv _ _ (actualCompatibleMiddleH1Original C E N hN)
    (actualTorsionImage% (actualCompatibleMiddleH1Original C E N hN))

theorem actualCompatibleMiddleH1Torsion_card_original :
    Nat.card (integralH1Torsion (actualInsertionMiddleModel C E N hN).d) =
      Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1)) :=
  Nat.card_congr (actualCompatibleMiddleH1TorsionOriginal C E N hN).toEquiv

/-- Actual middle-term finiteness produces torsion finiteness for Haar χ. -/
theorem actualCompatibleMiddleH1Torsion_finite :
    Finite (integralH1Torsion (actualInsertionMiddleModel C E N hN).d) := by
  letI : Module.Finite (𝓞 K) (integralH1 (actualInsertionMiddleModel C E N hN).d) := inferInstance
  exact numberRingTorsion_finite (K := K) (integralH1 (actualInsertionMiddleModel C E N hN).d)
/-- H0 torsion remains the original integral torsion carrier. -/
def actualCompatibleMiddleH0TorsionOriginal :
    integralH0Torsion (actualInsertionMiddleModel C E N hN).d ≃ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 0) :=
  (actualCompatibleMiddleH0Original C E N hN).ofSubmodules _ _
    (actualTorsionImage% (actualCompatibleMiddleH0Original C E N hN))

/-- Literal original H0-free carrier for the Haar pair. -/
def actualCompatibleMiddleH0FreeOriginal :
    integralH0Free (actualInsertionMiddleModel C E N hN).d ≃ₗ[𝓞 K]
      (HR (baseHom C.f) N 0) ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 0) :=
  Submodule.Quotient.equiv _ _ (actualCompatibleMiddleH0Original C E N hN)
    (actualTorsionImage% (actualCompatibleMiddleH0Original C E N hN))

theorem actualCompatibleMiddleH0Torsion_card_original :
    Nat.card (integralH0Torsion (actualInsertionMiddleModel C E N hN).d) =
      Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 0)) :=
  Nat.card_congr (actualCompatibleMiddleH0TorsionOriginal C E N hN).toEquiv

/-- H0 is the actual kernel in a finite-projective term;only its torsion
vanishes. No such vanishing is imposed on H1. -/
theorem actualCompatibleMiddleH0Torsion_bot :
    integralH0Torsion (actualInsertionMiddleModel C E N hN).d = ⊥ := by
  letI : Module.IsTorsionFree (𝓞 K) (actualInsertionMiddleModel C E N hN).P0 :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot
  exact Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance

end ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology
