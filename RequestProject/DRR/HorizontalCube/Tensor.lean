module

public import RequestProject.DRR.HorizontalIteration.RelativeRR

/-!
# Actual tensor comparisons for horizontal divisor words

The positive twist construction uses a common cover with the background line.
Uniqueness of the inverse of the actual immersion ideal compares these choices.
All comparisons below are isomorphisms of actual module sheaves; only their
existence, not monoidal coherence, is used in the ensuing Picard-class theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

def CurveLine.tensor (L M : CurveLine C) : CurveLine C :=
  ⟨sheafTensor L.sheaf M.sheaf, sheafTensor_locallyRankOne _ _ L.rankOne M.rankOne⟩

def CurveLine.inverse (L : CurveLine C) : CurveLine C :=
  ⟨lineInverse L.sheaf L.rankOne, lineInverse_locallyRankOne _ _⟩

theorem lambda_congr {L M : CurveLine C} (e : L.sheaf ≅ M.sheaf) :
    L.lambda C = M.lambda C := curveLambda_congr C e L.rankOne M.rankOne

theorem norm_congr (E : RelEffCartierDivisor C.f) {L M : CurveLine C}
    (e : L.sheaf ≅ M.sheaf) : L.norm C E = M.norm C E :=
  curveNormLine_congr C E e L.rankOne M.rankOne

theorem norm_tensor (E : RelEffCartierDivisor C.f) (L M : CurveLine C) :
    (L.tensor C M).norm C E = L.norm C E * M.norm C E :=
  curveNormLine_tensor C E L.sheaf M.sheaf L.rankOne M.rankOne

def tensorUnitIso (L : CurveLine C) :
    ((unitLine C).tensor C L).sheaf ≅ L.sheaf := sheafTensorLeftUnitIso _

def tensorInverseIso (L : CurveLine C) :
    (L.tensor C (L.inverse C)).sheaf ≅ (unitLine C).sheaf :=
  lineInverseEvaluation L.sheaf L.rankOne

def upUnitFrameIso (E : RelEffCartierDivisor C.f) (N M : CurveLine C) :
    twistUpUnit C E N.sheaf N.rankOne ≅ twistUpUnit C E M.sheaf M.rankOne :=
  inverseLineIso _ _ _ E.cartier
    (twistUpUnit_locallyRankOne C E N.sheaf N.rankOne)
    (twistUpUnit_locallyRankOne C E M.sheaf M.rankOne)
    (divisorFrames C E N.sheaf N.rankOne).tensorInvGIso
    (divisorFrames C E M.sheaf M.rankOne).tensorInvGIso

/-- The positive divisor factor uses the unit background, independently of `N`. -/
def upFactorIso (E : RelEffCartierDivisor C.f) (N : CurveLine C) :
    (((unitLine C).up C E).tensor C N).sheaf ≅ (N.up C E).sheaf := by
  let O := unitLine C
  let p := twistUpUnit C E O.sheaf O.rankOne
  let op : (O.up C E).sheaf ≅ p :=
    (twistUpTensorIso C E O.sheaf O.rankOne).symm ≪≫ sheafTensorRightUnitIso p
  exact sheafTensorIso op (Iso.refl N.sheaf) ≪≫
    sheafTensorIso (upUnitFrameIso C E O N) (Iso.refl N.sheaf) ≪≫
    twistUpTensorIso C E N.sheaf N.rankOne

def downFactorIso (E : RelEffCartierDivisor C.f) (N : CurveLine C) :
    (((unitLine C).down C E).tensor C N).sheaf ≅ (N.down C E).sheaf :=
  twistDownTensorIso E.ι N.sheaf N.rankOne

/-- Cancelling `L` against its actual inverse leaves `ω`. -/
def tensorSerreCancelIso (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve) :
    (L.tensor C.toProjectiveFlatRelativeCurve
      ((omegaLine C).tensor C.toProjectiveFlatRelativeCurve
        (L.inverse C.toProjectiveFlatRelativeCurve))).sheaf ≅ (omegaLine C).sheaf :=
  (tensorAssocLineIso _ _ _ L.rankOne (omegaLine C).rankOne
    (L.inverse C.toProjectiveFlatRelativeCurve).rankOne).symm ≪≫
    sheafTensorIso (tensorCommLineIso _ _ L.rankOne (omegaLine C).rankOne) (Iso.refl _) ≪≫
    tensorAssocLineIso _ _ _ (omegaLine C).rankOne L.rankOne
      (L.inverse C.toProjectiveFlatRelativeCurve).rankOne ≪≫
    sheafTensorIso (Iso.refl _) (tensorInverseIso C.toProjectiveFlatRelativeCurve L) ≪≫
    sheafTensorRightUnitIso _

end ArithCoh.DRR.HorizontalIteration
